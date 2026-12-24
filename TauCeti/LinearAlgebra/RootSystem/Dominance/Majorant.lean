/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Chamber
import TauCeti.LinearAlgebra.RootSystem.Base.SimplePairing
import TauCeti.LinearAlgebra.RootSystem.Finite.CanonicalBilinear

/-!
# The least dominant majorant

Let `b` be a base of a finite root pairing over an ordered field, `x` a weight and `mᵢ` a number for
each simple root `αᵢ`. Among the dominant weights `x - ∑ᵢ cᵢ αᵢ` with `c ≤ m` there is one for which
all `cᵢ` are as large as possible. It is the least dominant weight above
`x - ∑ᵢ mᵢ αᵢ` in the order defined by the cone of the simple roots. It lies on the wall of `αᵢ`
whenever `cᵢ ≠ mᵢ`, and this property characterizes it.

For type `A` this is the least concave majorant of a function on `{0, …, n}`, which is linear
wherever it exceeds the function.

## Main results

* `RootPairing.Base.nonpos_of_forall_pos_coroot'_nonpos`: the maximum principle for the Cartan
  matrix. If `⟨∑ⱼ yⱼ αⱼ, αᵢ^∨⟩ ≤ 0` for each `i` with `yᵢ > 0`, then `y ≤ 0`.
* `RootPairing.Base.exists_sub_sum_mem_dominantChamber`: existence of `c ≤ m` such that
  `x - ∑ᵢ cᵢ αᵢ` is dominant and lies on the wall of `αᵢ` whenever `cᵢ ≠ mᵢ`.
* `RootPairing.Base.le_of_forall_le_or_coroot'_nonpos`: comparison. If `c ≤ m` and `x - ∑ᵢ cᵢ αᵢ` is
  dominant, then `c ≤ d` for every `d` such that for each `i` either `mᵢ ≤ dᵢ` or
  `⟨x - ∑ⱼ dⱼ αⱼ, αᵢ^∨⟩ ≤ 0`.

## References

* C.-L. Chai, *Newton polygons as lattice points*, Amer. J. Math. 122 (2000), Theorem 6.5 and
  Lemma 6.2(i).
-/

public section

open Finset

namespace RootPairing.Base

variable {ι K M N : Type*} [Finite ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] {P : RootPairing ι K M N}
  (b : P.Base)

/-- **The maximum principle for the Cartan matrix.** If `⟨∑ⱼ yⱼ αⱼ, αᵢ^∨⟩ ≤ 0` for each simple root
`αᵢ` with `yᵢ > 0`, then `y ≤ 0`. -/
theorem nonpos_of_forall_pos_coroot'_nonpos {y : ι → K}
    (hy : ∀ i ∈ b.support, 0 < y i → P.coroot' i (∑ j ∈ b.support, y j • P.root j) ≤ 0) {i : ι}
    (hi : i ∈ b.support) : y i ≤ 0 := by
  have := Fintype.ofFinite ι
  -- The positive part of `y` satisfies the hypothesis of the anisotropy lemma.
  have h0 : ∑ j ∈ b.support, (y j)⁺ • P.root j = 0 := by
    refine P.sum_smul_root_eq_zero_of_forall_mul_coroot'_nonpos fun i hi ↦ ?_
    obtain hyi | hyi := le_or_gt (y i) 0
    · simp [posPart_eq_zero.mpr hyi]
    refine mul_nonpos_of_nonneg_of_nonpos (posPart_nonneg _) (le_trans ?_ (hy i hi hyi))
    simp only [map_sum, map_smul, smul_eq_mul, root_coroot'_eq_pairing]
    refine sum_le_sum fun j hj ↦ ?_
    obtain rfl | hij := eq_or_ne j i
    · rw [posPart_eq_self.mpr hyi.le]
    · exact mul_le_mul_of_nonpos_right (le_posPart _) (b.pairing_le_zero_of_ne hij hj hi)
  exact posPart_eq_zero.mp (linearIndepOn_finset_iff.mp b.linearIndepOn_root _ h0 i hi)

/-- **Comparison.** If `c ≤ m` and `x - ∑ᵢ cᵢ αᵢ` is dominant, then `c ≤ d` for every `d` such that
for each simple root `αᵢ` either `mᵢ ≤ dᵢ` or `⟨x - ∑ⱼ dⱼ αⱼ, αᵢ^∨⟩ ≤ 0`. -/
theorem le_of_forall_le_or_coroot'_nonpos {x : M} {c d m : ι → K} (hm : ∀ i ∈ b.support, c i ≤ m i)
    (hc : x - ∑ i ∈ b.support, c i • P.root i ∈ dominantChamber P b)
    (hd : ∀ i ∈ b.support, m i ≤ d i ∨ P.coroot' i (x - ∑ j ∈ b.support, d j • P.root j) ≤ 0)
    {i : ι} (hi : i ∈ b.support) : c i ≤ d i := by
  refine sub_nonpos.mp (b.nonpos_of_forall_pos_coroot'_nonpos (y := c - d) (fun k hk hlt ↦ ?_) hi)
  have h := ((hd k hk).resolve_left fun h ↦
    (sub_pos.mp hlt).not_ge ((hm k hk).trans h)).trans ((mem_dominantChamber _ _ _).mp hc k hk)
  simp only [Pi.sub_apply, sub_smul, sum_sub_distrib, map_sub] at h ⊢
  linarith

/-- For every set `J` of simple roots and numbers `mᵢ` there is `c` such that `x - ∑ᵢ cᵢ αᵢ` lies on
the walls of `J` and `cᵢ = mᵢ` off `J`. This linear system is regular by the maximum principle. -/
private theorem exists_coroot'_sub_sum_eq_zero (x : M) (m : ι → K) {J : Finset ι}
    (hJ : J ⊆ b.support) : ∃ c : ι → K,
      (∀ i ∈ J, P.coroot' i (x - ∑ j ∈ b.support, c j • P.root j) = 0) ∧ ∀ i ∉ J, c i = m i := by
  classical
  let f (c : ι → K) : M := ∑ i ∈ b.support, c i • P.root i
  let T : (ι → K) →ₗ[K] ι → K := LinearMap.pi fun i ↦ if i ∈ J then
    P.coroot' i ∘ₗ ∑ j ∈ b.support, (LinearMap.proj j).smulRight (P.root j) else LinearMap.proj i
  have hT (c : ι → K) (i : ι) : T c i = if i ∈ J then P.coroot' i (f c) else c i := by
    by_cases hi : i ∈ J <;> simp [T, f, hi]
  have hle {y : ι → K} (hy : T y = 0) {i : ι} (hi : i ∈ b.support) : y i ≤ 0 := by
    refine b.nonpos_of_forall_pos_coroot'_nonpos (fun k _ hpos ↦ ?_) hi
    have h := congrFun hy k
    rw [hT] at h
    split_ifs at h
    · exact h.le
    · exact absurd h hpos.ne'
  have hinj : Function.Injective T := (injective_iff_map_eq_zero T).mpr fun y hy ↦ funext fun i ↦
    if hi : i ∈ b.support then
      (hle hy hi).antisymm (neg_nonpos.mp (hle (y := -y) (by rw [map_neg, hy, neg_zero]) hi))
    else by simpa [hT, mt (@hJ i) hi] using congrFun hy i
  obtain ⟨c, hc⟩ := LinearMap.injective_iff_surjective.mp hinj
    fun i ↦ if i ∈ J then P.coroot' i x else m i
  refine ⟨c, fun i hi ↦ ?_, fun i hi ↦ by simpa [hT, hi] using congrFun hc i⟩
  rw [map_sub, sub_eq_zero]
  have h := congrFun hc i
  simp only [hT, hi, ↓reduceIte] at h
  exact h.symm

/-- **The least dominant majorant.** For every weight `x` and numbers `mᵢ` there is `c ≤ m` such
that `x - ∑ᵢ cᵢ αᵢ` is dominant and lies on the wall of `αᵢ` whenever `cᵢ ≠ mᵢ`. By
`RootPairing.Base.le_of_forall_le_or_coroot'_nonpos` it is unique on the simple roots, and
`d ≤ c` for every `d ≤ m` with `x - ∑ᵢ dᵢ αᵢ` dominant. -/
theorem exists_sub_sum_mem_dominantChamber (x : M) (m : ι → K) :
    ∃ c : ι → K, (∀ i ∈ b.support, c i ≤ m i) ∧
      x - ∑ i ∈ b.support, c i • P.root i ∈ dominantChamber P b ∧
      ∀ i ∈ b.support, c i = m i ∨ P.coroot' i (x - ∑ j ∈ b.support, c j • P.root j) = 0 := by
  classical
  let f (c : ι → K) : M := ∑ i ∈ b.support, c i • P.root i
  -- Take `J` maximal such that the solution is still at most `m`.
  let S : Set (Finset ι) := {J | J ⊆ b.support ∧ ∃ c : ι → K, (∀ i ∈ b.support, c i ≤ m i) ∧
    (∀ i ∈ J, P.coroot' i (x - f c) = 0) ∧ ∀ i ∉ J, c i = m i}
  obtain ⟨J, ⟨hJ, c, hcm, hcJ, hcm'⟩, hmax⟩ := S.toFinite.exists_maximal
    ⟨∅, empty_subset _, m, fun _ _ ↦ le_rfl, by simp⟩
  refine ⟨c, hcm, (mem_dominantChamber _ _ _).mpr fun i hi ↦ ?_,
    fun i _ ↦ (em (i ∈ J)).symm.imp (hcm' i) (hcJ i)⟩
  -- A simple root at which `x - ∑ cᵢ αᵢ` is negative could be added to `J`.
  by_contra! hneg
  have hiJ : i ∉ J := fun h ↦ hneg.ne (hcJ i h)
  have hJ' := insert_subset hi hJ
  obtain ⟨c', hc'J, hc'm⟩ := b.exists_coroot'_sub_sum_eq_zero x m hJ'
  have hle {k : ι} (hk : k ∈ b.support) : c' k ≤ c k := by
    refine sub_nonpos.mp (b.nonpos_of_forall_pos_coroot'_nonpos (y := c' - c) (fun k _ hlt ↦ ?_) hk)
    have hk' : k ∈ insert i J := by
      by_contra hk'
      exact (sub_pos.mp hlt).ne ((hcm' k (mt mem_insert_of_mem hk')).trans (hc'm k hk').symm)
    have h : P.coroot' k (x - f c) ≤ 0 := by
      obtain rfl | hkJ := mem_insert.mp hk'
      · exact hneg.le
      · exact (hcJ k hkJ).le
    have h' := hc'J k hk'
    simp only [f, Pi.sub_apply, sub_smul, sum_sub_distrib, map_sub] at h h' ⊢
    linarith
  exact hiJ (hmax ⟨hJ', c', fun k hk ↦ (hle hk).trans (hcm k hk), hc'J, hc'm⟩
    (subset_insert i J) (mem_insert_self i J))

end RootPairing.Base
