/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Chamber
public import TauCeti.LinearAlgebra.RootSystem.Component.Basic
public import TauCeti.LinearAlgebra.RootSystem.Dominance
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Based.Aut
import TauCeti.LinearAlgebra.RootSystem.Base.SimplePairing
import TauCeti.LinearAlgebra.RootSystem.Base.SpanInt
import TauCeti.LinearAlgebra.RootSystem.Component.Base
import TauCeti.LinearAlgebra.RootSystem.Finite.CanonicalBilinear
import TauCeti.LinearAlgebra.RootSystem.Indivisible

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
* `RootPairing.Base.nonneg_of_sum_smul_root_mem_dominantChamber` and
  `RootPairing.rootConeLE_zero_of_mem_dominantChamber`: a dominant combination of simple roots has
  nonnegative coefficients, so a dominant weight in the span of the roots is `≥ 0` in the order
  defined by the cone of the simple roots.
* `RootPairing.Base.pos_of_sum_smul_root_mem_dominantChamber`: if a simple root occurs with positive
  coefficient in a dominant combination of simple roots, so does every simple root of the same
  irreducible component.
* `RootPairing.Base.exists_sub_sum_mem_dominantChamber`: existence of `c ≤ m` such that
  `x - ∑ᵢ cᵢ αᵢ` is dominant and lies on the wall of `αᵢ` whenever `cᵢ ≠ mᵢ`.
* `RootPairing.Base.le_of_forall_le_or_coroot'_nonpos`: comparison. If `c ≤ m` and `x - ∑ᵢ cᵢ αᵢ` is
  dominant, then `c ≤ d` for every `d` such that for each `i` either `mᵢ ≤ dᵢ` or
  `⟨x - ∑ⱼ dⱼ αⱼ, αᵢ^∨⟩ ≤ 0`.
* `RootPairing.Base.smul_sub_sum_eq_self`: if `x` and `m` are invariant under a based automorphism,
  so is the least dominant majorant.

## References

* C.-L. Chai, *Newton polygons as lattice points*, Amer. J. Math. 122 (2000), Theorem 6.5 and
  Lemma 6.2(i).
-/

public section

open Finset Pointwise TauCeti

namespace RootPairing.Base

variable {ι R M N : Type*} [Finite ι] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}
  (b : P.Base)

/-- **The maximum principle for the Cartan matrix.** If `⟨∑ⱼ yⱼ αⱼ, αᵢ^∨⟩ ≤ 0` for each simple root
`αᵢ` with `yᵢ > 0`, then `y ≤ 0`. -/
theorem nonpos_of_forall_pos_coroot'_nonpos {y : ι → R}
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

variable {b} in
/-- **The coefficients of a dominant combination of simple roots are nonnegative.** -/
theorem nonneg_of_sum_smul_root_mem_dominantChamber {c : ι → R}
    (hc : ∑ i ∈ b.support, c i • P.root i ∈ dominantChamber P b) {i : ι} (hi : i ∈ b.support) :
    0 ≤ c i := by
  refine neg_nonpos.mp (b.nonpos_of_forall_pos_coroot'_nonpos (y := -c) (fun j hj _ ↦ ?_) hi)
  simpa only [Pi.neg_apply, neg_smul, sum_neg_distrib, map_neg, neg_nonpos] using
    (mem_dominantChamber P b _).mp hc j hj

/-- If `αⱼ` does not occur in a nonnegative combination `x` of simple roots, then
`⟨x, αⱼ^∨⟩ ≤ cᵢ ⟨αᵢ, αⱼ^∨⟩` for the coefficient `cᵢ` of every simple root `αᵢ`. -/
theorem coroot'_sum_smul_root_le_mul_pairing {ι R M N : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {P : RootPairing ι R M N} {b : P.Base} {c : ι → R} (hc : ∀ i ∈ b.support, 0 ≤ c i) {i j : ι}
    (hi : i ∈ b.support) (hj : j ∈ b.support) (hcj : c j = 0) :
    P.coroot' j (∑ k ∈ b.support, c k • P.root k) ≤ c i * P.pairing i j := by
  classical
  simp only [map_sum, map_smul, smul_eq_mul, root_coroot'_eq_pairing]
  rw [← add_sum_erase _ _ hi]
  refine add_le_of_nonpos_right (sum_nonpos fun k hk ↦ ?_)
  obtain ⟨-, hk⟩ := mem_erase.mp hk
  obtain rfl | hkj := eq_or_ne k j
  · simp [hcj]
  · exact mul_nonpos_of_nonneg_of_nonpos (hc k hk) (b.pairing_le_zero_of_ne hkj hk hj)

variable {b} in
/-- **Positivity spreads over an irreducible component**: if a simple root `αᵢ` occurs with positive
coefficient in a dominant combination of simple roots, then so does every simple root of the
irreducible component of `αᵢ`. -/
theorem pos_of_sum_smul_root_mem_dominantChamber [P.IsCrystallographic] {c : ι → R}
    (hc : ∑ i ∈ b.support, c i • P.root i ∈ dominantChamber P b) {i j : ι} (hi : i ∈ b.support)
    (hj : j ∈ b.support) (hij : P.componentOf i = P.componentOf j) (hci : 0 < c i) : 0 < c j := by
  have := b.isReduced
  have h : (diagramGraph b.cartanMatrix).Reachable ⟨i, hi⟩ ⟨j, hj⟩ :=
    b.reachable_nonorthogonalGraph_iff.mp (SimpleGraph.ConnectedComponent.exact hij)
  rw [b.diagramGraph_cartanMatrix_eq_comap, SimpleGraph.reachable_iff_reflTransGen] at h
  -- It suffices to pass from a simple root `αₖ` to a neighbour `αₗ` in the Dynkin diagram.
  refine h.head_induction_on (motive := fun (k : b.support) _ ↦ 0 < c k → 0 < c j) id
    (fun {k l} hkl _ ih hk ↦ ih ?_) hci
  refine (nonneg_of_sum_smul_root_mem_dominantChamber hc l.property).lt_of_ne' fun hl ↦ ?_
  obtain ⟨hne, horth⟩ := P.nonorthogonalGraph_adj.mp hkl
  have hpair : P.pairing k l < 0 := (b.pairing_le_zero_of_ne hne k.property l.property).lt_of_ne
    fun h0 ↦ horth ⟨h0, P.pairing_eq_zero_iff'.mp h0⟩
  exact (((mem_dominantChamber P b _).mp hc l l.property).trans
    (coroot'_sum_smul_root_le_mul_pairing (fun _ ↦ nonneg_of_sum_smul_root_mem_dominantChamber hc)
      k.property l.property hl)).not_gt (mul_neg_of_pos_of_neg hk hpair)

variable {b} in
/-- **A dominant weight in the span of the roots is `≥ 0`** in cone dominance. -/
theorem _root_.RootPairing.rootConeLE_zero_of_mem_dominantChamber {x : M}
    (hx : x ∈ dominantChamber P b) (hspan : x ∈ P.rootSpan R) : P.rootConeLE b 0 x := by
  obtain ⟨c, rfl⟩ := b.mem_rootSpan_iff_exists_sum_smul_root.mp hspan
  exact (P.rootConeLE_zero_sum_smul_root_iff b c).2 fun _ ↦
    nonneg_of_sum_smul_root_mem_dominantChamber hx

/-- If `⟨x - ∑ⱼ dⱼ αⱼ, αᵢ^∨⟩ ≤ ⟨x - ∑ⱼ cⱼ αⱼ, αᵢ^∨⟩` for each simple root `αᵢ` with `dᵢ < cᵢ`, then
`c ≤ d`. -/
private theorem le_of_forall_lt_coroot'_sub_sum_le {x : M} {c d : ι → R}
    (h : ∀ i ∈ b.support, d i < c i → P.coroot' i (x - ∑ j ∈ b.support, d j • P.root j) ≤
      P.coroot' i (x - ∑ j ∈ b.support, c j • P.root j)) {i : ι} (hi : i ∈ b.support) :
    c i ≤ d i := by
  refine sub_nonpos.mp (b.nonpos_of_forall_pos_coroot'_nonpos (y := c - d) (fun k hk hlt ↦ ?_) hi)
  have h := h k hk (sub_pos.mp hlt)
  simp only [Pi.sub_apply, sub_smul, sum_sub_distrib, map_sub] at h ⊢
  linarith

/-- **Comparison.** If `c ≤ m` and `x - ∑ᵢ cᵢ αᵢ` is dominant, then `c ≤ d` for every `d` such that
for each simple root `αᵢ` either `mᵢ ≤ dᵢ` or `⟨x - ∑ⱼ dⱼ αⱼ, αᵢ^∨⟩ ≤ 0`. -/
theorem le_of_forall_le_or_coroot'_nonpos {x : M} {c d m : ι → R} (hm : ∀ i ∈ b.support, c i ≤ m i)
    (hc : x - ∑ i ∈ b.support, c i • P.root i ∈ dominantChamber P b)
    (hd : ∀ i ∈ b.support, m i ≤ d i ∨ P.coroot' i (x - ∑ j ∈ b.support, d j • P.root j) ≤ 0)
    {i : ι} (hi : i ∈ b.support) : c i ≤ d i := by
  refine b.le_of_forall_lt_coroot'_sub_sum_le (x := x) (fun k hk hlt ↦ ?_) hi
  exact ((hd k hk).resolve_left fun h ↦ hlt.not_ge ((hm k hk).trans h)).trans
    ((mem_dominantChamber _ _ _).mp hc k hk)

/-- **The least dominant majorant is invariant.** Let the based automorphism `g` fix `x`, and let
the numbers `mᵢ` be constant along `g`. If `d ≤ m` and `x - ∑ᵢ dᵢ αᵢ` is dominant and lies on the
wall of `αᵢ` whenever `dᵢ ≠ mᵢ`, then `g` fixes `x - ∑ᵢ dᵢ αᵢ`. -/
theorem smul_sub_sum_eq_self {g : P.Aut} (hg : g ∈ b.basedAut) {x : M} (hx : g • x = x)
    {m d : ι → R} (hm : ∀ i ∈ b.support, m (g.indexEquiv i) = m i)
    (hdm : ∀ i ∈ b.support, d i ≤ m i)
    (hd : x - ∑ i ∈ b.support, d i • P.root i ∈ dominantChamber P b)
    (hslack : ∀ i ∈ b.support,
      d i = m i ∨ P.coroot' i (x - ∑ j ∈ b.support, d j • P.root j) = 0) :
    g • (x - ∑ i ∈ b.support, d i • P.root i) = x - ∑ i ∈ b.support, d i • P.root i := by
  have hsupp (i : ι) : i ∈ b.support ↔ g.indexEquiv i ∈ b.support :=
    (b.mem_support_indexEquiv_iff (mem_basedAut_iff_forall_mem_support.mp hg) i).symm
  have hsmul : g • (x - ∑ i ∈ b.support, d i • P.root i) =
      x - ∑ i ∈ b.support, d (g.indexEquiv.symm i) • P.root i := by
    rw [smul_sub, hx, smul_sum]
    refine congrArg _ (sum_equiv g.indexEquiv hsupp fun i _ ↦ ?_)
    rw [_root_.Equiv.symm_apply_apply, Equiv.root_indexEquiv_eq_smul, smul_comm g]
  have hdom := Set.smul_mem_smul_set (a := g) hd
  rw [smul_dominantChamber, map_eq_of_mem_basedAut hg, hsmul] at hdom
  -- The translate also satisfies the inequalities, so its coordinates are at most those of `d`.
  have hle {i : ι} (hi : i ∈ b.support) : d (g.indexEquiv.symm i) ≤ d i := by
    refine b.le_of_forall_le_or_coroot'_nonpos (m := m) (fun k hk ↦ ?_) hdom
      (fun k hk ↦ (hslack k hk).imp ge_of_eq le_of_eq) hi
    have hk' : g.indexEquiv.symm k ∈ b.support := (hsupp _).mpr (by simpa using hk)
    have h := hdm _ hk'
    rwa [← hm _ hk', _root_.Equiv.apply_symm_apply] at h
  -- Both families of coordinates have the same sum, so they agree.
  have hsum : ∑ i ∈ b.support, d (g.indexEquiv.symm i) = ∑ i ∈ b.support, d i :=
    (sum_equiv g.indexEquiv hsupp fun i _ ↦ by simp).symm
  have heq := (sum_eq_sum_iff_of_le fun i hi ↦ hle hi).mp hsum
  rw [hsmul]
  exact congrArg _ (sum_congr rfl fun i hi ↦ by rw [heq i hi])

variable {K V W : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] [AddCommGroup W] [Module K W] {P : RootPairing ι K V W} (b : P.Base)

/-- For every set `J` of simple roots and numbers `mᵢ` there is `c` such that `x - ∑ᵢ cᵢ αᵢ` lies on
the walls of `J` and `cᵢ = mᵢ` off `J`. This linear system is regular by the maximum principle. -/
private theorem exists_coroot'_sub_sum_eq_zero (x : V) (m : ι → K) {J : Finset ι}
    (hJ : J ⊆ b.support) : ∃ c : ι → K,
      (∀ i ∈ J, P.coroot' i (x - ∑ j ∈ b.support, c j • P.root j) = 0) ∧ ∀ i ∉ J, c i = m i := by
  classical
  let f (c : ι → K) : V := ∑ i ∈ b.support, c i • P.root i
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
theorem exists_sub_sum_mem_dominantChamber (x : V) (m : ι → K) :
    ∃ c : ι → K, (∀ i ∈ b.support, c i ≤ m i) ∧
      x - ∑ i ∈ b.support, c i • P.root i ∈ dominantChamber P b ∧
      ∀ i ∈ b.support, c i = m i ∨ P.coroot' i (x - ∑ j ∈ b.support, c j • P.root j) = 0 := by
  classical
  let f (c : ι → K) : V := ∑ i ∈ b.support, c i • P.root i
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
    refine b.le_of_forall_lt_coroot'_sub_sum_le (x := x) (fun k _ hlt ↦ ?_) hk
    have hk' : k ∈ insert i J := by
      by_contra hk'
      exact hlt.ne ((hcm' k (mt mem_insert_of_mem hk')).trans (hc'm k hk').symm)
    rw [hc'J k hk']
    obtain rfl | hkJ := mem_insert.mp hk'
    · exact hneg.le
    · exact (hcJ k hkJ).le
  exact hiJ (hmax ⟨hJ', c', fun k hk ↦ (hle hk).trans (hcm k hk), hc'J, hc'm⟩
    (subset_insert i J) (mem_insert_self i J))

end RootPairing.Base
