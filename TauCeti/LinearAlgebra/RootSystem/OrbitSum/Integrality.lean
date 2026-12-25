/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.OrbitSum.Basic
import TauCeti.LinearAlgebra.RootSystem.OrbitSum.Cone

/-!
# Integrality of sums over the orbits of simple roots

Let `σ` be an automorphism of a finite balanced root pairing over a field `K` which permutes the
simple roots `αᵢ` of a base, and let `J` be a `σ`-stable set of simple roots. In characteristic zero
every finite root pairing is balanced. In the weight space `V`, consider the subgroup
`ℤΦ + (1 - σ) V + ∑_{j ∈ J} K αⱼ`. It is the kernel of the map from `V` to the `σ`-coinvariants of
the quotient of `V` by the root lattice and by the `K`-span of the roots of `J`.

A combination `∑ᵢ eᵢ αᵢ` of the simple roots lies in this subgroup exactly when, for every `i ∉ J`,
the sum of the numbers `eⱼ` over the `σ`-orbit of `i` is an integer. For the coroots of a reductive
group over a local field and the action of Frobenius, this is the integrality condition satisfied by
the Newton points.

The subgroup is defined over any commutative ring, and there integral orbit sums are still
sufficient.

## Main definitions

* `RootPairing.displacementSubgroup`: the subgroup `ℤΦ + (1 - σ) V + ∑_{j ∈ J} K αⱼ`.

## Main results

* `RootPairing.Base.sum_smul_root_mem_displacementSubgroup`: over any commutative ring, a
  combination of the simple roots with integral orbit sums lies in the displacement subgroup.
* `RootPairing.Base.sum_smul_root_mem_displacementSubgroup_iff`: the criterion by orbit sums.

## References

* X. He, S. Nie, *On the acceptable elements*, Int. Math. Res. Not. 2018, Lemma 2.5.
-/

public section

open Finset Submodule

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The subgroup `ℤΦ + (1 - σ) V + ∑_{j ∈ J} R αⱼ` of the weight space `V`. -/
noncomputable def displacementSubgroup (P : RootPairing ι R M N) (σ : P.Aut) (J : Set ι) :
    AddSubgroup M :=
  (P.rootSpan ℤ).toAddSubgroup ⊔
    ((LinearMap.id - DistribSMul.toLinearMap R M σ).range.toAddSubgroup ⊔
      (span R (P.root '' J)).toAddSubgroup)

variable {P : RootPairing ι R M N} {σ : P.Aut} {J : Set ι}

/-- An element of the displacement subgroup is `q + ((v - σ v) + s)` with `q` in the root lattice
and `s` in the span of the roots of `J`. -/
theorem mem_displacementSubgroup {x : M} :
    x ∈ P.displacementSubgroup σ J ↔
      ∃ q ∈ P.rootSpan ℤ, ∃ v, ∃ s ∈ span R (P.root '' J), q + ((v - σ • v) + s) = x := by
  simp [displacementSubgroup, AddSubgroup.mem_sup]

/-- The displacement subgroup contains the root lattice. -/
theorem mem_displacementSubgroup_of_mem_rootSpan {x : M} (hx : x ∈ P.rootSpan ℤ) :
    x ∈ P.displacementSubgroup σ J :=
  mem_displacementSubgroup.mpr ⟨x, hx, 0, 0, zero_mem _, by simp⟩

/-- The displacement subgroup contains the span of the roots of `J`. -/
theorem mem_displacementSubgroup_of_mem_span {x : M} (hx : x ∈ span R (P.root '' J)) :
    x ∈ P.displacementSubgroup σ J :=
  mem_displacementSubgroup.mpr ⟨0, zero_mem _, 0, x, hx, by simp⟩

/-- The displacement subgroup contains the differences `v - σ v`. -/
theorem sub_smul_mem_displacementSubgroup (v : M) :
    v - σ • v ∈ P.displacementSubgroup σ J :=
  mem_displacementSubgroup.mpr ⟨0, zero_mem _, v, 0, zero_mem _, by simp⟩

/-- Two roots in the same `σ`-orbit agree modulo the displacement subgroup, also after multiplying
both by a scalar. -/
theorem smul_root_sub_smul_root_mem_displacementSubgroup [Finite ι] {i j : ι}
    (h : j ∈ P.orbitIndices σ i) (a : R) :
    a • P.root i - a • P.root j ∈ P.displacementSubgroup σ J := by
  obtain ⟨m, rfl⟩ := mem_orbitIndices_iff_exists_pow.mp h
  clear h
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← sub_add_sub_cancel _ (a • P.root ((σ.indexEquiv ^ m) i)), pow_succ', Equiv.Perm.mul_apply]
    refine add_mem ih ?_
    rw [Equiv.root_indexEquiv_eq_smul, ← smul_comm σ a]
    exact sub_smul_mem_displacementSubgroup _

/-- **Integral orbit sums are sufficient.** Let `σ` permute the simple roots. If, for every simple
root `αᵢ` outside `J`, the sum of the coefficients `eⱼ` over the `σ`-orbit of `i` is an integer,
then `∑ᵢ eᵢ αᵢ` lies in `ℤΦ + (1 - σ) V + ∑_{j ∈ J} R αⱼ`. For the converse see
`RootPairing.Base.sum_smul_root_mem_displacementSubgroup_iff`. -/
theorem Base.sum_smul_root_mem_displacementSubgroup [Finite ι] {b : P.Base}
    (hσ : ∀ i ∈ b.support, σ.indexEquiv i ∈ b.support) {e : ι → R}
    (h : ∀ i ∈ b.support, i ∉ J → ∃ n : ℤ, ∑ j ∈ P.orbitIndices σ i, e j = n) :
    ∑ i ∈ b.support, e i • P.root i ∈ P.displacementSubgroup σ J := by
  classical
  -- Group the sum by orbits: the fibre of the orbit map through a simple index is its orbit.
  rw [← sum_image' (g := P.orbitIndices σ) (f := fun O ↦ ∑ j ∈ O, e j • P.root j)
    (fun j ↦ e j • P.root j) fun i hi ↦ by rw [filter_orbitIndices_eq hσ hi]]
  refine sum_mem fun O hO ↦ ?_
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hO
  -- On the orbit of `i`, replace every root by `αᵢ`.
  have hsplit : ∑ j ∈ P.orbitIndices σ i, e j • P.root j =
      (∑ j ∈ P.orbitIndices σ i, e j) • P.root i -
        ∑ j ∈ P.orbitIndices σ i, (e j • P.root i - e j • P.root j) := by
    rw [sum_sub_distrib, ← sum_smul, sub_sub_cancel]
  rw [hsplit]
  refine sub_mem ?_ (sum_mem fun j hj ↦
    smul_root_sub_smul_root_mem_displacementSubgroup hj _)
  by_cases hiJ : i ∈ J
  · exact mem_displacementSubgroup_of_mem_span (smul_mem _ _ (subset_span ⟨i, hiJ, rfl⟩))
  · obtain ⟨n, hn⟩ := h i hi hiJ
    rw [hn, Int.cast_smul_eq_zsmul]
    exact mem_displacementSubgroup_of_mem_rootSpan (smul_mem _ _ (subset_span ⟨i, rfl⟩))

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {P : RootPairing ι K V W} [P.IsBalanced] {σ : P.Aut} [Finite ι] {b : P.Base}

/-- The orbit sums of an element of the displacement subgroup are integers. -/
private theorem exists_sum_orbitIndices_eq (hσ : ∀ i ∈ b.support, σ.indexEquiv i ∈ b.support)
    (hJ : J ⊆ b.support) (hJσ : ∀ i, σ.indexEquiv i ∈ J ↔ i ∈ J) {e : ι → K}
    (h : ∑ i ∈ b.support, e i • P.root i ∈ P.displacementSubgroup σ J) {i : ι}
    (hi : i ∈ b.support) (hiJ : i ∉ J) : ∃ n : ℤ, ∑ j ∈ P.orbitIndices σ i, e j = n := by
  classical
  -- Apply a `σ`-invariant linear form which is `1` on the orbit of `αᵢ` and `0` elsewhere.
  obtain ⟨φ, hφσ, hφ⟩ := b.exists_linearMap_smul_eq_and_root_eq hσ
    (c := fun j ↦ if j ∈ P.orbitIndices σ i then 1 else 0) fun j _ ↦ by
      simp only [indexEquiv_mem_orbitIndices_iff]
  obtain ⟨q, hq, v, s, hs, hsum⟩ := mem_displacementSubgroup.mp h
  have hs0 : φ s = 0 := by
    refine LinearMap.eqOn_span (g := 0) (Set.forall_mem_image.mpr fun j hj ↦ ?_) hs
    rw [hφ j (hJ hj), LinearMap.zero_apply]
    exact ite_eq_right fun hji ↦ hiJ ((mem_iff_of_mem_orbitIndices hJσ hji).mp hj)
  obtain ⟨n, hn⟩ : ∃ n : ℤ, φ q = n := by
    rw [rootSpan, ← b.span_int_root_support] at hq
    clear hsum
    induction hq using span_induction with
    | mem _ h =>
      obtain ⟨j, hj, rfl⟩ := h
      exact ⟨if j ∈ P.orbitIndices σ i then 1 else 0, by simp [hφ j hj]⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ h₁ h₂ =>
      obtain ⟨m₁, h₁⟩ := h₁
      obtain ⟨m₂, h₂⟩ := h₂
      exact ⟨m₁ + m₂, by simp [h₁, h₂]⟩
    | smul a _ _ h =>
      obtain ⟨m, h⟩ := h
      exact ⟨a * m, by simp [h]⟩
  refine ⟨n, ?_⟩
  have h1 := congrArg φ hsum
  rw [map_add, map_add, map_sub, hφσ, sub_self, zero_add, hs0, add_zero, map_sum] at h1
  rw [← hn, h1, ← Finset.sum_subset (Base.orbitIndices_subset_support b hσ hi)]
  · exact sum_congr rfl fun j hj ↦ by
      simp [hφ j (Base.orbitIndices_subset_support b hσ hi hj), mem_orbitIndices.mp hj]
  · exact fun j hj hji ↦ by simp [hφ j hj, mem_orbitIndices.not.mp hji]

/-- **Integrality by orbit sums.** Let `σ` permute the simple roots and let `J` be a `σ`-stable set
of simple roots. A combination `∑ᵢ eᵢ αᵢ` of the simple roots lies in
`ℤΦ + (1 - σ) V + ∑_{j ∈ J} K αⱼ` exactly when, for every simple root `αᵢ` outside `J`, the sum of
the coefficients `eⱼ` over the `σ`-orbit of `i` is an integer. -/
theorem Base.sum_smul_root_mem_displacementSubgroup_iff
    (hσ : ∀ i ∈ b.support, σ.indexEquiv i ∈ b.support) (hJ : J ⊆ b.support)
    (hJσ : ∀ i, σ.indexEquiv i ∈ J ↔ i ∈ J) (e : ι → K) :
    ∑ i ∈ b.support, e i • P.root i ∈ P.displacementSubgroup σ J ↔
      ∀ i ∈ b.support, i ∉ J → ∃ n : ℤ, ∑ j ∈ P.orbitIndices σ i, e j = n :=
  ⟨fun h _ hi hiJ ↦ exists_sum_orbitIndices_eq hσ hJ hJσ h hi hiJ,
    sum_smul_root_mem_displacementSubgroup hσ⟩

end RootPairing
