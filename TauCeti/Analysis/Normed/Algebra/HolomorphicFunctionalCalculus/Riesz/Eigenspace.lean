/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Riesz.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import TauCeti.LinearAlgebra.Eigenspace.Decomposition

/-!
# Generalized eigenspaces in the range of a Riesz idempotent

Let `T` be a bounded operator on a complex Banach space, `K` a clopen part of its spectrum and
`P = rieszIdempotent T K` the Riesz idempotent of `K`. The generalized eigenspace of `T` at a
point of `K` lies in the range of `P`, since `T - ν` is invertible on the range of `1 - P`
(`ContinuousLinearMap.maxGenEigenspace_le_range_rieszIdempotent`); at a scalar outside `K` it
meets the range of `P` only in `0`
(`ContinuousLinearMap.disjoint_range_rieszIdempotent_maxGenEigenspace`).

When the range of `P` is finite-dimensional, the restriction of `T` to it is an endomorphism of a
finite-dimensional complex vector space, whose spectrum is `K`. Hence every point of `K` is an
eigenvalue of `T`, `K` is finite, and the generalized eigenspaces of `T` at the points of `K` add
up to the range of `P`: the algebraic multiplicities of the points of `K` add up to the rank of
`P`. Applied to the part of the spectrum inside a circle, this is the conservation of algebraic
multiplicity under norm perturbations of compact operators
(`IsCompactOperator.eventually_sum_finrank_maxGenEigenspace_eq`).

## Main results

* `ContinuousLinearMap.maxGenEigenspace_le_range_rieszIdempotent` and
  `ContinuousLinearMap.disjoint_range_rieszIdempotent_maxGenEigenspace`: position of the
  generalized eigenspaces relative to the range of a Riesz idempotent.
* `ContinuousLinearMap.hasEigenvalue_of_finiteDimensional_range_rieszIdempotent`: if the range is
  finite-dimensional, every point of `K` is an eigenvalue.
* `ContinuousLinearMap.finite_coe_image_of_finiteDimensional_range_rieszIdempotent` and
  `ContinuousLinearMap.finsum_mem_finrank_maxGenEigenspace_eq_finrank_range_rieszIdempotent`: if
  the range is finite-dimensional, `K` is finite and the algebraic multiplicities of its points
  add up to the rank of the Riesz idempotent.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Springer, Chapter III, §6.4-6.5.
* D. Boffi, *Finite element approximation of eigenvalue problems*, Acta Numerica 19 (2010),
  Theorem 9.1.
-/

public section

open Module End Set TopologicalSpace TauCeti

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {T : E →L[ℂ] E} {K : Clopens (spectrum ℂ T)}

/-- If a scalar `ν` lies in the clopen part `K` of the spectrum of `T` or is not a spectral value
of `T`, then the generalized eigenspace of `T` at `ν` lies in the range of the Riesz idempotent of
`K`. -/
theorem maxGenEigenspace_le_range_rieszIdempotent {ν : ℂ}
    (hν : ∀ x : spectrum ℂ T, (x : ℂ) = ν → x ∈ K) :
    maxGenEigenspace (T : E →ₗ[ℂ] E) ν ≤ (rieszIdempotent T K).range := by
  set P := rieszIdempotent T K
  set g : E →L[ℂ] E := algebraMap ℂ (E →L[ℂ] E) ν - T
  have hP : IsIdempotentElem P := isIdempotentElem_rieszIdempotent T K
  have hgP : Commute g (1 - P) :=
    (Algebra.commute_algebraMap_left ν _).sub_left
      ((Commute.one_right T).sub_right (commute_rieszIdempotent T K))
  have hU := isUnit_sub_mul_one_sub_rieszIdempotent_add T hν
  -- `(ν - T) (1 - P) + P` agrees with `ν - T` on the range of `1 - P`
  have hUP : (g * (1 - P) + P) * (1 - P) = (1 - P) * g := by
    rw [add_mul, mul_assoc, hP.one_sub.eq, hP.mul_one_sub_self, add_zero, hgP.eq]
  have hcomm : Commute (g * (1 - P) + P) (1 - P) :=
    (hgP.mul_left (Commute.refl _)).add_left ((Commute.one_right P).sub_right (Commute.refl P))
  intro x hx
  obtain ⟨k, hk⟩ := (mem_maxGenEigenspace _ _ _).1 hx
  have hgk : (g ^ (k + 1)) x = 0 := by
    have hk' : ((T - ν • 1) ^ k : E →L[ℂ] E) x = 0 := by
      rw [← coe_coe, toLinearMap_pow]
      simpa using hk
    rw [show g = -(T - ν • 1) by simp [g, Algebra.algebraMap_eq_smul_one], pow_succ', neg_pow,
      mul_apply_eq_comp, mul_apply_eq_comp, hk', map_zero, map_zero]
  have h0 : ((g * (1 - P) + P) ^ (k + 1)) ((1 - P) x) = 0 := by
    have e := hcomm.mul_pow (k + 1)
    rw [hUP, hgP.symm.mul_pow, hP.one_sub.pow_succ_eq] at e
    rw [← mul_apply_eq_comp, ← e, mul_apply_eq_comp, hgk, map_zero]
  have h1 : (1 - P) x = 0 :=
    (isUnit_iff_bijective.1 (hU.pow (k + 1))).1 (h0.trans (map_zero _).symm)
  rw [sub_apply, one_apply_eq_self, sub_eq_zero] at h1
  exact h1 ▸ LinearMap.mem_range_self (P : E →ₗ[ℂ] E) x

/-- The generalized eigenspace of `T` at a scalar `ν` outside a clopen part `K` of the spectrum
meets the range of the Riesz idempotent of `K` only in `0`. -/
theorem disjoint_range_rieszIdempotent_maxGenEigenspace {ν : ℂ}
    (hν : ν ∉ ((↑) '' (K : Set (spectrum ℂ T)) : Set ℂ)) :
    Disjoint (rieszIdempotent T K).range (maxGenEigenspace (T : E →ₗ[ℂ] E) ν) :=
  (isTopCompl_range_rieszIdempotent_range_rieszIdempotent_compl T K).isCompl.disjoint.mono_right
    (maxGenEigenspace_le_range_rieszIdempotent fun x hx hxK ↦ hν ⟨x, hxK, hx⟩)

/-- If the Riesz idempotent of a clopen part `K` of the spectrum of `T` has finite-dimensional
range, then every point of `K` is an eigenvalue of `T`. -/
theorem hasEigenvalue_of_finiteDimensional_range_rieszIdempotent
    [FiniteDimensional ℂ (rieszIdempotent T K).range] {x : spectrum ℂ T} (hx : x ∈ K) :
    HasEigenvalue (T : E →ₗ[ℂ] E) x := by
  set P := rieszIdempotent T K
  set g : E →L[ℂ] E := algebraMap ℂ (E →L[ℂ] E) x - T
  have hP : ∀ z, P (P z) = P z := fun z ↦ by
    rw [← mul_apply_eq_comp, (isIdempotentElem_rieszIdempotent T K).eq]
  have hgP : ∀ z, g (P z) = P (g z) := fun z ↦ by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp,
      ((Algebra.commute_algebraMap_left _ P).sub_left (commute_rieszIdempotent T K)).eq]
  refine Classical.byContradiction fun hT ↦
    (isUnit_sub_mul_rieszIdempotent_add_iff T K x).1 ?_ ⟨x, hx, rfl⟩
  -- `x - T` is injective, as `x` is not an eigenvalue of `T`
  have hg : ∀ z, g z = 0 → z = 0 := fun z hz ↦ by
    have hz' : z ∈ eigenspace (T : E →ₗ[ℂ] E) x := by
      rw [mem_eigenspace_iff, coe_coe, eq_comm, ← sub_eq_zero]
      simpa [g, Algebra.algebraMap_eq_smul_one] using hz
    rwa [not_not.1 (hasEigenvalue_iff.not.1 hT), Submodule.mem_bot] at hz'
  -- so it maps the finite-dimensional range of `P` onto itself
  have hR : ∀ z ∈ P.range, g z ∈ P.range := fun z ⟨w, hw⟩ ↦ ⟨g w, by
    rw [← hw]
    exact (hgP w).symm⟩
  have hinj : Function.Injective ((g : E →ₗ[ℂ] E).restrict hR) := fun y z hyz ↦
    Subtype.ext <| sub_eq_zero.1 <| hg _ <| by
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val hyz
  have hsurj := LinearMap.injective_iff_surjective.1 hinj
  have hU : ∀ z, (g * P + (1 - P)) z = g (P z) + (z - P z) := fun z ↦ by
    rw [add_apply, mul_apply_eq_comp, sub_apply 1 P, one_apply_eq_self]
  rw [isUnit_iff_bijective]
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz ↦ ?_, fun y ↦ ?_⟩
  · have hPz : P z = 0 := hg _ <| by
      have := congrArg P hz
      rwa [hU, map_add, map_sub, hP, sub_self, add_zero, ← hgP, hP, map_zero] at this
    rwa [hU, hPz, map_zero, zero_add, sub_zero] at hz
  · obtain ⟨⟨w, v, rfl⟩, hw⟩ := hsurj ⟨P y, y, rfl⟩
    refine ⟨P v + (y - P y), ?_⟩
    -- the value of the restriction is `g (P v)`
    have hw' : g (P v) = P y := congrArg Subtype.val hw
    rw [hU, map_add, map_sub, hP, hP, sub_self, add_zero, hw']
    abel

/-- If the Riesz idempotent of a clopen part `K` of the spectrum of `T` has finite-dimensional
range, then `K` is finite. -/
theorem finite_coe_image_of_finiteDimensional_range_rieszIdempotent
    [FiniteDimensional ℂ (rieszIdempotent T K).range] :
    ((↑) '' (K : Set (spectrum ℂ T)) : Set ℂ).Finite := by
  have hT := (mem_invtSubmodule_iff_forall_mem_of_mem _).1
    ((Commute.refl T).range_rieszIdempotent_mem_invtSubmodule K)
  refine (finite_hasEigenvalue ((T : E →ₗ[ℂ] E).restrict hT)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨v, hv, hv0⟩ :=
    (hasEigenvalue_of_finiteDimensional_range_rieszIdempotent hx).exists_hasEigenvector
  have hvP : v ∈ (rieszIdempotent T K).range :=
    maxGenEigenspace_le_range_rieszIdempotent (fun y hy ↦ Subtype.ext hy ▸ hx)
      (eigenspace_le_maxGenEigenspace hv)
  refine hasEigenvalue_of_hasEigenvector (x := ⟨v, hvP⟩) ⟨?_, ?_⟩
  · rw [mem_eigenspace_iff] at hv ⊢
    exact Subtype.ext hv
  · simpa using hv0

/-- **Algebraic multiplicities in a spectral subspace.** If the Riesz idempotent of a clopen part
`K` of the spectrum of `T` has finite-dimensional range, then the dimensions of the generalized
eigenspaces of `T` at the points of `K` add up to the dimension of that range. -/
theorem finsum_mem_finrank_maxGenEigenspace_eq_finrank_range_rieszIdempotent
    [FiniteDimensional ℂ (rieszIdempotent T K).range] :
    ∑ᶠ ν ∈ ((↑) '' (K : Set (spectrum ℂ T)) : Set ℂ),
        finrank ℂ (maxGenEigenspace (T : E →ₗ[ℂ] E) ν) =
      finrank ℂ (rieszIdempotent T K).range := by
  have hT := (mem_invtSubmodule_iff_forall_mem_of_mem _).1
    ((Commute.refl T).range_rieszIdempotent_mem_invtSubmodule K)
  rw [← finsum_finrank_maxGenEigenspace ((T : E →ₗ[ℂ] E).restrict hT), finsum_mem_def]
  refine finsum_congr fun ν ↦ ?_
  rw [maxGenEigenspace, genEigenspace_restrict]
  by_cases hν : ν ∈ ((↑) '' (K : Set (spectrum ℂ T)) : Set ℂ)
  · obtain ⟨x, hx, rfl⟩ := hν
    rw [Set.indicator_of_mem (mem_image_of_mem _ hx), (Submodule.comapSubtypeEquivOfLe
      (maxGenEigenspace_le_range_rieszIdempotent fun y hy ↦ Subtype.ext hy ▸ hx)).finrank_eq]
  · rw [Set.indicator_of_notMem hν, Submodule.disjoint_iff_comap_eq_bot.1
      (disjoint_range_rieszIdempotent_maxGenEigenspace hν), finrank_bot]

end ContinuousLinearMap
