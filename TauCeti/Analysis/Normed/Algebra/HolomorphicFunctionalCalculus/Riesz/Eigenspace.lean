/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Riesz.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# Riesz idempotents and generalized eigenspaces

Let `T` be a bounded operator on a complex Banach space and `K` a clopen part of its spectrum,
with Riesz idempotent `P = rieszIdempotent T K`. A generalized eigenvector of `T` for a scalar `ν`
lies in the range of `P` when `ν` belongs to `K` or is not a spectral value
(`ContinuousLinearMap.maxGenEigenspace_le_range_rieszIdempotent`), and in its kernel when `ν` is
a spectral value outside `K` (`ContinuousLinearMap.maxGenEigenspace_le_ker_rieszIdempotent`).

When the range of `P` is finite dimensional, much more is true. The range is invariant under `T`,
and every point `ν` of `K` is an eigenvalue of the restriction of `T` to it: otherwise
`(ν - T) P + (1 - P)` would be bijective, so `ν` could not lie in `K`. Hence `K` is finite
(`ContinuousLinearMap.finite_of_finiteDimensional_range_rieszIdempotent`), the range of `P` is
the sum of the generalized eigenspaces of `T` for the points of `K`
(`ContinuousLinearMap.range_rieszIdempotent_eq_iSup_maxGenEigenspace`), and its dimension is the
sum of their dimensions, the algebraic multiplicities of these eigenvalues
(`ContinuousLinearMap.finrank_range_rieszIdempotent_eq_finsum_finrank_maxGenEigenspace`).

No compactness of `T` is assumed. These facts turn statements about the rank of Riesz
idempotents into statements about eigenvalues counted with algebraic multiplicity: this is how
the conservation of the rank of the spectral projection under norm perturbation gives the
conservation of algebraic multiplicity in the spectral approximation of compact operators.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, second edition, III §6.4–6.5.
* D. Boffi, *Finite element approximation of eigenvalue problems*, Acta Numerica 19 (2010),
  1–120, Theorem 9.1.
-/

public section

open Module Module.End TauCeti TopologicalSpace

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  (T : E →L[ℂ] E) (K : Clopens (spectrum ℂ T))

/-- **Generalized eigenvectors lie in the range of a Riesz idempotent.** If the scalar `ν`
belongs to the part `K` of the spectrum of `T` whenever it is a spectral value, then every
generalized eigenvector of `T` for `ν` lies in the range of the Riesz idempotent of `K`. -/
theorem maxGenEigenspace_le_range_rieszIdempotent {ν : ℂ}
    (hν : ∀ x : spectrum ℂ T, (x : ℂ) = ν → x ∈ K) :
    maxGenEigenspace (T : E →ₗ[ℂ] E) ν ≤ (rieszIdempotent T K).range := by
  set P := rieszIdempotent T K
  have hP : IsIdempotentElem P := isIdempotentElem_rieszIdempotent T K
  set g : E →L[ℂ] E := T - ν • 1
  have hc : algebraMap ℂ (E →L[ℂ] E) ν - T = -g := by
    simp [g, Algebra.algebraMap_eq_smul_one]
  -- `U = -g (1 - P) + P` is a unit, and it agrees with `-g` on the kernel of `P`.
  have hU := isUnit_sub_mul_one_sub_rieszIdempotent_add T hν
  rw [hc] at hU
  set U := -g * (1 - P) + P
  have hgP : Commute (-g) (1 - P) := (Commute.one_right _).sub_right
    ((commute_rieszIdempotent T K).sub_left ((Commute.one_left P).smul_left ν)).neg_left
  have hU1 : U * (1 - P) = -g * (1 - P) := by
    rw [add_mul, mul_assoc, hP.one_sub.eq, hP.mul_one_sub_self, add_zero]
  have hpow (n : ℕ) : U ^ n * (1 - P) = (-g) ^ n * (1 - P) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_assoc, hU1, hgP.eq, ← mul_assoc, ih, mul_assoc, ← hgP.eq, ← mul_assoc,
        ← pow_succ]
  intro x hx
  obtain ⟨k, hk⟩ := (mem_maxGenEigenspace _ _ _).1 hx
  have hgk : (g ^ k) x = 0 := by
    have hg : ((g : E →L[ℂ] E) : E →ₗ[ℂ] E) = (T : E →ₗ[ℂ] E) - ν • 1 := by
      ext; simp [g]
    rwa [← hg, ← toLinearMap_pow] at hk
  -- `(1 - P) x` is killed by the unit `U ^ k`, hence vanishes.
  have h0 : (U ^ k) ((1 - P) x) = 0 := by
    rw [← mul_apply_eq_comp, hpow, (hgP.pow_left k).eq, mul_apply_eq_comp, neg_pow,
      mul_apply_eq_comp, hgk, map_zero, map_zero]
  have h1 : (1 - P) x = 0 :=
    (isUnit_iff_bijective.mp (hU.pow k)).1 (h0.trans (map_zero _).symm)
  rw [_root_.sub_apply, one_apply_eq_self, sub_eq_zero] at h1
  exact ⟨x, h1.symm⟩

/-- A generalized eigenvector of `T` for a spectral value outside the part `K` of the spectrum
lies in the kernel of the Riesz idempotent of `K`. -/
theorem maxGenEigenspace_le_ker_rieszIdempotent {ν : ℂ}
    (hν : ν ∉ ((↑) '' (K : Set (spectrum ℂ T)) : Set ℂ)) :
    maxGenEigenspace (T : E →ₗ[ℂ] E) ν ≤ (rieszIdempotent T K).ker := by
  rw [ker_rieszIdempotent]
  exact maxGenEigenspace_le_range_rieszIdempotent T Kᶜ fun x hx hxK ↦ hν ⟨x, hxK, hx⟩

section FiniteDimensional

/-- The range of a Riesz idempotent of `T` is invariant under `T`. -/
private theorem mapsTo_range_rieszIdempotent :
    ∀ x ∈ (rieszIdempotent T K).range, T x ∈ (rieszIdempotent T K).range :=
  (mem_invtSubmodule_iff_forall_mem_of_mem _).mp
    ((Commute.refl T).range_rieszIdempotent_mem_invtSubmodule K)

variable [FiniteDimensional ℂ (rieszIdempotent T K).range]

/-- On a finite-dimensional range of the Riesz idempotent of `K`, every point of `K` is an
eigenvalue of `T`: otherwise `(x - T) P + (1 - P)` would be bijective, hence a unit, which by
`TauCeti.isUnit_sub_mul_rieszIdempotent_add_iff` happens only for `x` outside `K`. -/
private theorem hasEigenvalue_restrict_range_rieszIdempotent {x : spectrum ℂ T} (hx : x ∈ K) :
    HasEigenvalue ((T : E →ₗ[ℂ] E).restrict (mapsTo_range_rieszIdempotent T K)) (x : ℂ) := by
  set P := rieszIdempotent T K
  set f := (T : E →ₗ[ℂ] E).restrict (mapsTo_range_rieszIdempotent T K)
  by_contra hne
  rw [hasEigenvalue_iff_mem_spectrum, spectrum.mem_iff, not_not, Module.End.isUnit_iff] at hne
  refine (isUnit_sub_mul_rieszIdempotent_add_iff T K x).mp ?_ ⟨x, hx, rfl⟩
  have hPP (z : E) : P (P z) = P z := by
    rw [← mul_apply_eq_comp, (isIdempotentElem_rieszIdempotent T K).eq]
  have hPT (z : E) : P (T z) = T (P z) := by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, (commute_rieszIdempotent T K).eq]
  have hf (w : (rieszIdempotent T K).range) :
      ((algebraMap ℂ (End ℂ (rieszIdempotent T K).range) (x : ℂ) - f) w : E) =
        (x : ℂ) • (w : E) - T w := by
    simp [f]
  have hU (z : E) : ((algebraMap ℂ (E →L[ℂ] E) x - T) * P + (1 - P)) z =
      ((x : ℂ) • P z - T (P z)) + (z - P z) := by
    simp [Algebra.algebraMap_eq_smul_one]
  refine isUnit_iff_bijective.mpr ⟨(injective_iff_map_eq_zero _).2 fun z hz ↦ ?_, fun y ↦ ?_⟩
  · rw [hU] at hz
    have h1 := congrArg P hz
    rw [map_add, map_sub, map_sub, map_smul, hPP, hPT, hPP, sub_self, add_zero, map_zero] at h1
    have hw : (algebraMap ℂ (End ℂ (rieszIdempotent T K).range) (x : ℂ) - f)
        ⟨P z, LinearMap.mem_range_self _ z⟩ = 0 :=
      Subtype.ext (by rw [hf]; exact h1)
    have hPz : P z = 0 := congrArg Subtype.val ((injective_iff_map_eq_zero _).1 hne.1 _ hw)
    simpa [hPz] using hz
  · obtain ⟨v, hv⟩ := hne.2 ⟨P y, LinearMap.mem_range_self _ y⟩
    obtain ⟨u, hu⟩ := v.property
    rw [coe_coe] at hu
    have hPv : P v = v := by rw [← hu, hPP]
    refine ⟨v + (y - P y), ?_⟩
    have hv' := congrArg Subtype.val hv
    rw [hf] at hv'
    rw [hU, map_add, map_sub, hPP, hPv, sub_self, add_zero, hv']
    abel

/-- **A part of the spectrum with a finite-rank Riesz idempotent is finite.** If the Riesz
idempotent of the part `K` of the spectrum of `T` has finite rank, then `K` is a finite set. -/
theorem finite_of_finiteDimensional_range_rieszIdempotent : (K : Set (spectrum ℂ T)).Finite :=
  ((finite_hasEigenvalue _).preimage Subtype.val_injective.injOn).subset fun _ hx ↦
    hasEigenvalue_restrict_range_rieszIdempotent T K hx

/-- **The range of a finite-rank Riesz idempotent is spanned by generalized eigenvectors.** If the
Riesz idempotent of the part `K` of the spectrum of `T` has finite rank, its range is the sum of
the generalized eigenspaces of `T` for the points of `K`. -/
theorem range_rieszIdempotent_eq_iSup_maxGenEigenspace :
    (rieszIdempotent T K).range = ⨆ ν ∈ ((↑) '' (K : Set (spectrum ℂ T)) : Set ℂ),
      maxGenEigenspace (T : E →ₗ[ℂ] E) ν := by
  refine le_antisymm ?_ (iSup₂_le ?_)
  · -- Decompose the range into the generalized eigenspaces of the restriction of `T`.
    rw [← Submodule.map_subtype_top (rieszIdempotent T K).range,
      ← iSup_maxGenEigenspace_eq_top ((T : E →ₗ[ℂ] E).restrict (mapsTo_range_rieszIdempotent T K)),
      Submodule.map_iSup]
    refine iSup_le fun ν ↦ ?_
    rw [← Submodule.inf_genEigenspace _ _ (mapsTo_range_rieszIdempotent T K)]
    by_cases hν : ν ∈ ((↑) '' (K : Set (spectrum ℂ T)) : Set ℂ)
    · exact inf_le_right.trans (le_biSup (maxGenEigenspace (T : E →ₗ[ℂ] E)) hν)
    · have h := (isTopCompl_range_rieszIdempotent_range_rieszIdempotent_compl T K).isCompl
      rw [← ker_rieszIdempotent] at h
      rw [(h.disjoint.mono_right (maxGenEigenspace_le_ker_rieszIdempotent T K hν)).eq_bot]
      exact bot_le
  · rintro _ ⟨x, hx, rfl⟩
    exact maxGenEigenspace_le_range_rieszIdempotent T K fun y hy ↦ Subtype.ext hy ▸ hx

/-- **The rank of a finite-rank Riesz idempotent is a sum of algebraic multiplicities.** If the
Riesz idempotent of the part `K` of the spectrum of `T` has finite rank, this rank is the sum,
over the points `ν` of `K`, of the dimensions of the generalized eigenspaces of `T` for `ν`. -/
theorem finrank_range_rieszIdempotent_eq_finsum_finrank_maxGenEigenspace :
    finrank ℂ (rieszIdempotent T K).range = ∑ᶠ ν ∈ ((↑) '' (K : Set (spectrum ℂ T)) : Set ℂ),
      finrank ℂ (maxGenEigenspace (T : E →ₗ[ℂ] E) ν) := by
  set s := ((↑) '' (K : Set (spectrum ℂ T)) : Set ℂ)
  have := ((finite_of_finiteDimensional_range_rieszIdempotent T K).image Subtype.val).fintype
  have (ν : s) : FiniteDimensional ℂ (maxGenEigenspace (T : E →ₗ[ℂ] E) ν) :=
    Submodule.finiteDimensional_of_le
      ((le_iSup₂_of_le (ν : ℂ) ν.property le_rfl).trans
        (range_rieszIdempotent_eq_iSup_maxGenEigenspace T K).ge)
  rw [range_rieszIdempotent_eq_iSup_maxGenEigenspace, iSup_subtype',
    finrank_iSup_eq_sum_finrank_of_iSupIndep (V := fun ν : s ↦ maxGenEigenspace (T : E →ₗ[ℂ] E) ν)
      ((independent_maxGenEigenspace _).comp Subtype.val_injective),
    ← finsum_eq_sum_of_fintype]
  exact finsum_set_coe_eq_finsum_mem (f := fun ν ↦ finrank ℂ (maxGenEigenspace (T : E →ₗ[ℂ] E) ν)) s

end FiniteDimensional

end ContinuousLinearMap
