/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Semisimple

import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.LinearAlgebra.LinearMap.EqOn

/-!
# Decomposition into generalized eigenspaces

An injective endomorphism has no generalized eigenvectors with eigenvalue `0`. Over an
algebraically closed field, the generalized eigenspaces of an endomorphism of a finite-dimensional
vector space form an internal direct sum, combining Mathlib's
`Module.End.independent_maxGenEigenspace` and `Module.End.iSup_maxGenEigenspace_eq_top`, so an
endomorphism may be defined by prescribing a scalar on each of them.

## Main results

* `Module.End.maxGenEigenspace_zero_eq_bot_of_injective`: an injective endomorphism has no
  generalized eigenvectors with eigenvalue `0`.
* `Module.End.HasEigenvalue.of_restrict_biSup_maxGenEigenspace_ne`: an eigenvalue of the
  restriction of an endomorphism to the sum of its generalized eigenspaces for the eigenvalues
  other than `μ` is an eigenvalue of the endomorphism other than `μ`.
* `Module.End.isInternal_maxGenEigenspace`: the generalized eigenspaces form an internal direct
  sum.
* `Module.End.scalarOn`: the endomorphism acting on the generalized `μ`-eigenspace of `F` by a
  scalar `s μ`, with `Module.End.scalarOn_apply`, `Module.End.scalarOn_mul` and
  `Module.End.commute_scalarOn`.
* `Module.End.IsSemisimple.scalarOn_mem_adjoin_singleton`: for a semisimple `F`, `scalarOn F s` is
  a polynomial in `F`.
-/

public section

namespace Module.End

open Function

/-- An injective endomorphism has no generalized eigenvectors with eigenvalue `0`. -/
theorem maxGenEigenspace_zero_eq_bot_of_injective {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {F : End R M} (hF : Injective F) : F.maxGenEigenspace 0 = ⊥ := by
  refine eq_bot_iff.mpr fun v hv ↦ ?_
  obtain ⟨k, hk⟩ := (mem_maxGenEigenspace F 0 v).mp hv
  rw [zero_smul, sub_zero] at hk
  have hinj : Injective ⇑(F ^ k) := by
    rw [FunLike.coe_pow_eq_iterate]
    exact hF.iterate k
  exact (Submodule.mem_bot R).mpr ((injective_iff_map_eq_zero _).mp hinj v hk)

/-- An eigenvalue of the restriction of `f` to the sum of its generalized eigenspaces for the
eigenvalues other than `μ` is an eigenvalue of `f` other than `μ`. -/
theorem HasEigenvalue.of_restrict_biSup_maxGenEigenspace_ne {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [IsDomain R] [IsTorsionFree R M] {f : End R M} {μ ν : R}
    {hf : ∀ x ∈ ⨆ (ν : R) (_ : ν ≠ μ), f.maxGenEigenspace ν,
      f x ∈ ⨆ (ν : R) (_ : ν ≠ μ), f.maxGenEigenspace ν}
    (h : HasEigenvalue (f.restrict hf) ν) : f.HasEigenvalue ν ∧ ν ≠ μ := by
  obtain ⟨x, hx⟩ := h.exists_hasEigenvector
  have hxf : (x : M) ∈ f.eigenspace ν := f.eigenspace_restrict_le_eigenspace hf ν ⟨x, hx.1, rfl⟩
  have hx0 : (x : M) ≠ 0 := by simpa using hx.2
  refine ⟨hasEigenvalue_of_hasEigenvector ⟨hxf, hx0⟩, ?_⟩
  rintro rfl
  exact hasEigenvalue_iff.1 h <| eigenspace_restrict_eq_bot hf <|
    (f.independent_maxGenEigenspace.disjoint_biSup (y := {μ | μ ≠ ν}) fun h ↦ h rfl).mono_left
      eigenspace_le_maxGenEigenspace

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [IsAlgClosed K]
  [FiniteDimensional K V]

/-- The generalized eigenspaces of an endomorphism of a finite-dimensional vector space over an
algebraically closed field form an internal direct sum. -/
theorem isInternal_maxGenEigenspace [DecidableEq K] (F : End K V) :
    DirectSum.IsInternal fun μ ↦ F.maxGenEigenspace μ :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top F.independent_maxGenEigenspace
    (iSup_maxGenEigenspace_eq_top F)

open scoped Classical in
/-- The endomorphism of a finite-dimensional vector space over an algebraically closed field acting
on the generalized `μ`-eigenspace of `F` by the scalar `s μ`. -/
noncomputable def scalarOn (F : End K V) (s : K → K) : End K V :=
  DirectSum.toModule K K V (fun μ ↦ s μ • (F.maxGenEigenspace μ).subtype) ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun μ ↦ F.maxGenEigenspace μ)
      (isInternal_maxGenEigenspace F)).symm.toLinearMap

/-- `scalarOn F s` acts on the generalized `μ`-eigenspace of `F` by `s μ`. -/
theorem scalarOn_apply (F : End K V) (s : K → K) {μ : K} {v : V}
    (hv : v ∈ F.maxGenEigenspace μ) : scalarOn F s v = s μ • v := by
  classical
  have h : (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun μ ↦ F.maxGenEigenspace μ)
      (isInternal_maxGenEigenspace F)).symm v =
      DirectSum.lof K K (fun μ ↦ F.maxGenEigenspace μ) μ ⟨v, hv⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact (DirectSum.coeLinearMap_lof _ μ ⟨v, hv⟩).symm
  simp only [scalarOn, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
  rw [h, DirectSum.toModule_lof, LinearMap.smul_apply, Submodule.subtype_apply]

/-- Acting by `1` on every generalized eigenspace gives the identity. -/
@[simp]
theorem scalarOn_one (F : End K V) : scalarOn F 1 = 1 :=
  LinearMap.ext_of_iSup_eq_top (iSup_maxGenEigenspace_eq_top F) fun μ v hv ↦ by
    rw [scalarOn_apply F 1 hv, Pi.one_apply, one_smul, one_apply_eq_self]

/-- `scalarOn F` is multiplicative in the scalars. -/
theorem scalarOn_mul (F : End K V) (s t : K → K) :
    scalarOn F (s * t) = scalarOn F s * scalarOn F t :=
  LinearMap.ext_of_iSup_eq_top (iSup_maxGenEigenspace_eq_top F) fun μ v hv ↦ by
    rw [mul_apply_eq_comp, scalarOn_apply F t hv, scalarOn_apply F s (Submodule.smul_mem _ _ hv),
      scalarOn_apply F _ hv, smul_smul, Pi.mul_apply]

/-- `scalarOn F s` commutes with every endomorphism commuting with `F`. -/
theorem commute_scalarOn {F T : End K V} (hT : Commute F T) (s : K → K) :
    Commute (scalarOn F s) T :=
  (commute_iff_eq _ _).mpr <|
    LinearMap.ext_of_iSup_eq_top (iSup_maxGenEigenspace_eq_top F) fun μ v hv ↦ by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, scalarOn_apply F s hv,
        scalarOn_apply F s (mapsTo_maxGenEigenspace_of_comm hT μ hv), map_smul]

omit [IsAlgClosed K] in
/-- A nonzero vector in a generalized eigenspace of a semisimple endomorphism is an eigenvector,
and its eigenvalue is a root of the minimal polynomial. -/
private theorem IsSemisimple.hasEigenvector_and_mem_roots [DecidableEq K] {F : End K V}
    (hF : F.IsSemisimple) {μ : K} {v : V} (hv : v ∈ F.maxGenEigenspace μ) (hv₀ : v ≠ 0) :
    F.HasEigenvector μ v ∧ μ ∈ (minpoly K F).roots.toFinset := by
  have hev : F.HasEigenvector μ v := hasEigenvector_iff.mpr
    ⟨(isFinitelySemisimple_iff_isSemisimple.mpr hF).maxGenEigenspace_eq_eigenspace μ ▸ hv, hv₀⟩
  refine ⟨hev, ?_⟩
  rw [Multiset.mem_toFinset,
    Polynomial.mem_roots (minpoly.ne_zero (Algebra.IsIntegral.isIntegral F))]
  exact hasEigenvalue_iff_isRoot.mp (hasEigenvalue_of_hasEigenvector hev)

/-- For a semisimple endomorphism `F`, the endomorphism `scalarOn F s` acting by the scalar `s μ` on
each eigenspace of `F` is a polynomial in `F`. In particular each projection onto an eigenspace of
`F` along the others is a polynomial in `F`. -/
theorem IsSemisimple.scalarOn_mem_adjoin_singleton {F : End K V} (hF : F.IsSemisimple)
    (s : K → K) : scalarOn F s ∈ Algebra.adjoin K {F} := by
  classical
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  -- the witness is the Lagrange interpolation of `s` on the eigenvalues of `F`
  refine ⟨Lagrange.interpolate (minpoly K F).roots.toFinset id s, ?_⟩
  refine LinearMap.ext_of_iSup_eq_top (iSup_maxGenEigenspace_eq_top F) fun μ v hv ↦ ?_
  rcases eq_or_ne v 0 with rfl | hv₀
  · simp
  obtain ⟨hev, hμ⟩ := hF.hasEigenvector_and_mem_roots hv hv₀
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_apply_of_hasEigenvector hev,
    scalarOn_apply F s hv]
  -- the nodes of the interpolation are the eigenvalues themselves, so `id μ` is `μ`
  exact congrArg (· • v) (Lagrange.eval_interpolate_at_node (v := id) s (Set.injOn_id _) hμ)

/-- A semisimple endomorphism is the sum, over its eigenvalues `α`, of `α` times the projection
`scalarOn F (Pi.single α 1)` onto its `α`-eigenspace along the others. -/
theorem IsSemisimple.sum_smul_scalarOn_single [DecidableEq K] {F : End K V}
    (hF : F.IsSemisimple) :
    ∑ α ∈ (minpoly K F).roots.toFinset, α • scalarOn F (Pi.single α 1) = F := by
  refine LinearMap.ext_of_iSup_eq_top (iSup_maxGenEigenspace_eq_top F) fun μ v hv ↦ ?_
  rcases eq_or_ne v 0 with rfl | hv₀
  · simp
  obtain ⟨hev, hμ⟩ := hF.hasEigenvector_and_mem_roots hv hv₀
  rw [LinearMap.sum_apply, hev.apply_eq_smul]
  simp only [LinearMap.smul_apply, scalarOn_apply F _ hv, Pi.single_apply, ite_smul, one_smul,
    zero_smul, smul_ite, smul_zero]
  rw [Finset.sum_ite_eq]
  simp [hμ]

end Module.End
