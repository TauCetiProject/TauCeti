/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.Map
public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.SpectralSequence.Coefficients

/-!
# The row-finite index spectral sequence along a morphism of DG algebras

Let `f : 𝒜 → ℬ` be a morphism of differential graded algebras, `m` a one-sided row-finite twisting
cocycle over `𝒜` and `ℳ` a DG right `ℬ`-module. The twisted complex of the restriction of scalars
`f^* ℳ` with the cocycle `m` is the twisted complex of `ℳ` with the image cocycle `f ∘ m`
(`TauCeti.RowFiniteTwistingCocycle.coefficientCochainComplexRestrictScalarsIso`). This
identification is the identity of the underlying coefficient vectors, so it preserves their
supports, hence the index filtrations, and it induces an isomorphism of index spectral sequences on
every page
(`TauCeti.RowFiniteTwistingCocycle.indexSpectralSequenceRestrictScalarsIso`), natural in `ℳ`
(`TauCeti.RowFiniteTwistingCocycle.indexSpectralSequenceRestrictScalarsIso_hom_naturality`).

For DG local systems it is the change of base: with `f` the morphism of loop-chain algebras of a
map `φ` of spaces, it identifies the index spectral sequence of a cocycle with coefficients in a
pulled-back DG local system with that of the pushed-forward cocycle.

## Main definitions

* `TauCeti.RowFiniteTwistingCocycle.indexSpectralSequenceRestrictScalarsIso`: the index spectral
  sequence of `m` with coefficients in `f^* ℳ` is that of `f ∘ m` with coefficients in `ℳ`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 3--4 and Remark 4.6.
-/

public section

open CategoryTheory

namespace TauCeti.RowFiniteTwistingCocycle

universe uR uA uB uM uP

variable {R : Type uR} {A : Type uA} {B : Type uB} {M N : Type uM}
  [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
  [AddCommGroup M] [Module R M] [Module Bᵐᵒᵖ M] [IsScalarTower R Bᵐᵒᵖ M]
  [AddCommGroup N] [Module R N] [Module Bᵐᵒᵖ N] [IsScalarTower R Bᵐᵒᵖ N]
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition ℬ).opposite.piece ℳ]
  {𝒩 : ℤ → Submodule R N} [DirectSum.Decomposition 𝒩]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition ℬ).opposite.piece 𝒩]
  {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} {P : Type uP} {ind : P → ℤ}
  (m : RowFiniteTwistingCocycle 𝒜 dA P ind) (f : DGAlgHom hA hB)
  (hM : IsDGRightModule hB ℳ dM) (hN : IsDGRightModule hB 𝒩 dN)
  (hm : ∀ x y, ind x ≤ ind y → m.m x y = 0)

include hm in
/-- The image of a one-sided cocycle under a morphism of DG algebras is one-sided. -/
theorem map_m_eq_zero_of_le (x y : P) (h : ind x ≤ ind y) : (m.map f).m x y = 0 := by
  rw [map_m_apply, hm x y h, map_zero]

/-- The identification of the twisted complex of a restricted module with the twisted complex of
the image cocycle carries each stage of the index filtration into the corresponding stage. -/
theorem factors_indexSubobject_restrictScalarsIso_hom (p : ℤ) :
    ((m.map f).indexSubobject hM (m.map_m_eq_zero_of_le f hm) p).Factors
      ((m.indexSubobject (hM.restrictScalars f) hm p).arrow ≫
        (m.coefficientCochainComplexRestrictScalarsIso f hM).hom) := by
  refine Subobject.factors_of_forall_mem_range _ _ fun n x ↦ ?_
  rw [mem_range_indexSubobject_arrow_f_iff, HomologicalComplex.comp_f, ModuleCat.hom_comp,
    LinearMap.comp_apply, coefficientCochainComplexXEquiv_restrictScalarsIso_hom_f_apply]
  intro y hy
  rw [Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_apply,
    (m.mem_range_indexSubobject_arrow_f_iff _ hm p n _).1 ⟨x, rfl⟩ y hy, map_zero]

/-- The inverse of the identification of the twisted complex of a restricted module with the
twisted complex of the image cocycle carries each stage of the index filtration into the
corresponding stage. -/
theorem factors_indexSubobject_restrictScalarsIso_inv (p : ℤ) :
    (m.indexSubobject (hM.restrictScalars f) hm p).Factors
      (((m.map f).indexSubobject hM (m.map_m_eq_zero_of_le f hm) p).arrow ≫
        (m.coefficientCochainComplexRestrictScalarsIso f hM).inv) := by
  refine Subobject.factors_of_forall_mem_range _ _ fun n x ↦ ?_
  rw [mem_range_indexSubobject_arrow_f_iff, HomologicalComplex.comp_f, ModuleCat.hom_comp,
    LinearMap.comp_apply, coefficientCochainComplexXEquiv_restrictScalarsIso_inv_f_apply]
  intro y hy
  rw [Finsupp.mapRange.linearEquiv_symm, Finsupp.mapRange.linearEquiv_apply,
    Finsupp.mapRange_apply, ((m.map f).mem_range_indexSubobject_arrow_f_iff _ _ p n _).1
      ⟨x, rfl⟩ y hy, map_zero]

/-- **The index spectral sequence of a restricted module.** For a morphism `f` of DG algebras, the
index spectral sequence of a one-sided row-finite cocycle `m` with coefficients in the restriction
of scalars `f^* ℳ` is isomorphic, on every page, to the index spectral sequence of the image
cocycle `f ∘ m` with coefficients in `ℳ`. -/
noncomputable def indexSpectralSequenceRestrictScalarsIso :
    m.indexSpectralSequence (hM.restrictScalars f) hm ≅
      (m.map f).indexSpectralSequence hM (m.map_m_eq_zero_of_le f hm) :=
  CochainComplex.filtrationSpectralSequenceIso _ _
    (m.coefficientCochainComplexRestrictScalarsIso f hM)
    (m.factors_indexSubobject_restrictScalarsIso_hom f hM hm)
    (m.factors_indexSubobject_restrictScalarsIso_inv f hM hm)

/-- `indexSpectralSequenceRestrictScalarsIso` is the isomorphism of spectral sequences induced by
the identification of the twisted complexes. -/
theorem indexSpectralSequenceRestrictScalarsIso_eq :
    m.indexSpectralSequenceRestrictScalarsIso f hM hm =
      CochainComplex.filtrationSpectralSequenceIso _ _
        (m.coefficientCochainComplexRestrictScalarsIso f hM)
        (m.factors_indexSubobject_restrictScalarsIso_hom f hM hm)
        (m.factors_indexSubobject_restrictScalarsIso_inv f hM hm) :=
  (rfl)

/-- The index spectral sequence of a restricted module is natural in the module: the isomorphisms
`indexSpectralSequenceRestrictScalarsIso` carry the morphism induced by the restriction `f^* g` of
a morphism `g` of DG right modules to the morphism induced by `g`. -/
@[reassoc]
theorem indexSpectralSequenceRestrictScalarsIso_hom_naturality (g : DGRightModuleHom hM hN) :
    m.indexSpectralSequenceCoefficientMap _ _ hm (g.restrictScalars f) ≫
        (m.indexSpectralSequenceRestrictScalarsIso f hN hm).hom =
      (m.indexSpectralSequenceRestrictScalarsIso f hM hm).hom ≫
        (m.map f).indexSpectralSequenceCoefficientMap hM hN (m.map_m_eq_zero_of_le f hm) g := by
  simp only [indexSpectralSequenceCoefficientMap_eq, indexFiltrationCoefficientMap_eq,
    indexSpectralSequenceRestrictScalarsIso_eq, CochainComplex.filtrationSpectralSequenceIso_hom]
  exact CochainComplex.spectralSequenceMap_filtrationFunctorMap_comm
    (m.coefficientCochainComplexMap_restrictScalars_comp_restrictScalarsIso_hom f hM hN g) _ _ _ _

end TauCeti.RowFiniteTwistingCocycle
