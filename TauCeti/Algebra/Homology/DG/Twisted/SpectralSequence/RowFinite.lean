/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.SpectralSequence.Coefficients
public import TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence.Coefficients

/-!
# The index spectral sequence of a finite cocycle and of its row-finite form

A twisting cocycle `m` on a finite set `P` of generators has a twisted complex on the functions
`P → M`, and its row-finite form `m.toRowFinite` has one on the finitely supported functions
`P →₀ M`. On a finite set these are the same, and the identification
`TauCeti.TwistingCocycle.twistedCochainComplexIsoToRowFinite` is an isomorphism of complexes. It is
the identity of the underlying families of coefficients, so it preserves the index filtrations, and
the two index spectral sequences are isomorphic on every page
(`TauCeti.TwistingCocycle.indexSpectralSequenceIsoToRowFinite`), naturally in the coefficients
(`TauCeti.TwistingCocycle.indexSpectralSequenceIsoToRowFinite_hom_naturality`).

The DG Morse complex of a closed manifold is the twisted complex of a finite cocycle, while the
comparison with fibrations is made for row-finite cocycles, on the cells of an arbitrary CW
complex. The isomorphism carries results on index spectral sequences from the second setting to the
first.

## Main definitions

* `TauCeti.TwistingCocycle.indexSpectralSequenceIsoToRowFinite`: the index spectral sequence of a
  twisting cocycle on a finite set is that of its row-finite form.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 3--4.
-/

public section

open CategoryTheory

namespace TauCeti.TwistingCocycle

universe uR uA uM uP

variable {R : Type uR} {A : Type uA} {M N : Type uM} [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  [AddCommGroup N] [Module R N] [Module Aᵐᵒᵖ N] [IsScalarTower R Aᵐᵒᵖ N]
  {P : Type uP} {ind : P → ℤ} [Fintype P]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  {𝒩 : ℤ → Submodule R N} [DirectSum.Decomposition 𝒩]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece 𝒩]
  {dM : M →ₗ[R] M} {dN : N →ₗ[R] N}
  (m : TwistingCocycle 𝒜 d P ind) (hM : IsDGRightModule h ℳ dM) (hN : IsDGRightModule h 𝒩 dN)

/-- The identification of the twisted complex of a twisting cocycle on a finite set with that of
its row-finite form carries each stage of the index filtration into the corresponding stage. -/
theorem factors_indexSubobject_twistedCochainComplexIsoToRowFinite_hom (p : ℤ) :
    (m.toRowFinite.indexSubobject hM m.toRowFinite_m_eq_zero_of_le p).Factors
      ((m.twistedIndexSubobject hM p).arrow ≫ (m.twistedCochainComplexIsoToRowFinite hM).hom) := by
  refine Subobject.factors_of_forall_mem_range _ _ fun n x ↦ ?_
  rw [RowFiniteTwistingCocycle.mem_range_indexSubobject_arrow_f_iff, HomologicalComplex.comp_f,
    ModuleCat.hom_comp, LinearMap.comp_apply,
    coefficientCochainComplexXEquiv_twistedCochainComplexIsoToRowFinite_hom_f_apply]
  intro y hy
  rw [Finsupp.linearEquivFunOnFinite_symm_apply]
  exact (m.mem_range_twistedIndexSubobject_arrow_f_iff hM p n _).1 ⟨x, rfl⟩ y hy

/-- The inverse of the identification of the twisted complex of a twisting cocycle on a finite set
with that of its row-finite form carries each stage of the index filtration into the corresponding
stage. -/
theorem factors_twistedIndexSubobject_twistedCochainComplexIsoToRowFinite_inv (p : ℤ) :
    (m.twistedIndexSubobject hM p).Factors
      ((m.toRowFinite.indexSubobject hM m.toRowFinite_m_eq_zero_of_le p).arrow ≫
        (m.twistedCochainComplexIsoToRowFinite hM).inv) := by
  refine Subobject.factors_of_forall_mem_range _ _ fun n x ↦ ?_
  rw [mem_range_twistedIndexSubobject_arrow_f_iff, HomologicalComplex.comp_f, ModuleCat.hom_comp,
    LinearMap.comp_apply,
    twistedCochainComplexXEquiv_twistedCochainComplexIsoToRowFinite_inv_f_apply]
  intro y hy
  exact (m.toRowFinite.mem_range_indexSubobject_arrow_f_iff hM _ p n _).1 ⟨x, rfl⟩ y hy

/-- **The index spectral sequence of a finite cocycle is that of its row-finite form**, on every
page, through the identification `twistedCochainComplexIsoToRowFinite` of the twisted complexes. -/
noncomputable def indexSpectralSequenceIsoToRowFinite :
    m.indexSpectralSequence dM hM ≅
      m.toRowFinite.indexSpectralSequence hM m.toRowFinite_m_eq_zero_of_le :=
  CochainComplex.filtrationSpectralSequenceIso _ _ (m.twistedCochainComplexIsoToRowFinite hM)
    (m.factors_indexSubobject_twistedCochainComplexIsoToRowFinite_hom hM)
    (m.factors_twistedIndexSubobject_twistedCochainComplexIsoToRowFinite_inv hM)

/-- `indexSpectralSequenceIsoToRowFinite` is the isomorphism of spectral sequences induced by the
identification of the twisted complexes. -/
theorem indexSpectralSequenceIsoToRowFinite_eq :
    m.indexSpectralSequenceIsoToRowFinite hM =
      CochainComplex.filtrationSpectralSequenceIso _ _ (m.twistedCochainComplexIsoToRowFinite hM)
        (m.factors_indexSubobject_twistedCochainComplexIsoToRowFinite_hom hM)
        (m.factors_twistedIndexSubobject_twistedCochainComplexIsoToRowFinite_inv hM) :=
  (rfl)

/-- The isomorphisms `indexSpectralSequenceIsoToRowFinite` are natural in the coefficients. -/
@[reassoc]
theorem indexSpectralSequenceIsoToRowFinite_hom_naturality (f : DGRightModuleHom hM hN) :
    m.indexSpectralSequenceCoefficientMap hM hN f ≫
        (m.indexSpectralSequenceIsoToRowFinite hN).hom =
      (m.indexSpectralSequenceIsoToRowFinite hM).hom ≫
        m.toRowFinite.indexSpectralSequenceCoefficientMap hM hN
          m.toRowFinite_m_eq_zero_of_le f := by
  simp only [indexSpectralSequenceCoefficientMap_eq, indexFiltrationCoefficientMap_eq,
    RowFiniteTwistingCocycle.indexSpectralSequenceCoefficientMap_eq,
    RowFiniteTwistingCocycle.indexFiltrationCoefficientMap_eq,
    indexSpectralSequenceIsoToRowFinite_eq, CochainComplex.filtrationSpectralSequenceIso_hom]
  exact CochainComplex.spectralSequenceMap_filtrationFunctorMap_comm
    (m.twistedCochainComplexIsoToRowFinite_hom_coefficientCochainComplexMap hM hN f).symm _ _ _ _

end TauCeti.TwistingCocycle
