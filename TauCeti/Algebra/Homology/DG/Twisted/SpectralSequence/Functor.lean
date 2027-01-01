/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Functor
public import TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence.Coefficients

/-!
# The index spectral sequence as a functor of the coefficients

Let `m` be a twisting cocycle on finitely many generators, with values in a DG algebra `A`. Its
index spectral sequence `TauCeti.TwistingCocycle.indexSpectralSequence` is natural in the DG right
`A`-module of coefficients (`TauCeti.TwistingCocycle.indexSpectralSequenceCoefficientMap`), so it
is a functor on the category of DG right `A`-modules
(`TauCeti.TwistingCocycle.indexSpectralSequenceFunctor`), the counterpart for spectral sequences of
`TauCeti.TwistingCocycle.twistedCochainComplexFunctor`.

Let `A` be concentrated in cohomological degrees `≤ 0`, as the chains on a based loop space are. A
continuation cocycle `ν` then has no entries strictly increasing the index, and its morphisms of
index spectral sequences form a natural transformation
(`TauCeti.ContinuationCocycle.indexSpectralSequenceNatTrans`). If the matrix of `ν` is a unit, its
inverse is a continuation cocycle too (`TauCeti.ContinuationCocycle.inverse`), so it does not
increase the index either, for the same reason of degree. Hence the continuation isomorphism of
twisted complexes is an isomorphism of filtered complexes, and `ν` induces an isomorphism of index
spectral sequences on every page
(`TauCeti.ContinuationCocycle.indexSpectralSequenceIsoOfIsUnit`), natural in the coefficients
(`TauCeti.ContinuationCocycle.indexSpectralSequenceNatIsoOfIsUnit`). Nothing is assumed about the
diagonal blocks of `ν`: in Floer theory the matrix is a unit because of the action, not of the
index.

## Main definitions

* `TauCeti.TwistingCocycle.indexSpectralSequenceFunctor`: the index spectral sequence as a functor
  of the coefficients.
* `TauCeti.ContinuationCocycle.indexSpectralSequenceNatTrans`: the natural transformation of a
  continuation cocycle.
* `TauCeti.ContinuationCocycle.indexSpectralSequenceIsoOfIsUnit`: the isomorphism of index spectral
  sequences of an invertible continuation cocycle.
* `TauCeti.ContinuationCocycle.indexSpectralSequenceNatIsoOfIsUnit`: the same, as a natural
  isomorphism.

## Main results

* `TauCeti.TwistingCocycle.isIso_indexSpectralSequenceFunctor_map`: a quasi-isomorphism of
  coefficients induces an isomorphism of index spectral sequences.
* `TauCeti.ContinuationCocycle.indexSpectralSequenceIsoOfIsUnit_refl`,
  `TauCeti.ContinuationCocycle.indexSpectralSequenceIsoOfIsUnit_comp`: compatibility with the
  Kronecker cocycle and with composites.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4, Definition 3.38 and Theorem 3.39.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Section 4.2.
-/

public section

open CategoryTheory

namespace TauCeti

universe uR uA uM uP

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {P Q S : Type uP} {ind : P → ℤ} {indQ : Q → ℤ} {indS : S → ℤ}
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}

/-! ### The functor of the coefficients -/

namespace TwistingCocycle

variable [Fintype P] (m : TwistingCocycle 𝒜 d P ind)

variable (h) in
/-- **The index spectral sequence as a functor of the coefficient module**: a DG right module `M`
goes to the spectral sequence of the index filtration of `M ⊗ ⟨P⟩`. Its body is exposed so that its
objects are the index spectral sequences. -/
@[expose] noncomputable def indexSpectralSequenceFunctor :
    DGRightModuleCat.{uR, uA, uM} h ⥤
      CohomologicalSpectralSequence (ModuleCat.{max uP uM} R) 2 where
  obj M := m.indexSpectralSequence M.differential M.isDGRightModule
  map {M N} f := m.indexSpectralSequenceCoefficientMap M.isDGRightModule N.isDGRightModule f
  map_id M := m.indexSpectralSequenceCoefficientMap_id M.isDGRightModule
  map_comp f g := m.indexSpectralSequenceCoefficientMap_comp _ _ _ f g

@[simp]
theorem indexSpectralSequenceFunctor_obj (M : DGRightModuleCat.{uR, uA, uM} h) :
    (m.indexSpectralSequenceFunctor h).obj M =
      m.indexSpectralSequence M.differential M.isDGRightModule :=
  (rfl)

@[simp]
theorem indexSpectralSequenceFunctor_map {M N : DGRightModuleCat.{uR, uA, uM} h} (f : M ⟶ N) :
    (m.indexSpectralSequenceFunctor h).map f =
      m.indexSpectralSequenceCoefficientMap M.isDGRightModule N.isDGRightModule f :=
  (rfl)

/-- A quasi-isomorphism of DG right modules induces an isomorphism of index spectral sequences. -/
theorem isIso_indexSpectralSequenceFunctor_map {M N : DGRightModuleCat.{uR, uA, uM} h} {f : M ⟶ N}
    (hf : DGRightModuleCat.IsQuasiIso f) : IsIso ((m.indexSpectralSequenceFunctor h).map f) :=
  m.isIso_indexSpectralSequenceCoefficientMap M.isDGRightModule N.isDGRightModule hf

end TwistingCocycle

namespace ContinuationCocycle

variable [Fintype P] [Fintype Q] [Fintype S]
  {mP : TwistingCocycle 𝒜 d P ind} {mQ : TwistingCocycle 𝒜 d Q indQ}
  {mS : TwistingCocycle 𝒜 d S indS} (h𝒜 : ∀ n, 0 < n → 𝒜 n = ⊥)

/-! ### The natural transformation of a continuation cocycle -/

variable (h) in
/-- **The natural transformation of index spectral sequences induced by a continuation cocycle**
over an algebra concentrated in cohomological degrees `≤ 0`: at each DG right module `M`, the
morphism `TauCeti.ContinuationCocycle.indexSpectralSequenceMap`. -/
noncomputable def indexSpectralSequenceNatTrans (ν : ContinuationCocycle mP mQ) :
    mP.indexSpectralSequenceFunctor.{uR, uA, uM} h ⟶ mQ.indexSpectralSequenceFunctor h where
  app M := ν.indexSpectralSequenceMap M.isDGRightModule
    fun _ _ ↦ ν.ν_eq_zero_of_lt_of_nonpos h𝒜
  naturality M N f := (ν.indexSpectralSequenceMap_comp_indexSpectralSequenceCoefficientMap
    M.isDGRightModule N.isDGRightModule _ f).symm

@[simp]
theorem indexSpectralSequenceNatTrans_app (ν : ContinuationCocycle mP mQ)
    (M : DGRightModuleCat.{uR, uA, uM} h) :
    (ν.indexSpectralSequenceNatTrans h h𝒜).app M =
      ν.indexSpectralSequenceMap M.isDGRightModule
        fun _ _ ↦ ν.ν_eq_zero_of_lt_of_nonpos h𝒜 :=
  (rfl)

/-! ### The isomorphism of an invertible continuation cocycle -/

section IsUnit

variable {M : Type uM} [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ] {dM : M →ₗ[R] M}
  [DecidableEq P] {m₁ m₂ m₃ : TwistingCocycle 𝒜 d P ind}

/-- **The isomorphism of index spectral sequences of a continuation cocycle whose matrix is a
unit**, over an algebra concentrated in cohomological degrees `≤ 0`: the morphisms of spectral
sequences of `ν` and of its inverse continuation cocycle are mutually inverse. -/
noncomputable def indexSpectralSequenceIsoOfIsUnit (ν : ContinuationCocycle m₁ m₂)
    (hν : IsUnit (Matrix.of ν.ν)) (hM : IsDGRightModule h ℳ dM) :
    m₁.indexSpectralSequence dM hM ≅ m₂.indexSpectralSequence dM hM where
  hom := ν.indexSpectralSequenceMap hM fun _ _ ↦ ν.ν_eq_zero_of_lt_of_nonpos h𝒜
  inv := (ν.inverse h ↑hν.unit⁻¹ hν.mul_val_inv hν.val_inv_mul).indexSpectralSequenceMap hM
    fun _ _ ↦ ν_eq_zero_of_lt_of_nonpos _ h𝒜
  hom_inv_id := by
    rw [← indexSpectralSequenceMap_comp hM _ _ _ _ fun _ _ ↦ ν_eq_zero_of_lt_of_nonpos _ h𝒜]
    simp only [comp_inverse, indexSpectralSequenceMap_refl]
  inv_hom_id := by
    rw [← indexSpectralSequenceMap_comp hM _ _ _ _ fun _ _ ↦ ν_eq_zero_of_lt_of_nonpos _ h𝒜]
    simp only [inverse_comp, indexSpectralSequenceMap_refl]

@[simp]
theorem indexSpectralSequenceIsoOfIsUnit_hom (ν : ContinuationCocycle m₁ m₂)
    (hν : IsUnit (Matrix.of ν.ν)) (hM : IsDGRightModule h ℳ dM) :
    (ν.indexSpectralSequenceIsoOfIsUnit h𝒜 hν hM).hom =
      ν.indexSpectralSequenceMap hM fun _ _ ↦ ν.ν_eq_zero_of_lt_of_nonpos h𝒜 :=
  (rfl)

@[simp]
theorem indexSpectralSequenceIsoOfIsUnit_inv (ν : ContinuationCocycle m₁ m₂)
    (hν : IsUnit (Matrix.of ν.ν)) (hM : IsDGRightModule h ℳ dM) :
    (ν.indexSpectralSequenceIsoOfIsUnit h𝒜 hν hM).inv =
      (ν.inverse h ↑hν.unit⁻¹ hν.mul_val_inv hν.val_inv_mul).indexSpectralSequenceMap hM
        fun _ _ ↦ ν_eq_zero_of_lt_of_nonpos _ h𝒜 :=
  (rfl)

/-- The Kronecker continuation cocycle induces the identity isomorphism of index spectral
sequences. -/
@[simp]
theorem indexSpectralSequenceIsoOfIsUnit_refl
    (hν : IsUnit (Matrix.of (refl h.map_one_eq_zero m₁).ν)) (hM : IsDGRightModule h ℳ dM) :
    (refl h.map_one_eq_zero m₁).indexSpectralSequenceIsoOfIsUnit h𝒜 hν hM = Iso.refl _ := by
  ext : 1
  rw [indexSpectralSequenceIsoOfIsUnit_hom, indexSpectralSequenceMap_refl, Iso.refl_hom]

/-- The composite of invertible continuation cocycles induces the composite of their isomorphisms
of index spectral sequences. -/
theorem indexSpectralSequenceIsoOfIsUnit_comp (ν₁ : ContinuationCocycle m₁ m₂)
    (ν₂ : ContinuationCocycle m₂ m₃) (hν : IsUnit (Matrix.of (ν₁.comp h ν₂).ν))
    (hν₁ : IsUnit (Matrix.of ν₁.ν)) (hν₂ : IsUnit (Matrix.of ν₂.ν))
    (hM : IsDGRightModule h ℳ dM) :
    (ν₁.comp h ν₂).indexSpectralSequenceIsoOfIsUnit h𝒜 hν hM =
      ν₁.indexSpectralSequenceIsoOfIsUnit h𝒜 hν₁ hM ≪≫
        ν₂.indexSpectralSequenceIsoOfIsUnit h𝒜 hν₂ hM := by
  ext : 1
  exact indexSpectralSequenceMap_comp hM ν₁ ν₂ _ _ _

variable (h) in
/-- **The natural isomorphism of index spectral sequences of a continuation cocycle whose matrix is
a unit**: at each DG right module, the isomorphism
`TauCeti.ContinuationCocycle.indexSpectralSequenceIsoOfIsUnit`. -/
noncomputable def indexSpectralSequenceNatIsoOfIsUnit (ν : ContinuationCocycle m₁ m₂)
    (hν : IsUnit (Matrix.of ν.ν)) :
    m₁.indexSpectralSequenceFunctor.{uR, uA, uM} h ≅ m₂.indexSpectralSequenceFunctor h :=
  NatIso.ofComponents (fun M ↦ ν.indexSpectralSequenceIsoOfIsUnit h𝒜 hν M.isDGRightModule)
    fun f ↦ (ν.indexSpectralSequenceNatTrans h h𝒜).naturality f

@[simp]
theorem indexSpectralSequenceNatIsoOfIsUnit_app (ν : ContinuationCocycle m₁ m₂)
    (hν : IsUnit (Matrix.of ν.ν)) (M : DGRightModuleCat.{uR, uA, uM} h) :
    (ν.indexSpectralSequenceNatIsoOfIsUnit h h𝒜 hν).app M =
      ν.indexSpectralSequenceIsoOfIsUnit h𝒜 hν M.isDGRightModule :=
  (rfl)

@[simp]
theorem indexSpectralSequenceNatIsoOfIsUnit_hom (ν : ContinuationCocycle m₁ m₂)
    (hν : IsUnit (Matrix.of ν.ν)) :
    (ν.indexSpectralSequenceNatIsoOfIsUnit.{uR, uA, uM} h h𝒜 hν).hom =
      ν.indexSpectralSequenceNatTrans h h𝒜 :=
  (rfl)

end IsUnit

end ContinuationCocycle

end TauCeti
