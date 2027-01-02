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

Let `ν` be a continuation cocycle with no entries strictly increasing the index. Its morphisms of
index spectral sequences form a natural transformation
(`TauCeti.ContinuationCocycle.indexSpectralSequenceNatTrans`). If `ν` has an inverse continuation
cocycle with no entries strictly increasing the index either, the continuation isomorphism of
twisted complexes is an isomorphism of filtered complexes, and `ν` induces an isomorphism of index
spectral sequences on every page (`TauCeti.ContinuationCocycle.indexSpectralSequenceIso`), natural
in the coefficients (`TauCeti.ContinuationCocycle.indexSpectralSequenceNatIso`).

If `A` is concentrated in cohomological degrees `≤ 0`, as the chains on a based loop space are, no
continuation cocycle has entries strictly increasing the index, for reasons of degree. The inverse
of the matrix of `ν` is a continuation cocycle too (`TauCeti.ContinuationCocycle.inverse`), so it is
then enough that this matrix is a unit
(`TauCeti.ContinuationCocycle.indexSpectralSequenceIsoOfIsUnit`,
`TauCeti.ContinuationCocycle.indexSpectralSequenceNatIsoOfIsUnit`). Nothing is assumed about the
diagonal blocks of `ν`: in Floer theory the matrix is a unit because of the action, not of the
index.

## Main definitions

* `TauCeti.TwistingCocycle.indexSpectralSequenceFunctor`: the index spectral sequence as a functor
  of the coefficients.
* `TauCeti.ContinuationCocycle.indexSpectralSequenceNatTrans`: the natural transformation of a
  continuation cocycle.
* `TauCeti.ContinuationCocycle.indexSpectralSequenceIso`,
  `TauCeti.ContinuationCocycle.indexSpectralSequenceNatIso`: the isomorphism of index spectral
  sequences of an invertible continuation cocycle, and the same as a natural isomorphism.
* `TauCeti.ContinuationCocycle.indexSpectralSequenceIsoOfIsUnit`,
  `TauCeti.ContinuationCocycle.indexSpectralSequenceNatIsoOfIsUnit`: the case of an algebra in
  degrees `≤ 0` and a cocycle whose matrix is a unit.

## Main results

* `TauCeti.TwistingCocycle.isIso_indexSpectralSequenceFunctor_map`: a quasi-isomorphism of
  coefficients induces an isomorphism of index spectral sequences.
* `TauCeti.ContinuationCocycle.indexSpectralSequenceIsoOfIsUnit_refl`,
  `TauCeti.ContinuationCocycle.indexSpectralSequenceIsoOfIsUnit_comp`: compatibility with the
  Kronecker cocycle and with composites.
* `TauCeti.ContinuationCocycle.indexSpectralSequenceNatTrans_refl`,
  `TauCeti.ContinuationCocycle.indexSpectralSequenceNatTrans_comp`,
  `TauCeti.ContinuationCocycle.indexSpectralSequenceNatIsoOfIsUnit_refl`,
  `TauCeti.ContinuationCocycle.indexSpectralSequenceNatIsoOfIsUnit_comp`: the same for the natural
  transformations and the natural isomorphisms.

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
  {mS : TwistingCocycle 𝒜 d S indS}

/-! ### The natural transformation of a continuation cocycle -/

variable (h) in
/-- **The natural transformation of index spectral sequences induced by a continuation cocycle**
with no entries strictly increasing the index: at each DG right module `M`, the morphism
`TauCeti.ContinuationCocycle.indexSpectralSequenceMap`. Over an algebra concentrated in
cohomological degrees `≤ 0` the condition holds by
`TauCeti.ContinuationCocycle.ν_eq_zero_of_lt_of_nonpos`. -/
noncomputable def indexSpectralSequenceNatTrans (ν : ContinuationCocycle mP mQ)
    (hν : ∀ x y, ind x < indQ y → ν.ν x y = 0) :
    mP.indexSpectralSequenceFunctor.{uR, uA, uM} h ⟶ mQ.indexSpectralSequenceFunctor h where
  app M := ν.indexSpectralSequenceMap M.isDGRightModule hν
  naturality M N f := (ν.indexSpectralSequenceMap_comp_indexSpectralSequenceCoefficientMap
    M.isDGRightModule N.isDGRightModule hν f).symm

@[simp]
theorem indexSpectralSequenceNatTrans_app (ν : ContinuationCocycle mP mQ)
    (hν : ∀ x y, ind x < indQ y → ν.ν x y = 0) (M : DGRightModuleCat.{uR, uA, uM} h) :
    (ν.indexSpectralSequenceNatTrans h hν).app M =
      ν.indexSpectralSequenceMap M.isDGRightModule hν :=
  (rfl)

/-- The Kronecker continuation cocycle induces the identity natural transformation of index spectral
sequences. -/
@[simp]
theorem indexSpectralSequenceNatTrans_refl [DecidableEq P]
    (hν : ∀ x y, ind x < ind y → (refl h.map_one_eq_zero mP).ν x y = 0) :
    (refl h.map_one_eq_zero mP).indexSpectralSequenceNatTrans.{uR, uA, uM} h hν = 𝟙 _ := by
  ext M : 2
  exact indexSpectralSequenceMap_refl M.isDGRightModule hν

/-- The composite of continuation cocycles induces the composite of the natural transformations of
index spectral sequences. -/
theorem indexSpectralSequenceNatTrans_comp (ν₁ : ContinuationCocycle mP mQ)
    (ν₂ : ContinuationCocycle mQ mS) (hν₁ : ∀ x y, ind x < indQ y → ν₁.ν x y = 0)
    (hν₂ : ∀ x y, indQ x < indS y → ν₂.ν x y = 0)
    (hν : ∀ x y, ind x < indS y → (ν₁.comp h ν₂).ν x y = 0) :
    (ν₁.comp h ν₂).indexSpectralSequenceNatTrans.{uR, uA, uM} h hν =
      ν₁.indexSpectralSequenceNatTrans h hν₁ ≫ ν₂.indexSpectralSequenceNatTrans h hν₂ := by
  ext M : 2
  exact indexSpectralSequenceMap_comp M.isDGRightModule ν₁ ν₂ hν₁ hν₂ hν

/-! ### The isomorphism of an invertible continuation cocycle -/

section Inverse

variable {M : Type uM} [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ] {dM : M →ₗ[R] M}
  [DecidableEq P] [DecidableEq Q]

/-- **The isomorphism of index spectral sequences of an invertible continuation cocycle**: if two
continuation cocycles `ν : mP → mQ` and `ν' : mQ → mP` are mutually inverse and neither has entries
strictly increasing the index, their morphisms of index spectral sequences are mutually inverse. The
generators of `mP` and `mQ` may be different. -/
noncomputable def indexSpectralSequenceIso
    (ν : ContinuationCocycle mP mQ) (ν' : ContinuationCocycle mQ mP)
    (hνν' : ν.comp h ν' = refl h.map_one_eq_zero mP)
    (hν'ν : ν'.comp h ν = refl h.map_one_eq_zero mQ)
    (hν : ∀ x y, ind x < indQ y → ν.ν x y = 0) (hν' : ∀ y x, indQ y < ind x → ν'.ν y x = 0)
    (hM : IsDGRightModule h ℳ dM) :
    mP.indexSpectralSequence dM hM ≅ mQ.indexSpectralSequence dM hM where
  hom := ν.indexSpectralSequenceMap hM hν
  inv := ν'.indexSpectralSequenceMap hM hν'
  hom_inv_id := by
    rw [← indexSpectralSequenceMap_comp hM _ _ _ _ fun x y hxy ↦ by
      rw [hνν', refl_ν, Matrix.one_apply_ne (ne_of_apply_ne ind hxy.ne)]]
    simp only [hνν', indexSpectralSequenceMap_refl]
  inv_hom_id := by
    rw [← indexSpectralSequenceMap_comp hM _ _ _ _ fun x y hxy ↦ by
      rw [hν'ν, refl_ν, Matrix.one_apply_ne (ne_of_apply_ne indQ hxy.ne)]]
    simp only [hν'ν, indexSpectralSequenceMap_refl]

@[simp]
theorem indexSpectralSequenceIso_hom
    (ν : ContinuationCocycle mP mQ) (ν' : ContinuationCocycle mQ mP)
    (hνν' : ν.comp h ν' = refl h.map_one_eq_zero mP)
    (hν'ν : ν'.comp h ν = refl h.map_one_eq_zero mQ)
    (hν : ∀ x y, ind x < indQ y → ν.ν x y = 0) (hν' : ∀ y x, indQ y < ind x → ν'.ν y x = 0)
    (hM : IsDGRightModule h ℳ dM) :
    (ν.indexSpectralSequenceIso ν' hνν' hν'ν hν hν' hM).hom = ν.indexSpectralSequenceMap hM hν :=
  (rfl)

@[simp]
theorem indexSpectralSequenceIso_inv
    (ν : ContinuationCocycle mP mQ) (ν' : ContinuationCocycle mQ mP)
    (hνν' : ν.comp h ν' = refl h.map_one_eq_zero mP)
    (hν'ν : ν'.comp h ν = refl h.map_one_eq_zero mQ)
    (hν : ∀ x y, ind x < indQ y → ν.ν x y = 0) (hν' : ∀ y x, indQ y < ind x → ν'.ν y x = 0)
    (hM : IsDGRightModule h ℳ dM) :
    (ν.indexSpectralSequenceIso ν' hνν' hν'ν hν hν' hM).inv = ν'.indexSpectralSequenceMap hM hν' :=
  (rfl)

variable (h) in
/-- **The natural isomorphism of index spectral sequences of an invertible continuation cocycle**,
when neither the cocycle nor its inverse has entries strictly increasing the index: at each DG right
module, the isomorphism `TauCeti.ContinuationCocycle.indexSpectralSequenceIso`. -/
noncomputable def indexSpectralSequenceNatIso
    (ν : ContinuationCocycle mP mQ) (ν' : ContinuationCocycle mQ mP)
    (hνν' : ν.comp h ν' = refl h.map_one_eq_zero mP)
    (hν'ν : ν'.comp h ν = refl h.map_one_eq_zero mQ)
    (hν : ∀ x y, ind x < indQ y → ν.ν x y = 0) (hν' : ∀ y x, indQ y < ind x → ν'.ν y x = 0) :
    mP.indexSpectralSequenceFunctor.{uR, uA, uM} h ≅ mQ.indexSpectralSequenceFunctor h :=
  NatIso.ofComponents
    (fun M ↦ ν.indexSpectralSequenceIso ν' hνν' hν'ν hν hν' M.isDGRightModule)
    fun f ↦ (ν.indexSpectralSequenceNatTrans h hν).naturality f

@[simp]
theorem indexSpectralSequenceNatIso_app
    (ν : ContinuationCocycle mP mQ) (ν' : ContinuationCocycle mQ mP)
    (hνν' : ν.comp h ν' = refl h.map_one_eq_zero mP)
    (hν'ν : ν'.comp h ν = refl h.map_one_eq_zero mQ)
    (hν : ∀ x y, ind x < indQ y → ν.ν x y = 0) (hν' : ∀ y x, indQ y < ind x → ν'.ν y x = 0)
    (M : DGRightModuleCat.{uR, uA, uM} h) :
    (ν.indexSpectralSequenceNatIso h ν' hνν' hν'ν hν hν').app M =
      ν.indexSpectralSequenceIso ν' hνν' hν'ν hν hν' M.isDGRightModule :=
  (rfl)

@[simp]
theorem indexSpectralSequenceNatIso_hom
    (ν : ContinuationCocycle mP mQ) (ν' : ContinuationCocycle mQ mP)
    (hνν' : ν.comp h ν' = refl h.map_one_eq_zero mP)
    (hν'ν : ν'.comp h ν = refl h.map_one_eq_zero mQ)
    (hν : ∀ x y, ind x < indQ y → ν.ν x y = 0) (hν' : ∀ y x, indQ y < ind x → ν'.ν y x = 0) :
    (ν.indexSpectralSequenceNatIso.{uR, uA, uM} h ν' hνν' hν'ν hν hν').hom =
      ν.indexSpectralSequenceNatTrans h hν :=
  (rfl)

@[simp]
theorem indexSpectralSequenceNatIso_inv
    (ν : ContinuationCocycle mP mQ) (ν' : ContinuationCocycle mQ mP)
    (hνν' : ν.comp h ν' = refl h.map_one_eq_zero mP)
    (hν'ν : ν'.comp h ν = refl h.map_one_eq_zero mQ)
    (hν : ∀ x y, ind x < indQ y → ν.ν x y = 0) (hν' : ∀ y x, indQ y < ind x → ν'.ν y x = 0) :
    (ν.indexSpectralSequenceNatIso.{uR, uA, uM} h ν' hνν' hν'ν hν hν').inv =
      ν'.indexSpectralSequenceNatTrans h hν' :=
  (rfl)

end Inverse

section IsUnit

variable {M : Type uM} [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ] {dM : M →ₗ[R] M}
  [DecidableEq P] {m₁ m₂ m₃ : TwistingCocycle 𝒜 d P ind} (h𝒜 : ∀ n, 0 < n → 𝒜 n = ⊥)

/-- **The isomorphism of index spectral sequences of a continuation cocycle whose matrix is a
unit**, over an algebra concentrated in cohomological degrees `≤ 0`: there `ν` and its inverse have
no entries strictly increasing the index for reasons of degree, and the isomorphism is
`TauCeti.ContinuationCocycle.indexSpectralSequenceIso`. -/
noncomputable def indexSpectralSequenceIsoOfIsUnit (ν : ContinuationCocycle m₁ m₂)
    (hν : IsUnit (Matrix.of ν.ν)) (hM : IsDGRightModule h ℳ dM) :
    m₁.indexSpectralSequence dM hM ≅ m₂.indexSpectralSequence dM hM :=
  ν.indexSpectralSequenceIso (ν.inverse h ↑hν.unit⁻¹ hν.mul_val_inv hν.val_inv_mul)
    (comp_inverse ..) (inverse_comp ..) (fun _ _ ↦ ν.ν_eq_zero_of_lt_of_nonpos h𝒜)
    (fun _ _ ↦ ν_eq_zero_of_lt_of_nonpos _ h𝒜) hM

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
a unit**, over an algebra concentrated in cohomological degrees `≤ 0`: at each DG right module, the
isomorphism `TauCeti.ContinuationCocycle.indexSpectralSequenceIsoOfIsUnit`. -/
noncomputable def indexSpectralSequenceNatIsoOfIsUnit (ν : ContinuationCocycle m₁ m₂)
    (hν : IsUnit (Matrix.of ν.ν)) :
    m₁.indexSpectralSequenceFunctor.{uR, uA, uM} h ≅ m₂.indexSpectralSequenceFunctor h :=
  ν.indexSpectralSequenceNatIso h (ν.inverse h ↑hν.unit⁻¹ hν.mul_val_inv hν.val_inv_mul)
    (comp_inverse ..) (inverse_comp ..) (fun _ _ ↦ ν.ν_eq_zero_of_lt_of_nonpos h𝒜)
    fun _ _ ↦ ν_eq_zero_of_lt_of_nonpos _ h𝒜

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
      ν.indexSpectralSequenceNatTrans h fun _ _ ↦ ν.ν_eq_zero_of_lt_of_nonpos h𝒜 :=
  (rfl)

@[simp]
theorem indexSpectralSequenceNatIsoOfIsUnit_inv (ν : ContinuationCocycle m₁ m₂)
    (hν : IsUnit (Matrix.of ν.ν)) :
    (ν.indexSpectralSequenceNatIsoOfIsUnit.{uR, uA, uM} h h𝒜 hν).inv =
      (ν.inverse h ↑hν.unit⁻¹ hν.mul_val_inv hν.val_inv_mul).indexSpectralSequenceNatTrans h
        fun _ _ ↦ ν_eq_zero_of_lt_of_nonpos _ h𝒜 :=
  (rfl)

/-- The Kronecker continuation cocycle induces the identity natural isomorphism of index spectral
sequences. -/
@[simp]
theorem indexSpectralSequenceNatIsoOfIsUnit_refl
    (hν : IsUnit (Matrix.of (refl h.map_one_eq_zero m₁).ν)) :
    (refl h.map_one_eq_zero m₁).indexSpectralSequenceNatIsoOfIsUnit.{uR, uA, uM} h h𝒜 hν =
      Iso.refl _ := by
  ext : 1
  rw [indexSpectralSequenceNatIsoOfIsUnit_hom, indexSpectralSequenceNatTrans_refl, Iso.refl_hom]

/-- The composite of invertible continuation cocycles induces the composite of their natural
isomorphisms of index spectral sequences. -/
theorem indexSpectralSequenceNatIsoOfIsUnit_comp (ν₁ : ContinuationCocycle m₁ m₂)
    (ν₂ : ContinuationCocycle m₂ m₃) (hν : IsUnit (Matrix.of (ν₁.comp h ν₂).ν))
    (hν₁ : IsUnit (Matrix.of ν₁.ν)) (hν₂ : IsUnit (Matrix.of ν₂.ν)) :
    (ν₁.comp h ν₂).indexSpectralSequenceNatIsoOfIsUnit.{uR, uA, uM} h h𝒜 hν =
      ν₁.indexSpectralSequenceNatIsoOfIsUnit h h𝒜 hν₁ ≪≫
        ν₂.indexSpectralSequenceNatIsoOfIsUnit h h𝒜 hν₂ := by
  ext : 1
  exact indexSpectralSequenceNatTrans_comp ν₁ ν₂ _ _ _

end IsUnit

end ContinuationCocycle

end TauCeti
