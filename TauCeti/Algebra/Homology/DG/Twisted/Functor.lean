/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Module.Right.Category
public import TauCeti.Algebra.Homology.DG.Twisted.Coefficients
public import TauCeti.Algebra.Homology.DG.Twisted.Invertible

/-!
# The twisted complex as a functor of the coefficient module

Let `m` be a twisting cocycle on a finite set `P` of generators graded by `ind`, with values in a
differential graded algebra `A`. The twisted complex `M ⊗ ⟨P⟩`
(`TauCeti.TwistingCocycle.twistedCochainComplex`) is functorial in the DG right module `M`: a
morphism `f : M ⟶ N` acts on `M ⊗ ⟨P⟩ = P → M` coefficientwise, through
`TauCeti.TwistingCocycle.twistedCochainComplexMap`. This file packages that construction, and its
functoriality `TauCeti.TwistingCocycle.twistedCochainComplexMap_id` and
`TauCeti.TwistingCocycle.twistedCochainComplexMap_comp`, as a functor on the category
`TauCeti.DGRightModuleCat` of DG right modules. The continuation maps of a continuation cocycle
`ν : mP → mQ` are natural in the coefficient module, so they form a natural transformation between
the two functors (`TauCeti.ContinuationCocycle.continuationNatTrans`), compatible with identities
and composites. When the matrix of `ν` is a unit, the continuation isomorphisms
(`TauCeti.ContinuationCocycle.continuationIsoOfIsUnit`) form a natural isomorphism
(`TauCeti.ContinuationCocycle.continuationNatIsoOfIsUnit`).

## Main definitions

* `TauCeti.TwistingCocycle.twistedCochainComplexFunctor`: the twisted complex as a functor of the
  coefficient module.
* `TauCeti.TwistingCocycle.twistedCochainComplexMapIso`: the isomorphism of twisted complexes
  induced by an isomorphism of coefficient modules.
* `TauCeti.ContinuationCocycle.continuationNatTrans`: the natural transformation of twisted
  complexes induced by a continuation cocycle.
* `TauCeti.TwistingCocycle.twistedCochainComplexNatIsoOfEquiv`: the natural isomorphism of twisted
  complexes induced by a relabelling of the generators.
* `TauCeti.ContinuationCocycle.continuationNatIsoOfIsUnit`: the natural isomorphism of twisted
  complexes induced by a continuation cocycle whose matrix is a unit.

## Main results

* `TauCeti.TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply_apply`:
  the map induced by `f : M ⟶ N` applies `f` to the coefficient of each generator.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4.
-/

public section

open CategoryTheory MulOpposite

namespace TauCeti

universe uR uA uM uP

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {P : Type uP} {ind : P → ℤ}
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}

namespace TwistingCocycle

variable [Fintype P] (m : TwistingCocycle 𝒜 d P ind) {M N : DGRightModuleCat.{uR, uA, uM} h}

/-- For a morphism `f : M ⟶ N` of DG right modules, the induced map of twisted complexes applies
`f` to the coefficient of each generator. -/
@[simp]
theorem twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply_apply (f : M ⟶ N) (k : ℤ)
    (g : (m.twistedCochainComplex M.differential M.isDGRightModule).X k) (x : P) :
    (twistedCochainComplexXEquiv m.mem_graded m.twisting N.isDGRightModule k
        (((m.twistedCochainComplexMap M.isDGRightModule N.isDGRightModule f).f k).hom g) :
          P → N) x =
      f ((twistedCochainComplexXEquiv m.mem_graded m.twisting M.isDGRightModule k g : P → M) x) :=
  congrFun (m.twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply _ _ f k g) x

variable (h) in
/-- **The twisted complex as a functor of the coefficient module**: `M ↦ M ⊗ ⟨P⟩`. Its body is
exposed so that its objects are the twisted complexes. -/
@[expose] noncomputable def twistedCochainComplexFunctor :
    DGRightModuleCat.{uR, uA, uM} h ⥤ CochainComplex (ModuleCat.{max uP uM} R) ℤ where
  obj M := m.twistedCochainComplex M.differential M.isDGRightModule
  map {M N} f := m.twistedCochainComplexMap M.isDGRightModule N.isDGRightModule f
  map_id M := m.twistedCochainComplexMap_id M.isDGRightModule
  map_comp f g := m.twistedCochainComplexMap_comp _ _ _ f g

@[simp]
theorem twistedCochainComplexFunctor_obj (M : DGRightModuleCat.{uR, uA, uM} h) :
    (m.twistedCochainComplexFunctor h).obj M =
      m.twistedCochainComplex M.differential M.isDGRightModule :=
  (rfl)

@[simp]
theorem twistedCochainComplexFunctor_map (f : M ⟶ N) :
    (m.twistedCochainComplexFunctor h).map f =
      m.twistedCochainComplexMap M.isDGRightModule N.isDGRightModule f :=
  (rfl)

/-- The isomorphism of twisted complexes induced by an isomorphism of coefficient modules, the image
of `e` under `twistedCochainComplexFunctor`, between the twisted complexes themselves. -/
noncomputable def twistedCochainComplexMapIso (e : M ≅ N) :
    m.twistedCochainComplex M.differential M.isDGRightModule ≅
      m.twistedCochainComplex N.differential N.isDGRightModule :=
  (m.twistedCochainComplexFunctor h).mapIso e

@[simp]
theorem twistedCochainComplexMapIso_hom (e : M ≅ N) :
    (m.twistedCochainComplexMapIso e).hom =
      m.twistedCochainComplexMap M.isDGRightModule N.isDGRightModule e.hom :=
  (rfl)

@[simp]
theorem twistedCochainComplexMapIso_inv (e : M ≅ N) :
    (m.twistedCochainComplexMapIso e).inv =
      m.twistedCochainComplexMap N.isDGRightModule M.isDGRightModule e.inv :=
  (rfl)

end TwistingCocycle

/-! ### The natural transformation of a continuation cocycle -/

namespace ContinuationCocycle

variable {Q S : Type uP} {indQ : Q → ℤ} {indS : S → ℤ} [Fintype P] [Fintype Q] [Fintype S]
  {mP : TwistingCocycle 𝒜 d P ind} {mQ : TwistingCocycle 𝒜 d Q indQ}
  {mS : TwistingCocycle 𝒜 d S indS}

variable (h) in
/-- **The natural transformation of twisted complexes induced by a continuation cocycle**
`ν : mP → mQ`: at each DG right module `M`, the continuation map `M ⊗ ⟨P⟩ → M ⊗ ⟨Q⟩`. It is
natural by `TauCeti.ContinuationCocycle.continuationHom_twistedCochainComplexMap`. -/
noncomputable def continuationNatTrans (ν : ContinuationCocycle mP mQ) :
    mP.twistedCochainComplexFunctor.{uR, uA, uM} h ⟶ mQ.twistedCochainComplexFunctor h where
  app M := ν.continuationHom M.isDGRightModule
  naturality M N f :=
    (ν.continuationHom_twistedCochainComplexMap M.isDGRightModule N.isDGRightModule f).symm

/-- At a DG right module, the natural transformation of a continuation cocycle is its continuation
map. -/
@[simp]
theorem continuationNatTrans_app (ν : ContinuationCocycle mP mQ)
    (M : DGRightModuleCat.{uR, uA, uM} h) :
    (ν.continuationNatTrans h).app M = ν.continuationHom M.isDGRightModule :=
  (rfl)

/-- The Kronecker continuation cocycle induces the identity natural transformation. -/
@[simp]
theorem continuationNatTrans_refl [DecidableEq P] :
    (refl h.map_one_eq_zero mP).continuationNatTrans.{uR, uA, uM} h = 𝟙 _ := by
  ext M : 2
  rw [continuationNatTrans_app, continuationHom_refl, NatTrans.id_app]
  -- Both sides are the identity of the twisted complex `M ⊗ ⟨P⟩`, which is the object of
  -- `twistedCochainComplexFunctor` at `M` by `twistedCochainComplexFunctor_obj`, proved by `rfl`.
  rfl

/-- The composite of continuation cocycles induces the composite of the natural transformations. -/
@[simp, reassoc]
theorem continuationNatTrans_comp (ν₁ : ContinuationCocycle mP mQ)
    (ν₂ : ContinuationCocycle mQ mS) :
    (ν₁.comp h ν₂).continuationNatTrans.{uR, uA, uM} h =
      ν₁.continuationNatTrans h ≫ ν₂.continuationNatTrans h := by
  ext M : 2
  rw [continuationNatTrans_app, continuationHom_comp, NatTrans.comp_app, continuationNatTrans_app,
    continuationNatTrans_app]
  -- The two sides differ only in how the middle object `M ⊗ ⟨Q⟩` is written.
  rfl

/-! ### The natural isomorphism of an invertible continuation cocycle -/

section IsUnit

variable [DecidableEq P] {m₁ m₂ m₃ : TwistingCocycle 𝒜 d P ind}

variable (h) in
/-- **The natural isomorphism of twisted complexes induced by a continuation cocycle whose matrix
is a unit**: at each DG right module `M`, the continuation isomorphism
`TauCeti.ContinuationCocycle.continuationIsoOfIsUnit` of `M ⊗ ⟨P⟩`. Its forward direction is
`TauCeti.ContinuationCocycle.continuationNatTrans`. -/
noncomputable def continuationNatIsoOfIsUnit (ν : ContinuationCocycle m₁ m₂)
    (hν : IsUnit (Matrix.of ν.ν)) :
    m₁.twistedCochainComplexFunctor.{uR, uA, uM} h ≅ m₂.twistedCochainComplexFunctor h :=
  NatIso.ofComponents (fun M ↦ ν.continuationIsoOfIsUnit hν M.isDGRightModule)
    fun f ↦ by
      rw [continuationIsoOfIsUnit_hom, continuationIsoOfIsUnit_hom]
      exact (ν.continuationNatTrans h).naturality f

/-- The natural isomorphism of an invertible continuation cocycle is its natural transformation. -/
@[simp]
theorem continuationNatIsoOfIsUnit_hom (ν : ContinuationCocycle m₁ m₂)
    (hν : IsUnit (Matrix.of ν.ν)) :
    (ν.continuationNatIsoOfIsUnit.{uR, uA, uM} h hν).hom = ν.continuationNatTrans h := by
  ext M : 2
  exact ν.continuationIsoOfIsUnit_hom hν M.isDGRightModule

/-- The inverse of the natural isomorphism of an invertible continuation cocycle is the natural
transformation of the continuation cocycle of the inverse matrix. -/
@[simp]
theorem continuationNatIsoOfIsUnit_inv (ν : ContinuationCocycle m₁ m₂)
    (hν : IsUnit (Matrix.of ν.ν)) :
    (ν.continuationNatIsoOfIsUnit.{uR, uA, uM} h hν).inv =
      (ν.inverse h ↑hν.unit⁻¹ hν.mul_val_inv hν.val_inv_mul).continuationNatTrans h := by
  ext M : 2
  exact ν.continuationIsoOfIsUnit_inv hν M.isDGRightModule

/-- The Kronecker continuation cocycle induces the identity natural isomorphism. -/
@[simp]
theorem continuationNatIsoOfIsUnit_refl (hν : IsUnit (Matrix.of (refl h.map_one_eq_zero m₁).ν)) :
    (refl h.map_one_eq_zero m₁).continuationNatIsoOfIsUnit.{uR, uA, uM} h hν = Iso.refl _ := by
  ext : 1
  rw [continuationNatIsoOfIsUnit_hom, continuationNatTrans_refl, Iso.refl_hom]

/-- The composite of invertible continuation cocycles induces the composite of their natural
isomorphisms. -/
theorem continuationNatIsoOfIsUnit_comp (ν₁ : ContinuationCocycle m₁ m₂)
    (ν₂ : ContinuationCocycle m₂ m₃) (hν : IsUnit (Matrix.of (ν₁.comp h ν₂).ν))
    (hν₁ : IsUnit (Matrix.of ν₁.ν)) (hν₂ : IsUnit (Matrix.of ν₂.ν)) :
    (ν₁.comp h ν₂).continuationNatIsoOfIsUnit.{uR, uA, uM} h hν =
      ν₁.continuationNatIsoOfIsUnit h hν₁ ≪≫ ν₂.continuationNatIsoOfIsUnit h hν₂ := by
  ext : 1
  rw [continuationNatIsoOfIsUnit_hom, continuationNatTrans_comp, Iso.trans_hom,
    continuationNatIsoOfIsUnit_hom, continuationNatIsoOfIsUnit_hom]

end IsUnit

end ContinuationCocycle

/-! ### Relabelling the generators -/

namespace TwistingCocycle

variable {Q : Type uP} {indQ : Q → ℤ} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
  {mP : TwistingCocycle 𝒜 d P ind} {mQ : TwistingCocycle 𝒜 d Q indQ}

variable (h) in
/-- **Relabelling the generators is natural in the coefficients**: for a bijection `e` of the
generators which preserves the grading and matches the two twisting cocycles, the isomorphisms
`M ⊗ ⟨P⟩ ≅ M ⊗ ⟨Q⟩` (`TauCeti.TwistingCocycle.twistedCochainComplexIsoOfEquiv`) are natural
in `M`. -/
noncomputable def twistedCochainComplexNatIsoOfEquiv (e : P ≃ Q)
    (hind : ∀ x, indQ (e x) = ind x) (hm : ∀ x y, mQ.m (e x) (e y) = mP.m x y) :
    mP.twistedCochainComplexFunctor.{uR, uA, uM} h ≅ mQ.twistedCochainComplexFunctor h :=
  NatIso.ofComponents (fun M ↦ twistedCochainComplexIsoOfEquiv e hind hm M.isDGRightModule)
    fun f ↦ by
      rw [twistedCochainComplexIsoOfEquiv_hom, twistedCochainComplexIsoOfEquiv_hom]
      -- The functors are written here with their values, the twisted complexes and the maps between
      -- them, by `twistedCochainComplexFunctor_obj` and `twistedCochainComplexFunctor_map`, both
      -- proved by `rfl`.
      exact (ContinuationCocycle.continuationHom_twistedCochainComplexMap _ _ _ f).symm

/-- The component of `twistedCochainComplexNatIsoOfEquiv` at `M` is
`twistedCochainComplexIsoOfEquiv`. -/
@[simp]
theorem twistedCochainComplexNatIsoOfEquiv_app (e : P ≃ Q)
    (hind : ∀ x, indQ (e x) = ind x) (hm : ∀ x y, mQ.m (e x) (e y) = mP.m x y)
    (M : DGRightModuleCat.{uR, uA, uM} h) :
    (twistedCochainComplexNatIsoOfEquiv h e hind hm).app M =
      twistedCochainComplexIsoOfEquiv e hind hm M.isDGRightModule :=
  (rfl)

/-- The natural isomorphism of a relabelling `e` of the generators is the natural transformation of
the continuation cocycle of `e`. -/
@[simp]
theorem twistedCochainComplexNatIsoOfEquiv_hom (e : P ≃ Q)
    (hind : ∀ x, indQ (e x) = ind x) (hm : ∀ x y, mQ.m (e x) (e y) = mP.m x y) :
    (twistedCochainComplexNatIsoOfEquiv.{uR, uA, uM} h e hind hm).hom =
      (ContinuationCocycle.ofEquiv h.map_one_eq_zero e hind hm).continuationNatTrans h := by
  ext M : 2
  rw [← Iso.app_hom, twistedCochainComplexNatIsoOfEquiv_app, twistedCochainComplexIsoOfEquiv_hom,
    ContinuationCocycle.continuationNatTrans_app]

/-- The inverse of the natural isomorphism of a relabelling `e` of the generators is the natural
transformation of the continuation cocycle of `e⁻¹`. -/
@[simp]
theorem twistedCochainComplexNatIsoOfEquiv_inv (e : P ≃ Q)
    (hind : ∀ x, indQ (e x) = ind x) (hm : ∀ x y, mQ.m (e x) (e y) = mP.m x y) :
    (twistedCochainComplexNatIsoOfEquiv.{uR, uA, uM} h e hind hm).inv =
      (ContinuationCocycle.ofEquiv h.map_one_eq_zero e.symm
        (fun y ↦ by rw [← hind, e.apply_symm_apply])
        (fun x y ↦ by rw [← hm, e.apply_symm_apply, e.apply_symm_apply])).continuationNatTrans
          h := by
  ext M : 2
  rw [← Iso.app_inv, twistedCochainComplexNatIsoOfEquiv_app, twistedCochainComplexIsoOfEquiv_inv,
    ContinuationCocycle.continuationNatTrans_app]

end TwistingCocycle

end TauCeti
