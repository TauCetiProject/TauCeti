/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Comonad
public import TauCeti.RingTheory.TensorProduct.Overlap

/-!
# Tensor-overlap descent data are scalar-extension coalgebras

Let `S` be a commutative `R`-algebra. A *tensor-overlap descent datum* along `R → S`
(`TauCeti.ModuleOverlapDatum R S`) is an `S`-module `N` with an isomorphism
`θ : N ⊗_R S ≃ S ⊗_R N` of `S ⊗_R S`-modules satisfying the cocycle condition `θ₁₂ ∘ θ₀₁ = θ₀₂`:
the classical presentation of descent data for modules along a ring map
([Stacks, Definition 35.3.1](https://stacks.math.columbia.edu/tag/023F)). Here `N ⊗_R S` and
`S ⊗_R N` are formed from the restriction of scalars of `N` to `R`.

This file proves that these data are exactly the coalgebras for Mathlib's comonad of the
adjunction `ModuleCat.extendRestrictScalarsAdj (algebraMap R S)` between extension and
restriction of scalars (`TauCeti.ModuleOverlapDatum.coalgebraEquivalence`), for every `R`-algebra
`S`, with no flatness hypothesis. The functor `TauCeti.ModuleOverlapDatum.toCoalgebra` takes `θ`
to the coaction `n ↦ θ (n ⊗ 1)`, and its inverse `TauCeti.ModuleOverlapDatum.ofCoalgebra` takes a
coaction `n ↦ Σ aᵢ ⊗ nᵢ` to the transition map `n ⊗ b ↦ Σ aᵢ ⊗ b nᵢ`. Both keep the underlying
`S`-module and the underlying `S`-linear maps. The coalgebra laws and the overlap axioms are
matched by the module-level results of `TauCeti.RingTheory.TensorProduct.Overlap`;
this file transports them along the identification
`S ⊗_R N ≅ (extendScalars (algebraMap R S)).obj N` of `ModuleCat.extendScalarsAlgebraMapIso`, using
the coaction `CategoryTheory.Comonad.Coalgebra.tensorCoaction` of a coalgebra read on `S ⊗_R N`
from `TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Comonad`.

Every `R`-module `M` has a *canonical* tensor-overlap datum on `S ⊗_R M`, with
`θ ((s ⊗ m) ⊗ t) = s ⊗ (t ⊗ m)`, functorially in `M` (`TauCeti.ModuleOverlapDatum.canonical`).
Under the equivalence above it is Mathlib's comparison functor `CategoryTheory.Comonad.comparison`
of the adjunction, whose coaction is `s ⊗ m ↦ s ⊗ (1 ⊗ m)`
(`TauCeti.ModuleOverlapDatum.canonicalCompToCoalgebraIso`), and one is an equivalence exactly when
the other is
(`TauCeti.ModuleOverlapDatum.isEquivalence_canonical_iff_isEquivalence_comparison`). When `S` is
faithfully flat over `R`, Mathlib's `comonadicExtendScalars` makes the comparison functor an
equivalence, so tensor-overlap descent data are then effective.

If `R → S` is a ring epimorphism, a tensor-overlap datum is no more than an `S`-module: the
forgetful functor `TauCeti.ModuleOverlapDatum.forget` is an equivalence. In particular
tensor-overlap data along `ℤ → ℤ/2ℤ` are the `ℤ/2ℤ`-modules, not the `ℤ`-modules.

## Main definitions

* `TauCeti.ModuleOverlapDatum R S`: tensor-overlap descent data, forming a category whose
  morphisms are the `S`-linear maps `h` with `(1 ⊗ h) ∘ θ = θ' ∘ (h ⊗ 1)`.
* `TauCeti.ModuleOverlapDatum.toCoalgebra`, `TauCeti.ModuleOverlapDatum.ofCoalgebra`: the
  functors between tensor-overlap descent data and scalar-extension coalgebras.
* `TauCeti.ModuleOverlapDatum.coalgebraEquivalence`: the equivalence of categories.
* `TauCeti.ModuleOverlapDatum.canonical`: the canonical tensor-overlap datum of an `R`-module.
* `TauCeti.ModuleOverlapDatum.canonicalCompToCoalgebraIso`: the coalgebra of the canonical datum
  is Mathlib's comparison coalgebra.

## References

* [The Stacks Project, Section 35.3, Descent for modules](https://stacks.math.columbia.edu/tag/023F)
-/

public section

noncomputable section

universe u

open CategoryTheory TensorProduct
open scoped ChangeOfRings
open ModuleCat (extendRestrictScalarsAdj_counit_app_extendScalarsAlgebraMapIso_inv_apply
  extendRestrictScalarsAdj_toComonad_δ_app_extendScalarsAlgebraMapIso_inv_apply
  extendRestrictScalarsAdj_toComonad_map_extendScalarsAlgebraMapIso_inv_apply
  extendRestrictScalarsAdj_toComonad_map_extendScalarsAlgebraMapIso_inv_apply_of_apply_eq)

namespace TauCeti

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

local notation3 "res" N:max => (ModuleCat.restrictScalars (algebraMap R S)).obj N

/-- The comonad `S ⊗_R -` on `S`-modules, of the adjunction between extension and restriction of
scalars along `algebraMap R S`. -/
local notation3 "𝒢" => (ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).toComonad

/-- A *tensor-overlap descent datum* for modules along `R → S`
([Stacks, Definition 35.3.1](https://stacks.math.columbia.edu/tag/023F)): an `S`-module `N`
with an isomorphism `θ : N ⊗_R S ≃ S ⊗_R N` of `S ⊗_R S`-modules satisfying the cocycle condition
`θ₁₂ ∘ θ₀₁ = θ₀₂`. The `S ⊗_R S`-linearity of `θ` is `S`-linearity for the first factors together
with `θ_tmul_mul`, compatibility with the second factors. -/
structure ModuleOverlapDatum where
  /-- The underlying `S`-module. -/
  N : ModuleCat.{u} S
  /-- The overlap isomorphism `θ : N ⊗_R S ≃ S ⊗_R N`. -/
  θ : (res N) ⊗[R] S ≃ₗ[S] S ⊗[R] (res N)
  /-- `θ` is linear for the second factors: `θ (n ⊗ c b) = (1 ⊗ c) • θ (n ⊗ b)`. -/
  θ_tmul_mul (n : res N) (b c : S) :
    θ (n ⊗ₜ (c * b)) = (Algebra.lsmul R R (res N) c).baseChange S (θ (n ⊗ₜ b))
  /-- The cocycle condition `θ₁₂ ∘ θ₀₁ = θ₀₂` on `N ⊗_R S ⊗_R S`. -/
  cocycle : TensorOverlap.baseChange12 (θ.toLinearMap.restrictScalars R) ∘ₗ
      TensorOverlap.baseChange01 (θ.toLinearMap.restrictScalars R) =
    TensorOverlap.baseChange02 (θ.toLinearMap.restrictScalars R)

namespace ModuleOverlapDatum

variable {R S}

/-- A morphism of tensor-overlap descent data: an `S`-linear map `h` with
`(1 ⊗ h) ∘ θ = θ' ∘ (h ⊗ 1)`. -/
@[ext]
structure Hom (D D' : ModuleOverlapDatum R S) where
  /-- The underlying `S`-linear map. -/
  hom : D.N ⟶ D'.N
  /-- Compatibility with the overlap isomorphisms. -/
  comm : ((ModuleCat.restrictScalars (algebraMap R S)).map hom).hom.lTensor S ∘ₗ
      D.θ.toLinearMap.restrictScalars R =
    D'.θ.toLinearMap.restrictScalars R ∘ₗ
      ((ModuleCat.restrictScalars (algebraMap R S)).map hom).hom.rTensor S

instance : Category (ModuleOverlapDatum R S) where
  Hom := Hom
  id D := ⟨𝟙 D.N, by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, by
    rw [Functor.map_comp, ModuleCat.hom_comp, LinearMap.lTensor_comp, LinearMap.rTensor_comp,
      LinearMap.comp_assoc, f.comm, ← LinearMap.comp_assoc, g.comm, LinearMap.comp_assoc]⟩

@[simp]
theorem id_hom (D : ModuleOverlapDatum R S) : (𝟙 D : D ⟶ D).hom = 𝟙 D.N :=
  rfl

@[simp]
theorem comp_hom {D D' D'' : ModuleOverlapDatum R S} (f : D ⟶ D') (g : D' ⟶ D'') :
    (f ≫ g).hom = f.hom ≫ g.hom :=
  rfl

@[ext]
theorem hom_ext {D D' : ModuleOverlapDatum R S} {f g : D ⟶ D'} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

variable (R S) in
/-- The forgetful functor from tensor-overlap descent data to `S`-modules. -/
@[expose, simps]
def forget : ModuleOverlapDatum R S ⥤ ModuleCat.{u} S where
  obj D := D.N
  map f := f.hom

instance : (forget R S).Faithful where
  map_injective h := hom_ext h

instance {D D' : ModuleOverlapDatum R S} : Zero (D ⟶ D') := ⟨⟨0, by simp⟩⟩

@[simp]
theorem zero_hom {D D' : ModuleOverlapDatum R S} : (0 : D ⟶ D').hom = 0 :=
  rfl

instance : Limits.HasZeroMorphisms (ModuleOverlapDatum R S) where
  comp_zero _ _ := hom_ext Limits.comp_zero
  zero_comp _ _ _ _ := hom_ext Limits.zero_comp

instance : (forget R S).PreservesZeroMorphisms where

/-- An isomorphism of tensor-overlap descent data from an isomorphism of the underlying modules
compatible with the overlap isomorphisms. -/
def isoMk {D D' : ModuleOverlapDatum R S} (e : D.N ≅ D'.N)
    (comm : ((ModuleCat.restrictScalars (algebraMap R S)).map e.hom).hom.lTensor S ∘ₗ
        D.θ.toLinearMap.restrictScalars R =
      D'.θ.toLinearMap.restrictScalars R ∘ₗ
        ((ModuleCat.restrictScalars (algebraMap R S)).map e.hom).hom.rTensor S) :
    D ≅ D' where
  hom := ⟨e.hom, comm⟩
  inv := ⟨e.inv, by
    -- `eR` is `e` on the restrictions of scalars: by definition, `eR` and `eR.symm` are the
    -- restrictions of scalars of `e.hom` and `e.inv`.
    let eR := ((ModuleCat.restrictScalars (algebraMap R S)).mapIso e).toLinearEquiv
    change (eR.symm.lTensor S).toLinearMap ∘ₗ _ = _ ∘ₗ (eR.symm.rTensor S).toLinearMap
    rw [← LinearEquiv.symm_lTensor, ← LinearEquiv.symm_rTensor,
      LinearEquiv.toLinearMap_symm_comp_eq, ← LinearMap.comp_assoc,
      LinearEquiv.eq_comp_toLinearMap_symm]
    exact comm.symm⟩
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

@[simp]
theorem isoMk_hom_hom {D D' : ModuleOverlapDatum R S} (e : D.N ≅ D'.N) (comm) :
    (isoMk e comm).hom.hom = e.hom := by
  unfold isoMk
  rfl

@[simp]
theorem isoMk_inv_hom {D D' : ModuleOverlapDatum R S} (e : D.N ≅ D'.N) (comm) :
    (isoMk e comm).inv.hom = e.inv := by
  unfold isoMk
  rfl

end ModuleOverlapDatum

/-! ### The comparison with scalar-extension coalgebras -/

namespace TensorOverlap

variable {R S}

/-- A morphism of `S`-modules, as an `S`-linear map between their restrictions of scalars. -/
private def resHom {N N' : ModuleCat.{u} S} (f : N ⟶ N') : (res N) →ₗ[S] (res N') :=
  -- `res N` has, by definition, the carrier and the `S`-action of `N`.
  f.hom

/-- The restriction of scalars to `R` of `resHom f` is the restriction of scalars of `f`. -/
private theorem restrictScalars_resHom {N N' : ModuleCat.{u} S} (f : N ⟶ N') :
    (resHom f).restrictScalars R = ((ModuleCat.restrictScalars (algebraMap R S)).map f).hom :=
  rfl

end TensorOverlap

namespace ModuleOverlapDatum

open TensorOverlap

variable {R S}

/-- The coaction `n ↦ θ (n ⊗ 1)` of a tensor-overlap datum, as a morphism into the value
`S ⊗_R N` of the comonad of extension and restriction of scalars. -/
def coaction (D : ModuleOverlapDatum R S) :
    D.N ⟶ (𝒢 : ModuleCat S ⥤ ModuleCat S).obj D.N :=
  let c : (res D.N) →ₗ[S] S ⊗[R] (res D.N) := TensorOverlap.coaction D.θ.toLinearMap
  ModuleCat.ofHom (X := D.N) (Y := ModuleCat.of S (S ⊗[R] (res D.N))) c ≫
    (ModuleCat.extendScalarsAlgebraMapIso (S := S) (res D.N)).inv

/-- The coaction of a tensor-overlap datum sends `n` to `θ (n ⊗ 1)`, read in the value of the
comonad through `ModuleCat.extendScalarsAlgebraMapIso`. -/
@[simp]
theorem coaction_apply (D : ModuleOverlapDatum R S) (n : D.N) :
    D.coaction.hom n = (ModuleCat.extendScalarsAlgebraMapIso (S := S) (res D.N)).inv
      (TensorOverlap.coaction D.θ.toLinearMap n) := by
  -- A composite in `ModuleCat` applied to `n` is, by definition, the composite of its maps.
  unfold coaction
  rfl

/-- The counit law of the coaction of a tensor-overlap datum: the normalisation of `θ` on the
diagonal. -/
theorem coaction_counit (D : ModuleOverlapDatum R S) :
    D.coaction ≫ (𝒢 : Comonad (ModuleCat S)).ε.app D.N = 𝟙 D.N := by
  ext n
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, coaction_apply]
  exact (extendRestrictScalarsAdj_counit_app_extendScalarsAlgebraMapIso_inv_apply (R := R)
    D.N _).trans (liftBaseChange_coaction D.θ_tmul_mul D.cocycle n)

/-- The coassociativity of the coaction of a tensor-overlap datum: the cocycle condition at
`n ⊗ 1 ⊗ 1`. -/
theorem coaction_coassoc (D : ModuleOverlapDatum R S) :
    D.coaction ≫ (𝒢 : Comonad (ModuleCat S)).δ.app D.N =
      D.coaction ≫ (𝒢 : ModuleCat S ⥤ ModuleCat S).map D.coaction := by
  ext n
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
    coaction_apply,
    extendRestrictScalarsAdj_toComonad_δ_app_extendScalarsAlgebraMapIso_inv_apply,
    extendRestrictScalarsAdj_toComonad_map_extendScalarsAlgebraMapIso_inv_apply_of_apply_eq
      D.coaction _ D.coaction_apply, baseChange_coaction_coaction D.cocycle n]

/-- A morphism of tensor-overlap descent data intertwines their coactions. -/
theorem coaction_naturality {D D' : ModuleOverlapDatum R S} (f : D ⟶ D') :
    D.coaction ≫ (𝒢 : ModuleCat S ⥤ ModuleCat S).map f.hom = f.hom ≫ D'.coaction := by
  have H := (lTensor_comp_eq_comp_rTensor_iff (θ := D.θ.toLinearMap) (θ' := D'.θ.toLinearMap)
    D.θ_tmul_mul D'.θ_tmul_mul (resHom f.hom)).1 f.comm
  ext n
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
    coaction_apply, coaction_apply,
    extendRestrictScalarsAdj_toComonad_map_extendScalarsAlgebraMapIso_inv_apply]
  exact congrArg _ congr($H n)

variable (R S) in
/-- A tensor-overlap descent datum is a coalgebra for the comonad of extension and restriction
of scalars along `algebraMap R S`, with coaction `n ↦ θ (n ⊗ 1)`. -/
-- Reducible, so that the underlying module of an image reduces to the original module when
-- instances on `N ⊗_R S` are unified.
@[expose, reducible, simps]
def toCoalgebra : ModuleOverlapDatum R S ⥤ (𝒢 : Comonad (ModuleCat.{u} S)).Coalgebra where
  obj D :=
    { A := D.N
      a := D.coaction
      counit := D.coaction_counit
      coassoc := D.coaction_coassoc }
  map f :=
    { f := f.hom
      h := coaction_naturality f }

variable (R S) in
/-- A coalgebra for the comonad of extension and restriction of scalars along `algebraMap R S`
is a tensor-overlap descent datum, with overlap isomorphism the transition map
`n ⊗ b ↦ Σ aᵢ ⊗ b nᵢ` of its coaction `n ↦ Σ aᵢ ⊗ nᵢ`. -/
-- Reducible for the same reason as `toCoalgebra`.
@[expose, reducible, simps!]
def ofCoalgebra : (𝒢 : Comonad (ModuleCat.{u} S)).Coalgebra ⥤ ModuleOverlapDatum R S where
  obj C :=
    { N := C.A
      θ := transitionEquiv C.liftBaseChange_tensorCoaction
        C.baseChange_tensorCoaction_tensorCoaction
      θ_tmul_mul n b c := by
        simp only [transitionEquiv_apply]
        exact transition_tmul_mul _ n b c
      cocycle := by
        simp only [transitionEquiv_toLinearMap]
        exact baseChange12_comp_baseChange01_transition
          C.baseChange_tensorCoaction_tensorCoaction }
  map {C C'} f :=
    { hom := f.f
      comm := by
        simp only [transitionEquiv_toLinearMap]
        refine (lTensor_comp_eq_comp_rTensor_iff (transition_tmul_mul _)
          (transition_tmul_mul _) (resHom f.f)).2 ?_
        rw [coaction_transition, coaction_transition, restrictScalars_resHom]
        exact LinearMap.ext (Comonad.Coalgebra.tensorCoaction_naturality f) }

/-- The coalgebra of a tensor-overlap datum has coaction `n ↦ θ (n ⊗ 1)`. -/
theorem tensorCoaction_toCoalgebra_obj (D : ModuleOverlapDatum R S) :
    ((toCoalgebra R S).obj D).tensorCoaction = TensorOverlap.coaction D.θ.toLinearMap :=
  LinearMap.ext fun n ↦ (ConcreteCategory.bijective_of_isIso
    (ModuleCat.extendScalarsAlgebraMapIso (S := S) (res D.N)).inv).1 <|
      (Comonad.Coalgebra.extendScalarsAlgebraMapIso_inv_tensorCoaction _ n).trans
        (D.coaction_apply n)

/-- Passing from a tensor-overlap datum to its coalgebra and back recovers the overlap
isomorphism. -/
theorem θ_ofCoalgebra_obj_toCoalgebra_obj (D : ModuleOverlapDatum R S) :
    ((ofCoalgebra R S).obj ((toCoalgebra R S).obj D)).θ.toLinearMap = D.θ.toLinearMap := by
  rw [ofCoalgebra_obj_θ, transitionEquiv_toLinearMap, tensorCoaction_toCoalgebra_obj,
    transition_coaction D.θ_tmul_mul]

/-- Passing from a coalgebra to its tensor-overlap datum and back recovers the coaction. -/
theorem coaction_ofCoalgebra_obj
    (C : (ModuleCat.extendRestrictScalarsAdj.{u} (algebraMap R S)).toComonad.Coalgebra) :
    ((ofCoalgebra R S).obj C).coaction = C.a := by
  ext n
  rw [coaction_apply, ofCoalgebra_obj_θ, transitionEquiv_toLinearMap, coaction_transition]
  exact C.extendScalarsAlgebraMapIso_inv_tensorCoaction n

variable (R S) in
/-- **Tensor-overlap descent data are scalar-extension coalgebras.** For every `R`-algebra `S`,
with no flatness hypothesis, the category of tensor-overlap descent data along `R → S` is
equivalent to the category of coalgebras for the comonad `S ⊗_R -` of the adjunction between
extension and restriction of scalars. Both functors keep the underlying `S`-module and the
underlying `S`-linear maps; the coaction of `θ` is `n ↦ θ (n ⊗ 1)`, and the overlap isomorphism
of a coaction `n ↦ Σ aᵢ ⊗ nᵢ` is `n ⊗ b ↦ Σ aᵢ ⊗ b nᵢ`. -/
@[expose] def coalgebraEquivalence :
    ModuleOverlapDatum R S ≌ (𝒢 : Comonad (ModuleCat.{u} S)).Coalgebra :=
  CategoryTheory.Equivalence.mk (toCoalgebra R S) (ofCoalgebra R S)
    (NatIso.ofComponents (fun D ↦ isoMk (Iso.refl D.N) (by
      dsimp only [Functor.comp_obj, Functor.id_obj, toCoalgebra_obj_A, ofCoalgebra_obj_N,
        Iso.refl_hom]
      rw [CategoryTheory.Functor.map_id, ModuleCat.hom_id, LinearMap.lTensor_id,
        LinearMap.rTensor_id, LinearMap.id_comp, LinearMap.comp_id]
      exact congrArg (LinearMap.restrictScalars R) (θ_ofCoalgebra_obj_toCoalgebra_obj D).symm))
      fun f ↦ by
        ext1
        simp only [comp_hom, isoMk_hom_hom, Iso.refl_hom]
        exact (Category.comp_id _).trans (Category.id_comp _).symm)
    (NatIso.ofComponents (fun C ↦ Comonad.Coalgebra.isoMk (Iso.refl C.A) (by
      dsimp only [Functor.comp_obj, Functor.id_obj, toCoalgebra_obj_A, toCoalgebra_obj_a,
        ofCoalgebra_obj_N, Iso.refl_hom]
      rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
      exact coaction_ofCoalgebra_obj C))
      fun f ↦ by
        ext1
        simp only [Comonad.Coalgebra.comp_f, Comonad.Coalgebra.isoMk_hom_f, Iso.refl_hom]
        exact (Category.comp_id _).trans (Category.id_comp _).symm)

@[simp]
theorem coalgebraEquivalence_functor : (coalgebraEquivalence R S).functor = toCoalgebra R S := by
  unfold coalgebraEquivalence
  rfl

@[simp]
theorem coalgebraEquivalence_inverse : (coalgebraEquivalence R S).inverse = ofCoalgebra R S := by
  unfold coalgebraEquivalence
  rfl

instance : (toCoalgebra R S).IsEquivalence :=
  (coalgebraEquivalence R S).isEquivalence_functor

instance : (ofCoalgebra R S).IsEquivalence :=
  (coalgebraEquivalence R S).isEquivalence_inverse

/-- The unit of `coalgebraEquivalence` is the identity on underlying `S`-modules. -/
@[simp]
theorem coalgebraEquivalence_unitIso_hom_app_hom (D : ModuleOverlapDatum R S) :
    ((coalgebraEquivalence R S).unitIso.hom.app D).hom = 𝟙 D.N := by
  unfold coalgebraEquivalence
  rfl

/-- The inverse of the unit of `coalgebraEquivalence` is the identity on underlying
`S`-modules. -/
@[simp]
theorem coalgebraEquivalence_unitIso_inv_app_hom (D : ModuleOverlapDatum R S) :
    ((coalgebraEquivalence R S).unitIso.inv.app D).hom = 𝟙 D.N := by
  unfold coalgebraEquivalence
  rfl

/-- The counit of `coalgebraEquivalence` is the identity on underlying `S`-modules. -/
@[simp]
theorem coalgebraEquivalence_counitIso_hom_app_f
    (C : (ModuleCat.extendRestrictScalarsAdj.{u} (algebraMap R S)).toComonad.Coalgebra) :
    ((coalgebraEquivalence R S).counitIso.hom.app C).f = 𝟙 C.A := by
  unfold coalgebraEquivalence
  rfl

/-- The inverse of the counit of `coalgebraEquivalence` is the identity on underlying
`S`-modules. -/
@[simp]
theorem coalgebraEquivalence_counitIso_inv_app_f
    (C : (ModuleCat.extendRestrictScalarsAdj.{u} (algebraMap R S)).toComonad.Coalgebra) :
    ((coalgebraEquivalence R S).counitIso.inv.app C).f = 𝟙 C.A := by
  unfold coalgebraEquivalence
  rfl

/-- The coalgebra of a tensor-overlap datum has the same underlying `S`-module. -/
theorem toCoalgebra_comp_forget :
    toCoalgebra R S ⋙
        Comonad.forget (ModuleCat.extendRestrictScalarsAdj.{u} (algebraMap R S)).toComonad =
      forget R S :=
  rfl

/-- The tensor-overlap datum of a coalgebra has the same underlying `S`-module. -/
theorem ofCoalgebra_comp_forget :
    ofCoalgebra R S ⋙ forget R S =
      Comonad.forget (ModuleCat.extendRestrictScalarsAdj.{u} (algebraMap R S)).toComonad :=
  rfl

/-! ### The canonical tensor-overlap datum of an `R`-module -/

/-- The adjunction between extension and restriction of scalars along `algebraMap R S`. -/
local notation3 "𝒜" => ModuleCat.extendRestrictScalarsAdj (algebraMap R S)

/-- The extension of scalars `S ⊗_R M` of an `R`-module `M` along `algebraMap R S`. -/
local notation3 "𝓔" M:max => (ModuleCat.extendScalars (algebraMap R S)).obj M

variable (R S) in
/-- The *canonical tensor-overlap descent datum* of an `R`-module
([Stacks, Section 35.3](https://stacks.math.columbia.edu/tag/023F), the canonical descent datum
after Lemma 35.3.2), as a functor. An `R`-module `M` goes to `N = S ⊗_R M` with overlap
isomorphism `θ ((s ⊗ m) ⊗ t) = s ⊗ (t ⊗ m)` (`TauCeti.ModuleOverlapDatum.canonical_obj_θ_tmul`),
and an `R`-linear map `h` goes to its extension of scalars `s ⊗ m ↦ s ⊗ h m`. No flatness of `S`
over `R` is assumed.

It is Mathlib's comparison functor `CategoryTheory.Comonad.comparison` into scalar-extension
coalgebras, read as tensor-overlap data through `TauCeti.ModuleOverlapDatum.ofCoalgebra`. -/
@[expose] def canonical : ModuleCat.{u} R ⥤ ModuleOverlapDatum R S :=
  Comonad.comparison 𝒜 ⋙ ofCoalgebra R S

/-- The underlying `S`-module of the canonical datum of `M` is the extension of scalars of `M`. -/
theorem canonical_obj_N (M : ModuleCat.{u} R) : ((canonical R S).obj M).N = 𝓔 M :=
  rfl

/-- The morphism of canonical data induced by an `R`-linear map `h` is the extension of scalars
of `h`. -/
@[simp]
theorem canonical_map_hom {M M' : ModuleCat.{u} R} (h : M ⟶ M') :
    ((canonical R S).map h).hom = (ModuleCat.extendScalars (algebraMap R S)).map h :=
  rfl

instance : (canonical R S).PreservesZeroMorphisms where
  map_zero _ _ := hom_ext ((ModuleCat.extendScalars (algebraMap R S)).map_zero _ _)

variable (R S) in
/-- Forgetting the overlap isomorphism of the canonical datum gives extension of scalars. -/
theorem canonical_comp_forget :
    canonical R S ⋙ forget R S = ModuleCat.extendScalars (algebraMap R S) :=
  rfl

/-- The overlap isomorphism of the canonical datum of `M` sends `(s ⊗ m) ⊗ t` to `s ⊗ (t ⊗ m)`:
it keeps `s` in the first factor and moves `t` into the second. -/
@[simp]
theorem canonical_obj_θ_tmul (M : ModuleCat.{u} R) (s t : S) (m : M) :
    ((canonical R S).obj M).θ
        ((s ⊗ₜ[R, algebraMap R S] m : res ((canonical R S).obj M).N) ⊗ₜ t) =
      s ⊗ₜ[R] (t ⊗ₜ[R, algebraMap R S] m : res ((canonical R S).obj M).N) := by
  -- The overlap isomorphism is the transition map `n ⊗ t ↦ (1 ⊗ t) • d n` of the comparison
  -- coaction `d`, and `d (s ⊗ m) = s ⊗ (1 ⊗ m)`.
  simp only [canonical, Functor.comp_obj]
  refine ((TensorOverlap.transitionEquiv_apply _ _ _).trans
    (TensorOverlap.transition_tmul _ _ _)).trans ?_
  rw [Comonad.Coalgebra.tensorCoaction_comparison_obj_tmul]
  -- `(1 ⊗ t) • (s ⊗ (1 ⊗ m)) = s ⊗ (t ⊗ m)`.
  exact (LinearMap.baseChange_tmul _ _ _).trans (congrArg (s ⊗ₜ ·)
    ((ModuleCat.ExtendScalars.smul_tmul _ t 1 m).trans
      (congrArg (· ⊗ₜ[R, algebraMap R S] m) (mul_one t))))

/-- The inverse of the overlap isomorphism of the canonical datum of `M` sends `s ⊗ (t ⊗ m)` to
`(s ⊗ m) ⊗ t`. -/
@[simp]
theorem canonical_obj_θ_symm_tmul (M : ModuleCat.{u} R) (s t : S) (m : M) :
    ((canonical R S).obj M).θ.symm
        (s ⊗ₜ[R] (t ⊗ₜ[R, algebraMap R S] m : res ((canonical R S).obj M).N)) =
      (s ⊗ₜ[R, algebraMap R S] m : res ((canonical R S).obj M).N) ⊗ₜ t :=
  (LinearEquiv.symm_apply_eq _).2 (canonical_obj_θ_tmul M s t m).symm

/-- The coaction of the canonical datum of `M` is the extension of scalars of the unit
`m ↦ 1 ⊗ m` of the adjunction: the coaction of Mathlib's comparison coalgebra of `M`. -/
@[simp]
theorem canonical_obj_coaction (M : ModuleCat.{u} R) :
    ((canonical R S).obj M).coaction =
      (ModuleCat.extendScalars (algebraMap R S)).map ((𝒜).unit.app M) :=
  coaction_ofCoalgebra_obj ((Comonad.comparison 𝒜).obj M)

variable (R S) in
/-- **The canonical datum is the comparison coalgebra.** The coalgebra of the canonical
tensor-overlap datum of an `R`-module `M` is Mathlib's comparison coalgebra
`(CategoryTheory.Comonad.comparison _).obj M`, naturally in `M`, with identity underlying
`S`-linear maps. No flatness hypothesis is needed. -/
def canonicalCompToCoalgebraIso : canonical R S ⋙ toCoalgebra R S ≅ Comonad.comparison 𝒜 :=
  Functor.isoWhiskerLeft (Comonad.comparison 𝒜) (coalgebraEquivalence R S).counitIso ≪≫
    Functor.rightUnitor _

@[simp]
theorem canonicalCompToCoalgebraIso_hom_app_f (M : ModuleCat.{u} R) :
    ((canonicalCompToCoalgebraIso R S).hom.app M).f = 𝟙 (𝓔 M) :=
  (Category.comp_id _).trans (coalgebraEquivalence_counitIso_hom_app_f _)

@[simp]
theorem canonicalCompToCoalgebraIso_inv_app_f (M : ModuleCat.{u} R) :
    ((canonicalCompToCoalgebraIso R S).inv.app M).f = 𝟙 (𝓔 M) :=
  (Category.id_comp _).trans (coalgebraEquivalence_counitIso_inv_app_f _)

variable (R S) in
/-- The canonical functor from `R`-modules to tensor-overlap data is an equivalence exactly when
Mathlib's comparison functor from `R`-modules to scalar-extension coalgebras is. -/
theorem isEquivalence_canonical_iff_isEquivalence_comparison :
    (canonical R S).IsEquivalence ↔
      (Comonad.comparison
        (ModuleCat.extendRestrictScalarsAdj.{u} (algebraMap R S))).IsEquivalence := by
  unfold canonical
  exact ⟨fun _ ↦ Functor.isEquivalence_of_comp_right _ (ofCoalgebra R S), fun _ ↦ inferInstance⟩

/-! ### Tensor-overlap data along a ring epimorphism -/

/-- **Tensor-overlap data along a ring epimorphism are modules.** If `R → S` is a ring
epimorphism, the forgetful functor to `S`-modules is an equivalence: every `S`-linear map between
the underlying modules of two data is a morphism of data, and every `S`-module is isomorphic to the
underlying module of a datum. -/
instance [Algebra.IsEpi R S] : (forget R S).IsEquivalence where
  full := ⟨fun {D D'} f ↦ ⟨⟨f, LinearMap.ext fun x ↦ by
    simp [apply_eq_comm_of_isEpi D.cocycle, apply_eq_comm_of_isEpi D'.cocycle,
      LinearMap.lTensor_comm]⟩, rfl⟩⟩
  -- The canonical datum of the restriction of scalars of `N` lives on `S ⊗_R N ≅ N`. The target
  -- of `lid'` is `res N` with its `S`-action, which is `N` by definition.
  essSurj := ⟨fun N ↦ ⟨(canonical R S).obj (res N),
    ⟨ModuleCat.extendScalarsAlgebraMapIso (S := S) (res N) ≪≫
      (TensorProduct.lid' R S (res N)).toModuleIso⟩⟩⟩

end ModuleOverlapDatum

end TauCeti
