/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Comonad
public import TauCeti.Algebra.Category.ModuleCat.TensorOverlap.Basic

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
matched by the module-level results of `TauCeti.Algebra.Category.ModuleCat.TensorOverlap.Basic`;
this file transports them along the identification
`S ⊗_R N ≅ (extendScalars (algebraMap R S)).obj N` of `ModuleCat.extendScalarsAlgebraMapIso`.

When `S` is faithfully flat over `R`, Mathlib's `ModuleCat.comonadicExtendScalars` makes these
coalgebras equivalent to `R`-modules, so tensor-overlap descent data are then effective.

## Main definitions

* `TauCeti.ModuleOverlapDatum R S`: tensor-overlap descent data, forming a category whose
  morphisms are the `S`-linear maps `h` with `(1 ⊗ h) ∘ θ = θ' ∘ (h ⊗ 1)`.
* `TauCeti.ModuleOverlapDatum.toCoalgebra`, `TauCeti.ModuleOverlapDatum.ofCoalgebra`: the
  functors between tensor-overlap descent data and scalar-extension coalgebras.
* `TauCeti.ModuleOverlapDatum.coalgebraEquivalence`: the equivalence of categories.

## References

* [The Stacks Project, Section 35.3, Descent for modules](https://stacks.math.columbia.edu/tag/023F)
-/

public section

noncomputable section

universe u

open CategoryTheory TensorProduct
open scoped ChangeOfRings

namespace ModuleCat

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

/-- The restriction of scalars of an `S`-module along `algebraMap R S` is an `R`-module for which
the actions of `R` and `S` form a scalar tower. -/
instance isScalarTower_restrictScalars_algebraMap (N : ModuleCat.{u} S) :
    IsScalarTower R S ((restrictScalars (algebraMap R S)).obj N) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

end ModuleCat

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
    θ (n ⊗ₜ (c * b)) = (DistribSMul.toLinearMap R (res N) c).baseChange S (θ (n ⊗ₜ b))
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
    set r := ModuleCat.restrictScalars (algebraMap R S)
    have hinv {N N' : ModuleCat.{u} S} (f : N ⟶ N') (g : N' ⟶ N) (h : f ≫ g = 𝟙 _) :
        (r.map g).hom ∘ₗ (r.map f).hom = LinearMap.id := by
      rw [← ModuleCat.hom_comp, ← r.map_comp, h, r.map_id, ModuleCat.hom_id]
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨y, rfl⟩ : ∃ y, (r.map e.hom).hom.rTensor S y = x :=
      ⟨(r.map e.inv).hom.rTensor S x, by
        rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hinv _ _ e.inv_hom_id,
          LinearMap.rTensor_id, LinearMap.id_apply]⟩
    have hy := congr($comm y)
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply] at hy ⊢
    rw [← hy, ← LinearMap.comp_apply ((r.map e.inv).hom.lTensor S), ← LinearMap.lTensor_comp,
      hinv _ _ e.hom_inv_id, LinearMap.lTensor_id, LinearMap.id_apply,
      ← LinearMap.comp_apply ((r.map e.inv).hom.rTensor S), ← LinearMap.rTensor_comp,
      hinv _ _ e.hom_inv_id, LinearMap.rTensor_id, LinearMap.id_apply]⟩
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


/-- The identification `S ⊗_R N ≅ (extendScalars (algebraMap R S)).obj N`, as an `R`-linear
equivalence onto the restriction of scalars of the value of the comonad at `N`. -/
private def iotaR (N : ModuleCat.{u} S) :
    S ⊗[R] (res N) ≃ₗ[R] res ((𝒢 : ModuleCat S ⥤ ModuleCat S).obj N) where
  toFun x := (ModuleCat.extendScalarsAlgebraMapIso (S := S) (res N)).inv x
  invFun y := (ModuleCat.extendScalarsAlgebraMapIso (S := S) (res N)).hom y
  map_add' := map_add _
  map_smul' r x := by
    rw [← algebraMap_smul S r x, map_smul]
    rfl
  left_inv x := by
    simp only
    exact congr($((ModuleCat.extendScalarsAlgebraMapIso (S := S) (res N)).inv_hom_id) x)
  right_inv y := by
    simp only
    exact congr($((ModuleCat.extendScalarsAlgebraMapIso (S := S) (res N)).hom_inv_id) y)

/-- The comparison `S ⊗_R (S ⊗_R N) ≃ S ⊗_R (S ⊗_R N)`, `s ⊗ y ↦ s ⊗ y`, onto the value of the
comonad at the value of the comonad at `N`. -/
private def iotaTwo (N : ModuleCat.{u} S) :
    S ⊗[R] (S ⊗[R] (res N)) ≃ₗ[S]
      (𝒢 : ModuleCat S ⥤ ModuleCat S).obj ((𝒢 : ModuleCat S ⥤ ModuleCat S).obj N) :=
  (LinearEquiv.baseChange R S _ _ (iotaR N)).trans
    (ModuleCat.extendScalarsAlgebraMapIso (S := S)
      (res ((𝒢 : ModuleCat S ⥤ ModuleCat S).obj N))).toLinearEquiv.symm

private theorem iotaR_apply (N : ModuleCat.{u} S) (x : S ⊗[R] (res N)) :
    iotaR N x = (ModuleCat.extendScalarsAlgebraMapIso (S := S) (res N)).inv x :=
  rfl

private theorem iotaTwo_tmul (N : ModuleCat.{u} S) (s : S) (y : S ⊗[R] (res N)) :
    iotaTwo N (s ⊗ₜ y) = s ⊗ₜ[R, algebraMap R S] iotaR N y :=
  ModuleCat.extendScalarsAlgebraMapIso_inv_tmul _ s (iotaR N y)

/-- The counit of the comonad, read on `S ⊗_R N`, is the multiplication `s ⊗ n ↦ s n`. -/
private theorem counit_app_inv (N : ModuleCat.{u} S) (x : S ⊗[R] (res N)) :
    (ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).counit.app N
        ((ModuleCat.extendScalarsAlgebraMapIso (S := S) (res N)).inv x) =
      (LinearMap.id : (res N) →ₗ[R] (res N)).liftBaseChange S x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add, map_add (LinearMap.liftBaseChange S LinearMap.id), ← hx, ← hy]
    exact map_add _ _ _
  | tmul s n =>
    rw [ModuleCat.extendScalarsAlgebraMapIso_inv_tmul, LinearMap.liftBaseChange_tmul,
      LinearMap.id_apply]
    exact ModuleCat.extendRestrictScalarsAdj_counit_app_apply_tmul (algebraMap R S) N s n

/-- The comultiplication of the comonad, read on `S ⊗_R N`, is `s ⊗ n ↦ s ⊗ 1 ⊗ n`. -/
private theorem comul_app_inv (N : ModuleCat.{u} S) (x : S ⊗[R] (res N)) :
    (𝒢 : Comonad (ModuleCat S)).δ.app N
        ((ModuleCat.extendScalarsAlgebraMapIso (S := S) (res N)).inv x) =
      iotaTwo N ((TensorProduct.mk R S (res N) 1).baseChange S x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add, map_add (LinearMap.baseChange S _), map_add (iotaTwo N), ← hx, ← hy]
    exact map_add _ _ _
  | tmul s n =>
    rw [ModuleCat.extendScalarsAlgebraMapIso_inv_tmul, LinearMap.baseChange_tmul,
      iotaTwo_tmul, TensorProduct.mk_apply, iotaR_apply,
      ModuleCat.extendScalarsAlgebraMapIso_inv_tmul]
    exact ModuleCat.extendRestrictScalarsAdj_toComonad_δ_app_apply_tmul (algebraMap R S) N s n

/-- The comonad applied to a map `a : N ⟶ S ⊗_R N`, read on `S ⊗_R N`, is the base change of
`a`. -/
private theorem map_app_inv {N : ModuleCat.{u} S}
    (a : N ⟶ (𝒢 : ModuleCat S ⥤ ModuleCat S).obj N) (d : (res N) →ₗ[S] S ⊗[R] (res N))
    (had : ∀ n, a n = (ModuleCat.extendScalarsAlgebraMapIso (S := S) (res N)).inv (d n))
    (x : S ⊗[R] (res N)) :
    (𝒢 : ModuleCat S ⥤ ModuleCat S).map a
        ((ModuleCat.extendScalarsAlgebraMapIso (S := S) (res N)).inv x) =
      iotaTwo N ((d.restrictScalars R).baseChange S x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add, map_add (LinearMap.baseChange S _), map_add (iotaTwo N), ← hx, ← hy]
    exact map_add _ _ _
  | tmul s n =>
    rw [ModuleCat.extendScalarsAlgebraMapIso_inv_tmul, LinearMap.baseChange_tmul, iotaTwo_tmul,
      LinearMap.restrictScalars_apply, iotaR_apply]
    exact (ModuleCat.ExtendScalars.map_tmul (algebraMap R S) _ s n).trans
      (congrArg (s ⊗ₜ[R, algebraMap R S] ·) (had n))

/-- A morphism of `S`-modules, as an `S`-linear map between their restrictions of scalars. -/
private def resHom {N N' : ModuleCat.{u} S} (f : N ⟶ N') : (res N) →ₗ[S] (res N') :=
  f.hom

/-- The comonad applied to a morphism `f`, read on `S ⊗_R N`, is the base change of `f`. -/
private theorem comonad_map_inv {N N' : ModuleCat.{u} S} (f : N ⟶ N') (x : S ⊗[R] (res N)) :
    (𝒢 : ModuleCat S ⥤ ModuleCat S).map f
        ((ModuleCat.extendScalarsAlgebraMapIso (S := S) (res N)).inv x) =
      (ModuleCat.extendScalarsAlgebraMapIso (S := S) (res N')).inv
        (((resHom f).restrictScalars R).baseChange S x) :=
  congr($(ModuleCat.extendScalarsAlgebraMapIso_inv_naturality
    ((ModuleCat.restrictScalars (algebraMap R S)).map f)) x).symm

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
theorem coaction_apply (D : ModuleOverlapDatum R S) (n : D.N) :
    D.coaction.hom n = (ModuleCat.extendScalarsAlgebraMapIso (S := S) (res D.N)).inv
      (TensorOverlap.coaction D.θ.toLinearMap n) := by
  unfold coaction
  rfl

/-- The counit law of the coaction of a tensor-overlap datum: the normalisation of `θ` on the
diagonal. -/
theorem coaction_counit (D : ModuleOverlapDatum R S) :
    D.coaction ≫ (𝒢 : Comonad (ModuleCat S)).ε.app D.N = 𝟙 D.N := by
  ext n
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, coaction_apply]
  exact (counit_app_inv (R := R) D.N _).trans (liftBaseChange_coaction D.θ_tmul_mul D.cocycle n)

/-- The coassociativity of the coaction of a tensor-overlap datum: the cocycle condition at
`n ⊗ 1 ⊗ 1`. -/
theorem coaction_coassoc (D : ModuleOverlapDatum R S) :
    D.coaction ≫ (𝒢 : Comonad (ModuleCat S)).δ.app D.N =
      D.coaction ≫ (𝒢 : ModuleCat S ⥤ ModuleCat S).map D.coaction := by
  ext n
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
    coaction_apply, comul_app_inv, map_app_inv D.coaction _ D.coaction_apply]
  exact congrArg _ (baseChange_coaction_coaction D.cocycle n).symm

/-- A morphism of tensor-overlap descent data intertwines their coactions. -/
theorem coaction_naturality {D D' : ModuleOverlapDatum R S} (f : D ⟶ D') :
    D.coaction ≫ (𝒢 : ModuleCat S ⥤ ModuleCat S).map f.hom = f.hom ≫ D'.coaction := by
  have H := (lTensor_comp_eq_comp_rTensor_iff (θ := D.θ.toLinearMap) (θ' := D'.θ.toLinearMap)
    D.θ_tmul_mul D'.θ_tmul_mul (resHom f.hom)).1 f.comm
  ext n
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
    coaction_apply, coaction_apply, comonad_map_inv]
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

section OfCoalgebra

variable (C : (ModuleCat.extendRestrictScalarsAdj.{u} (algebraMap R S)).toComonad.Coalgebra)

/-- The coaction `N → S ⊗_R N` of a coalgebra for the comonad of extension and restriction of
scalars, with `S ⊗_R N` formed with the algebra structure of `S`. -/
def coalgebraCoaction : (res C.A) →ₗ[S] S ⊗[R] (res C.A) :=
  let a : C.A ⟶ ModuleCat.of S (S ⊗[R] (res C.A)) :=
    C.a ≫ (ModuleCat.extendScalarsAlgebraMapIso (S := S) (res C.A)).hom
  a.hom

/-- `coalgebraCoaction C` is the coaction of `C`, read through
`ModuleCat.extendScalarsAlgebraMapIso`. -/
theorem extendScalarsAlgebraMapIso_inv_coalgebraCoaction (n : C.A) :
    (ModuleCat.extendScalarsAlgebraMapIso (S := S) (res C.A)).inv (coalgebraCoaction C n) =
      C.a n := by
  unfold coalgebraCoaction
  exact congr($((ModuleCat.extendScalarsAlgebraMapIso (S := S) (res C.A)).hom_inv_id) (C.a n))

/-- The counit law of a coalgebra: if its coaction sends `n` to `Σ aᵢ ⊗ nᵢ`, then
`Σ aᵢ nᵢ = n`. -/
theorem liftBaseChange_coalgebraCoaction (n : res C.A) :
    (LinearMap.id : (res C.A) →ₗ[R] (res C.A)).liftBaseChange S (coalgebraCoaction C n) = n :=
  (counit_app_inv (R := R) C.A _).symm.trans
    ((congrArg (fun x ↦ (ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).counit.app C.A x)
      (extendScalarsAlgebraMapIso_inv_coalgebraCoaction C n)).trans congr($C.counit n))

/-- The coassociativity law of a coalgebra: if its coaction `d` sends `n` to `Σ aᵢ ⊗ nᵢ`, then
`Σ aᵢ ⊗ d nᵢ = Σ aᵢ ⊗ 1 ⊗ nᵢ`. -/
theorem baseChange_coalgebraCoaction_coalgebraCoaction (n : res C.A) :
    ((coalgebraCoaction C).restrictScalars R).baseChange S (coalgebraCoaction C n) =
      (TensorProduct.mk R S (res C.A) 1).baseChange S (coalgebraCoaction C n) := by
  apply (iotaTwo (R := R) C.A).injective
  have h := extendScalarsAlgebraMapIso_inv_coalgebraCoaction C n
  rw [← map_app_inv C.a _ (fun n ↦ (extendScalarsAlgebraMapIso_inv_coalgebraCoaction C n).symm),
    ← comul_app_inv]
  exact (congrArg (fun x ↦ (𝒢 : ModuleCat S ⥤ ModuleCat S).map C.a x) h).trans
    (congr($C.coassoc n).symm.trans
      (congrArg (fun x ↦ (𝒢 : Comonad (ModuleCat S)).δ.app C.A x) h.symm))

end OfCoalgebra

variable (R S) in
/-- A coalgebra for the comonad of extension and restriction of scalars along `algebraMap R S`
is a tensor-overlap descent datum, with overlap isomorphism the transition map
`n ⊗ b ↦ Σ aᵢ ⊗ b nᵢ` of its coaction `n ↦ Σ aᵢ ⊗ nᵢ`. -/
-- Reducible for the same reason as `toCoalgebra`.
@[expose, reducible, simps!]
def ofCoalgebra : (𝒢 : Comonad (ModuleCat.{u} S)).Coalgebra ⥤ ModuleOverlapDatum R S where
  obj C :=
    { N := C.A
      θ := transitionEquiv (liftBaseChange_coalgebraCoaction C)
        (baseChange_coalgebraCoaction_coalgebraCoaction C)
      θ_tmul_mul n b c := by
        simp only [transitionEquiv_apply]
        exact transition_tmul_mul _ n b c
      cocycle := by
        simp only [transitionEquiv_toLinearMap]
        exact baseChange12_comp_baseChange01_transition
          (baseChange_coalgebraCoaction_coalgebraCoaction C) }
  map {C C'} f :=
    { hom := f.f
      comm := by
        simp only [transitionEquiv_toLinearMap]
        refine (lTensor_comp_eq_comp_rTensor_iff (transition_tmul_mul _)
          (transition_tmul_mul _) (resHom f.f)).2 ?_
        rw [coaction_transition, coaction_transition]
        refine LinearMap.ext fun n ↦ (ModuleCat.mono_iff_injective
          (ModuleCat.extendScalarsAlgebraMapIso (S := S) (res C'.A)).inv).1 inferInstance ?_
        exact (comonad_map_inv (R := R) f.f (coalgebraCoaction C n)).symm.trans <|
          (congrArg (fun x ↦ (𝒢 : ModuleCat S ⥤ ModuleCat S).map f.f x)
            (extendScalarsAlgebraMapIso_inv_coalgebraCoaction C n)).trans <|
          congr($f.h n).trans (extendScalarsAlgebraMapIso_inv_coalgebraCoaction C' (f.f n)).symm }

/-- The coalgebra of a tensor-overlap datum has coaction `n ↦ θ (n ⊗ 1)`. -/
theorem coalgebraCoaction_toCoalgebra_obj (D : ModuleOverlapDatum R S) :
    coalgebraCoaction ((toCoalgebra R S).obj D) = TensorOverlap.coaction D.θ.toLinearMap :=
  LinearMap.ext fun n ↦ (ModuleCat.mono_iff_injective
    (ModuleCat.extendScalarsAlgebraMapIso (S := S) (res D.N)).inv).1 inferInstance <|
      (extendScalarsAlgebraMapIso_inv_coalgebraCoaction _ n).trans (D.coaction_apply n)

/-- Passing from a tensor-overlap datum to its coalgebra and back recovers the overlap
isomorphism. -/
theorem θ_ofCoalgebra_obj_toCoalgebra_obj (D : ModuleOverlapDatum R S) :
    ((ofCoalgebra R S).obj ((toCoalgebra R S).obj D)).θ.toLinearMap = D.θ.toLinearMap := by
  rw [ofCoalgebra_obj_θ]
  exact (transitionEquiv_toLinearMap _ _).trans <|
    (congrArg transition (coalgebraCoaction_toCoalgebra_obj D)).trans
      (transition_coaction D.θ_tmul_mul)

/-- Passing from a coalgebra to its tensor-overlap datum and back recovers the coaction. -/
theorem coaction_ofCoalgebra_obj
    (C : (ModuleCat.extendRestrictScalarsAdj.{u} (algebraMap R S)).toComonad.Coalgebra) :
    ((ofCoalgebra R S).obj C).coaction = C.a := by
  have h : ((ofCoalgebra R S).obj C).θ.toLinearMap = transition (coalgebraCoaction C) :=
    transitionEquiv_toLinearMap _ _
  ext n
  exact (coaction_apply _ n).trans <|
    (congrArg (fun φ ↦ (ModuleCat.extendScalarsAlgebraMapIso (S := S) (res C.A)).inv
      (TensorOverlap.coaction φ n)) h).trans <|
    (congrArg (fun x ↦ (ModuleCat.extendScalarsAlgebraMapIso (S := S) (res C.A)).inv x)
      congr($(coaction_transition (coalgebraCoaction C)) n)).trans
    (extendScalarsAlgebraMapIso_inv_coalgebraCoaction C n)

variable (R S) in
/-- **Tensor-overlap descent data are scalar-extension coalgebras.** For every `R`-algebra `S`,
with no flatness hypothesis, the category of tensor-overlap descent data along `R → S` is
equivalent to the category of coalgebras for the comonad `S ⊗_R -` of the adjunction between
extension and restriction of scalars. Both functors keep the underlying `S`-module and the
underlying `S`-linear maps; the coaction of `θ` is `n ↦ θ (n ⊗ 1)`, and the overlap isomorphism
of a coaction `n ↦ Σ aᵢ ⊗ nᵢ` is `n ⊗ b ↦ Σ aᵢ ⊗ b nᵢ`. -/
def coalgebraEquivalence :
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

/-- The coalgebra of a tensor-overlap datum has the same underlying `S`-module. -/
theorem toCoalgebra_comp_forget :
    toCoalgebra R S ⋙
        Comonad.forget (ModuleCat.extendRestrictScalarsAdj.{u} (algebraMap R S)).toComonad =
      forget R S :=
  rfl

end ModuleOverlapDatum

end TauCeti
