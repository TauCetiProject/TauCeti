/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon

/-!
# Localized Yoneda presheaves of commutative group objects

Let `C` be a braided cartesian monoidal category and `D` a commutative ring. For a commutative
group object `G` of `C`, the `T`-valued points `T ⟶ G.X` form an abelian group under the pointwise
group law, and precomposition makes them a presheaf of abelian groups on `C`. Tensoring with `D`
over `ℤ` gives the *localized Yoneda presheaf*
`T ↦ D ⊗[ℤ] (T ⟶ G.X)`, a presheaf of `D`-modules on `C`
(`CategoryTheory.CommGrp.localizedYoneda`). No topology and no sheafification enter.

A homomorphism `φ : G ⟶ H` acts on these presheaves by postcomposition, so every element of
`D ⊗[ℤ] (G ⟶ H)` gives a `D`-linear natural transformation between the localized Yoneda presheaves
(`CategoryTheory.CommGrp.yonedaComparison`). When `D` is flat over `ℤ`, for instance a localization
`ℤ ⊆ D ⊆ ℚ` or `ℚ` itself, this comparison is bijective
(`CategoryTheory.CommGrp.yonedaComparisonEquiv`): natural `D`-linear transformations are exactly
the homomorphisms with coefficients in `D`. For `D = ℤ` this is the Yoneda description of
homomorphisms of group objects (Mathlib's `CategoryTheory.yonedaGrpFullyFaithful`).

For commutative group schemes over a base `S`, that is `C = Over S`, and in particular for abelian
schemes and abelian varieties, for flat `D` the comparison identifies `D ⊗[ℤ] Hom_S(A, B)` with
the natural transformations between the presheaves `T ↦ D ⊗[ℤ] A(T)` on all `S`-schemes. When `D`
is a localization of `ℤ` (such as `ℤ_(p)` or `ℚ`), `D ⊗[ℤ] Hom_S(A, B)` is the group of
homomorphisms up to `D`-isogeny; for other flat `D` it is only the group of homomorphisms with
coefficients in `D`. Over a field, Tau Ceti's
`TauCeti.AlgebraicGeometry.AbelianVariety.CoefficientHom D A B` is this group of homomorphisms with
coefficients.

## Implementation notes

A natural transformation is determined by its value on the universal point `1 ⊗ 𝟙 G.X`. The
underlying morphisms of homomorphisms are the kernel of an explicit additive map
(`CategoryTheory.CommGrp.exact_homPoints_mulDefect`), and flatness of `D` preserves this
description after tensoring.

## Main definitions

* `CategoryTheory.CommGrp.localizedYoneda D`: the functor `G ↦ (T ↦ D ⊗[ℤ] (T ⟶ G.X))` from
  commutative group objects of `C` to presheaves of `D`-modules on `C`.
* `CategoryTheory.CommGrp.yonedaComparison D G H`: the `D`-linear map from
  `D ⊗[ℤ] (G ⟶ H)` to natural transformations of localized Yoneda presheaves.

## Main results

* `CategoryTheory.CommGrp.yonedaComparison_bijective`: for `D` flat over `ℤ` the comparison is
  bijective, and `CategoryTheory.CommGrp.yonedaComparisonEquiv` is the resulting linear
  equivalence.

## References

* M. Kisin and G. Pappas, *Integral models of Shimura varieties with parahoric level structure*,
  Publ. Math. IHÉS 128 (2018), §4.4.5, for abelian schemes up to `ℤ_(p)`-isogeny and their
  description on points.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite TensorProduct
open scoped CategoryTheory.MonObj

namespace CategoryTheory.CommGrp

universe w v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

section Points

variable (G H : CommGrp C)

/-- Precomposition with `t : T' ⟶ T`, as an additive map from the `T`-valued points of a
commutative group object `G` to its `T'`-valued points. -/
noncomputable def pointsPrecomp {T T' : C} (t : T' ⟶ T) :
    Additive (T ⟶ G.X) →+ Additive (T' ⟶ G.X) :=
  MonoidHom.toAdditive ((yonedaMonObj G.X).map t.op).hom

@[simp]
theorem pointsPrecomp_apply {T T' : C} (t : T' ⟶ T) (f : Additive (T ⟶ G.X)) :
    pointsPrecomp G t f = .ofMul (t ≫ f.toMul) :=
  (rfl)

variable {G H} in
/-- Postcomposition with a homomorphism `φ : G ⟶ H`, as an additive map from the `T`-valued
points of `G` to those of `H`. -/
noncomputable def pointsPostcomp (φ : G ⟶ H) (T : C) :
    Additive (T ⟶ G.X) →+ Additive (T ⟶ H.X) :=
  MonoidHom.toAdditive (IsMonHom.monoidHom φ.hom.hom.hom T)

@[simp]
theorem pointsPostcomp_apply {φ : G ⟶ H} {T : C} (f : Additive (T ⟶ G.X)) :
    pointsPostcomp φ T f = .ofMul (f.toMul ≫ φ.hom.hom.hom) :=
  (rfl)

/-- The underlying morphism `G.X ⟶ H.X` of a homomorphism of commutative group objects, as an
additive map into the `G.X`-valued points of `H`. -/
noncomputable def homPoints : (G ⟶ H) →+ Additive (G.X ⟶ H.X) where
  toFun φ := .ofMul φ.hom.hom.hom
  map_zero' := congrArg Additive.ofMul zero_hom_hom_hom
  map_add' φ ψ := congrArg Additive.ofMul (add_hom_hom_hom φ ψ)

@[simp]
theorem homPoints_apply (φ : G ⟶ H) : homPoints G H φ = .ofMul φ.hom.hom.hom :=
  (rfl)

theorem homPoints_injective : Function.Injective (homPoints G H) :=
  fun _ _ h ↦ hom_ext _ _ (Additive.ofMul.injective h)

/-- The defect `f ↦ μ ≫ f - fst ≫ f - snd ≫ f` of a morphism `f : G.X ⟶ H.X` from being
compatible with the group laws, as an additive map into the `G.X ⊗ G.X`-valued points of `H`.
It vanishes exactly on the underlying morphisms of homomorphisms
(`CategoryTheory.CommGrp.exact_homPoints_mulDefect`). -/
noncomputable def mulDefect : Additive (G.X ⟶ H.X) →+ Additive (G.X ⊗ G.X ⟶ H.X) :=
  pointsPrecomp H μ[G.X] - pointsPrecomp H (fst G.X G.X) - pointsPrecomp H (snd G.X G.X)

@[simp]
theorem mulDefect_apply (f : Additive (G.X ⟶ H.X)) :
    mulDefect G H f = .ofMul (μ[G.X] ≫ f.toMul) - .ofMul (fst G.X G.X ≫ f.toMul) -
      .ofMul (snd G.X G.X ≫ f.toMul) :=
  (rfl)

/-- The homomorphisms `G ⟶ H` are exactly the morphisms `G.X ⟶ H.X` whose defect
`μ ≫ f - fst ≫ f - snd ≫ f` vanishes. -/
theorem exact_homPoints_mulDefect : Function.Exact (homPoints G H) (mulDefect G H) := by
  intro f
  have key : mulDefect G H f = 0 ↔ IsMonHom f.toMul := by
    rw [isMonHom_iff_mul_hom, ← lift_fst_comp_snd_comp, ← Hom.mul_def]
    rw [mulDefect_apply]
    rw [sub_sub, sub_eq_zero, ← ofMul_mul, Additive.ofMul.injective.eq_iff]
  rw [key]
  refine ⟨fun _ ↦ ⟨homMk f.toMul, by simp⟩, ?_⟩
  rintro ⟨φ, rfl⟩
  exact inferInstanceAs (IsMonHom φ.hom.hom.hom)

end Points

variable (D : Type w) [CommRing D]

/-- The localized Yoneda functor, sending a commutative group object `G` to the presheaf of
`D`-modules `T ↦ D ⊗[ℤ] (T ⟶ G.X)`, whose restriction maps are precomposition, and a homomorphism
to postcomposition. -/
-- Reducible so that the `D`-module structure of each value is reducibly that of
-- `D ⊗[ℤ] (T ⟶ G.X)`: with a plain definition, scalar multiplication of pure tensors elaborates
-- with instances that are not reducibly equal, and rewriting with `smul_tmul'` fails.
noncomputable abbrev localizedYoneda : CommGrp C ⥤ Cᵒᵖ ⥤ ModuleCat.{max v w} D where
  obj G :=
    { obj T := ModuleCat.of D (D ⊗[ℤ] Additive (T.unop ⟶ G.X))
      map t := ModuleCat.ofHom ((pointsPrecomp G t.unop).toIntLinearMap.baseChange D)
      map_id T := ModuleCat.hom_ext <| AlgebraTensorModule.ext fun d f ↦ by simp
      map_comp t t' := ModuleCat.hom_ext <| AlgebraTensorModule.ext fun d f ↦ by simp }
  map φ :=
    { app T := ModuleCat.ofHom ((pointsPostcomp φ T.unop).toIntLinearMap.baseChange D)
      naturality T T' t := by
        ext1
        simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom]
        rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
        congr 1
        ext f
        simp }
  map_id G := by
    ext T : 3
    simp only [NatTrans.id_app, ModuleCat.hom_ofHom, ModuleCat.hom_id]
    rw [← LinearMap.baseChange_id]
    congr 1
    ext f
    simp
  map_comp φ ψ := by
    ext T : 3
    simp only [NatTrans.comp_app, ModuleCat.hom_comp, ModuleCat.hom_ofHom]
    rw [← LinearMap.baseChange_comp]
    congr 1
    ext f
    simp

variable {D}

/-- The localized Yoneda presheaf of `G` takes `T` to `D ⊗[ℤ] (T ⟶ G.X)`. -/
@[simp]
theorem localizedYoneda_obj_obj (G : CommGrp C) (T : Cᵒᵖ) :
    ((localizedYoneda D).obj G).obj T = ModuleCat.of D (D ⊗[ℤ] Additive (T.unop ⟶ G.X)) :=
  (rfl)

/-- The restriction maps of a localized Yoneda presheaf are base changes of precomposition. -/
theorem localizedYoneda_obj_map (G : CommGrp C) {T T' : Cᵒᵖ} (t : T ⟶ T') :
    ((localizedYoneda D).obj G).map t =
      ModuleCat.ofHom ((pointsPrecomp G t.unop).toIntLinearMap.baseChange D) :=
  (rfl)

/-- A homomorphism acts on localized Yoneda presheaves by base change of postcomposition. -/
theorem localizedYoneda_map_app {G H : CommGrp C} (φ : G ⟶ H) (T : Cᵒᵖ) :
    ((localizedYoneda D).map φ).app T =
      ModuleCat.ofHom ((pointsPostcomp φ T.unop).toIntLinearMap.baseChange D) :=
  (rfl)

/-- The restriction maps of a localized Yoneda presheaf are precomposition on pure tensors. -/
theorem localizedYoneda_obj_map_tmul (G : CommGrp C) {T T' : Cᵒᵖ} (t : T ⟶ T') (d : D)
    (f : Additive (T.unop ⟶ G.X)) :
    (((localizedYoneda D).obj G).map t).hom (d ⊗ₜ f) = d ⊗ₜ .ofMul (t.unop ≫ f.toMul) :=
  (rfl)

/-- A homomorphism acts on localized Yoneda presheaves by postcomposition on pure tensors. -/
theorem localizedYoneda_map_app_tmul {G H : CommGrp C} (φ : G ⟶ H) (T : Cᵒᵖ) (d : D)
    (f : Additive (T.unop ⟶ G.X)) :
    (((localizedYoneda D).map φ).app T).hom (d ⊗ₜ f) = d ⊗ₜ .ofMul (f.toMul ≫ φ.hom.hom.hom) :=
  (rfl)

instance : (localizedYoneda.{w} (C := C) D).Additive where
  map_add {G H φ ψ} := by
    ext T : 3
    rw [NatTrans.app_add, ModuleCat.hom_add]
    simp only [ModuleCat.hom_ofHom]
    rw [← LinearMap.baseChange_add]
    congr 1
    ext f
    simp [MonObj.comp_mul]

variable (D)

/-- The comparison between homomorphisms with coefficients in `D` and natural transformations of
localized Yoneda presheaves: `d ⊗ φ` acts as `d` times postcomposition with `φ`. -/
noncomputable def yonedaComparison (G H : CommGrp C) :
    D ⊗[ℤ] (G ⟶ H) →ₗ[D] ((localizedYoneda D).obj G ⟶ (localizedYoneda D).obj H) :=
  (localizedYoneda D).mapAddHom.toIntLinearMap.liftBaseChange D

variable {D}

@[simp]
theorem yonedaComparison_tmul {G H : CommGrp C} (d : D) (φ : G ⟶ H) :
    yonedaComparison D G H (d ⊗ₜ φ) = d • (localizedYoneda D).map φ := by
  rw [yonedaComparison, LinearMap.liftBaseChange_tmul, AddMonoidHom.coe_toIntLinearMap,
    Functor.mapAddHom_apply]

section Comparison

variable {G H : CommGrp C}

variable (G H) in
/-- Evaluation of a natural transformation at the universal point `𝟙 G.X`. -/
private noncomputable def evalId :
    ((localizedYoneda D).obj G ⟶ (localizedYoneda D).obj H) →ₗ[D]
      D ⊗[ℤ] Additive (G.X ⟶ H.X) where
  toFun α := (α.app (op G.X)).hom (1 ⊗ₜ .ofMul (𝟙 G.X))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem evalId_apply (α : (localizedYoneda D).obj G ⟶ (localizedYoneda D).obj H) :
    evalId G H α = (α.app (op G.X)).hom (1 ⊗ₜ .ofMul (𝟙 G.X)) :=
  rfl

private theorem app_tmul (α : (localizedYoneda D).obj G ⟶ (localizedYoneda D).obj H) (T : Cᵒᵖ)
    (d : D) (t : Additive (T.unop ⟶ G.X)) :
    (α.app T).hom (d ⊗ₜ t) =
      (((localizedYoneda D).obj H).map t.toMul.op).hom (d • evalId G H α) := by
  have h₁ : (d ⊗ₜ t : D ⊗[ℤ] Additive (T.unop ⟶ G.X)) =
      (((localizedYoneda D).obj G).map t.toMul.op).hom (d • (1 ⊗ₜ .ofMul (𝟙 G.X))) := by
    rw [smul_tmul', smul_eq_mul, _root_.mul_one, localizedYoneda_obj_map_tmul]
    simp
  rw [h₁, map_smul, map_smul, map_smul]
  congr 1
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (α.naturality t.toMul.op)) _

private theorem evalId_injective : Function.Injective (evalId (D := D) G H) := by
  intro α β h
  ext T : 3
  refine AlgebraTensorModule.ext fun d t ↦ ?_
  rw [app_tmul α T d t, app_tmul β T d t, h]

private theorem evalId_yonedaComparison (y : D ⊗[ℤ] (G ⟶ H)) :
    evalId G H (yonedaComparison D G H y) = (homPoints G H).toIntLinearMap.baseChange D y := by
  refine LinearMap.congr_fun (f := evalId G H ∘ₗ yonedaComparison D G H)
    (AlgebraTensorModule.ext fun d φ ↦ ?_) y
  rw [LinearMap.comp_apply, yonedaComparison_tmul, map_smul, evalId_apply,
    localizedYoneda_map_app_tmul, smul_tmul', smul_eq_mul, _root_.mul_one,
    LinearMap.baseChange_tmul]
  simp

theorem yonedaComparison_injective [Module.Flat ℤ D] :
    Function.Injective (yonedaComparison D G H) := by
  intro y y' h
  have h' := congrArg (evalId G H) h
  rw [evalId_yonedaComparison, evalId_yonedaComparison] at h'
  exact Module.Flat.lTensor_preserves_injective_linearMap _ (homPoints_injective G H) h'

/-- Precomposition with `t` on the localized points of `H` is evaluation of a natural
transformation at the point `t`. -/
private theorem lTensor_pointsPrecomp_evalId
    (α : (localizedYoneda D).obj G ⟶ (localizedYoneda D).obj H) {T : C} (t : T ⟶ G.X) :
    (pointsPrecomp H t).toIntLinearMap.lTensor D (evalId G H α) =
      (α.app (op T)).hom (1 ⊗ₜ .ofMul t) := by
  rw [app_tmul α (op T) 1 (.ofMul t), one_smul, localizedYoneda_obj_map, Quiver.Hom.unop_op,
    toMul_ofMul, ModuleCat.hom_ofHom, LinearMap.baseChange_eq_lTensor]

/-- The multiplication defect as a `ℤ`-linear map is the corresponding combination of
precompositions. -/
private theorem toIntLinearMap_mulDefect :
    (mulDefect G H).toIntLinearMap = (pointsPrecomp H μ[G.X]).toIntLinearMap -
      (pointsPrecomp H (fst G.X G.X)).toIntLinearMap -
        (pointsPrecomp H (snd G.X G.X)).toIntLinearMap := by
  ext f
  simp

private theorem lTensor_mulDefect_evalId
    (α : (localizedYoneda D).obj G ⟶ (localizedYoneda D).obj H) :
    (mulDefect G H).toIntLinearMap.lTensor D (evalId G H α) = 0 := by
  rw [toIntLinearMap_mulDefect, LinearMap.lTensor_sub, LinearMap.lTensor_sub, LinearMap.sub_apply,
    LinearMap.sub_apply, lTensor_pointsPrecomp_evalId, lTensor_pointsPrecomp_evalId,
    lTensor_pointsPrecomp_evalId]
  -- On the universal pair of points, `μ` is the product `fst * snd`, so the defect cancels.
  simp [← map_sub, ← tmul_sub, MonObj.mul_eq_mul]

theorem yonedaComparison_surjective [Module.Flat ℤ D] :
    Function.Surjective (yonedaComparison D G H) := by
  intro α
  obtain ⟨y, hy⟩ := (Module.Flat.lTensor_exact D (f := (homPoints G H).toIntLinearMap)
    (g := (mulDefect G H).toIntLinearMap) (exact_homPoints_mulDefect G H)
    (evalId G H α)).mp (lTensor_mulDefect_evalId α)
  refine ⟨y, evalId_injective ?_⟩
  rw [evalId_yonedaComparison]
  exact hy

/-- For coefficients flat over `ℤ`, the comparison map is bijective. -/
theorem yonedaComparison_bijective [Module.Flat ℤ D] :
    Function.Bijective (yonedaComparison D G H) :=
  ⟨yonedaComparison_injective, yonedaComparison_surjective⟩

variable (D G H) in
/-- For coefficients flat over `ℤ`, homomorphisms with coefficients in `D` are the `D`-linear
natural transformations between localized Yoneda presheaves. -/
noncomputable def yonedaComparisonEquiv [Module.Flat ℤ D] :
    D ⊗[ℤ] (G ⟶ H) ≃ₗ[D] ((localizedYoneda D).obj G ⟶ (localizedYoneda D).obj H) :=
  .ofBijective (yonedaComparison D G H) yonedaComparison_bijective

@[simp]
theorem yonedaComparisonEquiv_apply [Module.Flat ℤ D] (y : D ⊗[ℤ] (G ⟶ H)) :
    yonedaComparisonEquiv D G H y = yonedaComparison D G H y :=
  LinearEquiv.ofBijective_apply _ y

/-- The inverse comparison: the element of `D ⊗[ℤ] (G ⟶ H)` corresponding to a natural
transformation `α` has underlying morphisms the value of `α` at the universal point `1 ⊗ 𝟙 G.X`. -/
theorem baseChange_homPoints_yonedaComparisonEquiv_symm [Module.Flat ℤ D]
    (α : (localizedYoneda D).obj G ⟶ (localizedYoneda D).obj H) :
    (homPoints G H).toIntLinearMap.baseChange D ((yonedaComparisonEquiv D G H).symm α) =
      (α.app (op G.X)).hom (1 ⊗ₜ .ofMul (𝟙 G.X)) := by
  rw [← evalId_yonedaComparison, ← yonedaComparisonEquiv_apply, LinearEquiv.apply_symm_apply,
    evalId_apply]

end Comparison

end CategoryTheory.CommGrp
