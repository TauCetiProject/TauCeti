/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Sites.Canonical
public import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp
public import TauCeti.CategoryTheory.Preadditive.BalancedHom.Projective
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basic
import Mathlib.Algebra.Category.Grp.Limits
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon

/-!
# The Serre tensor construction for commutative group objects

Let `C` be a braided cartesian monoidal category, for example the category of schemes over a base.
Let a ring `R` act on a commutative group object `G` of `C` through `ρ : R →+* End G`. The points
`T ⟶ G.X`, written additively, are then a left `R`-module, naturally in `T`. For a right `R`-module
`M`, this file compares the presheaf `T ↦ M ⊗_R G(T)` with commutative group objects.

A balanced map `β : M →+ (G ⟶ B)` induces `M ⊗_R G(T) →+ B(T)`, `m ⊗ x ↦ x ≫ β m`, naturally in `T`.
We say that `β` is a *Serre tensor* if all these maps are bijective, that is, if `B` represents the
presheaf `T ↦ M ⊗_R G(T)` and `β` is the universal balanced map on points. A Serre tensor is a
universal balanced map in the category of commutative group objects, so the representing pair is
unique up to a unique isomorphism and functorial in `M` and `G`. Conversely, if `M` is a finite
projective module, then every universal balanced map is a Serre tensor.

If the Grothendieck topology on `C` is subcanonical, then `T ↦ M ⊗_R G(T)` is a sheaf as soon as a
Serre tensor exists.

## Main definitions

* `CategoryTheory.CommGrp.pointsModule ρ`: the presheaf of left `R`-modules of points of `G`.
* `CategoryTheory.CommGrp.tensorPresheaf ρ M`: the presheaf `T ↦ M ⊗_R G(T)` of abelian groups.
* `CategoryTheory.CommGrp.tensorPoints β T`: the comparison `M ⊗_R G(T) →+ B(T)`.
* `CategoryTheory.CommGrp.IsSerreTensor β`: the comparison is bijective for every `T`.

## Main results

* `CategoryTheory.CommGrp.IsSerreTensor.isUniversal` and
  `CategoryTheory.CommGrp.isSerreTensor_iff_isUniversal`: the relation with universal balanced maps.
* `CategoryTheory.CommGrp.IsSerreTensor.representableBy` and
  `CategoryTheory.CommGrp.IsSerreTensor.isSheaf_tensorPresheaf`: representability and the sheaf
  condition.
* `CategoryTheory.CommGrp.IsSerreTensor.functorMap`: braided functors preserve Serre tensors of
  finite projective modules.

## References

* B. Conrad, *Gross–Zagier revisited*, §7, Theorem 7.2.
* C.-L. Chai, B. Conrad and F. Oort, *Complex multiplication and lifting problems*, §1.7.4.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj MulOpposite Opposite
open CategoryTheory.Preadditive TauCeti

open scoped CategoryTheory.MonObj

universe w v u

namespace CategoryTheory.CommGrp

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {G G' B B' Y : CommGrp C} {R : Type*} [Ring R]

/-! ### Homomorphisms on points -/

/-- A homomorphism `g : B ⟶ Y` of commutative group objects acts on points by postcomposition,
additively in the homomorphism and in the point. -/
def pointsHom (T : C) : (B ⟶ Y) →+ Additive (T ⟶ B.X) →+ Additive (T ⟶ Y.X) where
  toFun g := (IsMonHom.monoidHom g.hom.hom.hom T).toAdditive
  map_zero' := AddMonoidHom.ext fun x ↦ Additive.toMul.injective <| by simp [MonObj.comp_one]
  map_add' g h := AddMonoidHom.ext fun x ↦ Additive.toMul.injective <| by simp [MonObj.comp_mul]

@[simp]
theorem toMul_pointsHom_apply {T : C} (g : B ⟶ Y) (x : Additive (T ⟶ B.X)) :
    (pointsHom T g x).toMul = x.toMul ≫ g.hom.hom.hom :=
  (rfl)

@[simp]
theorem pointsHom_id {T : C} (x : Additive (T ⟶ B.X)) : pointsHom T (𝟙 B) x = x :=
  Additive.toMul.injective <| by simp

theorem pointsHom_comp {T : C} (g : G ⟶ B) (h : B ⟶ Y) (x : Additive (T ⟶ G.X)) :
    pointsHom T (g ≫ h) x = pointsHom T h (pointsHom T g x) :=
  Additive.toMul.injective <| by simp

/-- Two homomorphisms of commutative group objects agree if they agree on all points. -/
theorem hom_ext_of_pointsHom {g h : B ⟶ Y}
    (H : ∀ (T : Cᵒᵖ) x, pointsHom T.unop g x = pointsHom T.unop h x) : g = h :=
  CommGrp.hom_ext _ _ <| by simpa using congrArg Additive.toMul (H (op B.X) (.ofMul (𝟙 B.X)))

/-! ### The points of a commutative group object with a ring action -/

variable (ρ : R →+* End G)

/-- The presheaf of left `R`-modules of points of a commutative group object `G` with an action
`ρ : R →+* End G`: a ring element `r` acts on a point `x : T ⟶ G.X` by `x ≫ ρ r`. -/
noncomputable def pointsModule : Cᵒᵖ ⥤ ModuleCat.{v} R :=
  yonedaModule G ⋙ ModuleCat.restrictScalars ρ

/-- The elements of `pointsModule ρ` over `T` are the points `T ⟶ G.X`, written additively. -/
noncomputable def pointsModuleEquiv (T : Cᵒᵖ) : (pointsModule ρ).obj T ≃+ Additive (T.unop ⟶ G.X) :=
  AddEquiv.refl _

variable {ρ}

@[simp]
theorem pointsModuleEquiv_smul {T : Cᵒᵖ} (r : R) (x : (pointsModule ρ).obj T) :
    pointsModuleEquiv ρ T (r • x) = pointsHom T.unop (ρ r).asHom (pointsModuleEquiv ρ T x) :=
  (rfl)

@[simp]
theorem toMul_pointsModuleEquiv_map {T T' : Cᵒᵖ} (t : T ⟶ T') (x : (pointsModule ρ).obj T) :
    (pointsModuleEquiv ρ T' ((pointsModule ρ).map t x)).toMul =
      t.unop ≫ (pointsModuleEquiv ρ T x).toMul :=
  (rfl)

/-! ### Tensoring points with a right module -/

variable {M : Type w} [AddCommGroup M] [Module Rᵐᵒᵖ M]

variable (ρ M) in
/-- The presheaf of abelian groups `T ↦ M ⊗_R G(T)`, for a right `R`-module `M` and a commutative
group object `G` with an action `ρ` of `R`. -/
-- Exposed so that the values are seen to be balanced tensor products.
@[expose] noncomputable def tensorPresheaf : Cᵒᵖ ⥤ AddCommGrpCat.{max w v} where
  obj T := .of (BalancedTensorProduct ℤ R M ((pointsModule ρ).obj T))
  map t := AddCommGrpCat.ofHom
    (BalancedTensorProduct.lTensor ℤ M ((pointsModule ρ).map t).hom).toAddMonoidHom
  map_id T := by
    ext x
    simp
  map_comp t t' := by
    ext x
    simp [BalancedTensorProduct.lTensor_comp]

@[simp]
theorem tensorPresheaf_obj (T : Cᵒᵖ) : (tensorPresheaf ρ M).obj T =
    .of (BalancedTensorProduct ℤ R M ((pointsModule ρ).obj T)) :=
  (rfl)

/-- A morphism `t : T' ⟶ T` sends `m ⊗ x` to `m ⊗ (t ≫ x)`. -/
@[simp]
theorem tensorPresheaf_map {T T' : Cᵒᵖ} (t : T ⟶ T') : (tensorPresheaf ρ M).map t =
    AddCommGrpCat.ofHom
      (BalancedTensorProduct.lTensor ℤ M ((pointsModule ρ).map t).hom).toAddMonoidHom :=
  (rfl)

/-- The comparison `M ⊗_R G(T) →+ B(T)`, `m ⊗ x ↦ x ≫ β m`, given by a balanced map `β` from `M` to
`G ⟶ B`. -/
noncomputable def tensorPoints (β : BalancedHom ρ M B) (T : Cᵒᵖ) :
    BalancedTensorProduct ℤ R M ((pointsModule ρ).obj T) →+ Additive (T.unop ⟶ B.X) :=
  BalancedTensorProduct.liftAddHom
    (((AddMonoidHom.compHom'
      (pointsModuleEquiv ρ T).toAddMonoidHom).comp (pointsHom T.unop)).comp β.val)
    fun r m x ↦ by simp [pointsHom_comp]

@[simp]
theorem tensorPoints_tmul (β : BalancedHom ρ M B) {T : Cᵒᵖ} (m : M) (x : (pointsModule ρ).obj T) :
    tensorPoints β T (BalancedTensorProduct.tmul ℤ R m x) =
      pointsHom T.unop (β.val m) (pointsModuleEquiv ρ T x) := by
  simp [tensorPoints]

/-- The comparison `M ⊗_R G(T) →+ B(T)` is natural in `T`. -/
theorem toMul_tensorPoints_map (β : BalancedHom ρ M B) {T T' : Cᵒᵖ} (t : T ⟶ T')
    (z : BalancedTensorProduct ℤ R M ((pointsModule ρ).obj T)) :
    (tensorPoints β T' (BalancedTensorProduct.lTensor ℤ M ((pointsModule ρ).map t).hom z)).toMul =
      t.unop ≫ (tensorPoints β T z).toMul := by
  induction z using BalancedTensorProduct.induction_on with
  | ht m x => simp
  | ha x y hx hy => simp only [map_add, toMul_add, hx, hy, MonObj.comp_mul]

/-- The comparison is natural in the target of the balanced map. -/
theorem tensorPoints_postcomp (β : BalancedHom ρ M B) (g : B ⟶ Y) {T : Cᵒᵖ}
    (z : BalancedTensorProduct ℤ R M ((pointsModule ρ).obj T)) :
    tensorPoints (β.postcomp Y g) T z = pointsHom T.unop g (tensorPoints β T z) := by
  induction z using BalancedTensorProduct.induction_on with
  | ht m x => simp [pointsHom_comp]
  | ha x y hx hy => simp only [map_add, hx, hy]

/-! ### Serre tensors -/

/-- A balanced map `β : M →+ (G ⟶ B)` is a **Serre tensor** of the commutative group object `G` with
its action of `R` by the right `R`-module `M` if `m ⊗ x ↦ x ≫ β m` is a bijection
`M ⊗_R G(T) → B(T)` for all `T`. The commutative group object `B` then represents the presheaf
`T ↦ M ⊗_R G(T)`. -/
structure IsSerreTensor (β : BalancedHom ρ M B) : Prop where
  /-- The points of `B` are the balanced tensor product of `M` with the points of `G`. -/
  bijective_tensorPoints (T : Cᵒᵖ) : Function.Bijective (tensorPoints β T)

namespace IsSerreTensor

variable {β : BalancedHom ρ M B}

/-- **The points of a Serre tensor**: `M ⊗_R G(T) ≃+ B(T)`. -/
noncomputable def pointsEquiv (h : IsSerreTensor β) (T : Cᵒᵖ) :
    BalancedTensorProduct ℤ R M ((pointsModule ρ).obj T) ≃+ Additive (T.unop ⟶ B.X) :=
  .ofBijective (tensorPoints β T) (h.bijective_tensorPoints T)

@[simp]
theorem pointsEquiv_apply (h : IsSerreTensor β) {T : Cᵒᵖ}
    (z : BalancedTensorProduct ℤ R M ((pointsModule ρ).obj T)) :
    h.pointsEquiv T z = tensorPoints β T z :=
  (rfl)

@[simp]
theorem tensorPoints_pointsEquiv_symm (h : IsSerreTensor β) {T : Cᵒᵖ}
    (y : Additive (T.unop ⟶ B.X)) : tensorPoints β T ((h.pointsEquiv T).symm y) = y :=
  (h.pointsEquiv T).apply_symm_apply y

/-- The inverse of the comparison is natural in `T`. -/
theorem pointsEquiv_symm_comp (h : IsSerreTensor β) {T T' : Cᵒᵖ} (t : T ⟶ T')
    (y : T.unop ⟶ B.X) :
    (h.pointsEquiv T').symm (.ofMul (t.unop ≫ y)) =
      BalancedTensorProduct.lTensor ℤ M ((pointsModule ρ).map t).hom
        ((h.pointsEquiv T).symm (.ofMul y)) := by
  rw [AddEquiv.symm_apply_eq, pointsEquiv_apply]
  exact Additive.toMul.injective <| by simp [toMul_tensorPoints_map]

/-- The commutative group object of a Serre tensor represents the presheaf `T ↦ M ⊗_R G(T)`. -/
noncomputable def representableBy (h : IsSerreTensor β) :
    (tensorPresheaf ρ M ⋙ CategoryTheory.forget AddCommGrpCat).RepresentableBy B.X where
  homEquiv {T} := Additive.ofMul.trans (h.pointsEquiv (op T)).symm.toEquiv
  homEquiv_comp t y := h.pointsEquiv_symm_comp t.op y

theorem representableBy_homEquiv_apply (h : IsSerreTensor β) {T : C} (y : T ⟶ B.X) :
    h.representableBy.homEquiv y = (h.pointsEquiv (op T)).symm (.ofMul y) :=
  (rfl)

/-- **The presheaf `T ↦ M ⊗_R G(T)` is a sheaf** of abelian groups for every subcanonical topology,
if it is represented by a commutative group object. -/
theorem isSheaf_tensorPresheaf (h : IsSerreTensor β) (J : GrothendieckTopology C)
    [J.Subcanonical] : Presheaf.IsSheaf J (tensorPresheaf ρ M) := by
  let e : uliftYoneda.{w}.obj B.X ≅
      tensorPresheaf ρ M ⋙ CategoryTheory.forget AddCommGrpCat.{max w v} :=
    NatIso.ofComponents
      (fun T ↦ (Equiv.ulift.trans (h.representableBy.homEquiv (X := T.unop))).toIso)
      fun t ↦ by
        ext y
        exact h.representableBy.homEquiv_comp t.unop y.down
  exact Presheaf.isSheaf_of_isSheaf_comp J _ (CategoryTheory.forget AddCommGrpCat.{max w v})
    ((Presheaf.isSheaf_of_iso_iff e).1 (J.uliftYoneda.{w}.obj B.X).property)

/-- **A Serre tensor is a universal balanced map** in the category of commutative group objects. -/
theorem isUniversal (h : IsSerreTensor β) : β.IsUniversal where
  bijective_postcomp Y := by
    refine ⟨fun g g' hg ↦ hom_ext_of_pointsHom fun T y ↦ ?_, fun γ ↦ ?_⟩
    · obtain ⟨z, rfl⟩ := (h.bijective_tensorPoints T).surjective y
      exact (tensorPoints_postcomp β g z).symm.trans
        ((congrArg (tensorPoints · T z) hg).trans (tensorPoints_postcomp β g' z))
    · -- The morphism is the image of the universal point of `B`.
      let k : B.X ⟶ Y.X :=
        (tensorPoints γ (op B.X) ((h.pointsEquiv (op B.X)).symm (.ofMul (𝟙 B.X)))).toMul
      have hk {T : Cᵒᵖ} (y : T.unop ⟶ B.X) :
          y ≫ k = (tensorPoints γ T ((h.pointsEquiv T).symm (.ofMul y))).toMul := by
        have := toMul_tensorPoints_map γ y.op ((h.pointsEquiv (op B.X)).symm (.ofMul (𝟙 B.X)))
        rw [← h.pointsEquiv_symm_comp] at this
        simpa using this.symm
      have : IsMonHom k := (isMonHom_iff_forall_one_comp_mul_comp k).2 fun T ↦
        ⟨by simp [hk (T := op T)], fun x y ↦ by simp [hk (T := op T)]⟩
      refine ⟨homMk k, BalancedHom.ext fun m ↦
        hom_ext_of_pointsHom fun T x ↦ Additive.toMul.injective ?_⟩
      have hx : (h.pointsEquiv T).symm (pointsHom T.unop (β.val m) x) =
          BalancedTensorProduct.tmul ℤ R m ((pointsModuleEquiv ρ T).symm x) := by
        rw [AddEquiv.symm_apply_eq]
        simp
      have := hk (pointsHom T.unop (β.val m) x).toMul
      rw [ofMul_toMul, hx] at this
      simpa using this

end IsSerreTensor

section Projective

variable [Module.Finite Rᵐᵒᵖ M] [Module.Projective Rᵐᵒᵖ M] {β : BalancedHom ρ M B}

/-- **For a finite projective module, a universal balanced map is a Serre tensor.** The inverse of
`M ⊗_R G(T) → B(T)` is `y ↦ ∑ i, v i ⊗ (y ≫ σ i)`, where `x = ∑ i, v i · f i x` is a splitting of
`M` and `σ i : B ⟶ G` is induced by the linear form `f i`. -/
theorem _root_.CategoryTheory.Preadditive.BalancedHom.IsUniversal.isSerreTensor
    (h : β.IsUniversal) : IsSerreTensor β where
  bijective_tensorPoints T := by
    obtain ⟨n, v, f, hf⟩ := BimoduleRightDual.exists_sum_op_dual_smul_eq (S := R) (V := M)
    let σ (i : Fin n) : B ⟶ G := h.desc (.ofLinearForm ρ (f i))
    refine Function.bijective_iff_has_inverse.2 ⟨fun y ↦ ∑ i, BalancedTensorProduct.tmul ℤ R (v i)
      ((pointsModuleEquiv ρ T).symm (pointsHom T.unop (σ i) y)), fun z ↦ ?_, fun y ↦ ?_⟩
    · induction z using BalancedTensorProduct.induction_on with
      | ht m x =>
        have hx (i : Fin n) : (pointsModuleEquiv ρ T).symm (pointsHom T.unop (σ i)
            (pointsHom T.unop (β.val m) (pointsModuleEquiv ρ T x))) = f i m • x := by
          rw [AddEquiv.symm_apply_eq, pointsModuleEquiv_smul, ← pointsHom_comp, h.fac,
            BalancedHom.ofLinearForm_val_apply]
        simp only [tensorPoints_tmul, hx, ← BalancedTensorProduct.balance,
          ← BalancedTensorProduct.sum_tmul, hf]
      | ha x y hx hy =>
        simp only [map_add, BalancedTensorProduct.tmul_add, Finset.sum_add_distrib] at hx hy ⊢
        rw [hx, hy]
    · simp only [map_sum, tensorPoints_tmul, AddEquiv.apply_symm_apply, ← pointsHom_comp]
      rw [← sum_apply, ← map_sum, h.sum_desc_ofLinearForm_comp hf, pointsHom_id]

/-- For a finite projective module, Serre tensors are the universal balanced maps. -/
theorem isSerreTensor_iff_isUniversal : IsSerreTensor β ↔ β.IsUniversal :=
  ⟨fun h ↦ h.isUniversal, fun h ↦ h.isSerreTensor⟩

/-- **Braided functors preserve Serre tensors of finite projective modules.** For group schemes, a
base change functor sends a Serre tensor to a Serre tensor for the action by base change. -/
theorem IsSerreTensor.functorMap (h : IsSerreTensor β) {D : Type*} [Category* D]
    [CartesianMonoidalCategory D] [BraidedCategory D] (F : C ⥤ D) [F.Braided]
    {τ : R →+* End (F.mapCommGrp.obj G)} (hτ : ∀ r, (τ r).asHom = F.mapCommGrp.map (ρ r).asHom) :
    IsSerreTensor (BalancedHom.functorMap F.mapCommGrp hτ β) :=
  (h.isUniversal.functorMap F.mapCommGrp hτ).isSerreTensor

end Projective

end CategoryTheory.CommGrp
