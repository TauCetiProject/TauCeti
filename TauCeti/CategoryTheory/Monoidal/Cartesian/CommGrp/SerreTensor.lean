/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Sites.Canonical
public import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp.Points
public import TauCeti.CategoryTheory.Preadditive.BalancedHom.Projective
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.RightDual.Transpose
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

* `TauCeti.pointsTensorPresheaf ρ M`: the presheaf `T ↦ M ⊗_R G(T)` of abelian groups.
* `TauCeti.pointsTensorHom β T`: the comparison `M ⊗_R G(T) →+ B(T)`.
* `TauCeti.IsSerreTensor β`: the comparison is bijective for every `T`.
* `TauCeti.IsSerreTensor.pointsEquivHomDual`: `B(T) ≃+ Hom_R(M*, G(T))` for a Serre tensor `B` with
  `M` finite projective.

## Main results

* `TauCeti.IsSerreTensor.isUniversal` and
  `TauCeti.isSerreTensor_iff_isUniversal`: the relation with universal balanced maps.
* `TauCeti.IsSerreTensor.representableBy` and
  `TauCeti.IsSerreTensor.isSheaf_pointsTensorPresheaf`: representability and the sheaf
  condition.
* `TauCeti.IsSerreTensor.functorMap`: braided functors preserve Serre tensors.

## References

* B. Conrad, *Gross–Zagier revisited*, §7, Theorem 7.2.
* C.-L. Chai, B. Conrad and F. Oort, *Complex multiplication and lifting problems*, §1.7.4.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj MulOpposite Opposite
open CategoryTheory.CommGrp

open scoped CategoryTheory.MonObj

universe w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {G G' B B' Y : CommGrp C} {R : Type*} [Ring R]

/-! ### Tensoring points with a right module -/

variable {ρ : R →+* End G}

variable {M : Type w} [AddCommGroup M] [Module Rᵐᵒᵖ M]

variable (ρ M) in
/-- The presheaf of abelian groups `T ↦ M ⊗_R G(T)`, for a right `R`-module `M` and a commutative
group object `G` with an action `ρ` of `R`. -/
-- Exposed so that the values are seen to be balanced tensor products.
@[expose] noncomputable def pointsTensorPresheaf : Cᵒᵖ ⥤ AddCommGrpCat.{max w v} where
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
theorem pointsTensorPresheaf_obj (T : Cᵒᵖ) : (pointsTensorPresheaf ρ M).obj T =
    .of (BalancedTensorProduct ℤ R M ((pointsModule ρ).obj T)) :=
  (rfl)

/-- A morphism `t : T' ⟶ T` sends `m ⊗ x` to `m ⊗ (t ≫ x)`. -/
@[simp]
theorem pointsTensorPresheaf_map {T T' : Cᵒᵖ} (t : T ⟶ T') : (pointsTensorPresheaf ρ M).map t =
    AddCommGrpCat.ofHom
      (BalancedTensorProduct.lTensor ℤ M ((pointsModule ρ).map t).hom).toAddMonoidHom :=
  (rfl)

/-- The comparison `M ⊗_R G(T) →+ B(T)`, `m ⊗ x ↦ x ≫ β m`, given by a balanced map `β` from `M` to
`G ⟶ B`. -/
noncomputable def pointsTensorHom (β : BalancedHom ρ M B) (T : Cᵒᵖ) :
    BalancedTensorProduct ℤ R M ((pointsModule ρ).obj T) →+ Additive (T.unop ⟶ B.X) :=
  BalancedTensorProduct.liftAddHom
    (((AddMonoidHom.compHom'
      (pointsModuleEquiv ρ T).toAddMonoidHom).comp (pointsPostcomp T.unop)).comp β.val)
    fun r m x ↦ by simp

@[simp]
theorem pointsTensorHom_tmul (β : BalancedHom ρ M B) {T : Cᵒᵖ} (m : M)
    (x : (pointsModule ρ).obj T) :
    pointsTensorHom β T (BalancedTensorProduct.tmul ℤ R m x) =
      pointsPostcomp T.unop (β.val m) (pointsModuleEquiv ρ T x) := by
  simp [pointsTensorHom]

/-- The comparison `M ⊗_R G(T) →+ B(T)` is natural in `T`. -/
theorem toMul_pointsTensorHom_map (β : BalancedHom ρ M B) {T T' : Cᵒᵖ} (t : T ⟶ T')
    (z : BalancedTensorProduct ℤ R M ((pointsModule ρ).obj T)) :
    (pointsTensorHom β T'
      (BalancedTensorProduct.lTensor ℤ M ((pointsModule ρ).map t).hom z)).toMul =
      t.unop ≫ (pointsTensorHom β T z).toMul := by
  induction z using BalancedTensorProduct.induction_on with
  | ht m x => simp
  | ha x y hx hy => simp only [map_add, toMul_add, hx, hy, MonObj.comp_mul]

/-- The comparison is natural in the target of the balanced map. -/
theorem pointsTensorHom_postcomp (β : BalancedHom ρ M B) (g : B ⟶ Y) {T : Cᵒᵖ}
    (z : BalancedTensorProduct ℤ R M ((pointsModule ρ).obj T)) :
    pointsTensorHom (β.postcomp Y g) T z = pointsPostcomp T.unop g (pointsTensorHom β T z) := by
  induction z using BalancedTensorProduct.induction_on with
  | ht m x => simp
  | ha x y hx hy => simp only [map_add, hx, hy]

/-! ### Serre tensors -/

/-- A balanced map `β : M →+ (G ⟶ B)` is a **Serre tensor** of the commutative group object `G` with
its action of `R` by the right `R`-module `M` if `m ⊗ x ↦ x ≫ β m` is a bijection
`M ⊗_R G(T) → B(T)` for all `T`. The commutative group object `B` then represents the presheaf
`T ↦ M ⊗_R G(T)`. -/
structure IsSerreTensor (β : BalancedHom ρ M B) : Prop where
  /-- The points of `B` are the balanced tensor product of `M` with the points of `G`. -/
  bijective_pointsTensorHom (T : Cᵒᵖ) : Function.Bijective (pointsTensorHom β T)

namespace IsSerreTensor

variable {β : BalancedHom ρ M B}

/-- **The points of a Serre tensor**: `M ⊗_R G(T) ≃+ B(T)`. -/
noncomputable def pointsEquiv (h : IsSerreTensor β) (T : Cᵒᵖ) :
    BalancedTensorProduct ℤ R M ((pointsModule ρ).obj T) ≃+ Additive (T.unop ⟶ B.X) :=
  .ofBijective (pointsTensorHom β T) (h.bijective_pointsTensorHom T)

@[simp]
theorem pointsEquiv_apply (h : IsSerreTensor β) {T : Cᵒᵖ}
    (z : BalancedTensorProduct ℤ R M ((pointsModule ρ).obj T)) :
    h.pointsEquiv T z = pointsTensorHom β T z :=
  (rfl)

@[simp]
theorem pointsTensorHom_pointsEquiv_symm (h : IsSerreTensor β) {T : Cᵒᵖ}
    (y : Additive (T.unop ⟶ B.X)) : pointsTensorHom β T ((h.pointsEquiv T).symm y) = y :=
  (h.pointsEquiv T).apply_symm_apply y

/-- The inverse of the comparison is natural in `T`. -/
theorem pointsEquiv_symm_comp (h : IsSerreTensor β) {T T' : Cᵒᵖ} (t : T ⟶ T')
    (y : T.unop ⟶ B.X) :
    (h.pointsEquiv T').symm (.ofMul (t.unop ≫ y)) =
      BalancedTensorProduct.lTensor ℤ M ((pointsModule ρ).map t).hom
        ((h.pointsEquiv T).symm (.ofMul y)) := by
  rw [AddEquiv.symm_apply_eq, pointsEquiv_apply]
  exact Additive.toMul.injective <| by simp [toMul_pointsTensorHom_map]

/-- The commutative group object of a Serre tensor represents the presheaf `T ↦ M ⊗_R G(T)`. -/
noncomputable def representableBy (h : IsSerreTensor β) :
    (pointsTensorPresheaf ρ M ⋙ CategoryTheory.forget AddCommGrpCat).RepresentableBy B.X where
  homEquiv {T} := Additive.ofMul.trans (h.pointsEquiv (op T)).symm.toEquiv
  homEquiv_comp t y := h.pointsEquiv_symm_comp t.op y

theorem representableBy_homEquiv_apply (h : IsSerreTensor β) {T : C} (y : T ⟶ B.X) :
    h.representableBy.homEquiv y = (h.pointsEquiv (op T)).symm (.ofMul y) :=
  (rfl)

/-- **The presheaf `T ↦ M ⊗_R G(T)` is a sheaf** of abelian groups for every subcanonical topology,
if it is represented by a commutative group object. -/
theorem isSheaf_pointsTensorPresheaf (h : IsSerreTensor β) (J : GrothendieckTopology C)
    [J.Subcanonical] : Presheaf.IsSheaf J (pointsTensorPresheaf ρ M) := by
  have := h.representableBy.isRepresentable
  exact Presheaf.isSheaf_of_isSheaf_comp J _ (CategoryTheory.forget AddCommGrpCat.{max w v})
    ((isSheaf_iff_isSheaf_of_type J _).2
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _))

/-- **A Serre tensor is a universal balanced map** in the category of commutative group objects. -/
theorem isUniversal (h : IsSerreTensor β) : β.IsUniversal where
  bijective_postcomp Y := by
    refine ⟨fun g g' hg ↦ hom_ext_of_pointsPostcomp fun T y ↦ ?_, fun γ ↦ ?_⟩
    · obtain ⟨z, rfl⟩ := (h.bijective_pointsTensorHom T).surjective y
      exact (pointsTensorHom_postcomp β g z).symm.trans
        ((congrArg (pointsTensorHom · T z) hg).trans (pointsTensorHom_postcomp β g' z))
    · -- The morphism is the image of the universal point of `B`.
      let k : B.X ⟶ Y.X :=
        (pointsTensorHom γ (op B.X) ((h.pointsEquiv (op B.X)).symm (.ofMul (𝟙 B.X)))).toMul
      have hk {T : Cᵒᵖ} (y : T.unop ⟶ B.X) :
          y ≫ k = (pointsTensorHom γ T ((h.pointsEquiv T).symm (.ofMul y))).toMul := by
        have := toMul_pointsTensorHom_map γ y.op ((h.pointsEquiv (op B.X)).symm (.ofMul (𝟙 B.X)))
        rw [← h.pointsEquiv_symm_comp] at this
        simpa using this.symm
      have : IsMonHom k := (isMonHom_iff_forall_one_comp_mul_comp k).2 fun T ↦
        ⟨by simp [hk (T := op T)], fun x y ↦ by simp [hk (T := op T)]⟩
      refine ⟨homMk k, BalancedHom.ext fun m ↦
        hom_ext_of_pointsPostcomp fun T x ↦ Additive.toMul.injective ?_⟩
      have hx : (h.pointsEquiv T).symm (pointsPostcomp T.unop (β.val m) x) =
          BalancedTensorProduct.tmul ℤ R m ((pointsModuleEquiv ρ T).symm x) := by
        rw [AddEquiv.symm_apply_eq]
        simp
      have := hk (pointsPostcomp T.unop (β.val m) x).toMul
      rw [ofMul_toMul, hx] at this
      simpa using this

end IsSerreTensor

section Projective

variable [Module.Finite Rᵐᵒᵖ M] [Module.Projective Rᵐᵒᵖ M] {β : BalancedHom ρ M B}

/-- **For a finite projective module, a universal balanced map is a Serre tensor.** -/
theorem BalancedHom.IsUniversal.isSerreTensor
    (h : β.IsUniversal) : IsSerreTensor β where
  bijective_pointsTensorHom T := by
    -- For a splitting `x = ∑ i, v i · f i x` of `M`, with `σ i : B ⟶ G` induced by the linear form
    -- `f i`, the inverse of `M ⊗_R G(T) → B(T)` is `y ↦ ∑ i, v i ⊗ (y ≫ σ i)`.
    obtain ⟨n, v, f, hf⟩ := BimoduleRightDual.exists_sum_op_dual_smul_eq (S := R) (V := M)
    let σ (i : Fin n) : B ⟶ G := h.desc (.ofLinearForm ρ (f i))
    refine Function.bijective_iff_has_inverse.2 ⟨fun y ↦ ∑ i, BalancedTensorProduct.tmul ℤ R (v i)
      ((pointsModuleEquiv ρ T).symm (pointsPostcomp T.unop (σ i) y)), fun z ↦ ?_, fun y ↦ ?_⟩
    · induction z using BalancedTensorProduct.induction_on with
      | ht m x =>
        have hx (i : Fin n) : (pointsModuleEquiv ρ T).symm (pointsPostcomp T.unop (σ i)
            (pointsPostcomp T.unop (β.val m) (pointsModuleEquiv ρ T x))) = f i m • x := by
          rw [AddEquiv.symm_apply_eq, pointsModuleEquiv_smul, ← pointsPostcomp_comp, h.fac,
            BalancedHom.ofLinearForm_val_apply]
        simp only [pointsTensorHom_tmul, hx, ← BalancedTensorProduct.balance,
          ← BalancedTensorProduct.sum_tmul, hf]
      | ha x y hx hy =>
        simp only [map_add, BalancedTensorProduct.tmul_add, Finset.sum_add_distrib] at hx hy ⊢
        rw [hx, hy]
    · simp only [map_sum, pointsTensorHom_tmul, AddEquiv.apply_symm_apply, ← pointsPostcomp_comp]
      rw [← sum_apply, ← map_sum, h.sum_desc_ofLinearForm_comp_eq_id hf, pointsPostcomp_id]

/-- For a finite projective module, Serre tensors are the universal balanced maps. -/
theorem isSerreTensor_iff_isUniversal : IsSerreTensor β ↔ β.IsUniversal :=
  ⟨fun h ↦ h.isUniversal, fun h ↦ h.isSerreTensor⟩

/-- **The points of a Serre tensor as homomorphisms from the dual module**:
`B(T) ≃+ Hom_R(M*, G(T))` for a finite projective module `M`, where `M* = Hom_{Rᵐᵒᵖ}(M, R)`. -/
noncomputable def IsSerreTensor.pointsEquivHomDual (h : IsSerreTensor β) (T : Cᵒᵖ) :
    Additive (T.unop ⟶ B.X) ≃+ (BimoduleRightDual R M →ₗ[R] (pointsModule ρ).obj T) :=
  (h.pointsEquiv T).symm.trans (BalancedTensorProduct.rightDualHomEquivBase ℤ R M _).toAddEquiv

/-- The homomorphism attached to the image of `m ⊗ x` is `φ ↦ φ m • x`. -/
theorem IsSerreTensor.pointsEquivHomDual_pointsTensorHom_tmul_apply (h : IsSerreTensor β) {T : Cᵒᵖ}
    (m : M) (x : (pointsModule ρ).obj T) (φ : BimoduleRightDual R M) :
    h.pointsEquivHomDual T (pointsTensorHom β T (BalancedTensorProduct.tmul ℤ R m x)) φ =
      φ m • x := by
  rw [← h.pointsEquiv_apply]
  simp [pointsEquivHomDual, -pointsEquiv_apply]

/-- The identification `B(T) ≃+ Hom_R(M*, G(T))` is natural in `T`. -/
theorem IsSerreTensor.pointsEquivHomDual_comp (h : IsSerreTensor β) {T T' : Cᵒᵖ} (t : T ⟶ T')
    (y : T.unop ⟶ B.X) :
    h.pointsEquivHomDual T' (.ofMul (t.unop ≫ y)) =
      ((pointsModule ρ).map t).hom ∘ₗ h.pointsEquivHomDual T (.ofMul y) := by
  simp only [pointsEquivHomDual, AddEquiv.trans_apply, h.pointsEquiv_symm_comp]
  generalize (h.pointsEquiv T).symm (.ofMul y) = z
  ext φ
  induction z using BalancedTensorProduct.induction_on with
  | ht m x => simp
  | ha z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz', LinearMap.comp_add]

end Projective

/-! ### Images under braided functors -/

section Functor

open scoped CategoryTheory.Obj

variable {β : BalancedHom ρ M B} {D : Type*} [Category* D] [CartesianMonoidalCategory D]
  [BraidedCategory D] (F : C ⥤ D) [F.Braided] {τ : R →+* End (F.mapCommGrp.obj G)}
  (hτ : ∀ r, (τ r).asHom = F.mapCommGrp.map (ρ r).asHom)

/-- The comparison `M ⊗_R G(T) →+ B(T)` commutes with a braided functor applied to points. -/
theorem toMul_pointsTensorHom_functorMap {T : C}
    (z : BalancedTensorProduct ℤ R M ((pointsModule ρ).obj (op T))) :
    (pointsTensorHom (BalancedHom.functorMap F.mapCommGrp hτ β) (op (F.obj T))
      (BalancedTensorProduct.lTensor ℤ M (pointsModuleMap F hτ T) z)).toMul =
        F.map (pointsTensorHom β (op T) z).toMul := by
  induction z using BalancedTensorProduct.induction_on with
  | ht m x =>
    -- `simp` reduces `(op T).unop` to `T` in the types, and then `pointsTensorHom_tmul` does not
    -- apply.
    rw [BalancedTensorProduct.lTensor_tmul, pointsTensorHom_tmul, pointsTensorHom_tmul,
      BalancedHom.functorMap_apply_val_apply, pointsPostcomp_apply, pointsPostcomp_apply,
      toMul_ofMul, toMul_pointsModuleEquiv_pointsModuleMap]
    exact (F.map_comp _ _).symm
  | ha x y hx hy =>
    simp only [map_add, toMul_add, hx, hy]
    exact (F.map_mul _ _).symm

/-- Applying a braided functor to points in `M ⊗_R G(T)` commutes with precomposition. -/
private theorem lTensor_pointsModuleMap_map {T T' : C} (t : T' ⟶ T)
    (z : BalancedTensorProduct ℤ R M ((pointsModule ρ).obj (op T))) :
    BalancedTensorProduct.lTensor ℤ M (pointsModuleMap F hτ T')
        (BalancedTensorProduct.lTensor ℤ M ((pointsModule ρ).map t.op).hom z) =
      BalancedTensorProduct.lTensor ℤ M ((pointsModule τ).map (F.map t).op).hom
        (BalancedTensorProduct.lTensor ℤ M (pointsModuleMap F hτ T) z) := by
  induction z using BalancedTensorProduct.induction_on with
  | ht m x =>
    simp only [BalancedTensorProduct.lTensor_tmul]
    exact congrArg _ (pointsModuleMap_map F hτ t x)
  | ha x y hx hy => simp only [map_add, hx, hy]

/-- An element of `M ⊗_R G(T)` pulled back along a composite. -/
private theorem lTensor_map_comp {T T' T'' : Cᵒᵖ} (t : T ⟶ T') (t' : T' ⟶ T'')
    (z : BalancedTensorProduct ℤ R M ((pointsModule ρ).obj T)) :
    BalancedTensorProduct.lTensor ℤ M ((pointsModule ρ).map (t ≫ t')).hom z =
      BalancedTensorProduct.lTensor ℤ M ((pointsModule ρ).map t').hom
        (BalancedTensorProduct.lTensor ℤ M ((pointsModule ρ).map t).hom z) := by
  rw [Functor.map_comp, ModuleCat.hom_comp, BalancedTensorProduct.lTensor_comp,
    LinearMap.comp_apply]

/-- Every element of `M ⊗_R F(G)(T)` is the pullback of the image under `F` of an element of
`M ⊗_R G(T₀)` for some object `T₀`, a product of copies of `G`. -/
private theorem exists_lTensor_map_eq {T : D}
    (w : BalancedTensorProduct ℤ R M ((pointsModule τ).obj (op T))) :
    ∃ (T₀ : C) (t : T ⟶ F.obj T₀) (w₀ : BalancedTensorProduct ℤ R M ((pointsModule ρ).obj (op T₀))),
      BalancedTensorProduct.lTensor ℤ M ((pointsModule τ).map t.op).hom
        (BalancedTensorProduct.lTensor ℤ M (pointsModuleMap F hτ T₀) w₀) = w := by
  induction w using BalancedTensorProduct.induction_on with
  | ht m x =>
    refine ⟨G.X, (pointsModuleEquiv τ _ x).toMul, BalancedTensorProduct.tmul ℤ R m
      ((pointsModuleEquiv ρ _).symm (.ofMul (𝟙 G.X))), ?_⟩
    simp only [BalancedTensorProduct.lTensor_tmul]
    refine congrArg _ ((pointsModuleEquiv τ _).injective (Additive.toMul.injective ?_))
    refine (toMul_pointsModuleEquiv_map _ _).trans ?_
    rw [toMul_pointsModuleEquiv_pointsModuleMap, AddEquiv.apply_symm_apply, toMul_ofMul, F.map_id]
    exact Category.comp_id _
  | ha x y hx hy =>
    obtain ⟨T₁, t₁, w₁, rfl⟩ := hx
    obtain ⟨T₂, t₂, w₂, rfl⟩ := hy
    refine ⟨T₁ ⊗ T₂, lift t₁ t₂ ≫ Functor.LaxMonoidal.μ F T₁ T₂,
      BalancedTensorProduct.lTensor ℤ M ((pointsModule ρ).map (fst T₁ T₂).op).hom w₁ +
        BalancedTensorProduct.lTensor ℤ M ((pointsModule ρ).map (snd T₁ T₂).op).hom w₂, ?_⟩
    rw [map_add, map_add, lTensor_pointsModuleMap_map, lTensor_pointsModuleMap_map,
      ← lTensor_map_comp, ← lTensor_map_comp, ← op_comp, ← op_comp]
    simp

/-- **Braided functors preserve Serre tensors.** For group schemes, a base change functor sends a
Serre tensor to a Serre tensor for the action by base change. No finiteness of the module is
needed. -/
theorem IsSerreTensor.functorMap (h : IsSerreTensor β) :
    IsSerreTensor (BalancedHom.functorMap F.mapCommGrp hτ β) where
  bijective_pointsTensorHom T := by
    -- The inverse of the comparison is given by one element of `M ⊗_R G(B)`, the one which
    -- corresponds to the identity of `B`, through its image `z'` under `F`.
    obtain ⟨z, hz⟩ := (h.bijective_pointsTensorHom (op B.X)).surjective (.ofMul (𝟙 B.X))
    let z' := BalancedTensorProduct.lTensor ℤ M (pointsModuleMap F hτ B.X) z
    refine Function.bijective_iff_has_inverse.2 ⟨fun y ↦
      BalancedTensorProduct.lTensor ℤ M ((pointsModule τ).map (Quiver.Hom.op y.toMul)).hom z',
      fun w ↦ ?_, fun y ↦ Additive.toMul.injective ?_⟩
    · obtain ⟨T₀, t, w₀, rfl⟩ := exists_lTensor_map_eq F hτ w
      -- Over `T₀` the claim is injectivity of the comparison for `β`.
      have hw₀ : BalancedTensorProduct.lTensor ℤ M
          ((pointsModule ρ).map (Quiver.Hom.op (pointsTensorHom β (op T₀) w₀).toMul)).hom z =
            w₀ := by
        refine (h.bijective_pointsTensorHom (op T₀)).injective (Additive.toMul.injective ?_)
        rw [toMul_pointsTensorHom_map, hz]
        exact Category.comp_id _
      have key : (pointsTensorHom (BalancedHom.functorMap F.mapCommGrp hτ β) T
          (BalancedTensorProduct.lTensor ℤ M ((pointsModule τ).map t.op).hom
            (BalancedTensorProduct.lTensor ℤ M (pointsModuleMap F hτ T₀) w₀))).toMul =
          t ≫ F.map (pointsTensorHom β (op T₀) w₀).toMul :=
        (toMul_pointsTensorHom_map _ t.op _).trans
          (congrArg (t ≫ ·) (toMul_pointsTensorHom_functorMap F hτ w₀))
      dsimp only
      rw [key]
      exact (lTensor_map_comp (F.map _).op t.op z').trans <| congrArg _ <|
        (lTensor_pointsModuleMap_map F hτ _ z).symm.trans (congrArg _ hw₀)
    · have hz' : (pointsTensorHom (BalancedHom.functorMap F.mapCommGrp hτ β) (op (F.obj B.X))
          z').toMul = 𝟙 (F.obj B.X) := by
        rw [toMul_pointsTensorHom_functorMap, hz, toMul_ofMul, F.map_id]
      exact (toMul_pointsTensorHom_map _ _ _).trans <|
        (congrArg (y.toMul ≫ ·) hz').trans (Category.comp_id _)

end Functor

end TauCeti
