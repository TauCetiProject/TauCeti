/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Points
public import TauCeti.AlgebraicGeometry.AbelianScheme.Retract
public import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp
public import TauCeti.CategoryTheory.ObjectProperty.Retract
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Pi
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.RingTheory.Finiteness.Projective

/-!
# The Serre tensor construction for abelian schemes

Let `A` be a commutative abelian scheme over a scheme `S`, let `ρ : O →+* End_S(A)` be a ring
homomorphism from an associative ring `O`, and let `M` be a finitely generated projective right
`O`-module. The groups of points `A(T) = Hom_S(T, A)`, written additively, are left `O`-modules
through `ρ`, and `T ↦ M ⊗_O A(T)` is a presheaf of abelian groups on `S`-schemes. This file shows
that it is represented by an abelian scheme `M ⊗_O A`, unique up to unique isomorphism.

Abelian schemes embed fully faithfully into presheaves of groups on `S`-schemes through their
points (`TauCeti.AlgebraicGeometry.AbelianScheme.yonedaAddGrp`), and they form an idempotent
complete category, so the presheaves they represent are stable under retracts. A splitting
`M → Oⁿ → M` of the identity exhibits `M ⊗_O A(T)` as a natural retract of
`Oⁿ ⊗_O A(T) ≅ A(T)ⁿ`, and `A(T)ⁿ` is represented by the `n`-fold fibre power of `A`
(`TauCeti.AlgebraicGeometry.AbelianScheme.powPoints_mem_essImage`).

Commutativity of `A` is taken as the hypothesis `[IsCommMonObj A.toOver]`, as in the base-change
file `TauCeti.AlgebraicGeometry.AbelianScheme.BaseChange`.

## Main definitions

* `TauCeti.AlgebraicGeometry.AbelianScheme.pointsModule`: the points of `A` as a presheaf of left
  `O`-modules.
* `TauCeti.AlgebraicGeometry.AbelianScheme.serreTensorPresheaf`: the presheaf `T ↦ M ⊗_O A(T)`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.serreTensor`: the abelian scheme `M ⊗_O A`, with
  `serreTensorIso` identifying its points with `serreTensorPresheaf`, and
  `serreTensorPointsEquiv` the resulting identification on `T`-points.
* `TauCeti.AlgebraicGeometry.AbelianScheme.isoSerreTensor`: the isomorphism to `M ⊗_O A` from any
  abelian scheme with the same points.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianScheme.serreTensorPresheaf_mem_essImage`: the Serre tensor
  presheaf is represented by an abelian scheme.
* `TauCeti.AlgebraicGeometry.AbelianScheme.yonedaAddGrp_mapIso_isoSerreTensor` and
  `TauCeti.AlgebraicGeometry.AbelianScheme.eq_isoSerreTensor`: `isoSerreTensor` is the unique
  isomorphism compatible with the identifications of points.

## References

* B. Conrad, *Gross–Zagier revisited*, §7, Theorem 7.2 and its proof, pp. 101–102.
* C.-L. Chai, B. Conrad, F. Oort, *Complex multiplication and lifting problems*, §1.7.4.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
  Opposite

open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.AlgebraicGeometry.AbelianScheme

variable {S : Scheme.{u}}

/-! ### The Serre tensor presheaf -/

section SerreTensor

variable {A : AbelianScheme S} [IsCommMonObj A.toOver] {O : Type*} [Ring O]
  (ρ : O →+* End (CommGrp.mk A.toOver))

/-- The points of `A` as a presheaf of left `O`-modules, where `O` acts on `A` through `ρ`: the
group `Hom_S(T, A)`, written additively, on which `o : O` acts by postcomposition with `ρ o`. -/
-- Exposed so that consumers see that the values are the groups of points.
@[expose] noncomputable def pointsModule : (Over S)ᵒᵖ ⥤ ModuleCat.{u} O :=
  CommGrp.yonedaModule (CommGrp.mk A.toOver) ⋙ ModuleCat.restrictScalars ρ

/-- The value of `pointsModule ρ` at `T` is the group of points `Hom_S(T, A)`. -/
theorem pointsModule_obj_carrier (T : (Over S)ᵒᵖ) :
    ((pointsModule ρ).obj T : Type u) = Additive (T.unop ⟶ A.toOver) :=
  (rfl)

/-- An element `o : O` acts on a point by postcomposition with the endomorphism `ρ o`. -/
@[simp]
theorem toMul_pointsModule_smul (T : (Over S)ᵒᵖ) (o : O) (x : (pointsModule ρ).obj T) :
    Additive.toMul (o • x) = Additive.toMul x ≫ (ρ o).asHom.hom.hom.hom :=
  (rfl)

/-- A morphism acts on the points of `pointsModule ρ` by precomposition. -/
@[simp]
theorem toMul_pointsModule_map_hom_apply {T T' : (Over S)ᵒᵖ} (f : T ⟶ T')
    (x : (pointsModule ρ).obj T) :
    Additive.toMul (((pointsModule ρ).map f).hom x) = f.unop ≫ Additive.toMul x :=
  (rfl)

variable (M : Type u) [AddCommGroup M] [Module Oᵐᵒᵖ M]

open BalancedTensorProduct in
/-- **The Serre tensor presheaf** `T ↦ M ⊗_O A(T)` of a right `O`-module `M`: the balanced tensor
product over `O` of `M` with the left `O`-module of points `Hom_S(T, A)`, functorial in `T` through
precomposition of points. -/
-- Exposed so that consumers see that the values are balanced tensor products.
@[expose] noncomputable def serreTensorPresheaf : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj T := AddCommGrpCat.of (BalancedTensorProduct ℤ O M ((pointsModule ρ).obj T))
  map f := AddCommGrpCat.ofHom (lTensor ℤ M ((pointsModule ρ).map f).hom).toAddMonoidHom
  map_id T := by
    ext
    simp
  map_comp f g := by
    ext
    simp [lTensor_comp]

/-- The value of the Serre tensor presheaf at `T` is the balanced tensor product
`M ⊗_O Hom_S(T, A)`. -/
theorem serreTensorPresheaf_obj (T : (Over S)ᵒᵖ) :
    (serreTensorPresheaf ρ M).obj T =
      AddCommGrpCat.of (BalancedTensorProduct ℤ O M ((pointsModule ρ).obj T)) :=
  (rfl)

open BalancedTensorProduct in
/-- A morphism acts on a pure tensor `m ⊗ x` of the Serre tensor presheaf through its action on the
point `x`. -/
@[simp]
theorem serreTensorPresheaf_map_tmul {T T' : (Over S)ᵒᵖ} (f : T ⟶ T') (m : M)
    (x : (pointsModule ρ).obj T) :
    (serreTensorPresheaf ρ M).map f (tmul ℤ O m x) =
      tmul ℤ O m (((pointsModule ρ).map f).hom x) :=
  lTensor_tmul _ _ _

open BalancedTensorProduct in
/-- A splitting `f ∘ g = id` of the right `O`-module `M` off the free module `Oⁿ` exhibits the
Serre tensor presheaf as a retract of the presheaf of `n`-tuples of points, through
`M ⊗_O A(T) → Oⁿ ⊗_O A(T) ≅ A(T)ⁿ` and back. -/
private noncomputable def serreTensorRetract {n : ℕ} (f : (Fin n → Oᵐᵒᵖ) →ₗ[Oᵐᵒᵖ] M)
    (g : M →ₗ[Oᵐᵒᵖ] Fin n → Oᵐᵒᵖ) (hfg : f ∘ₗ g = .id) :
    Retract (serreTensorPresheaf ρ M ⋙ forget₂ AddCommGrpCat AddGrpCat) (powPoints A n) where
  i :=
    { app T := AddGrpCat.ofHom ((piLeft ℤ O ((pointsModule ρ).obj T) (Fin n)).toLinearMap ∘ₗ
        rTensor ℤ ((pointsModule ρ).obj T) g).toAddMonoidHom
      -- On `z`, both sides are `piLeft (rTensor g (lTensor φ z))` and `φ ∘ piLeft (rTensor g z)`.
      naturality T T' φ :=
        AddGrpCat.ext fun (z : BalancedTensorProduct ℤ O M ((pointsModule ρ).obj T)) ↦
          (congrArg (piLeft ℤ O _ (Fin n)) (LinearMap.congr_fun
            (rTensor_comp_lTensor_comm g ((pointsModule ρ).map φ).hom) z)).trans
            (piLeft_lTensor _ _) }
  r :=
    { app T := AddGrpCat.ofHom (rTensor ℤ ((pointsModule ρ).obj T) f ∘ₗ
        (piLeft ℤ O ((pointsModule ρ).obj T) (Fin n)).symm.toLinearMap).toAddMonoidHom
      -- On `v`, both sides are `rTensor f (piLeft.symm (φ ∘ v))` and
      -- `lTensor φ (rTensor f (piLeft.symm v))`.
      naturality T T' φ := AddGrpCat.ext fun (v : Fin n → (pointsModule ρ).obj T) ↦
        (congrArg (rTensor ℤ _ f) (piLeft_symm_comp _ v)).trans
          (LinearMap.congr_fun (rTensor_comp_lTensor_comm f ((pointsModule ρ).map φ).hom) _) }
  retract := by
    ext T : 2
    -- On `z`, the composite is `rTensor f (piLeft.symm (piLeft (rTensor g z)))`.
    exact AddGrpCat.ext fun (z : BalancedTensorProduct ℤ O M ((pointsModule ρ).obj T)) ↦
      (congrArg (rTensor ℤ _ f) ((piLeft ℤ O _ (Fin n)).symm_apply_apply _)).trans <|
        LinearMap.congr_fun ((rTensor_comp g f).symm.trans (by rw [hfg, rTensor_id])) z

/-- **The Serre tensor presheaf is representable** by an abelian scheme, for `M` finitely generated
and projective: it is a retract of the presheaf of `n`-tuples of points, which is represented by
the `n`-fold fibre power of `A`, and abelian schemes form an idempotent complete category. -/
theorem serreTensorPresheaf_mem_essImage [Module.Finite Oᵐᵒᵖ M] [Module.Projective Oᵐᵒᵖ M] :
    yonedaAddGrp.essImage (serreTensorPresheaf ρ M ⋙ forget₂ AddCommGrpCat AddGrpCat) := by
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective Oᵐᵒᵖ M
  exact ObjectProperty.prop_of_retract _ (serreTensorRetract ρ M f g hfg)
    (powPoints_mem_essImage A n)

variable [Module.Finite Oᵐᵒᵖ M] [Module.Projective Oᵐᵒᵖ M]

/-- **The Serre tensor construction** `M ⊗_O A`: for a finitely generated projective right
`O`-module `M`, the abelian scheme representing the presheaf `T ↦ M ⊗_O A(T)`. It is unique up to
unique isomorphism, see `isoSerreTensor`. -/
noncomputable def serreTensor : AbelianScheme S :=
  (serreTensorPresheaf_mem_essImage ρ M).witness

/-- The defining property of the Serre tensor construction: its points with values in `T` are
`M ⊗_O A(T)`, naturally in `T`. -/
noncomputable def serreTensorIso :
    yonedaAddGrp.obj (serreTensor ρ M) ≅ serreTensorPresheaf ρ M ⋙ forget₂ _ _ :=
  (serreTensorPresheaf_mem_essImage ρ M).getIso

/-- The points of `M ⊗_O A` with values in an `S`-scheme `T` are the balanced tensor product
`M ⊗_O Hom_S(T, A)`. -/
noncomputable def serreTensorPointsEquiv (T : Over S) :
    Additive (T ⟶ (serreTensor ρ M).toOver) ≃+
      BalancedTensorProduct ℤ O M ((pointsModule ρ).obj (op T)) :=
  ((serreTensorIso ρ M).app (op T)).addGroupIsoToAddEquiv

/-- The identification `serreTensorPointsEquiv` is the component of `serreTensorIso` at `T`. -/
theorem serreTensorPointsEquiv_apply (T : Over S) (x : Additive (T ⟶ (serreTensor ρ M).toOver)) :
    serreTensorPointsEquiv ρ M T x = ((serreTensorIso ρ M).hom.app (op T)).hom x :=
  (rfl)

/-- The inverse of `serreTensorPointsEquiv` is the inverse of the component of `serreTensorIso` at
`T`. -/
theorem serreTensorPointsEquiv_symm_apply (T : Over S)
    (z : BalancedTensorProduct ℤ O M ((pointsModule ρ).obj (op T))) :
    (serreTensorPointsEquiv ρ M T).symm z = ((serreTensorIso ρ M).inv.app (op T)).hom z :=
  (rfl)

open BalancedTensorProduct in
/-- The identification `serreTensorPointsEquiv` is natural: precomposing a point of `M ⊗_O A` with
`h : T' ⟶ T` corresponds to precomposing the points of `A` with `h`. -/
theorem serreTensorPointsEquiv_comp {T T' : Over S} (h : T' ⟶ T)
    (x : Additive (T ⟶ (serreTensor ρ M).toOver)) :
    serreTensorPointsEquiv ρ M T' (.ofMul (h ≫ x.toMul)) =
      lTensor ℤ M ((pointsModule ρ).map h.op).hom (serreTensorPointsEquiv ρ M T x) :=
  congr($((serreTensorIso ρ M).hom.naturality h.op) x)

/-- **Uniqueness of the Serre tensor construction**: an abelian scheme `B` whose points are
naturally `M ⊗_O A(T)` is isomorphic to `serreTensor ρ M`. -/
noncomputable def isoSerreTensor {B : AbelianScheme S}
    (e : yonedaAddGrp.obj B ≅ serreTensorPresheaf ρ M ⋙ forget₂ _ _) : B ≅ serreTensor ρ M :=
  yonedaAddGrpFullyFaithful.preimageIso (e ≪≫ (serreTensorIso ρ M).symm)

/-- The isomorphism `isoSerreTensor e` is compatible with the identifications of points: on points
it is `e` followed by the inverse of `serreTensorIso`. -/
@[simp]
theorem yonedaAddGrp_mapIso_isoSerreTensor {B : AbelianScheme S}
    (e : yonedaAddGrp.obj B ≅ serreTensorPresheaf ρ M ⋙ forget₂ _ _) :
    yonedaAddGrp.mapIso (isoSerreTensor ρ M e) = e ≪≫ (serreTensorIso ρ M).symm :=
  yonedaAddGrpFullyFaithful.isoEquiv.apply_symm_apply _

/-- The isomorphism `isoSerreTensor e` is the only one compatible with the identifications of
points. -/
theorem eq_isoSerreTensor {B : AbelianScheme S}
    (e : yonedaAddGrp.obj B ≅ serreTensorPresheaf ρ M ⋙ forget₂ _ _) (i : B ≅ serreTensor ρ M)
    (hi : yonedaAddGrp.mapIso i = e ≪≫ (serreTensorIso ρ M).symm) : i = isoSerreTensor ρ M e :=
  yonedaAddGrpFullyFaithful.isoEquiv.injective <|
    hi.trans (yonedaAddGrp_mapIso_isoSerreTensor ρ M e).symm

end SerreTensor

end TauCeti.AlgebraicGeometry.AbelianScheme
