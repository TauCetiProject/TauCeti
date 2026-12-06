/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subfunctor.Basic
public import TauCeti.Algebra.Category.CommAlgCat.IndexedTensorProduct
public import TauCeti.Algebra.Category.CommAlgCat.Quotient

/-!
# Separated and affinely covered functors on commutative algebras

A functor `X : CommAlgCat R ⥤ Type v` is *separated* (`TauCeti.CommAlgCat.IsSeparatedFunctor`) when
the equalizer of any two `B`-points `x, y ∈ X(B)` is cut out by an ideal `J` of `B`: `φ : B ⟶ B'`
equalizes `x` and `y` iff `J ≤ ker φ`. A functor `X` is *affinely covered* relative to
`ι : C ⥤ CommAlgCat R` (`TauCeti.CommAlgCat.IsAffinelyCovered`) when `X` is separated and admits a
point `y ∈ X(B)` whose images under morphisms `B ⟶ ι c` exhaust `X(ι c)` for all `c : C`.

The main theorem (`TauCeti.CommAlgCat.exists_quotient_tensor_iso_pointFiberProduct`) shows that for
any separated `X`, finite index type `α`, and family of affine points `y i ∈ X(T i)`, the fibre
product `TauCeti.CommAlgCat.pointFiberProduct y` is corepresented by a quotient of `⨂[R] i, T i`,
hence is corepresentable and affinely covered.

Adapted and generalized from `New.Variety.IsSeparatedFunctor`, `New.Variety.IsAffinelyCovered`
(`src/Lib/General/Geometry/EtaleCharts.lean`), `New.Variety.isAffinelyCovered_reprBy`, and
`New.Variety.isAffinelyCovered_cech` (`src/Lib/PadicComparison/Descent/TestCovers.lean`) in
`grh-lean` (https://github.com/lsernau/grh-lean, commit
`cf8d57980d503952316f62ee86a46790e7d60e8c`; Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open CategoryTheory Limits Opposite CommAlgCat
open scoped TensorProduct
universe u v w w₁ w₂

namespace TauCeti.CommAlgCat
variable {R : Type u} [CommRing R]

/-- A functor `X : CommAlgCat R ⥤ Type v` is separated when the equalizer of any two `B`-points
is cut out by an ideal `J` of `B`: `φ : B ⟶ B'` equalizes `x` and `y` iff `J ≤ ker φ`. -/
class IsSeparatedFunctor (X : CommAlgCat.{u} R ⥤ Type v) : Prop where
  /-- For any two points of `X(B)`, there is an ideal `J` of `B` cutting out their equalizer. -/
  exists_ideal (B : CommAlgCat.{u} R) (x y : X.obj B) :
    ∃ J : Ideal B, ∀ (B' : CommAlgCat.{u} R) (φ : B ⟶ B'),
      X.map φ x = X.map φ y ↔ J ≤ RingHom.ker φ.hom

/-- A pointwise injective natural transformation into a separated functor has separated source. -/
theorem IsSeparatedFunctor.of_app_injective {X Y : CommAlgCat.{u} R ⥤ Type v} (f : X ⟶ Y)
    (hf : ∀ B : CommAlgCat.{u} R, Function.Injective (f.app B)) [IsSeparatedFunctor Y] :
    IsSeparatedFunctor X where
  exists_ideal B x y :=
    let ⟨J, hJ⟩ := IsSeparatedFunctor.exists_ideal (X := Y) B (f.app B x) (f.app B y)
    ⟨J, fun B' φ ↦ by
      rw [← (hf B').eq_iff, NatTrans.naturality_apply, NatTrans.naturality_apply]; exact hJ B' φ⟩

/-- Separatedness is invariant under natural isomorphism. -/
theorem IsSeparatedFunctor.of_iso {X Y : CommAlgCat.{u} R ⥤ Type v} (e : X ≅ Y)
    [IsSeparatedFunctor X] : IsSeparatedFunctor Y :=
  IsSeparatedFunctor.of_app_injective e.inv fun B ↦ (e.app B).symm.toEquiv.injective

/-- Universe lifting preserves separatedness. -/
instance IsSeparatedFunctor.comp_uliftFunctor {X : CommAlgCat.{u} R ⥤ Type v}
    [IsSeparatedFunctor X] :
    IsSeparatedFunctor (X ⋙ CategoryTheory.uliftFunctor.{w, v}) where
  exists_ideal B x y :=
    let ⟨J, hJ⟩ := IsSeparatedFunctor.exists_ideal (X := X) B x.down y.down
    ⟨J, fun B' φ ↦ ULift.up_inj.trans (hJ B' φ)⟩

/-- The corepresentable functor `coyoneda.obj (op T)` is separated; the cut-out ideal is generated
by the differences `x a - y a`. -/
instance IsSeparatedFunctor.coyoneda (T : CommAlgCat.{u} R) :
    IsSeparatedFunctor (coyoneda.obj (op T)) where
  exists_ideal _ x y := ⟨⨆ a : T, Ideal.span {x.hom a - y.hom a}, fun _ _ ↦ by
    simp [iSup_le_iff, sub_eq_zero, ConcreteCategory.hom_ext_iff]⟩

/-- Every subfunctor of a separated functor is separated. -/
instance IsSeparatedFunctor.subfunctor {X : CommAlgCat.{u} R ⥤ Type v} [IsSeparatedFunctor X]
    (U : Subfunctor X) : IsSeparatedFunctor U.toFunctor :=
  IsSeparatedFunctor.of_app_injective U.ι fun _ ↦ Subtype.val_injective

/-- The fibre product over `X` of a family of affine points `y i ∈ X(T i)`: tuples
`s : ∀ i, T i ⟶ B` whose images `X.map (s i) (y i)` in `X(B)` all coincide. -/
@[expose] def pointFiberProduct {X : CommAlgCat.{u} R ⥤ Type v} {α : Type w}
    {T : α → CommAlgCat.{u} R} (y : ∀ i, X.obj (T i)) :
    CommAlgCat.{u} R ⥤ Type (max w u) where
  obj B := { s : ∀ i, T i ⟶ B // ∀ i j : α, X.map (s i) (y i) = X.map (s j) (y j) }
  map φ := TypeCat.ofHom fun s ↦ ⟨fun i ↦ s.val i ≫ φ, fun i j ↦ by
    simp only [Functor.map_comp_apply, s.property i j]⟩

/-- Evaluating the functorial action of `pointFiberProduct` on a tuple composes each component
with `φ`. -/
@[simp]
theorem pointFiberProduct_map_val {X : CommAlgCat.{u} R ⥤ Type v} {α : Type w}
    {T : α → CommAlgCat.{u} R} (y : ∀ i, X.obj (T i)) {B B' : CommAlgCat.{u} R} (φ : B ⟶ B')
    (s : (pointFiberProduct y).obj B) (i : α) :
    ((pointFiberProduct y).map φ s).val i = s.val i ≫ φ :=
  rfl

/-- Two points of `pointFiberProduct y` are equal iff all their components are equal. -/
theorem pointFiberProduct_ext_iff {X : CommAlgCat.{u} R ⥤ Type v} {α : Type w}
    {T : α → CommAlgCat.{u} R} {y : ∀ i, X.obj (T i)} {B : CommAlgCat.{u} R}
    {s s' : (pointFiberProduct y).obj B} :
    s = s' ↔ ∀ i : α, s.val i = s'.val i :=
  Subtype.ext_iff.trans funext_iff

/-- The fibre product of a family of affine points is separated. -/
instance IsSeparatedFunctor.pointFiberProduct {X : CommAlgCat.{u} R ⥤ Type v} {α : Type w}
    {T : α → CommAlgCat.{u} R} (y : ∀ i, X.obj (T i)) :
    IsSeparatedFunctor (pointFiberProduct y) where
  exists_ideal _ s s' :=
    ⟨⨆ (i : α) (a : T i), Ideal.span {(s.val i).hom a - (s'.val i).hom a}, fun _ _ ↦ by
      simp [pointFiberProduct_ext_iff, iSup_le_iff, sub_eq_zero, ConcreteCategory.hom_ext_iff]⟩

section Corepresentable

variable {X : CommAlgCat.{u} R ⥤ Type v} [IsSeparatedFunctor X] {α : Type u} [DecidableEq α]
  {T : α → CommAlgCat.{u} R} (y : ∀ i, X.obj (T i))

/-- The ideal of `⨂[R] i, T i` cutting out pairwise agreement of the images of `y i` along the
coproduct inclusions `(tensorCofan T).inj i`. -/
noncomputable def pointFiberProductIdeal : Ideal (CommAlgCat.of R (⨂[R] i, T i)) :=
  ⨆ p : α × α, (IsSeparatedFunctor.exists_ideal (X := X) (CommAlgCat.of R (⨂[R] i, T i))
    (X.map ((tensorCofan T).inj p.fst) (y p.fst))
    (X.map ((tensorCofan T).inj p.snd) (y p.snd))).choose

/-- A morphism `σ : ⨂[R] i, T i ⟶ B` kills `pointFiberProductIdeal y` iff its compositions with
the coproduct inclusions equalize all `y i`. -/
theorem pointFiberProductIdeal_le_ker_iff {B : CommAlgCat.{u} R}
    (σ : CommAlgCat.of R (⨂[R] i, T i) ⟶ B) :
    pointFiberProductIdeal y ≤ RingHom.ker σ.hom ↔
      ∀ i j : α, X.map ((tensorCofan T).inj i ≫ σ) (y i) =
        X.map ((tensorCofan T).inj j ≫ σ) (y j) := by
  simp only [pointFiberProductIdeal, iSup_le_iff, Prod.forall, Functor.map_comp_apply]
  refine forall₂_congr fun i j ↦ ?_
  exact ((IsSeparatedFunctor.exists_ideal (X := X) (CommAlgCat.of R (⨂[R] i, T i))
    (X.map ((tensorCofan T).inj i) (y i))
    (X.map ((tensorCofan T).inj j) (y j))).choose_spec B σ).symm

/-- For finite `α`, morphisms out of `(⨂[R] i, T i) ⧸ pointFiberProductIdeal y` correspond
bijectively to points of `pointFiberProduct y`. -/
noncomputable def pointFiberProductEquiv [Finite α] (B : CommAlgCat.{u} R) :
    (CommAlgCat.of R ((CommAlgCat.of R (⨂[R] i, T i)) ⧸ pointFiberProductIdeal y) ⟶ B) ≃
      (pointFiberProduct y).obj B where
  toFun ψ :=
    ⟨fun i ↦ (tensorCofan T).inj i ≫ quotientMk (pointFiberProductIdeal y) ≫ ψ, fun i j ↦ by
      let I := pointFiberProductIdeal y
      have hker : I ≤ RingHom.ker (quotientMk I ≫ ψ).hom := fun a ha ↦ by
        simp only [RingHom.mem_ker, CommAlgCat.hom_comp, AlgHom.comp_apply, hom_quotientMk,
          Ideal.Quotient.mkₐ_eq_mk, (Ideal.Quotient.eq_zero_iff_mem (I := I)).mpr ha, map_zero]
      simpa only [Category.assoc] using (pointFiberProductIdeal_le_ker_iff y _).mp hker i j⟩
  invFun s :=
    let σ := (isColimitTensorCofan T).desc (Cofan.mk B s.val)
    have hfac (k : α) : (tensorCofan T).inj k ≫ σ = s.val k :=
      (isColimitTensorCofan T).fac (Cofan.mk B s.val) ⟨k⟩
    have hker : pointFiberProductIdeal y ≤ RingHom.ker σ.hom :=
      (pointFiberProductIdeal_le_ker_iff y σ).mpr fun i j ↦ by
        rw [hfac i, hfac j, s.property i j]
    ofHom (Ideal.Quotient.liftₐ (pointFiberProductIdeal y) σ.hom hker)
  left_inv ψ := by
    let I := pointFiberProductIdeal y
    let σ := (isColimitTensorCofan T).desc (Cofan.mk B fun i ↦
      (tensorCofan T).inj i ≫ quotientMk I ≫ ψ)
    have hfac (k : α) : (tensorCofan T).inj k ≫ σ =
        (tensorCofan T).inj k ≫ quotientMk I ≫ ψ :=
      (isColimitTensorCofan T).fac (Cofan.mk B _) ⟨k⟩
    apply (cancel_epi (quotientMk I)).mp
    have hcomp : quotientMk I ≫ ofHom (Ideal.Quotient.liftₐ I σ.hom
        ((pointFiberProductIdeal_le_ker_iff y σ).mpr fun i j ↦ by
          rw [hfac i, hfac j]
          have hker : I ≤ RingHom.ker (quotientMk I ≫ ψ).hom := fun a ha ↦ by
            simp only [RingHom.mem_ker, CommAlgCat.hom_comp, AlgHom.comp_apply, hom_quotientMk,
              Ideal.Quotient.mkₐ_eq_mk, (Ideal.Quotient.eq_zero_iff_mem (I := I)).mpr ha, map_zero]
          simpa only [Category.assoc] using (pointFiberProductIdeal_le_ker_iff y _).mp hker i j)) =
        σ :=
      hom_ext (AlgHom.ext fun a ↦ by
        simp only [CommAlgCat.hom_comp, AlgHom.comp_apply, hom_quotientMk, hom_ofHom,
          Ideal.Quotient.mkₐ_eq_mk]
        exact Ideal.Quotient.lift_mk I σ.hom.toRingHom _)
    rw [hcomp]
    exact (isColimitTensorCofan T).hom_ext fun ⟨k⟩ ↦ hfac k
  right_inv s := pointFiberProduct_ext_iff.mpr fun i ↦ by
    let I := pointFiberProductIdeal y
    let σ := (isColimitTensorCofan T).desc (Cofan.mk B s.val)
    have hcomp (hker : I ≤ RingHom.ker σ.hom) :
        quotientMk I ≫ ofHom (Ideal.Quotient.liftₐ I σ.hom hker) = σ :=
      hom_ext (AlgHom.ext fun a ↦ by
        simp only [CommAlgCat.hom_comp, AlgHom.comp_apply, hom_quotientMk, hom_ofHom,
          Ideal.Quotient.mkₐ_eq_mk]
        exact Ideal.Quotient.lift_mk I σ.hom.toRingHom hker)
    exact (congrArg ((tensorCofan T).inj i ≫ ·) (hcomp _)).trans
      ((isColimitTensorCofan T).fac (Cofan.mk B s.val) ⟨i⟩)

/-- Evaluating `pointFiberProductEquiv` on a morphism `ψ` composes `ψ` with the quotient map and
the coproduct inclusions. -/
@[simp]
theorem pointFiberProductEquiv_apply_val [Finite α] (B : CommAlgCat.{u} R)
    (ψ : CommAlgCat.of R ((CommAlgCat.of R (⨂[R] i, T i)) ⧸ pointFiberProductIdeal y) ⟶ B)
    (i : α) :
    (pointFiberProductEquiv y B ψ).val i =
      (tensorCofan T).inj i ≫ quotientMk (pointFiberProductIdeal y) ≫ ψ := by
  rfl

/-- Natural isomorphism corepresenting `pointFiberProduct y` by
`(⨂[R] i, T i) ⧸ pointFiberProductIdeal y`. -/
noncomputable def coyonedaQuotientTensorIsoPointFiberProduct [Finite α] :
    coyoneda.obj (op (CommAlgCat.of R
        ((CommAlgCat.of R (⨂[R] i, T i)) ⧸ pointFiberProductIdeal y))) ≅
      pointFiberProduct y :=
  NatIso.ofComponents (fun B ↦ (pointFiberProductEquiv y B).toIso)
    (fun φ ↦ by
      ext ψ
      exact pointFiberProduct_ext_iff.mpr fun i ↦ by
        refine (pointFiberProductEquiv_apply_val y _ (ψ ≫ φ) i).trans ?_
        have hr : ((pointFiberProduct y).map φ (pointFiberProductEquiv y _ ψ)).val i =
            ((tensorCofan T).inj i ≫ quotientMk (pointFiberProductIdeal y) ≫ ψ) ≫ φ := by
          rw [pointFiberProduct_map_val, pointFiberProductEquiv_apply_val]
        exact (by simp only [Category.assoc] : _ = ((tensorCofan T).inj i ≫
          quotientMk (pointFiberProductIdeal y) ≫ ψ) ≫ φ).trans hr.symm)

end Corepresentable

/-- For a separated functor `X`, finite `α`, and family `y i ∈ X(T i)`, `pointFiberProduct y` is
corepresented by a quotient of `⨂[R] i, T i` by the ideal cutting out pairwise agreement of the
`y i`. -/
theorem exists_quotient_tensor_iso_pointFiberProduct {X : CommAlgCat.{u} R ⥤ Type v}
    [IsSeparatedFunctor X] {α : Type u} [Finite α] {T : α → CommAlgCat.{u} R}
    (y : ∀ i, X.obj (T i)) :
    ∃ I : Ideal (⨂[R] i, T i),
      Nonempty (coyoneda.obj (op (CommAlgCat.of R ((⨂[R] i, T i) ⧸ I))) ≅
        pointFiberProduct y) := by
  classical
  exact ⟨pointFiberProductIdeal y, ⟨coyonedaQuotientTensorIsoPointFiberProduct y⟩⟩

/-- Every finite fibre product of affine points in a separated functor is corepresentable. -/
theorem isCorepresentable_pointFiberProduct {X : CommAlgCat.{u} R ⥤ Type v}
    [IsSeparatedFunctor X] {α : Type u} [Finite α] {T : α → CommAlgCat.{u} R}
    (y : ∀ i, X.obj (T i)) :
    (pointFiberProduct y).IsCorepresentable :=
  let ⟨I, ⟨e⟩⟩ := exists_quotient_tensor_iso_pointFiberProduct y
  ⟨⟨CommAlgCat.of R ((⨂[R] i, T i) ⧸ I), ⟨Functor.corepresentableByEquiv.symm e⟩⟩⟩

/-- A functor `X : CommAlgCat R ⥤ Type v` is affinely covered relative to `ι : C ⥤ CommAlgCat R`
when `X` is separated and admits a point `y ∈ X(B)` covering `X(ι c)` for every `c : C`. -/
structure IsAffinelyCovered {C : Type w₁} [Category.{w₂} C] (ι : C ⥤ CommAlgCat.{u} R)
    (X : CommAlgCat.{u} R ⥤ Type v) : Prop where
  /-- The functor `X` is separated. -/
  isSeparatedFunctor : IsSeparatedFunctor X
  /-- There is an affine point `y ∈ X(B)` whose images exhaust `X(ι c)` for every `c : C`. -/
  exists_point : ∃ (B : CommAlgCat.{u} R) (y : X.obj B),
    ∀ (c : C) (x : X.obj (ι.obj c)), ∃ φ : B ⟶ ι.obj c, X.map φ y = x

/-- Being affinely covered is invariant under natural isomorphism. -/
theorem IsAffinelyCovered.of_iso {C : Type w₁} [Category.{w₂} C] {ι : C ⥤ CommAlgCat.{u} R}
    {X Y : CommAlgCat.{u} R ⥤ Type v} (e : X ≅ Y) (hX : IsAffinelyCovered ι X) :
    IsAffinelyCovered ι Y :=
  let ⟨_, B, y, hy⟩ := hX
  ⟨IsSeparatedFunctor.of_iso e, B, e.hom.app B y, fun c x ↦
    let ⟨φ, hφ⟩ := hy c (e.inv.app (ι.obj c) x)
    ⟨φ, by rw [← NatTrans.naturality_apply, hφ, Iso.inv_hom_id_app_apply]⟩⟩

/-- Universe lifting preserves being affinely covered. -/
theorem IsAffinelyCovered.comp_uliftFunctor {C : Type w₁} [Category.{w₂} C]
    {ι : C ⥤ CommAlgCat.{u} R} {X : CommAlgCat.{u} R ⥤ Type v} (hX : IsAffinelyCovered ι X) :
    IsAffinelyCovered ι (X ⋙ CategoryTheory.uliftFunctor.{w, v}) :=
  let ⟨_, B, y, hy⟩ := hX
  ⟨inferInstance, B, ULift.up y, fun c x ↦
    let ⟨φ, hφ⟩ := hy c x.down; ⟨φ, ULift.ext hφ⟩⟩

/-- The functor `coyoneda.obj (op T)` is affinely covered relative to any `ι`, via the universal
point `𝟙 T`. -/
theorem isAffinelyCovered_coyoneda {C : Type w₁} [Category.{w₂} C] (ι : C ⥤ CommAlgCat.{u} R)
    (T : CommAlgCat.{u} R) : IsAffinelyCovered ι (coyoneda.obj (op T)) :=
  ⟨inferInstance, T, 𝟙 T, fun _ φ ↦ ⟨φ, Category.id_comp φ⟩⟩

/-- Every finite fibre product of affine points in a separated functor is affinely covered. -/
theorem isAffinelyCovered_pointFiberProduct {C : Type w₁} [Category.{w₂} C]
    (ι : C ⥤ CommAlgCat.{u} R) {X : CommAlgCat.{u} R ⥤ Type v} [IsSeparatedFunctor X]
    {α : Type u} [Finite α] {T : α → CommAlgCat.{u} R} (y : ∀ i, X.obj (T i)) :
    IsAffinelyCovered ι (pointFiberProduct y) :=
  let ⟨_, ⟨e⟩⟩ := exists_quotient_tensor_iso_pointFiberProduct y
  (isAffinelyCovered_coyoneda ι _).of_iso e

end TauCeti.CommAlgCat
