/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subfunctor.Basic
public import TauCeti.Algebra.Category.CommAlgCat.IndexedTensorProduct
import TauCeti.Algebra.Category.CommAlgCat.Quotient

/-!
# Separated and affinely covered functors on commutative algebras

A functor `X : CommAlgCat R ⥤ Type v` is *separated* (`CommAlgCat.IsSeparatedFunctor`) when the
equalizer of any two `B`-points `x, y ∈ X(B)` is cut out by an ideal `J` of `B`: `φ : B ⟶ B'`
equalizes `x` and `y` iff `J ≤ ker φ`. A functor `X` is *affinely covered* relative to
`ι : C ⥤ CommAlgCat R` (`CommAlgCat.IsAffinelyCovered`) when `X` is separated and admits a point
`y ∈ X(B)` whose images under morphisms `B ⟶ ι c` exhaust `X(ι c)` for all `c : C`.

The main theorem (`CommAlgCat.exists_quotient_tensor_iso_pointFiberPower`) shows that for any
separated `X`, `y ∈ X(T)`, and finite `α`, the `α`-fold fibre power `CommAlgCat.pointFiberPower y α`
is corepresented by a quotient of `⨂[R] _ : α, T`, hence is corepresentable and affinely covered.

Adapted and generalized from `New.Variety.IsSeparatedFunctor`, `New.Variety.IsAffinelyCovered`
(`src/Lib/General/Geometry/EtaleCharts.lean`), `New.Variety.isAffinelyCovered_reprBy`, and
`New.Variety.isAffinelyCovered_cech` (`src/Lib/PadicComparison/Descent/TestCovers.lean`) in
`grh-lean` (https://github.com/lsernau/grh-lean, commit
`cf8d57980d503952316f62ee86a46790e7d60e8c`; Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open CategoryTheory Opposite
open scoped TensorProduct
universe u v w w₁ w₂

namespace CommAlgCat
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
instance IsSeparatedFunctor.ulift {X : CommAlgCat.{u} R ⥤ Type v} [IsSeparatedFunctor X] :
    IsSeparatedFunctor (X ⋙ CategoryTheory.uliftFunctor.{w, v}) where
  exists_ideal B x y :=
    let ⟨J, hJ⟩ := IsSeparatedFunctor.exists_ideal (X := X) B x.down y.down
    ⟨J, fun B' φ ↦ ULift.up_inj.trans (hJ B' φ)⟩

/-- Corepresentable functors on `CommAlgCat R` are separated. -/
instance IsSeparatedFunctor.coyoneda (T : CommAlgCat.{u} R) :
    IsSeparatedFunctor (coyoneda.obj (op T)) where
  exists_ideal _ x y := ⟨⨆ a : T, Ideal.span {x.hom a - y.hom a}, fun _ _ ↦ by
    simp [iSup_le_iff, sub_eq_zero, ConcreteCategory.hom_ext_iff]⟩

/-- Every subfunctor of a separated functor is separated. -/
instance IsSeparatedFunctor.subfunctor {X : CommAlgCat.{u} R ⥤ Type v} [IsSeparatedFunctor X]
    (U : Subfunctor X) : IsSeparatedFunctor U.toFunctor :=
  IsSeparatedFunctor.of_app_injective U.ι fun _ ↦ Subtype.val_injective

/-- The `α`-fold fibre power over `X` of `y ∈ X(T)`: tuples `s : α → (T ⟶ B)` whose images
`X.map (s i) y` in `X(B)` all coincide. -/
@[expose] def pointFiberPower {X : CommAlgCat.{u} R ⥤ Type v} {T : CommAlgCat.{u} R}
    (y : X.obj T) (α : Type w) : CommAlgCat.{u} R ⥤ Type (max w u) where
  obj B := { s : α → (T ⟶ B) // ∀ i j : α, X.map (s i) y = X.map (s j) y }
  map φ := TypeCat.ofHom fun s ↦ ⟨fun i ↦ s.val i ≫ φ, fun i j ↦ by
    simp only [Functor.map_comp_apply, s.property i j]⟩

/-- The `α`-fold fibre power of an affine point is separated. -/
instance IsSeparatedFunctor.pointFiberPower {X : CommAlgCat.{u} R ⥤ Type v}
    {T : CommAlgCat.{u} R} (y : X.obj T) (α : Type w) :
    IsSeparatedFunctor (CommAlgCat.pointFiberPower y α) where
  exists_ideal _ s s' :=
    ⟨⨆ (i : α) (a : T), Ideal.span {(s.val i).hom a - (s'.val i).hom a}, fun _ _ ↦ by
      simp [CommAlgCat.pointFiberPower, Subtype.ext_iff, funext_iff, iSup_le_iff,
        sub_eq_zero, ConcreteCategory.hom_ext_iff]; rfl⟩

/-- For a separated functor `X`, `y ∈ X(T)`, and finite `α`, `pointFiberPower y α` is corepresented
by a quotient of `⨂[R] _ : α, T` by the ideal cutting out pairwise agreement of `y`. -/
theorem exists_quotient_tensor_iso_pointFiberPower {X : CommAlgCat.{u} R ⥤ Type v}
    [IsSeparatedFunctor X] {T : CommAlgCat.{u} R} (y : X.obj T) (α : Type u) [Finite α] :
    ∃ I : Ideal (⨂[R] _ : α, T),
      Nonempty (coyoneda.obj (op (of R ((⨂[R] _ : α, T) ⧸ I))) ≅ pointFiberPower y α) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let P := of R (⨂[R] _ : α, T)
  let e : α → (T ⟶ P) := fun i ↦ ofHom (PiTensorProduct.singleAlgHom (R := R) (A := fun _ ↦ T) i)
  choose J hJ using fun i j : α ↦ IsSeparatedFunctor.exists_ideal (X := X) P
    (X.map (e i) y) (X.map (e j) y)
  let I : Ideal P := ⨆ p : α × α, J p.fst p.snd
  let π : P ⟶ of R (P ⧸ I) := quotientMk I
  refine ⟨I, ⟨NatIso.ofComponents (fun B ↦ Equiv.toIso
    { toFun ψ := ⟨fun i ↦ e i ≫ π ≫ ψ, fun i j ↦ by
        rw [Functor.map_comp_apply (f := e i), Functor.map_comp_apply (f := e j)]
        exact (hJ i j B (π ≫ ψ)).mpr
          ((le_iSup (fun p : α × α ↦ J p.fst p.snd) (i, j)).trans fun a ha ↦ by
            simp only [RingHom.mem_ker, π, hom_comp, AlgHom.comp_apply, hom_quotientMk,
              Ideal.Quotient.mkₐ_eq_mk, (Ideal.Quotient.eq_zero_iff_mem (I := I)).mpr ha,
              map_zero])⟩
      invFun s :=
        let σ : P ⟶ B := ofHom (PiTensorProduct.productMap fun i ↦ (s.val i).hom)
        have h_ker : I ≤ RingHom.ker σ.hom := iSup_le fun ⟨i, j⟩ ↦ (hJ i j B σ).mp (by
          simp only [← Functor.map_comp_apply]
          have hσ (k : α) : e k ≫ σ = s.val k :=
            hom_ext (PiTensorProduct.productMap_comp_singleAlgHom (fun l ↦ (s.val l).hom) k)
          rw [hσ i, hσ j, s.property i j])
        ofHom (Ideal.Quotient.liftₐ I σ.hom h_ker)
      left_inv ψ := by
        apply hom_ext; apply Ideal.Quotient.algHom_ext R; apply PiTensorProduct.algHom_ext
        intro i; ext a; simp [π, e]; rfl
      right_inv s := Subtype.ext (funext fun i ↦ hom_ext (AlgHom.ext fun a ↦ by
        simp only [π, e, hom_comp, AlgHom.comp_apply, hom_quotientMk, hom_ofHom]
        exact PiTensorProduct.productMap_singleAlgHom (fun l ↦ (s.val l).hom) i a)) })
    (fun φ ↦ by ext ψ; exact Subtype.ext (funext fun i ↦ by simp [pointFiberPower]))⟩⟩

/-- Every finite fibre power of an affine point in a separated functor is corepresentable. -/
theorem isCorepresentable_pointFiberPower {X : CommAlgCat.{u} R ⥤ Type v}
    [IsSeparatedFunctor X] {T : CommAlgCat.{u} R} (y : X.obj T) (α : Type u) [Finite α] :
    (pointFiberPower y α).IsCorepresentable :=
  let ⟨I, ⟨e⟩⟩ := exists_quotient_tensor_iso_pointFiberPower y α
  ⟨⟨of R ((⨂[R] _ : α, T) ⧸ I), ⟨Functor.corepresentableByEquiv.symm e⟩⟩⟩

/-- A functor `X : CommAlgCat R ⥤ Type v` is affinely covered relative to `ι : C ⥤ CommAlgCat R`
when `X` is separated and admits a point `y ∈ X(B)` covering `X(ι c)` for every `c : C`. -/
def IsAffinelyCovered {C : Type w₁} [Category.{w₂} C] (ι : C ⥤ CommAlgCat.{u} R)
    (X : CommAlgCat.{u} R ⥤ Type v) : Prop :=
  IsSeparatedFunctor X ∧ ∃ (B : CommAlgCat.{u} R) (y : X.obj B),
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
theorem IsAffinelyCovered.ulift {C : Type w₁} [Category.{w₂} C] {ι : C ⥤ CommAlgCat.{u} R}
    {X : CommAlgCat.{u} R ⥤ Type v} (hX : IsAffinelyCovered ι X) :
    IsAffinelyCovered ι (X ⋙ CategoryTheory.uliftFunctor.{w, v}) :=
  let ⟨_, B, y, hy⟩ := hX
  ⟨inferInstance, B, ULift.up y, fun c x ↦
    let ⟨φ, hφ⟩ := hy c x.down; ⟨φ, ULift.ext hφ⟩⟩

/-- Every corepresentable functor on `CommAlgCat R` is affinely covered relative to any `ι`. -/
theorem isAffinelyCovered_coyoneda {C : Type w₁} [Category.{w₂} C] (ι : C ⥤ CommAlgCat.{u} R)
    (T : CommAlgCat.{u} R) : IsAffinelyCovered ι (coyoneda.obj (op T)) :=
  ⟨inferInstance, T, 𝟙 T, fun _ φ ↦ ⟨φ, Category.id_comp φ⟩⟩

/-- Every finite fibre power of an affine point in a separated functor is affinely covered. -/
theorem isAffinelyCovered_pointFiberPower {C : Type w₁} [Category.{w₂} C]
    (ι : C ⥤ CommAlgCat.{u} R) {X : CommAlgCat.{u} R ⥤ Type v} [IsSeparatedFunctor X]
    {T : CommAlgCat.{u} R} (y : X.obj T) (α : Type u) [Finite α] :
    IsAffinelyCovered ι (pointFiberPower y α) :=
  let ⟨_, ⟨e⟩⟩ := exists_quotient_tensor_iso_pointFiberPower y α
  (isAffinelyCovered_coyoneda ι _).of_iso e

end CommAlgCat
