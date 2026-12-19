/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Limits.FieldExtension.Diagonal
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.DescentDatum
import TauCeti.AlgebraicGeometry.Limits.Finite.Presentation
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import TauCeti.CategoryTheory.Comma.Over.Pullback

/-!
# Finite-stage invariance for descent actions

An action of the descent datum over an algebraic extension restricts to
the identity on the tensor diagonal. If the scheme has a finitely
presented model at a finite stage, equality of maps to this model holds
at a larger finite stage, by the limit theorem for morphisms.
-/

public section

open CategoryTheory Limits Opposite TensorProduct TauCeti
open TauCeti.IntermediateField

namespace AlgebraicGeometry

universe u

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

private theorem compatibleOverBase {Z : Scheme.{u}} {c d : Z ⟶ Spec (.of L)}
    {E : FiniteSubextension K L} (h : c ≫ Spec.algebraMap E.val L = d ≫ Spec.algebraMap E.val L) :
    c ≫ Spec.algebraMap K L =
      d ≫ Spec.algebraMap K L := by
  rw [← Spec.algebraMap_comp_algebraMap K E.val L, ← Category.assoc, ← Category.assoc, h]

private noncomputable abbrev actionSource {X : Over (Spec (.of L))}
    (E : FiniteSubextension K L) := pullback (tensorDiagonalSpecSnd E) X.hom

private theorem actionSource_condition {X : Over (Spec (.of L))}
    (E : FiniteSubextension K L) :
    (pullback.fst (tensorDiagonalSpecSnd E) X.hom ≫ tensorDiagonalSpecFst E) ≫
      Spec.algebraMap K L =
        pullback.snd (tensorDiagonalSpecSnd E) X.hom ≫ X.hom ≫
          Spec.algebraMap K L := by
  rw [← Category.assoc (pullback.snd _ _) X.hom]
  apply compatibleOverBase (E := E)
  rw [Category.assoc, (isPullback_tensorDiagonalSpec E).w, ← Category.assoc,
    pullback.condition]

private noncomputable def toActionSpace (X : Over (Spec (.of L)))
    (E : FiniteSubextension K L) :
    actionSource (X := X) E ⟶
      pullback (Spec.algebraMap K L)
        (X.hom ≫ Spec.algebraMap K L) :=
  pullback.lift (pullback.fst _ _ ≫ tensorDiagonalSpecFst E) (pullback.snd _ _)
    (actionSource_condition E)

private theorem toActionSpace_diagonal (X : Over (Spec (.of L)))
    (E : FiniteSubextension K L) :
    let δ : Spec (.of L) ⟶ Spec (.of (L ⊗[E.val] L)) :=
      (tensorDiagonalSpecCone K L).π.app (op E)
    let p : Spec (.of L) ⟶ Spec (.of K) := Spec.algebraMap K L
    pullback.fst (pullback.fst (tensorDiagonalSpecSnd E) X.hom) δ ≫ toActionSpace X E =
      pullback.fst (pullback.fst (tensorDiagonalSpecSnd E) X.hom) δ ≫
        pullback.snd (tensorDiagonalSpecSnd E) X.hom ≫
        pullback.lift X.hom (𝟙 X.left) (by simp : X.hom ≫ p = 𝟙 X.left ≫ X.hom ≫ p) := by
  let d : Spec (.of L) ⟶ Spec (.of (L ⊗[E.val] L)) := (tensorDiagonalSpecCone K L).π.app (op E)
  let k := pullback.fst (tensorDiagonalSpecSnd E) X.hom
  -- Use the same typed cone leg on both sides of the diagonal comparison.
  change pullback.fst k d ≫ toActionSpace X E = _
  apply pullback.hom_ext
  · simp only [toActionSpace, Category.assoc, pullback.lift_fst]
    change pullback.fst k d ≫ k ≫ tensorDiagonalSpecFst E =
      pullback.fst k d ≫ pullback.snd (tensorDiagonalSpecSnd E) X.hom ≫ X.hom
    have h₁ : d ≫ tensorDiagonalSpecFst E = 𝟙 _ := tensorDiagonalSpecCone_π_fst E
    have h₂ : d ≫ tensorDiagonalSpecSnd E = 𝟙 _ := tensorDiagonalSpecCone_π_snd E
    rw [pullback.condition_assoc (f := k) (g := d),
      ← pullback.condition (f := tensorDiagonalSpecSnd E) (g := X.hom)]
    change pullback.snd k d ≫ d ≫ tensorDiagonalSpecFst E =
      pullback.fst k d ≫ k ≫ tensorDiagonalSpecSnd E
    rw [pullback.condition_assoc (f := k) (g := d), h₁, h₂]
  · simp only [toActionSpace, Category.assoc, pullback.lift_snd, Category.comp_id]
    rfl

variable [Algebra.IsAlgebraic K L]

/-- The action on a finitely presented model is constant on fibres over a sufficiently large
finite intermediate field. The scheme over the extension need only be quasi-compact. -/
theorem exists_finiteSubextension_action_invariant
    {X : Over (Spec (.of L))} [QuasiCompact X.hom]
    (D : DescentDatum (Spec.algebraMap K L) X)
    {Y : Scheme.{u}} (E : FiniteSubextension K L) (g : Y ⟶ Spec (.of E.val))
    [LocallyOfFiniteType g] (a : X.left ⟶ Y)
    (ha : a ≫ g = X.hom ≫ Spec.algebraMap E.val L) :
    ∃ (F : FiniteSubextension K L) (_ : E ≤ F),
      ∀ {Z : Scheme.{u}} (c : Z ⟶ Spec (.of L)) (x : Z ⟶ X.left)
        (h : c ≫ Spec.algebraMap F.val L = x ≫ X.hom ≫ Spec.algebraMap F.val L),
        pullback.lift c x (by
          rw [← Spec.algebraMap_comp_algebraMap K F.val L, ← Category.assoc c, h, Category.assoc,
            Category.assoc]) ≫
            D.act ≫ a = x ≫ a := by
  let I := (FiniteSubextension K L)ᵒᵖ
  let diagram : I ⥤ Scheme.{u} := (tensorDiagonalDiagram K L).op ⋙ Scheme.Spec
  have {i j : I} (t : i ⟶ j) : IsAffineHom (diagram.map t) := by
    -- The transition is a map of affine spectra.
    change IsAffineHom (Spec.map _)
    infer_instance
  have (i : I) : CompactSpace (diagram.obj i) := inferInstanceAs (CompactSpace (Spec _))
  let A : Over (diagram.obj (op E)) :=
    Over.mk (pullback.fst (tensorDiagonalSpecSnd E) X.hom)
  let B : Over (diagram.obj (op E)) :=
    Over.mk (pullback.fst (tensorDiagonalSpecSnd E ≫ Spec.algebraMap E.val L) g)
  let u : A ⟶ B := Over.homMk (pullback.lift (pullback.fst _ _)
    (toActionSpace X E ≫ D.act ≫ a) (by
      rw [Category.assoc, Category.assoc, ha, D.act_hom_assoc]
      simp [toActionSpace, (isPullback_tensorDiagonalSpec E).w]))
    (pullback.lift_fst _ _ _)
  let v : A ⟶ B := Over.homMk (pullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ a) (by rw [Category.assoc, ha, ← pullback.condition_assoc]))
    (pullback.lift_fst _ _ _)
  have : QuasiCompact A.hom :=
    inferInstanceAs (QuasiCompact (pullback.fst (tensorDiagonalSpecSnd E) X.hom))
  have : LocallyOfFiniteType B.hom := inferInstanceAs
    (LocallyOfFiniteType (pullback.fst (tensorDiagonalSpecSnd E ≫ Spec.algebraMap E.val L) g))
  let δ : Spec (.of L) ⟶ Spec (.of (L ⊗[E.val] L)) :=
    (tensorDiagonalSpecCone K L).π.app (op E)
  let a₀ := pullback.fst (tensorDiagonalSpecSnd E) X.hom
  let b₀ := pullback.snd (tensorDiagonalSpecSnd E ≫ Spec.algebraMap E.val L) g
  have hu : u.left ≫ b₀ = toActionSpace X E ≫ D.act ≫ a := pullback.lift_snd _ _ _
  have hv : v.left ≫ b₀ = pullback.snd (tensorDiagonalSpecSnd E) X.hom ≫ a :=
    pullback.lift_snd _ _ _
  have hδ : (Over.pullback δ).map u = (Over.pullback δ).map v := by
    apply (Over.pullback_map_eq_map_iff δ u v).mpr
    refine pullback.hom_ext ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (pullback.fst A.hom δ ≫ ·)
        (Over.w u)).trans ((congrArg (pullback.fst A.hom δ ≫ ·)
          (Over.w v)).symm.trans (Category.assoc _ _ _).symm))
    -- The other projection is the component of the two maps into the finite model.
    · change (pullback.fst a₀ δ ≫ u.left) ≫ b₀ = (pullback.fst a₀ δ ≫ v.left) ≫ b₀
      rw [Category.assoc, Category.assoc, hu, hv]
      rw [← Category.assoc (pullback.fst a₀ δ) (toActionSpace X E)]
      rw [toActionSpace_diagonal X E, Category.assoc, Category.assoc, D.lift_act_assoc]
  obtain ⟨j, t, ht⟩ := (isLimitTensorDiagonalSpecCone K L).exists_overPullback_map_eq_map
    u v hδ
  refine ⟨j.unop, leOfHom t.unop, ?_⟩
  intro Z c x hx
  have hcx : c ≫ Spec.algebraMap j.unop.val L = (x ≫ X.hom) ≫ Spec.algebraMap j.unop.val L :=
    hx.trans (Category.assoc _ _ _).symm
  let q := (isPullback_tensorDiagonalSpec j.unop).lift c (x ≫ X.hom) hcx
  let m : Spec (.of (L ⊗[j.unop.val] L)) ⟶ Spec (.of (L ⊗[E.val] L)) := diagram.map t
  let q' := q ≫ m
  have hfst : q' ≫ tensorDiagonalSpecFst E = c := by
    exact (Category.assoc _ _ _).trans ((congrArg (q ≫ ·)
      (tensorDiagonalSpec_map_fst (E := E) (F := j.unop) t)).trans
        ((isPullback_tensorDiagonalSpec j.unop).lift_fst _ _ _))
  have hsnd : q' ≫ tensorDiagonalSpecSnd E = x ≫ X.hom := by
    exact (Category.assoc _ _ _).trans ((congrArg (q ≫ ·)
      (tensorDiagonalSpec_map_snd (E := E) (F := j.unop) t)).trans
        ((isPullback_tensorDiagonalSpec j.unop).lift_snd _ _ _))
  let r : Z ⟶ actionSource (X := X) E := pullback.lift q' x hsnd
  let r' : Z ⟶ pullback a₀ m := pullback.lift r q (pullback.lift_fst _ _ hsnd)
  have h : pullback.fst a₀ m ≫ u.left = pullback.fst a₀ m ≫ v.left :=
    (Over.pullback_map_eq_map_iff _ u v).mp ht
  have hr : r ≫ toActionSpace X E = pullback.lift c x
      ((compatibleOverBase hcx).trans (Category.assoc _ _ _)) := by
    apply pullback.hom_ext
    · exact ((Category.assoc _ _ _).trans
        ((congrArg (r ≫ ·) (pullback.lift_fst _ _ _)).trans
          ((pullback.lift_fst_assoc _ _ _ _).trans hfst))).trans
            (pullback.lift_fst _ _ _).symm
    · rw [Category.assoc]
      exact (congrArg (r ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm)
  have h' := congrArg (fun z ↦ r' ≫ z ≫ b₀) h
  simp only [r', Category.assoc, pullback.lift_fst_assoc, hu, hv] at h'
  simpa only [← Category.assoc, hr, r, pullback.lift_snd] using h'

end AlgebraicGeometry
