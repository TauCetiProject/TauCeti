/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Limits.FieldExtension.TensorSquare
public import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
public import TauCeti.CategoryTheory.Category.Basic
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.DescentDatum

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

private noncomputable abbrev actionSource {X : Over (Spec (.of L))}
    (E : FiniteSubextension K L) := pullback (tensorSquareSpecSnd E) X.hom

private theorem actionSource_condition {X : Over (Spec (.of L))}
    (E : FiniteSubextension K L) :
    (pullback.fst (tensorSquareSpecSnd E) X.hom ≫ tensorSquareSpecFst E) ≫
      Spec.algebraMap K L =
        pullback.snd (tensorSquareSpecSnd E) X.hom ≫ X.hom ≫
          Spec.algebraMap K L := by
  apply Category.comp_eq_of_comp_eq_comp (Spec.algebraMap_comp_algebraMap K E.val L)
  rw [Category.assoc, (isPullback_tensorSquareSpecFst_tensorSquareSpecSnd E).w, ← Category.assoc,
    pullback.condition, Category.assoc]

private noncomputable def toActionSpace (X : Over (Spec (.of L)))
    (E : FiniteSubextension K L) :
    actionSource (X := X) E ⟶
      pullback (Spec.algebraMap K L)
        (X.hom ≫ Spec.algebraMap K L) :=
  pullback.lift (pullback.fst _ _ ≫ tensorSquareSpecFst E) (pullback.snd _ _)
    (actionSource_condition E)

private theorem lift_toActionSpace {X : Over (Spec (.of L))} {E : FiniteSubextension K L}
    {Z : Scheme.{u}} {q : Z ⟶ Spec (.of (L ⊗[E.val] L))} {c : Z ⟶ Spec (.of L)}
    {x : Z ⟶ X.left} (hc : q ≫ tensorSquareSpecFst E = c)
    (hx : q ≫ tensorSquareSpecSnd E = x ≫ X.hom)
    (h : c ≫ Spec.algebraMap K L = x ≫ X.hom ≫ Spec.algebraMap K L) :
    pullback.lift q x hx ≫ toActionSpace X E = pullback.lift c x h := by
  apply pullback.hom_ext
  · simp only [toActionSpace, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, hc]
  · simp only [toActionSpace, Category.assoc, pullback.lift_snd]

private theorem toActionSpace_diagonal (X : Over (Spec (.of L)))
    (E : FiniteSubextension K L) :
    let δ : Spec (.of L) ⟶ Spec (.of (L ⊗[E.val] L)) :=
      (tensorDiagonalSpecCone K L).π.app (op E)
    let p : Spec (.of L) ⟶ Spec (.of K) := Spec.algebraMap K L
    pullback.fst (pullback.fst (tensorSquareSpecSnd E) X.hom) δ ≫ toActionSpace X E =
      pullback.fst (pullback.fst (tensorSquareSpecSnd E) X.hom) δ ≫
        pullback.snd (tensorSquareSpecSnd E) X.hom ≫
        pullback.lift X.hom (𝟙 X.left) (by simp : X.hom ≫ p = 𝟙 X.left ≫ X.hom ≫ p) := by
  let d : Spec (.of L) ⟶ Spec (.of (L ⊗[E.val] L)) := (tensorDiagonalSpecCone K L).π.app (op E)
  let k := pullback.fst (tensorSquareSpecSnd E) X.hom
  -- Use the same typed cone leg on both sides of the diagonal comparison.
  change pullback.fst k d ≫ toActionSpace X E = _
  apply pullback.hom_ext
  · simp only [toActionSpace, Category.assoc, pullback.lift_fst]
    -- Make the legs of the pullback along the diagonal explicit.
    change pullback.fst k d ≫ k ≫ tensorSquareSpecFst E =
      pullback.fst k d ≫ pullback.snd (tensorSquareSpecSnd E) X.hom ≫ X.hom
    rw [pullback.condition_assoc (f := k) (g := d),
      ← pullback.condition (f := tensorSquareSpecSnd E) (g := X.hom)]
    -- The two composites through the diagonal reduce by its section identities.
    change pullback.snd k d ≫ d ≫ tensorSquareSpecFst E =
      pullback.fst k d ≫ k ≫ tensorSquareSpecSnd E
    rw [pullback.condition_assoc (f := k) (g := d)]
    simp only [d, tensorDiagonalSpecCone_π_fst, tensorDiagonalSpecCone_π_snd]
  · simp only [toActionSpace, Category.assoc, pullback.lift_snd, Category.comp_id, k, d]

private theorem action_invariant_of_pullback_map_eq
    {X : Over (Spec (.of L))} (D : DescentDatum (Spec.algebraMap K L) X)
    {Y : Scheme.{u}} {E F : FiniteSubextension K L} (g : Y ⟶ Spec (.of E.val))
    (a : X.left ⟶ Y) (t : op F ⟶ op E)
    (u v : Over.mk (pullback.fst (tensorSquareSpecSnd E) X.hom) ⟶
      Over.mk (pullback.fst (tensorSquareSpecSnd E ≫ Spec.algebraMap E.val L) g))
    (hu : u.left ≫ pullback.snd (tensorSquareSpecSnd E ≫ Spec.algebraMap E.val L) g =
      toActionSpace X E ≫ D.act ≫ a)
    (hv : v.left ≫ pullback.snd (tensorSquareSpecSnd E ≫ Spec.algebraMap E.val L) g =
      pullback.snd (tensorSquareSpecSnd E) X.hom ≫ a)
    (ht : (Over.pullback ((tensorSquareSpecDiagram K L).map t)).map u =
      (Over.pullback ((tensorSquareSpecDiagram K L).map t)).map v)
    {Z : Scheme.{u}} (c : Z ⟶ Spec (.of L)) (x : Z ⟶ X.left)
    (hx : c ≫ Spec.algebraMap F.val L = x ≫ X.hom ≫ Spec.algebraMap F.val L) :
    pullback.lift c x (Category.comp_eq_of_comp_eq_comp
      (Spec.algebraMap_comp_algebraMap K F.val L) hx) ≫ D.act ≫ a = x ≫ a := by
  have hcx : c ≫ Spec.algebraMap F.val L = (x ≫ X.hom) ≫ Spec.algebraMap F.val L :=
    hx.trans (Category.assoc _ _ _).symm
  let q := (isPullback_tensorSquareSpecFst_tensorSquareSpecSnd F).lift c (x ≫ X.hom) hcx
  let m : Spec (.of (L ⊗[F.val] L)) ⟶ Spec (.of (L ⊗[E.val] L)) :=
    (tensorSquareSpecDiagram K L).map t
  let q' := q ≫ m
  have hfst : q' ≫ tensorSquareSpecFst E = c := by
    simpa only [q', m, Category.assoc, tensorSquareSpecDiagram_map_fst] using
      (isPullback_tensorSquareSpecFst_tensorSquareSpecSnd F).lift_fst c (x ≫ X.hom) hcx
  have hsnd : q' ≫ tensorSquareSpecSnd E = x ≫ X.hom := by
    simpa only [q', m, Category.assoc, tensorSquareSpecDiagram_map_snd] using
      (isPullback_tensorSquareSpecFst_tensorSquareSpecSnd F).lift_snd c (x ≫ X.hom) hcx
  let a₀ := pullback.fst (tensorSquareSpecSnd E) X.hom
  let b₀ := pullback.snd (tensorSquareSpecSnd E ≫ Spec.algebraMap E.val L) g
  have hu' : u.left ≫ b₀ = toActionSpace X E ≫ D.act ≫ a := hu
  have hv' : v.left ≫ b₀ = pullback.snd (tensorSquareSpecSnd E) X.hom ≫ a := hv
  let r : Z ⟶ actionSource (X := X) E := pullback.lift q' x hsnd
  let r' : Z ⟶ pullback a₀ m := pullback.lift r q (pullback.lift_fst _ _ hsnd)
  have h : pullback.fst a₀ m ≫ u.left = pullback.fst a₀ m ≫ v.left :=
    (Over.pullback_map_eq_map_iff _ u v).mp ht
  have hr : r ≫ toActionSpace X E = pullback.lift c x
      (Category.comp_eq_of_comp_eq_comp (Spec.algebraMap_comp_algebraMap K F.val L) hx) :=
    lift_toActionSpace hfst hsnd _
  have h' := congrArg (fun z ↦ r' ≫ z ≫ b₀) h
  simp only [r', Category.assoc, pullback.lift_fst_assoc, hu', hv'] at h'
  simpa only [← Category.assoc, hr, r, pullback.lift_snd] using h'

variable [Algebra.IsAlgebraic K L]

/-- A map `a` to a locally finite-type target is invariant under the descent action restricted
to a sufficiently large finite intermediate field. -/
theorem exists_finiteSubextension_action_invariant
    {X : Over (Spec (.of L))} [QuasiCompact X.hom]
    (D : DescentDatum (Spec.algebraMap K L) X)
    {Y : Scheme.{u}} (E : FiniteSubextension K L) (g : Y ⟶ Spec (.of E.val))
    [LocallyOfFiniteType g] (a : X.left ⟶ Y)
    (ha : a ≫ g = X.hom ≫ Spec.algebraMap E.val L) :
    ∃ (F : FiniteSubextension K L) (_ : E ≤ F),
      ∀ {Z : Scheme.{u}} (c : Z ⟶ Spec (.of L)) (x : Z ⟶ X.left)
        (h : c ≫ Spec.algebraMap F.val L = x ≫ X.hom ≫ Spec.algebraMap F.val L),
        pullback.lift c x (Category.comp_eq_of_comp_eq_comp
          (Spec.algebraMap_comp_algebraMap K F.val L) h) ≫ D.act ≫ a = x ≫ a := by
  let I := (FiniteSubextension K L)ᵒᵖ
  let diagram : I ⥤ Scheme.{u} := tensorSquareSpecDiagram K L
  have (i : I) : CompactSpace (diagram.obj i) :=
    inferInstanceAs (CompactSpace ((tensorSquareSpecDiagram K L).obj i))
  let A : Over (diagram.obj (op E)) :=
    Over.mk (pullback.fst (tensorSquareSpecSnd E) X.hom)
  let B : Over (diagram.obj (op E)) :=
    Over.mk (pullback.fst (tensorSquareSpecSnd E ≫ Spec.algebraMap E.val L) g)
  let u : A ⟶ B := Over.homMk (pullback.lift (pullback.fst _ _)
    (toActionSpace X E ≫ D.act ≫ a) (by
      rw [Category.assoc, Category.assoc, ha, D.act_hom_assoc]
      simp [toActionSpace, (isPullback_tensorSquareSpecFst_tensorSquareSpecSnd E).w]))
    (pullback.lift_fst _ _ _)
  let v : A ⟶ B := Over.homMk (pullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ a) (by rw [Category.assoc, ha, ← pullback.condition_assoc]))
    (pullback.lift_fst _ _ _)
  have : QuasiCompact A.hom :=
    inferInstanceAs (QuasiCompact (pullback.fst (tensorSquareSpecSnd E) X.hom))
  have : LocallyOfFiniteType B.hom := inferInstanceAs
    (LocallyOfFiniteType (pullback.fst (tensorSquareSpecSnd E ≫ Spec.algebraMap E.val L) g))
  let δ : Spec (.of L) ⟶ Spec (.of (L ⊗[E.val] L)) :=
    (tensorDiagonalSpecCone K L).π.app (op E)
  let a₀ := pullback.fst (tensorSquareSpecSnd E) X.hom
  let b₀ := pullback.snd (tensorSquareSpecSnd E ≫ Spec.algebraMap E.val L) g
  have hu : u.left ≫ b₀ = toActionSpace X E ≫ D.act ≫ a := pullback.lift_snd _ _ _
  have hv : v.left ≫ b₀ = pullback.snd (tensorSquareSpecSnd E) X.hom ≫ a :=
    pullback.lift_snd _ _ _
  have hδ : (Over.pullback δ).map u = (Over.pullback δ).map v := by
    apply (Over.pullback_map_eq_map_iff δ u v).mpr
    refine pullback.hom_ext ?_ ?_
    -- The first projection is the structure morphism of the target over-object.
    · change (pullback.fst A.hom δ ≫ u.left) ≫ B.hom =
        (pullback.fst A.hom δ ≫ v.left) ≫ B.hom
      rw [Category.assoc, Category.assoc, Over.w u, Over.w v]
    -- The other projection is the component of the two maps into the finite model.
    · change (pullback.fst a₀ δ ≫ u.left) ≫ b₀ = (pullback.fst a₀ δ ≫ v.left) ≫ b₀
      rw [Category.assoc, Category.assoc, hu, hv]
      rw [← Category.assoc (pullback.fst a₀ δ) (toActionSpace X E)]
      rw [toActionSpace_diagonal X E, Category.assoc, Category.assoc, D.lift_act_assoc]
  obtain ⟨j, t, ht⟩ := (isLimitTensorDiagonalSpecCone K L).exists_overPullback_map_eq_map
    u v hδ
  exact ⟨j.unop, leOfHom t.unop, fun c x hx ↦ action_invariant_of_pullback_map_eq D g a t
    u v hu hv ht c x hx⟩

end AlgebraicGeometry
