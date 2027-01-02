/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.AlgebraicGeometry.Fibers.Finite
public import TauCeti.Topology.Irreducible
import TauCeti.AlgebraicGeometry.Descent.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.Finite.Affine
import TauCeti.AlgebraicGeometry.RationalPoint.Finite.AlgClosed
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Coproduct

/-!
# Finite fibres of field-valued points

Let `f : X ⟶ Y` be a quasi-compact, locally quasi-finite morphism of schemes, for instance a finite
one, and `Ω` a field. Only finitely many `Ω`-valued points of `X` lie above a given `Ω`-valued point
of `Y`: they are the rational points of the fibre, which is a finite scheme over `Ω`. For a finite
homomorphism of group schemes this says that its kernel has finitely many `Ω`-valued points. If `f`
is finite and flat, there are at most as many of them as the rank of `f` at the given point of `Y`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.finite_comp_eq`: a quasi-compact, locally quasi-finite morphism has
  finitely many `Ω`-valued points above each `Ω`-valued point of the target.
* `AlgebraicGeometry.Scheme.Hom.natCard_comp_eq_le_finrank`: for a finite flat morphism, their
  number is at most the rank.
* `AlgebraicGeometry.Scheme.Hom.finite_overHom`: a separated, quasi-compact, locally quasi-finite
  morphism also has finitely many points above each point of the target with values in a reduced
  scheme with finitely many irreducible components, for example an integral scheme.
* `CategoryTheory.Over.Hom.finite_rationalFiber`: a quasi-compact, locally quasi-finite morphism of
  schemes over a field has finitely many rational points above each rational point.
* `AlgebraicGeometry.LocallyQuasiFinite.of_finite_comp_eq`: conversely, a morphism locally of finite
  type with finitely many points above each point of the target with values in an algebraically
  closed field is locally quasi-finite.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

universe u

section Fibre

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {Ω : Type u} [Field Ω] (y : Spec (.of Ω) ⟶ Y)

/-- An `Ω`-valued point of `X` above `y : Spec Ω ⟶ Y` defines a rational point of the fibre of `f`
over `y`. The unit of the slice is by definition the identity of `Spec Ω`, so its underlying scheme
is `Spec Ω` (`Over.tensorUnit_left`). -/
private noncomputable def fibrePoint (x : {x : Spec (.of Ω) ⟶ X // x ≫ f = y}) :
    𝟙_ (Over (Spec (.of Ω))) ⟶ Over.mk (pullback.snd f y) :=
  Over.homMk (pullback.lift x.val (𝟙 _) (x.property.trans (Category.id_comp y).symm))
    (pullback.lift_snd _ _ _)

/-- An `Ω`-valued point of `X` above `y` is determined by the rational point of the fibre. -/
private theorem fibrePoint_injective : Function.Injective (fibrePoint f y) := fun a b h ↦ by
  ext1
  simpa only [fibrePoint, Over.homMk_left, pullback.lift_fst] using
    congrArg (fun s : 𝟙_ (Over (Spec (.of Ω))) ⟶ Over.mk (pullback.snd f y) ↦
      s.left ≫ pullback.fst f y) h

/-- **A quasi-compact, locally quasi-finite morphism has finitely many field-valued points in each
fibre.** For such an `f : X ⟶ Y`, a field `Ω` and `y : Spec Ω ⟶ Y`, there are finitely many
`x : Spec Ω ⟶ X` with `x ≫ f = y`. -/
theorem AlgebraicGeometry.Scheme.Hom.finite_comp_eq [LocallyQuasiFinite f] [QuasiCompact f] :
    Finite {x : Spec (.of Ω) ⟶ X // x ≫ f = y} :=
  -- the fibre over `y` is finite over `Ω`, so it has finitely many rational points
  have := (pullback.snd f y).finite_points_of_isFinite
  .of_injective _ (fibrePoint_injective f y)

/-- **The number of field-valued points in a fibre of a finite flat morphism is at most the rank.**
For a finite flat `f : X ⟶ Y`, a field `Ω` and `y : Spec Ω ⟶ Y`, at most as many
`x : Spec Ω ⟶ X` satisfy `x ≫ f = y` as the rank of `f` at the image of `y`. -/
theorem AlgebraicGeometry.Scheme.Hom.natCard_comp_eq_le_finrank [IsFinite f] [Flat f] :
    Nat.card {x : Spec (.of Ω) ⟶ X // x ≫ f = y} ≤ f.finrank (y default) := by
  let pt : Spec (.of Ω) := default
  let g := pullback.snd f y
  have : Finite ↥(pullback f y) := Finite.of_finite_univ
    ((g.finite_preimage_singleton pt).subset fun z _ ↦ Subsingleton.elim (g z) _)
  -- a rational point of the fibre `g` is determined by its underlying point
  have hinj : Function.Injective fun x ↦ (fibrePoint f y x).left pt := fun _ _ h ↦
    fibrePoint_injective f y ((TauCeti.AlgebraicGeometry.left_apply_eq_iff_eq _ _ pt).mp h)
  exact (Nat.card_le_card_of_injective (β := ↥(pullback f y)) _ hinj).trans
    ((g.natCard_le_finrank_of_field pt).trans_eq (f.finrank_pullback_snd y pt))

end Fibre

/-- **A separated, quasi-compact, locally quasi-finite morphism has, in each fibre, finitely many
points with values in a reduced scheme with finitely many irreducible components.** For such an
`f : X ⟶ Y`, such a scheme `T`, for example an integral scheme, and `y : T ⟶ Y`, there are finitely
many morphisms `T ⟶ X` over `Y`: each of them is determined by its restrictions to the generic
points of the components of `T`. -/
instance AlgebraicGeometry.Scheme.Hom.finite_overHom {X Y T : Scheme.{u}} (f : X ⟶ Y)
    [LocallyQuasiFinite f] [QuasiCompact f] [IsSeparated f] [IsReduced T]
    [Finite (irreducibleComponents T)] (y : T ⟶ Y) : Finite (Over.mk y ⟶ Over.mk f) := by
  have : Finite (genericPoints T) :=
    (genericPoints.finite (Set.toFinite (irreducibleComponents T))).to_subtype
  have (η : genericPoints T) :
      Finite {x : Spec (T.residueField η) ⟶ X // x ≫ f = T.fromSpecResidueField η ≫ y} :=
    f.finite_comp_eq (Ω := T.residueField η) (T.fromSpecResidueField η ≫ y)
  have hw (x : Over.mk y ⟶ Over.mk f) : x.left ≫ f = y := by simpa using Over.w x
  refine .of_injective (fun x (η : genericPoints T) ↦
    (⟨T.fromSpecResidueField η ≫ x.left, by rw [Category.assoc, hw]⟩ :
      {x : Spec (T.residueField η) ⟶ X // x ≫ f = T.fromSpecResidueField η ≫ y}))
    fun a b h ↦ Over.OverMorphism.ext ?_
  refine ext_of_isDominant_of_isSeparated (X := T) f ((hw a).trans (hw b).symm)
    T.fromGenericPointScheme (Sigma.hom_ext _ _ fun η ↦ ?_)
  simpa only [Scheme.ι_fromGenericPointScheme_assoc] using congrArg Subtype.val (congrFun h η)

/-- **A morphism with finite geometric fibres is locally quasi-finite.** Let `f : X ⟶ Y` be locally
of finite type. If for every algebraically closed field `Ω` and every `y : Spec Ω ⟶ Y` there are
only finitely many `x : Spec Ω ⟶ X` with `x ≫ f = y`, then `f` is locally quasi-finite. -/
theorem AlgebraicGeometry.LocallyQuasiFinite.of_finite_comp_eq {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] (h : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (y : Spec (.of Ω) ⟶ Y),
      Finite {x : Spec (.of Ω) ⟶ X // x ≫ f = y}) : LocallyQuasiFinite f := by
  refine .of_fiberToSpecResidueField f fun y ↦ ?_
  let Ω : Type u := AlgebraicClosure (Y.residueField y)
  let q : Spec (.of Ω) ⟶ Spec (Y.residueField y) :=
    Spec.map (CommRingCat.ofHom (algebraMap (Y.residueField y) Ω))
  let r := pullback.snd (f.fiberToSpecResidueField y) q
  have hfiber : IsPullback (f.fiberι y) (f.fiberToSpecResidueField y) f
    (Y.fromSpecResidueField y) := .of_hasPullback _ _
  have H := (IsPullback.of_hasPullback (f.fiberToSpecResidueField y) q).paste_horiz hfiber
  have : LocallyOfFiniteType (f.fiberToSpecResidueField y) :=
    MorphismProperty.of_isPullback hfiber ‹_›
  have := h Ω (q ≫ Y.fromSpecResidueField y)
  -- the rational points of the geometric fibre are the points of `X` above the geometric point
  let F (x : 𝟙_ (Over (Spec (.of Ω))) ⟶ Over.mk r) :
      {x : Spec (.of Ω) ⟶ X // x ≫ f = q ≫ Y.fromSpecResidueField y} :=
    ⟨x.left ≫ pullback.fst _ _ ≫ f.fiberι y, by
      have hx : x.left ≫ r = 𝟙 _ := by simpa using Over.w x
      rw [Category.assoc, H.w, reassoc_of% hx]⟩
  have : Finite (𝟙_ (Over (Spec (.of Ω))) ⟶ Over.mk r) :=
    .of_injective F fun a b hab ↦ Over.OverMorphism.ext
      (H.hom_ext (congrArg Subtype.val hab) (by simpa using (Over.w a).trans (Over.w b).symm))
  have : IsFinite r := r.isFinite_of_finite_points
  exact .of_isPullback_of_surjective (.of_hasPullback (f.fiberToSpecResidueField y) q)

/-- A quasi-compact, locally quasi-finite morphism of schemes over a field has finitely many
rational lifts of a fixed rational point. -/
instance CategoryTheory.Over.Hom.finite_rationalFiber {k : Type u} [Field k]
    {C T : Over (Spec (.of k))} (p : C ⟶ T) [LocallyQuasiFinite p.left] [QuasiCompact p.left]
    (q : 𝟙_ (Over (Spec (.of k))) ⟶ T) :
    Finite {c : 𝟙_ (Over (Spec (.of k))) ⟶ C // c ≫ p = q} := by
  have := p.left.finite_comp_eq q.left
  -- as above, the underlying scheme of the unit of the slice is `Spec k` by definition
  let F (c : {c : 𝟙_ (Over (Spec (.of k))) ⟶ C // c ≫ p = q}) :
      {x : Spec (.of k) ⟶ C.left // x ≫ p.left = q.left} :=
    ⟨c.val.left, (Over.comp_left _ _).symm.trans (congrArg Over.Hom.left c.property)⟩
  exact Finite.of_injective F fun a b h ↦
    Subtype.ext (Over.OverMorphism.ext (congrArg Subtype.val h))
