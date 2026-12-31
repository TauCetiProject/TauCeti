/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.AlgebraicGeometry.Fibers.Finite
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.Finite.Affine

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
* `CategoryTheory.Over.Hom.finite_rationalFiber`: the same for rational points of schemes over a
  field.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

universe u

/-- **A quasi-compact, locally quasi-finite morphism has finitely many field-valued points in each
fibre.** For such an `f : X ⟶ Y`, a field `Ω` and `y : Spec Ω ⟶ Y`, there are finitely many
`x : Spec Ω ⟶ X` with `x ≫ f = y`. -/
theorem AlgebraicGeometry.Scheme.Hom.finite_comp_eq {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyQuasiFinite f] [QuasiCompact f] {Ω : Type u} [Field Ω] (y : Spec (.of Ω) ⟶ Y) :
    Finite {x : Spec (.of Ω) ⟶ X // x ≫ f = y} := by
  -- the fibre over `y` is finite over `Ω`, so it has finitely many rational points
  have := (pullback.snd f y).finite_points_of_isFinite
  -- the unit of the slice is by definition the identity of `Spec Ω`, so its underlying scheme is
  -- `Spec Ω` (`Over.tensorUnit_left`)
  let F (x : {x : Spec (.of Ω) ⟶ X // x ≫ f = y}) :
      𝟙_ (Over (Spec (.of Ω))) ⟶ Over.mk (pullback.snd f y) :=
    Over.homMk (pullback.lift x.val (𝟙 _) (x.property.trans (Category.id_comp y).symm))
      (pullback.lift_snd _ _ _)
  refine Finite.of_injective F fun a b h ↦ Subtype.ext ?_
  simpa only [F, Over.homMk_left, pullback.lift_fst] using
    congrArg (fun s : 𝟙_ (Over (Spec (.of Ω))) ⟶ Over.mk (pullback.snd f y) ↦
      s.left ≫ pullback.fst f y) h

open TauCeti.AlgebraicGeometry in
/-- **The number of field-valued points in a fibre of a finite flat morphism is at most the rank.**
For a finite flat `f : X ⟶ Y`, a field `Ω` and `y : Spec Ω ⟶ Y`, at most as many
`x : Spec Ω ⟶ X` satisfy `x ≫ f = y` as the rank of `f` at the image of `y`. -/
theorem AlgebraicGeometry.Scheme.Hom.natCard_comp_eq_le_finrank {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsFinite f] [Flat f] {Ω : Type u} [Field Ω] (y : Spec (.of Ω) ⟶ Y) :
    Nat.card {x : Spec (.of Ω) ⟶ X // x ≫ f = y} ≤ f.finrank (y default) := by
  let pt : Spec (.of Ω) := IsLocalRing.closedPoint Ω
  rw [Subsingleton.elim default pt]
  -- send `x` to the point which it defines on the fibre `g` of `f` over `y`
  let g := pullback.snd f y
  let l (x : {x : Spec (.of Ω) ⟶ X // x ≫ f = y}) : Spec (.of Ω) ⟶ pullback f y :=
    pullback.lift x.val (𝟙 _) (x.property.trans (Category.id_comp y).symm)
  have hl (x) : l x ≫ g = 𝟙 _ := pullback.lift_snd _ _ _
  have : Finite ↥(pullback f y) := Finite.of_finite_univ
    ((g.finite_preimage_singleton pt).subset fun z _ ↦ Subsingleton.elim (g z) _)
  refine (Nat.card_le_card_of_injective (fun x ↦ l x pt) fun a b h ↦ ?_).trans
    ((g.natCard_le_finrank_of_field pt).trans_eq (f.finrank_pullback_snd y pt))
  have := isIso_residueFieldMap_of_section (hl a) pt
  have hab := hom_ext_of_isIso_residueFieldMap ((hl a).trans (hl b).symm) h
  ext1
  simpa only [l, pullback.lift_fst] using congrArg (· ≫ pullback.fst f y) hab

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
