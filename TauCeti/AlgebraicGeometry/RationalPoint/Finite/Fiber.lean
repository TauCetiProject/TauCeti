/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.AlgebraicGeometry.Fibers.Finite
public import TauCeti.Topology.Irreducible
import TauCeti.AlgebraicGeometry.RationalPoint.Finite.Affine
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Coproduct

/-!
# Finite fibres of field-valued points

Let `f : X ⟶ Y` be a quasi-compact, locally quasi-finite morphism of schemes, for instance a finite
one, and `Ω` a field. Only finitely many `Ω`-valued points of `X` lie above a given `Ω`-valued point
of `Y`: they are the rational points of the fibre, which is a finite scheme over `Ω`. For a finite
homomorphism of group schemes this says that its kernel has finitely many `Ω`-valued points.

## Main results

* `AlgebraicGeometry.Scheme.Hom.finite_comp_eq`: a quasi-compact, locally quasi-finite morphism has
  finitely many `Ω`-valued points above each `Ω`-valued point of the target.
* `AlgebraicGeometry.Scheme.Hom.finite_overHom`: if the morphism is moreover separated, the same
  holds for points with values in a reduced scheme with finitely many irreducible components, for
  example an integral scheme.
* `CategoryTheory.Over.Hom.finite_rationalFiber`: a quasi-compact, locally quasi-finite morphism of
  schemes over a field has finitely many rational points above each rational point.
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
