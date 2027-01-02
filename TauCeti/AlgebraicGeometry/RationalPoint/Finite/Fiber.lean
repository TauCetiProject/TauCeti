/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.AlgebraicGeometry.Fibers.Finite
import TauCeti.AlgebraicGeometry.Morphisms.Integral.Connected
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.RationalPoint.Finite.Affine
import TauCeti.CategoryTheory.Comma.Over

/-!
# Finite fibres of field-valued points

Let `f : X ⟶ Y` be a quasi-compact, locally quasi-finite morphism of schemes, for instance a finite
one, and `Ω` a field. Only finitely many `Ω`-valued points of `X` lie above a given `Ω`-valued point
of `Y`: they are the rational points of the fibre, which is a finite scheme over `Ω`. For a finite
homomorphism of group schemes this says that its kernel has finitely many `Ω`-valued points.

## Main results

* `AlgebraicGeometry.Scheme.Hom.finite_comp_eq`: a quasi-compact, locally quasi-finite morphism has
  finitely many `Ω`-valued points above each `Ω`-valued point of the target.
* `AlgebraicGeometry.Scheme.Hom.finite_comp_eq_comp`: more generally, such a morphism has finitely
  many lifts of a morphism that factors through a totally disconnected scheme, for instance a
  constant one, if the source of the lifted morphism is reduced with finitely many connected
  components.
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

/-- **A constant morphism from a reduced scheme with finitely many connected components has finitely
many lifts along a quasi-compact, locally quasi-finite morphism.** Let `f : X ⟶ Y` be such a
morphism, `s : S ⟶ Y` with `S` totally disconnected, for instance the spectrum of a field, and
`φ : T ⟶ S` with `T` reduced and with finitely many connected components. Then there are finitely
many `v : T ⟶ X` with `v ≫ f = φ ≫ s`. -/
theorem AlgebraicGeometry.Scheme.Hom.finite_comp_eq_comp {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyQuasiFinite f] [QuasiCompact f] {S : Scheme.{u}} [TotallyDisconnectedSpace S]
    (s : S ⟶ Y) {T : Scheme.{u}} [IsReduced T] [Finite (ConnectedComponents T)] (φ : T ⟶ S) :
    Finite {v : T ⟶ X // v ≫ f = φ ≫ s} := by
  -- restrict to the residue field at one point of each connected component
  choose t ht using ConnectedComponents.surjective_coe (X := T)
  let q (c : ConnectedComponents T) : Spec (.of (T.residueField (t c))) ⟶ T :=
    T.fromSpecResidueField (t c)
  have (c : ConnectedComponents T) := f.finite_comp_eq (q c ≫ φ ≫ s)
  let F (v : {v : T ⟶ X // v ≫ f = φ ≫ s}) (c : ConnectedComponents T) :
      {x : Spec (.of (T.residueField (t c))) ⟶ X // x ≫ f = q c ≫ φ ≫ s} :=
    ⟨q c ≫ v.val, by rw [Category.assoc, v.property]⟩
  refine Finite.of_injective F fun v w h ↦ Subtype.ext ?_
  -- lifts are morphisms into `X ×[Y] S`, which is locally quasi-finite over `S`, so its fibre
  -- product with itself over `S` is totally disconnected
  have := (pullback.fst (pullback.snd f s) (pullback.snd f s) ≫
    pullback.snd f s).totallyDisconnectedSpace_of_locallyQuasiFinite
  have hvw : pullback.lift v.val φ v.property = pullback.lift w.val φ w.property :=
    TauCeti.AlgebraicGeometry.ext_of_isReduced_of_totallyDisconnectedSpace_pullback
      (pullback.snd f s) (by simp) q
      (fun x ↦ ⟨x, IsLocalRing.closedPoint (T.residueField (t x)),
        ConnectedComponents.coe_eq_coe'.mp <|
          (congrArg _ (T.fromSpecResidueField_apply _ _)).trans (ht x)⟩)
      fun c ↦ by ext1 <;> simp [show q c ≫ v.val = q c ≫ w.val from congr(($h c).val)]
  simpa using congr($hvw ≫ pullback.fst f s)

/-- A quasi-compact, locally quasi-finite morphism of schemes over a field has finitely many
rational lifts of a fixed rational point. -/
instance CategoryTheory.Over.Hom.finite_rationalFiber {k : Type u} [Field k]
    {C T : Over (Spec (.of k))} (p : C ⟶ T) [LocallyQuasiFinite p.left] [QuasiCompact p.left]
    (q : 𝟙_ (Over (Spec (.of k))) ⟶ T) :
    Finite {c : 𝟙_ (Over (Spec (.of k))) ⟶ C // c ≫ p = q} :=
  -- as above, the underlying scheme of the unit of the slice is `Spec k` by definition
  (p.liftEquiv q).finite_iff.mpr (p.left.finite_comp_eq q.left)
