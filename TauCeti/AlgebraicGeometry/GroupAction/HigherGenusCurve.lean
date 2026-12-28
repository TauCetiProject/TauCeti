/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.IdentityComponent
public import TauCeti.AlgebraicGeometry.GroupScheme.Reduced
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Action
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Geometrically.Integral
import TauCeti.AlgebraicGeometry.Morphisms.UniversalHomeomorphism
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.CategoryTheory.Monoidal.Cartesian.SectionAction
import TauCeti.GroupTheory.Index.Map

/-!
# Group schemes acting on curves of genus at least two

Let `G` be a group scheme locally of finite type over an algebraically closed field `k`, acting
on a smooth proper integral curve `X` over `k` whose function field has genus at least two.
Every rational point of the identity component `G⁰` acts trivially on `X`
(`TauCeti.AlgebraicGeometry.translation_eq_refl_of_mem_identityComponentPoints`). Hence the
translation by a rational point depends only on its class in the component group, and when `G`
has finitely many connected components (for instance when `G` is of finite type), the rational
points of `G` act on `X` through finitely many automorphisms
(`TauCeti.AlgebraicGeometry.finite_range_translation`).

The argument is Rosenlicht's. The reduced identity component `(G⁰)_red` is a smooth connected
group scheme, hence geometrically integral, and every rational point of `G⁰` lifts to it because
`Spec k` is reduced. A geometrically integral group scheme acts trivially on a curve of genus at
least two (`TauCeti.AlgebraicGeometry.translation_hom_eq_id_of_two_le_genus`), and the action of
`(G⁰)_red` is the restriction of that of `G`. In Rosenlicht's finiteness theorem for automorphism
groups in genus at least two, this is applied to the stabilizer of a projective model of the curve,
whose rational points induce all automorphisms of its function field.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955), 1–11,
  §2, second lemma and proof of the theorem, pp. 3–4.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open _root_.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsIntegral X] [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  {G : Grp (Over (Spec (.of k)))} [LocallyOfFiniteType G.X.hom]
  [ModObj G.X (Over.mk (X ↘ Spec (.of k)))]

/-- **The identity component acts trivially on a curve of genus at least two** (Rosenlicht, §2).
Over an algebraically closed field, let a group scheme locally of finite type act on a smooth
proper integral curve whose function field has genus at least two. Then translation by every
rational point of the identity component of the group is the identity of the curve. No
reducedness or smoothness of the group is assumed. -/
theorem translation_eq_refl_of_mem_identityComponentPoints
    (hg : 2 ≤ TauCeti.genus k X.functionField) {p : 𝟙_ (Over (Spec (.of k))) ⟶ G.X}
    (hp : p ∈ G.identityComponentPoints) :
    translation (Over.mk (X ↘ Spec (.of k))) p = Iso.refl _ := by
  obtain ⟨q, rfl⟩ := G.mem_identityComponentPoints_iff.mp hp
  -- The reduced identity component `N` is smooth, and connected since it is homeomorphic to the
  -- identity component; with its unit section, it is geometrically integral.
  let N := GroupScheme.reduced G.identityComponent
  have : ConnectedSpace N.X.left :=
    (IsUniversalHomeomorphism.homeomorph
      (GroupScheme.reducedι G.identityComponent).hom.hom.left).connectedSpace_iff.mpr inferInstance
  have : GeometricallyConnected N.X.hom :=
    geometricallyConnected_of_section ((Over.w η[N.X]).trans Over.tensorUnit_hom)
  -- The rational point `q` of the identity component lifts along the surjection onto it.
  obtain ⟨q', hq'⟩ :=
    (GroupScheme.reducedι G.identityComponent).hom.hom.exists_point_comp_eq_of_surjective q
  let φ : N ⟶ G := GroupScheme.reducedι G.identityComponent ≫ G.identityComponentι
  replace hq' : q' ≫ φ.hom.hom = q ≫ G.identityComponentι.hom.hom := by
    rw [Grp.comp_hom_hom, ← Category.assoc, hq']
  -- Restricted to `N` along `φ`, the action is trivial on rational points.
  let := Mod.scalarRestriction φ.hom.hom (Over.mk (X ↘ Spec (.of k)))
  have h := translation_hom_eq_id_of_two_le_genus hg q'
  rw [translation_scalarRestriction, hq'] at h
  exact Iso.ext h

/-- **Translation depends only on the connected component of the point.** Over an algebraically
closed field, two rational points of a group scheme locally of finite type acting on a smooth
proper integral curve of genus at least two give the same translation when they lie in the same
coset of the rational points of the identity component. -/
theorem translation_eq_translation_of_inv_mul_mem_identityComponentPoints
    (hg : 2 ≤ TauCeti.genus k X.functionField) {p p' : 𝟙_ (Over (Spec (.of k))) ⟶ G.X}
    (h : p⁻¹ * p' ∈ G.identityComponentPoints) :
    translation (Over.mk (X ↘ Spec (.of k))) p = translation (Over.mk (X ↘ Spec (.of k))) p' := by
  rw [← mul_inv_cancel_left p p', translation_mul,
    translation_eq_refl_of_mem_identityComponentPoints hg h, Iso.refl_trans]

/-- **A group scheme with finitely many components acts on a curve of genus at least two through
finitely many automorphisms** (Rosenlicht, §2). Over an algebraically closed field, let a group
scheme locally of finite type with finitely many connected components, for instance one of finite
type, act on a smooth proper integral curve whose function field has genus at least two. Then
the translations of the curve by the rational points of the group form a finite set. -/
theorem finite_range_translation [Finite (ConnectedComponents G.X.left)]
    (hg : 2 ≤ TauCeti.genus k X.functionField) :
    (Set.range (translation (G := G.X) (Over.mk (X ↘ Spec (.of k))))).Finite := by
  -- Translation is a homomorphism to `Aut X` whose kernel contains the identity-component points.
  let τ := TauCeti.ModObj.monoidHomAut (MonoidHom.id (𝟙_ (Over (Spec (.of k))) ⟶ G.X))
    (Over.mk (X ↘ Spec (.of k)))
  have hτ : Aut.asIso ∘ τ = translation (Over.mk (X ↘ Spec (.of k))) := funext fun p ↦
    Iso.ext <| by
      rw [Function.comp_apply, ← Category.id_comp (τ p).asIso.hom,
        TauCeti.ModObj.comp_monoidHomAut_apply_hom, MonoidHom.id_apply, ← comp_translation_hom,
        Category.id_comp]
  have hle : G.identityComponentPoints ≤ τ.ker := fun p hp ↦ Aut.ext <|
    (congrFun hτ p).trans (translation_eq_refl_of_mem_identityComponentPoints hg hp)
  have := (τ.finite_range_of_le_ker hle).image Aut.asIso
  rwa [← Set.range_comp, hτ] at this

end TauCeti.AlgebraicGeometry
