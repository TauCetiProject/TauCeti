/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupAction.Transporter.Stabilizer
public import TauCeti.AlgebraicGeometry.RationalPoint.Over
import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Stabilizer.ClosedSet
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mod
import TauCeti.Topology.NoetherianSpace.Iterate

/-!
# The translation stabilizer of a set of points of a group scheme

Let `G` be a group scheme over `S` and `Z` a set of points of `G`. The global points `x` of `G`
whose left translation `y ↦ x * y` has `Z` as preimage form a subgroup
`TauCeti.GroupScheme.translationStabilizer Z` of the group of global points of `G`: the stabilizer
of `Z` for the action of the global points on the underlying space of `G` by left translation
(`TauCeti.SchemeAction.translationMulAction`).

When the underlying space of `G` is Noetherian and `Z` is closed, a global point stabilizes `Z` as
soon as its left translation carries `Z` into itself
(`TauCeti.GroupScheme.mem_translationStabilizer_iff_mapsTo`): the images of `Z` under the powers
of the translation form a decreasing sequence of closed sets. If `G` is locally of finite type over
an algebraically closed field, it is enough to test the translates of rational points
(`TauCeti.GroupScheme.mem_translationStabilizer_iff_forall_pointValue`).

Over a field, if a rational point `x` lies in a closed set `Z`, then the whole Zariski closure of
the underlying points of the stabilizer of `Z` is carried into `Z` by right multiplication by `x`
(`TauCeti.GroupScheme.closure_pointValue_translationStabilizer_subset`): for a point `h` of the
stabilizer, `h * x` is the left translate of `x` by `h`, and the condition on `h` is closed. This
is the step of the effective divisor criterion for ampleness in which a positive-dimensional
stabilizer moves a point of the support of the divisor along a translate of an abelian
subvariety inside the support. If `G` is of finite type over an algebraically closed field and the
stabilizer of the support of a closed subscheme `D` is finite, then the closed transporter of `D`
into itself, with its nilpotent structure, is finite over the field
(`TauCeti.GroupScheme.isFinite_transporterIdeal_subschemeι_comp_of_finite`).

The last two statements are the case of the action of `G` on itself of those in
`TauCeti.AlgebraicGeometry.GroupAction.Orbit.Stabilizer.ClosedSet` and
`TauCeti.AlgebraicGeometry.GroupAction.Transporter.Stabilizer`. By
`TauCeti.GroupScheme.translationStabilizer_def`, the other results there also apply to the
translation stabilizer; in particular the translation stabilizer of a closed set is Zariski closed
among the rational points
(`TauCeti.SchemeAction.pointValue_mem_closure_stabilizer_iff`).

## Main declarations

* `TauCeti.GroupScheme.translationStabilizer`: the translation stabilizer of a set of points.
* `TauCeti.GroupScheme.mem_translationStabilizer_iff_mapsTo`: for closed sets in a Noetherian
  group scheme, stabilizing is carrying into itself.
* `TauCeti.GroupScheme.mem_translationStabilizer_iff_forall_pointValue`: over an algebraically
  closed field, stabilizing a closed set can be tested on rational points.
* `TauCeti.GroupScheme.closure_pointValue_translationStabilizer_subset`: the closure of the
  stabilizer of a closed set `Z` moves rational points of `Z` inside `Z`.
* `TauCeti.GroupScheme.isFinite_transporterIdeal_subschemeι_comp_of_finite`: for a group scheme
  of finite type over an algebraically closed field, the closed transporter of `D` into itself is
  finite as soon as the stabilizer of the support of `D` is.

## References

* D. Mumford, *Abelian Varieties*, §6, Application 1, the translation stabilizer of an effective
  divisor.
* J. Caro and H. Pasten, *A Chabauty–Coleman bound for surfaces*, Lemma 5.1 and its proof, p. 16.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped MonObj Pointwise

namespace TauCeti.GroupScheme

universe u

section Base

variable {S : Scheme.{u}} {G : Over S} [GrpObj G]

/-- The **translation stabilizer** of a set `Z` of points of a group scheme `G`: the stabilizer of
`Z` for the action of the global points of `G` on its underlying space by left translation. -/
noncomputable def translationStabilizer (Z : Set G.left) : Subgroup (𝟙_ (Over S) ⟶ G) :=
  letI := ModObj.regular G
  letI := SchemeAction.translationMulAction G G
  MulAction.stabilizer (𝟙_ (Over S) ⟶ G) Z

/-- The translation stabilizer is the `MulAction.stabilizer` of `Z` for the action of the global
points of `G` on its underlying space by left translation. -/
theorem translationStabilizer_def (Z : Set G.left) :
    translationStabilizer Z =
      letI := ModObj.regular G
      letI := SchemeAction.translationMulAction G G
      MulAction.stabilizer (𝟙_ (Over S) ⟶ G) Z :=
  (rfl)

/-- A global point lies in the translation stabilizer of `Z` exactly when its left translation
has `Z` as its preimage. -/
@[simp]
theorem mem_translationStabilizer_iff {Z : Set G.left} {x : 𝟙_ (Over S) ⟶ G} :
    x ∈ translationStabilizer Z ↔ (MonObj.mulLeft x).left ⁻¹' Z = Z := by
  let := ModObj.regular G
  let := SchemeAction.translationMulAction G G
  rw [translationStabilizer_def, MulAction.mem_stabilizer_set, Set.ext_iff]
  simp only [SchemeAction.translationMulAction_regular_smul, Set.mem_preimage]

/-- If the underlying space of `G` is Noetherian, a global point stabilizes a closed set `Z`
as soon as its left translation carries `Z` into itself. -/
theorem mem_translationStabilizer_iff_mapsTo [TopologicalSpace.NoetherianSpace G.left]
    {Z : Set G.left} (hZ : IsClosed Z) {x : 𝟙_ (Over S) ⟶ G} :
    x ∈ translationStabilizer Z ↔ Set.MapsTo (MonObj.mulLeft x).left Z Z := by
  let := ModObj.regular G
  let := SchemeAction.translationMulAction G G
  have := SchemeAction.continuousConstSMul_translationMulAction (G := G) (X := G)
  rw [translationStabilizer_def, hZ.mem_stabilizer_iff_mapsTo_of_noetherianSpace]
  simp only [SchemeAction.translationMulAction_regular_smul]

end Base

section Field

variable {K : Type u} [Field K] {G : Over (Spec (.of K))} [GrpObj G]

/-- If a rational point `x` of a group scheme over a field lies in a closed set `Z`, then right
multiplication by `x` carries the Zariski closure of the underlying points of the translation
stabilizer of `Z` into `Z`. -/
theorem closure_pointValue_translationStabilizer_subset {Z : Set G.left} (hZ : IsClosed Z)
    {x : 𝟙_ (Over (Spec (.of K))) ⟶ G} (hx : Over.pointValue x ∈ Z) :
    closure (Over.pointValue '' (translationStabilizer Z : Set (𝟙_ (Over (Spec (.of K))) ⟶ G))) ⊆
      (GrpObj.mulRight x).hom.left ⁻¹' Z := by
  let := ModObj.regular G
  have h : orbitMap G x = (GrpObj.mulRight x).hom := by
    rw [← Category.id_comp (orbitMap G x), comp_orbitMap, TauCeti.ModObj.regular_smul_eq_mul,
      ← comp_mulRight_hom, Category.id_comp]
  rw [translationStabilizer_def, ← h]
  exact SchemeAction.closure_pointValue_stabilizer_subset hZ hx

end Field

section AlgClosed

variable {K : Type u} [Field K] [IsAlgClosed K] {G : Over (Spec (.of K))} [GrpObj G]

/-- On a group scheme locally of finite type over an algebraically closed field, a rational point
`x` stabilizes a closed set `Z` exactly when `x * y` lies in `Z` for the same rational points `y`
as `y` itself. -/
theorem mem_translationStabilizer_iff_forall_pointValue [LocallyOfFiniteType G.hom]
    {Z : Set G.left} (hZ : IsClosed Z) {x : 𝟙_ (Over (Spec (.of K))) ⟶ G} :
    x ∈ translationStabilizer Z ↔ ∀ y : 𝟙_ (Over (Spec (.of K))) ⟶ G,
      Over.pointValue (x * y) ∈ Z ↔ Over.pointValue y ∈ Z := by
  have : JacobsonSpace G.left := LocallyOfFiniteType.jacobsonSpace G.hom
  rw [mem_translationStabilizer_iff]
  refine ⟨fun h y ↦ ?_, fun h ↦ ?_⟩
  · rw [Over.pointValue_mul, ← Set.mem_preimage, h]
  -- Both sides are closed, so they are the closures of their sets of closed points.
  have hcl {T : Set G.left} (hT : IsClosed T) : closure (T ∩ closedPoints G.left) = T :=
    (JacobsonSpace.closure_inter_closedPoints_eq_closure hT.isLocallyClosed).trans hT.closure_eq
  refine (hcl (hZ.preimage (MonObj.mulLeft x).left.continuous)).symm.trans
    (Eq.trans (congrArg closure ?_) (hcl hZ))
  ext p
  refine and_congr_left fun hp ↦ ?_
  have hpy : Over.pointValue (RationalPoint.pointOfClosedPoint p hp) = p :=
    RationalPoint.pointOfClosedPoint_apply p hp _
  have := h (RationalPoint.pointOfClosedPoint p hp)
  rwa [Over.pointValue_mul, hpy] at this

/-- **Finite transporters.** Let `D` be a closed subscheme of a group scheme of finite type over
an algebraically closed field whose support has finite translation stabilizer. Then the closed
transporter of `D` into itself under translations, a closed subscheme that keeps its nilpotent
structure, is finite over the field. -/
theorem isFinite_transporterIdeal_subschemeι_comp_of_finite [LocallyOfFiniteType G.hom]
    [QuasiCompact G.hom]
    (D : G.left.IdealSheafData) (hfin : Finite (translationStabilizer (D.support : Set G.left))) :
    IsFinite ((letI := ModObj.regular G
      SchemeAction.transporterIdeal G
        (Over.homMk D.subschemeι rfl : Over.mk (D.subschemeι ≫ G.hom) ⟶ G) D).subschemeι ≫
          G.hom) := by
  let := ModObj.regular G
  have : IsNoetherian G.left := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType G.hom
  rw [translationStabilizer_def] at hfin
  exact SchemeAction.isFinite_transporterIdeal_subschemeι_comp_of_finite_stabilizer D hfin

end AlgClosed

end TauCeti.GroupScheme
