/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.GroupAction.Transporter
public import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.Closure
public import TauCeti.AlgebraicGeometry.RationalPoint.Dense
public import TauCeti.AlgebraicGeometry.RationalPoint.Over
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation
import TauCeti.Topology.NoetherianSpace.Iterate

/-!
# The translation stabilizer of a set of points of a group scheme

Let `G` be a group scheme over `S` and `Z` a set of points of `G`. The global points `x` of `G`
whose left translation `y ↦ x * y` has `Z` as preimage form a subgroup
`TauCeti.GroupScheme.translationStabilizer Z` of the group of global points of `G`. It is defined
directly through `TauCeti.MonObj.mulLeft` rather than as the stabilizer of an action installed on
sets of points, so that it needs no local action instance.

When the underlying space of `G` is Noetherian and `Z` is closed, it is enough that the
translation carries `Z` into itself (`TauCeti.GroupScheme.mem_translationStabilizer_iff_mapsTo`):
the images of `Z` under the powers of the translation form a decreasing sequence of closed sets.
In particular a rational point of the closed transporter of a closed subscheme `D` into itself
stabilizes the support of `D`
(`TauCeti.GroupScheme.mem_translationStabilizer_of_transporterIdeal_le_ker`).

Over a field, if a rational point `x` lies in a closed set `Z`, then the whole Zariski closure of
the underlying points of the stabilizer of `Z` is carried into `Z` by right multiplication by `x`
(`TauCeti.GroupScheme.closure_pointValue_translationStabilizer_subset`): for a point `h` of the
stabilizer, `h * x` is the left translate of `x` by `h`, and the condition on `h` is closed. This
is the step of the effective divisor criterion for ampleness in which a positive-dimensional
stabilizer moves a point of the support of the divisor along a translate of an abelian
subvariety inside the support. Over an algebraically closed field the closed points of `Z` are
rational and dense, so the stabilizer is Zariski closed among rational points: it is the group of
rational points of its reduced closure
(`TauCeti.GroupScheme.exists_comp_ofPointSubgroup_translationStabilizer_arrow_iff`).

## Main declarations

* `TauCeti.GroupScheme.translationStabilizer`: the translation stabilizer of a set of points.
* `TauCeti.GroupScheme.mem_translationStabilizer_iff_mapsTo`: for closed sets in a Noetherian
  group scheme, stabilizing is carrying into itself.
* `TauCeti.GroupScheme.closure_pointValue_translationStabilizer_subset`: the closure of the
  stabilizer moves rational points of `Z` inside `Z`.
* `TauCeti.GroupScheme.subsingleton_connectedComponent_pointValue`: if the identity component is
  a point, so is the connected component of every rational point.
* `TauCeti.GroupScheme.mem_translationStabilizer_of_transporterIdeal_le_ker`: rational points of
  the closed transporter of `D` into itself stabilize the support of `D`.
* `TauCeti.GroupScheme.exists_comp_ofPointSubgroup_translationStabilizer_arrow_iff`: over an
  algebraically closed field the stabilizer is the group of rational points of its closure.

## References

* D. Mumford, *Abelian Varieties*, §6, Application 1, the translation stabilizer of an effective
  divisor.
* J. Caro and H. Pasten, *A Chabauty–Coleman bound for surfaces*, Lemma 5.1 and its proof, p. 16.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped MonObj

namespace TauCeti.GroupScheme

universe u

section Base

variable {S : Scheme.{u}} {G : Over S} [GrpObj G]

/-- The preimage under left translation by a product is the iterated preimage. -/
private theorem preimage_mulLeft_mul (x y : 𝟙_ (Over S) ⟶ G) (Z : Set G.left) :
    (MonObj.mulLeft (x * y)).left ⁻¹' Z =
      (MonObj.mulLeft y).left ⁻¹' ((MonObj.mulLeft x).left ⁻¹' Z) := by
  rw [← MonObj.mulLeft_comp_mulLeft, Over.comp_left]
  rfl

/-- The **translation stabilizer** of a set `Z` of points of a group scheme `G`: the subgroup of
global points `x` of `G` whose left translation `y ↦ x * y` has `Z` as its preimage. -/
def translationStabilizer (Z : Set G.left) : Subgroup (𝟙_ (Over S) ⟶ G) where
  carrier := {x | (MonObj.mulLeft x).left ⁻¹' Z = Z}
  one_mem' := by
    change (MonObj.mulLeft (1 : 𝟙_ (Over S) ⟶ G)).left ⁻¹' Z = Z
    rw [MonObj.mulLeft_one]
    rfl
  mul_mem' {x y} hx hy := by
    change (MonObj.mulLeft (x * y)).left ⁻¹' Z = Z
    rw [preimage_mulLeft_mul, hx, hy]
  inv_mem' {x} hx := by
    change (MonObj.mulLeft x⁻¹).left ⁻¹' Z = Z
    have h := preimage_mulLeft_mul x x⁻¹ Z
    rw [mul_inv_cancel, MonObj.mulLeft_one, hx] at h
    exact h.symm.trans (by ext; simp)

/-- A global point lies in the translation stabilizer of `Z` exactly when its left translation
has `Z` as its preimage. -/
theorem mem_translationStabilizer_iff {Z : Set G.left} {x : 𝟙_ (Over S) ⟶ G} :
    x ∈ translationStabilizer Z ↔ (MonObj.mulLeft x).left ⁻¹' Z = Z :=
  Iff.rfl

/-- Left translation by a global point of a group scheme is a homeomorphism of the underlying
space. -/
theorem isHomeomorph_mulLeft_left (x : 𝟙_ (Over S) ⟶ G) :
    IsHomeomorph (MonObj.mulLeft x).left := by
  let e := Scheme.homeoOfIso ((Over.forget S).mapIso (leftTranslation x))
  have he : ⇑e = (MonObj.mulLeft x).left := by
    simp [e, leftTranslation_hom]
  exact he ▸ e.isHomeomorph

/-- If the underlying space of `G` is Noetherian, a global point stabilizes a closed set `Z`
as soon as its left translation carries `Z` into itself. -/
theorem mem_translationStabilizer_iff_mapsTo [TopologicalSpace.NoetherianSpace G.left]
    {Z : Set G.left} (hZ : IsClosed Z) {x : 𝟙_ (Over S) ⟶ G} :
    x ∈ translationStabilizer Z ↔ Set.MapsTo (MonObj.mulLeft x).left Z Z := by
  refine ⟨fun hx z hz ↦ ?_, fun h ↦ ?_⟩
  · rw [mem_translationStabilizer_iff] at hx
    rw [← hx] at hz
    exact hz
  · have hx := isHomeomorph_mulLeft_left x
    exact IsClosedMap.preimage_eq_of_mapsTo_of_noetherianSpace (X := G.left) hx.isClosedMap
      hx.injective hZ h

end Base

section Field

variable {K : Type u} [Field K] {G : Over (Spec (.of K))} [GrpObj G]

/-- If a rational point `x` of a group scheme over a field lies in a closed set `Z`, then right
multiplication by `x` carries the Zariski closure of the underlying points of the translation
stabilizer of `Z` into `Z`. For `h` in the stabilizer, `h * x` is the left translate of `x` by
`h`, and the condition is closed. -/
theorem closure_pointValue_translationStabilizer_subset {Z : Set G.left} (hZ : IsClosed Z)
    {x : 𝟙_ (Over (Spec (.of K))) ⟶ G} (hx : Over.pointValue x ∈ Z) :
    closure (Over.pointValue '' (translationStabilizer Z : Set (𝟙_ (Over (Spec (.of K))) ⟶ G))) ⊆
      (GrpObj.mulRight x).hom.left ⁻¹' Z := by
  refine closure_minimal ?_ (hZ.preimage (GrpObj.mulRight x).hom.left.continuous)
  rintro _ ⟨h, hh, rfl⟩
  rw [Set.mem_preimage, ← Over.pointValue_comp, ← comp_leftTranslation_hom_eq_comp_mulRight,
    Over.pointValue_comp, leftTranslation_hom]
  rw [SetLike.mem_coe, mem_translationStabilizer_iff] at hh
  rw [← hh] at hx
  exact hx

/-- The connected component of a rational point of a group scheme over a field is a point as soon
as the connected component of the identity is: left translation by the inverse of the point is a
homeomorphism carrying the first component into the second. -/
theorem subsingleton_connectedComponent_pointValue
    (he : (connectedComponent (Over.pointValue η[G])).Subsingleton)
    (q : 𝟙_ (Over (Spec (.of K))) ⟶ G) :
    (connectedComponent (Over.pointValue q)).Subsingleton := by
  let τ := (MonObj.mulLeft q⁻¹).left
  have hτ : Function.Injective τ := (isHomeomorph_mulLeft_left q⁻¹).injective
  have hq : τ (Over.pointValue q) = Over.pointValue η[G] := by
    rw [← Over.pointValue_comp, MonObj.comp_mulLeft, toUnit_unit, Category.id_comp,
      inv_mul_cancel, CategoryTheory.Hom.one_def, toUnit_unit, Category.id_comp]
  intro y hy z hz
  have hsub := (MonObj.mulLeft q⁻¹).left.continuous.image_connectedComponent_subset
    (Over.pointValue q)
  rw [hq] at hsub
  exact hτ (he (hsub ⟨y, hy, rfl⟩) (hsub ⟨z, hz, rfl⟩))

/-- A rational point of the closed transporter of a closed subscheme `D` of a group scheme into
itself, for the action of the group scheme on itself by left multiplication, stabilizes the
support of `D`, provided the underlying space is Noetherian. The transporter condition says that
the left translate of `D` lies in `D` as a subscheme, so in particular on supports. -/
theorem mem_translationStabilizer_of_transporterIdeal_le_ker
    [TopologicalSpace.NoetherianSpace G.left] (D : G.left.IdealSheafData)
    {x : 𝟙_ (Over (Spec (.of K))) ⟶ G}
    (hx : letI := ModObj.regular G
      SchemeAction.transporterIdeal G
        (Over.homMk D.subschemeι rfl : Over.mk (D.subschemeι ≫ G.hom) ⟶ G) D ≤ x.left.ker) :
    x ∈ translationStabilizer (D.support : Set G.left) := by
  let _ : ModObj G G := ModObj.regular G
  let Y : Over (Spec (.of K)) := Over.mk (D.subschemeι ≫ G.hom)
  let j : Y ⟶ G := Over.homMk D.subschemeι rfl
  rw [mem_translationStabilizer_iff_mapsTo D.support.isClosed]
  have h := (SchemeAction.transporterIdeal_le_ker_iff_forall_smul G j D x).1 hx (toUnit Y) (𝟙 Y)
  have hj : (toUnit Y ≫ x) • (𝟙 Y ≫ j) = j ≫ MonObj.mulLeft x := by
    rw [MonObj.comp_mulLeft, Category.id_comp]
    rfl
  rw [hj] at h
  have : IsIso (leftTranslation x).hom.left := (Over.forget _).map_isIso (leftTranslation x).hom
  rw [leftTranslation_hom] at this
  have : QuasiCompact j.left := inferInstanceAs (QuasiCompact D.subschemeι)
  have hsupp : ((j ≫ MonObj.mulLeft x).left.ker.support : Set G.left) ⊆ D.support :=
    SetLike.coe_subset_coe.mpr (Scheme.IdealSheafData.support_antitone h)
  rw [Over.comp_left, Scheme.Hom.support_ker] at hsupp
  rintro _ hz
  rw [← Scheme.IdealSheafData.range_subschemeι] at hz
  obtain ⟨w, rfl⟩ := hz
  exact hsupp (subset_closure ⟨w, rfl⟩)

end Field

section AlgClosed

variable {K : Type u} [Field K] [IsAlgClosed K] {G : Over (Spec (.of K))} [GrpObj G]
  [LocallyOfFiniteType G.hom] [TopologicalSpace.NoetherianSpace G.left]

/-- **The translation stabilizer of a closed set is Zariski closed.** Over an algebraically closed
field, a rational point of a Noetherian group scheme of finite type whose underlying point lies in
the Zariski closure of the translation stabilizer of a closed set `Z` belongs to the stabilizer.
Left translation by such a point `g` carries every rational point `x` of `Z` into `Z`, since
`g * x` is the right translate of `g` by `x`; the closed points of `Z` are rational and dense in
`Z`, so the translation carries `Z` into itself. -/
theorem mem_translationStabilizer_of_pointValue_mem_closure {Z : Set G.left} (hZ : IsClosed Z)
    {g : 𝟙_ (Over (Spec (.of K))) ⟶ G}
    (hg : Over.pointValue g ∈
      closure (Over.pointValue '' (translationStabilizer Z : Set (𝟙_ (Over (Spec (.of K))) ⟶ G)))) :
    g ∈ translationStabilizer Z := by
  have : JacobsonSpace G.left := LocallyOfFiniteType.jacobsonSpace G.hom
  rw [mem_translationStabilizer_iff_mapsTo hZ]
  -- The closed points of `Z` are carried into `Z`.
  have hpre : Z ∩ closedPoints G.left ⊆ (MonObj.mulLeft g).left ⁻¹' Z := by
    rintro c ⟨hcZ, hc⟩
    let x := RationalPoint.pointOfClosedPoint (A := G) c hc
    have hx : Over.pointValue x = c := RationalPoint.pointOfClosedPoint_apply c hc _
    have h := closure_pointValue_translationStabilizer_subset hZ (hx ▸ hcZ) hg
    rwa [Set.mem_preimage, ← Over.pointValue_comp, ← comp_leftTranslation_hom_eq_comp_mulRight,
      Over.pointValue_comp, leftTranslation_hom, hx] at h
  have h := closure_minimal hpre (hZ.preimage (MonObj.mulLeft g).left.continuous)
  rwa [JacobsonSpace.closure_inter_closedPoints_eq_closure hZ.isLocallyClosed,
    hZ.closure_eq] at h

/-- **The translation stabilizer as a reduced closed subgroup scheme.** Over an algebraically
closed field, the rational points of the reduced Zariski closure of the translation stabilizer of
a closed set `Z` are exactly the points of the stabilizer. -/
theorem exists_comp_ofPointSubgroup_translationStabilizer_arrow_iff {Z : Set G.left}
    (hZ : IsClosed Z) {g : 𝟙_ (Over (Spec (.of K))) ⟶ G} :
    (∃ q, q ≫ (ClosedSubgroupScheme.ofPointSubgroup (G := Grp.mk G)
      (translationStabilizer Z)).val.arrow.hom.hom = g) ↔ g ∈ translationStabilizer Z := by
  rw [ClosedSubgroupScheme.exists_comp_ofPointSubgroup_arrow_iff]
  exact ⟨mem_translationStabilizer_of_pointValue_mem_closure hZ,
    fun hg ↦ subset_closure ⟨g, hg, rfl⟩⟩

end AlgClosed

end TauCeti.GroupScheme
