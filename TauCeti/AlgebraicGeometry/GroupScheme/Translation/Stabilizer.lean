/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupAction.Transporter.Stabilizer
public import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.Closure
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mod
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
import TauCeti.Topology.JacobsonSpace
import TauCeti.Topology.NoetherianSpace.Iterate

/-!
# The translation stabilizer of a set of points of a group scheme

Let `G` be a group scheme over `S` and `Z` a set of points of `G`. The global points `x` of `G`
whose left translation `y ↦ x * y` has `Z` as preimage form a subgroup
`TauCeti.GroupScheme.translationStabilizer Z` of the group of global points of `G`: the stabilizer
of `Z` for the action of the global points on the underlying space of `G` by left translation
(`TauCeti.SchemeAction.translationMulAction`).

A global point whose left translation and that of its inverse both carry `Z` into itself
stabilizes `Z`. When the underlying space of `G` is Noetherian and `Z` is closed, it is enough
that the translation itself carries `Z` into itself
(`TauCeti.GroupScheme.mem_translationStabilizer_iff_mapsTo`): the images of `Z` under the powers
of the translation form a decreasing sequence of closed sets. In particular, under the same
Noetherian hypothesis, a rational point of the closed transporter of a closed subscheme `D` into
itself stabilizes the support of `D`
(`TauCeti.GroupScheme.mem_translationStabilizer_of_transporterIdeal_le_ker`).

Over a field, if a rational point `x` lies in a closed set `Z`, then the whole Zariski closure of
the underlying points of the stabilizer of `Z` is carried into `Z` by right multiplication by `x`
(`TauCeti.GroupScheme.closure_pointValue_translationStabilizer_subset`): for a point `h` of the
stabilizer, `h * x` is the left translate of `x` by `h`, and the condition on `h` is closed. This
is the step of the effective divisor criterion for ampleness in which a positive-dimensional
stabilizer moves a point of the support of the divisor along a translate of an abelian
subvariety inside the support. For a group scheme locally of finite type over an algebraically
closed field and a closed set `Z`, the closed points of `Z` are rational and dense, so the
stabilizer is Zariski closed among rational points: it is the group of rational points of its
reduced closure
(`TauCeti.GroupScheme.exists_comp_ofPointSubgroup_translationStabilizer_arrow_iff`). If moreover
`G` is of finite type and the stabilizer of the support of a closed subscheme `D` is finite, then
the closed transporter of `D` into itself, with its nilpotent structure, is finite over the field
(`TauCeti.GroupScheme.isFinite_transporterIdeal_subschemeι_comp_of_finite`). The statements on
transporters are the case of the action of `G` on itself of those in
`TauCeti.AlgebraicGeometry.GroupAction.Transporter.Stabilizer`.

## Main declarations

* `TauCeti.GroupScheme.translationStabilizer`: the translation stabilizer of a set of points.
* `TauCeti.GroupScheme.translationMulAction_regular_smul`: a global point acts on the underlying
  space of `G` through its left translation.
* `TauCeti.GroupScheme.mem_translationStabilizer_iff_mapsTo`: for closed sets in a Noetherian
  group scheme, stabilizing is carrying into itself.
* `TauCeti.GroupScheme.closure_pointValue_translationStabilizer_subset`: the closure of the
  stabilizer of a closed set `Z` moves rational points of `Z` inside `Z`.
* `TauCeti.GroupScheme.mem_translationStabilizer_of_transporterIdeal_le_ker`: when the underlying
  space of `G` is Noetherian, rational points of the closed transporter of `D` into itself stabilize
  the support of `D`.
* `TauCeti.GroupScheme.exists_comp_ofPointSubgroup_translationStabilizer_arrow_iff`: for a group
  scheme locally of finite type over an algebraically closed field and a closed set `Z`, the
  stabilizer of `Z` is the group of rational points of its closure.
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

/-- For the action of `G` on itself by multiplication, a global point `x` acts on the underlying
space through the left translation by `x`. -/
theorem translationMulAction_regular_smul (x : 𝟙_ (Over S) ⟶ G) (y : G.left) :
    letI := ModObj.regular G
    letI := SchemeAction.translationMulAction G G
    x • y = (MonObj.mulLeft x).left y := by
  let := ModObj.regular G
  let := SchemeAction.translationMulAction G G
  have h : (translation G x).hom = MonObj.mulLeft x := by
    rw [← Category.id_comp (translation G x).hom, comp_translation_hom,
      ← Category.id_comp (MonObj.mulLeft x), MonObj.comp_mulLeft,
      TauCeti.ModObj.regular_smul_eq_mul]
  rw [SchemeAction.translationMulAction_smul, h]

/-- A global point lies in the translation stabilizer of `Z` exactly when its left translation
has `Z` as its preimage. -/
@[simp]
theorem mem_translationStabilizer_iff {Z : Set G.left} {x : 𝟙_ (Over S) ⟶ G} :
    x ∈ translationStabilizer Z ↔ (MonObj.mulLeft x).left ⁻¹' Z = Z := by
  let := ModObj.regular G
  let := SchemeAction.translationMulAction G G
  rw [translationStabilizer_def, MulAction.mem_stabilizer_set, Set.ext_iff]
  simp only [translationMulAction_regular_smul, Set.mem_preimage]

/-- A global point stabilizes `Z` as soon as its left translation and the left translation by its
inverse both carry `Z` into itself. -/
theorem mem_translationStabilizer_of_mapsTo_of_mapsTo_inv {Z : Set G.left}
    {x : 𝟙_ (Over S) ⟶ G} (h : Set.MapsTo (MonObj.mulLeft x).left Z Z)
    (hinv : Set.MapsTo (MonObj.mulLeft x⁻¹).left Z Z) :
    x ∈ translationStabilizer Z := by
  let := ModObj.regular G
  let := SchemeAction.translationMulAction G G
  rw [translationStabilizer_def, TauCeti.mem_stabilizer_set_iff_mapsTo]
  simp only [translationMulAction_regular_smul]
  exact ⟨h, hinv⟩

/-- If the underlying space of `G` is Noetherian, a global point stabilizes a closed set `Z`
as soon as its left translation carries `Z` into itself. -/
theorem mem_translationStabilizer_iff_mapsTo [TopologicalSpace.NoetherianSpace G.left]
    {Z : Set G.left} (hZ : IsClosed Z) {x : 𝟙_ (Over S) ⟶ G} :
    x ∈ translationStabilizer Z ↔ Set.MapsTo (MonObj.mulLeft x).left Z Z := by
  let := ModObj.regular G
  let := SchemeAction.translationMulAction G G
  have := SchemeAction.continuousConstSMul_translationMulAction (G := G) (X := G)
  rw [translationStabilizer_def, mem_stabilizer_iff_mapsTo_of_noetherianSpace hZ]
  simp only [translationMulAction_regular_smul]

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
  refine closure_minimal ?_ (hZ.preimage (GrpObj.mulRight x).hom.left.continuous)
  rintro _ ⟨h, hh, rfl⟩
  rw [SetLike.mem_coe, mem_translationStabilizer_iff] at hh
  rw [Set.mem_preimage, ← Over.Hom.leftTranslation_apply_point, leftTranslation_hom]
  rw [← hh] at hx
  exact hx

/-- A rational point of the closed transporter of a closed subscheme `D` of a group scheme into
itself, for the action of the group scheme on itself by left multiplication, stabilizes the
support of `D`, provided the underlying space is Noetherian. -/
theorem mem_translationStabilizer_of_transporterIdeal_le_ker
    [TopologicalSpace.NoetherianSpace G.left] (D : G.left.IdealSheafData)
    {x : 𝟙_ (Over (Spec (.of K))) ⟶ G}
    (hx : letI := ModObj.regular G
      SchemeAction.transporterIdeal G
        (Over.homMk D.subschemeι rfl : Over.mk (D.subschemeι ≫ G.hom) ⟶ G) D ≤ x.left.ker) :
    x ∈ translationStabilizer (D.support : Set G.left) := by
  let := ModObj.regular G
  rw [translationStabilizer_def]
  exact SchemeAction.mem_stabilizer_support_of_transporterIdeal_le_ker D hx

end Field

section AlgClosed

variable {K : Type u} [Field K] [IsAlgClosed K] {G : Over (Spec (.of K))} [GrpObj G]

/-- Over an algebraically closed field, left translation by a rational point of a group scheme
locally of finite type whose underlying point lies in the Zariski closure of the translation
stabilizer of a closed set `Z` carries `Z` into itself: it carries every rational point `x` of
`Z` into `Z`, since `g * x` is the right translate of `g` by `x`, and the closed points of `Z`
are rational and dense in `Z`. -/
private theorem mapsTo_mulLeft_of_pointValue_mem_closure [LocallyOfFiniteType G.hom]
    {Z : Set G.left} (hZ : IsClosed Z) {g : 𝟙_ (Over (Spec (.of K))) ⟶ G}
    (hg : Over.pointValue g ∈
      closure (Over.pointValue '' (translationStabilizer Z : Set (𝟙_ (Over (Spec (.of K))) ⟶ G)))) :
    Set.MapsTo (MonObj.mulLeft g).left Z Z := by
  have : JacobsonSpace G.left := LocallyOfFiniteType.jacobsonSpace G.hom
  -- The closed points of `Z` are carried into `Z`.
  have hpre : Z ∩ closedPoints G.left ⊆ (MonObj.mulLeft g).left ⁻¹' Z := by
    rintro c ⟨hcZ, hc⟩
    let x := RationalPoint.pointOfClosedPoint (A := G) c hc
    have hx : Over.pointValue x = c := RationalPoint.pointOfClosedPoint_apply c hc _
    have h := closure_pointValue_translationStabilizer_subset hZ (hx ▸ hcZ) hg
    rw [Set.mem_preimage, ← Over.Hom.leftTranslation_apply_point, leftTranslation_hom] at h
    rw [← hx]
    exact h
  have h := closure_minimal hpre (hZ.preimage (MonObj.mulLeft g).left.continuous)
  rwa [JacobsonSpace.closure_inter_closedPoints_eq_closure hZ.isLocallyClosed,
    hZ.closure_eq] at h

/-- **The translation stabilizer of a closed set is Zariski closed.** Over an algebraically
closed field, a rational point of a group scheme locally of finite type whose underlying point
lies in the Zariski closure of the translation stabilizer of a closed set `Z` belongs to the
stabilizer. -/
theorem mem_translationStabilizer_of_pointValue_mem_closure [LocallyOfFiniteType G.hom]
    {Z : Set G.left} (hZ : IsClosed Z) {g : 𝟙_ (Over (Spec (.of K))) ⟶ G}
    (hg : Over.pointValue g ∈
      closure (Over.pointValue '' (translationStabilizer Z : Set (𝟙_ (Over (Spec (.of K))) ⟶ G)))) :
    g ∈ translationStabilizer Z := by
  refine mem_translationStabilizer_of_mapsTo_of_mapsTo_inv
    (mapsTo_mulLeft_of_pointValue_mem_closure hZ hg)
    (mapsTo_mulLeft_of_pointValue_mem_closure hZ ?_)
  -- Inversion is continuous and carries the stabilizer into itself.
  have hinv : Set.MapsTo ι[G].left
      (Over.pointValue '' (translationStabilizer Z : Set (𝟙_ (Over (Spec (.of K))) ⟶ G)))
      (Over.pointValue '' (translationStabilizer Z : Set (𝟙_ (Over (Spec (.of K))) ⟶ G))) := by
    rintro _ ⟨h, hh, rfl⟩
    exact ⟨h⁻¹, inv_mem hh, by rw [Hom.inv_def, Over.pointValue_comp]⟩
  rw [Hom.inv_def, Over.pointValue_comp]
  exact hinv.closure ι[G].left.continuous hg

/-- **The translation stabilizer as a reduced closed subgroup scheme.** Over an algebraically
closed field, the rational points of the reduced Zariski closure of the translation stabilizer of
a closed set `Z` of a group scheme locally of finite type are exactly the points of the
stabilizer. -/
theorem exists_comp_ofPointSubgroup_translationStabilizer_arrow_iff [LocallyOfFiniteType G.hom]
    {Z : Set G.left} (hZ : IsClosed Z) {g : 𝟙_ (Over (Spec (.of K))) ⟶ G} :
    (∃ q, q ≫ (ClosedSubgroupScheme.ofPointSubgroup (G := Grp.mk G)
      (translationStabilizer Z)).val.arrow.hom.hom = g) ↔ g ∈ translationStabilizer Z := by
  rw [ClosedSubgroupScheme.exists_comp_ofPointSubgroup_arrow_iff]
  exact ⟨mem_translationStabilizer_of_pointValue_mem_closure hZ,
    fun hg ↦ subset_closure ⟨g, hg, rfl⟩⟩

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
