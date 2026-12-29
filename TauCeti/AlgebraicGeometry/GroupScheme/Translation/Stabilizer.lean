/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Basic
public import TauCeti.AlgebraicGeometry.GroupAction.Transporter
public import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.Closure
import Mathlib.Algebra.Pointwise.Stabilizer
import TauCeti.AlgebraicGeometry.GroupScheme.Translation
import TauCeti.AlgebraicGeometry.IdealSheaf.Over
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.RationalPoint.Over
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mod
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
of the translation form a decreasing sequence of closed sets. In particular a rational point of
the closed transporter of a closed subscheme `D` into itself stabilizes the support of `D`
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
(`TauCeti.GroupScheme.isFinite_transporterIdeal_subschemeι_comp_of_finite`).

## Main declarations

* `TauCeti.GroupScheme.translationStabilizer`: the translation stabilizer of a set of points.
* `TauCeti.GroupScheme.mem_translationStabilizer_iff_mapsTo`: for closed sets in a Noetherian
  group scheme, stabilizing is carrying into itself.
* `TauCeti.GroupScheme.closure_pointValue_translationStabilizer_subset`: the closure of the
  stabilizer of a closed set `Z` moves rational points of `Z` inside `Z`.
* `TauCeti.GroupScheme.mem_translationStabilizer_of_transporterIdeal_le_ker`: rational points of
  the closed transporter of `D` into itself stabilize the support of `D`.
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

/-- A global point lies in the translation stabilizer of `Z` exactly when its left translation
has `Z` as its preimage. -/
@[simp]
theorem mem_translationStabilizer_iff {Z : Set G.left} {x : 𝟙_ (Over S) ⟶ G} :
    x ∈ translationStabilizer Z ↔ (MonObj.mulLeft x).left ⁻¹' Z = Z := by
  let := ModObj.regular G
  let := SchemeAction.translationMulAction G G
  -- For the action of `G` on itself by multiplication, translation is left multiplication.
  have htr : (translation G x).hom = MonObj.mulLeft x := by
    rw [← Category.id_comp (translation G x).hom, comp_translation_hom,
      ← Category.id_comp (MonObj.mulLeft x), MonObj.comp_mulLeft,
      TauCeti.ModObj.regular_smul_eq_mul]
  rw [translationStabilizer_def, MulAction.mem_stabilizer_set, Set.ext_iff]
  simp only [SchemeAction.translationMulAction_smul, htr, Set.mem_preimage]

/-- A global point stabilizes `Z` as soon as its left translation and the left translation by its
inverse both carry `Z` into itself. -/
theorem mem_translationStabilizer_of_mapsTo_of_mapsTo_inv {Z : Set G.left}
    {x : 𝟙_ (Over S) ⟶ G} (h : Set.MapsTo (MonObj.mulLeft x).left Z Z)
    (hinv : Set.MapsTo (MonObj.mulLeft x⁻¹).left Z Z) :
    x ∈ translationStabilizer Z := by
  rw [mem_translationStabilizer_iff]
  refine Set.Subset.antisymm (fun y hy ↦ ?_) h
  have hy' := hinv hy
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, MonObj.mulLeft_comp_mulLeft, inv_mul_cancel,
    MonObj.mulLeft_one] at hy'
  simpa using hy'

/-- If the underlying space of `G` is Noetherian, a global point stabilizes a closed set `Z`
as soon as its left translation carries `Z` into itself. -/
theorem mem_translationStabilizer_iff_mapsTo [TopologicalSpace.NoetherianSpace G.left]
    {Z : Set G.left} (hZ : IsClosed Z) {x : 𝟙_ (Over S) ⟶ G} :
    x ∈ translationStabilizer Z ↔ Set.MapsTo (MonObj.mulLeft x).left Z Z := by
  refine ⟨fun hx z hz ↦ ?_, fun h ↦ ?_⟩
  · rw [mem_translationStabilizer_iff] at hx
    rw [← hx] at hz
    exact hz
  · have hx := AlgebraicGeometry.isHomeomorph_mulLeft_left x
    rw [mem_translationStabilizer_iff]
    exact IsClosedMap.preimage_eq_of_mapsTo_of_noetherianSpace (X := G.left) hx.isClosedMap
      hx.injective hZ h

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
  let _ : ModObj G G := ModObj.regular G
  let Y : Over (Spec (.of K)) := Over.mk (D.subschemeι ≫ G.hom)
  let j : Y ⟶ G := Over.homMk D.subschemeι rfl
  rw [mem_translationStabilizer_iff_mapsTo D.support.isClosed]
  have h := (SchemeAction.transporterIdeal_le_ker_iff_forall_smul G j D x).1 hx (toUnit Y) (𝟙 Y)
  have hj : (toUnit Y ≫ x) • (𝟙 Y ≫ j) = j ≫ MonObj.mulLeft x := by
    rw [MonObj.comp_mulLeft, Category.id_comp, TauCeti.ModObj.regular_smul_eq_mul]
  rw [hj] at h
  have hsupp : ((j ≫ MonObj.mulLeft x).left.ker.support : Set G.left) ⊆ D.support :=
    SetLike.coe_subset_coe.mpr (Scheme.IdealSheafData.support_antitone h)
  rintro _ hz
  rw [← Scheme.IdealSheafData.range_subschemeι] at hz
  obtain ⟨w, rfl⟩ := hz
  exact hsupp ((j ≫ MonObj.mulLeft x).left.range_subset_ker_support ⟨w, rfl⟩)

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
  have hinv : ι[G].left '' (Over.pointValue ''
      (translationStabilizer Z : Set (𝟙_ (Over (Spec (.of K))) ⟶ G))) ⊆
      Over.pointValue '' (translationStabilizer Z : Set (𝟙_ (Over (Spec (.of K))) ⟶ G)) := by
    rintro _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩
    exact ⟨h⁻¹, inv_mem hh, rfl⟩
  exact closure_mono hinv (image_closure_subset_closure_image ι[G].left.continuous ⟨_, hg, rfl⟩)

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
  let _ : ModObj G G := ModObj.regular G
  have : IsNoetherian G.left := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType G.hom
  set T := SchemeAction.transporterIdeal G
    (Over.homMk D.subschemeι rfl : Over.mk (D.subschemeι ≫ G.hom) ⟶ G) D
  let X : Over (Spec (.of K)) := Over.mk (T.subschemeι ≫ G.hom)
  have : LocallyOfFiniteType X.hom := by
    dsimp only [X, Over.mk_hom]
    infer_instance
  -- Every closed point of the transporter is a rational point of the stabilizer of the support.
  let φ : closedPoints T.subscheme → translationStabilizer (D.support : Set G.left) :=
    fun p ↦ ⟨RationalPoint.pointOfClosedPoint (A := X) p.val (mem_closedPoints_iff.mp p.property) ≫
        Over.homMk T.subschemeι rfl,
      mem_translationStabilizer_of_transporterIdeal_le_ker D
        ((Scheme.IdealSheafData.ker_subschemeι T).symm.le.trans
          (Scheme.Hom.le_ker_comp _ T.subschemeι))⟩
  have hpt : ∀ x hx, Over.pointValue (RationalPoint.pointOfClosedPoint (A := X) x hx) = x :=
    fun x hx ↦ RationalPoint.pointOfClosedPoint_apply x hx _
  have hφ : Function.Injective φ := by
    intro p q hpq
    have h := congrArg (fun y ↦ Over.pointValue y.val) hpq
    simp only [φ, Over.pointValue_comp, Over.homMk_left, hpt] at h
    exact Subtype.ext (T.subschemeι.isClosedEmbedding.injective h)
  -- In the Jacobson scheme `T` the finitely many closed points make up the whole space.
  have : JacobsonSpace T.subscheme := LocallyOfFiniteType.jacobsonSpace X.hom
  have huniv : (Set.univ : Set T.subscheme).Finite :=
    isClosed_univ.isLocallyClosed.finite_of_finite_inter_closedPoints (by
      simpa only [Set.univ_inter] using Set.finite_coe_iff.mp (Finite.of_injective φ hφ))
  -- A closed subscheme with finitely many points is finite over the field.
  let _ : G.left.Over (Spec (.of K)) := ⟨G.hom⟩
  have : LocallyOfFiniteType (G.left ↘ Spec (.of K)) := inferInstanceAs (LocallyOfFiniteType G.hom)
  refine T.isFinite_subschemeι_comp_of_finite_support K ?_
  rw [← Scheme.IdealSheafData.range_subschemeι, ← Set.image_univ]
  exact huniv.image _

end AlgClosed

end TauCeti.GroupScheme
