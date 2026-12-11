/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.Path.Consistency
public import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Word
public import TauCeti.Geometry.ScatteringDiagram.WallSubcomplex
public import TauCeti.LinearAlgebra.Alternating.Conormal.Basic
import TauCeti.Combinatorics.Quiver.Vertices
import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Filling
import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Regular
import TauCeti.Geometry.ScatteringDiagram.Path.JointTriangle
import TauCeti.Geometry.ScatteringDiagram.Path.Meridian
import TauCeti.Geometry.ScatteringDiagram.Path.TriangleFilling

/-!
# Generation of crossing words by joint meridians

Suppose each wall functional's kernel lies in the direction of its wall. In a convex open
region, the crossing word of every admissible loop belongs to the normal closure, in the free
group on the walls, of the words of the isolating triangular meridians filled in that region.
Admissible paths homotopic relative to their endpoints through a homotopy contained in an open
region have equal words modulo the normal closure of that region's meridian words. Inverting a
meridian word gives the word of the same triangle traversed backwards, so for any choice of
conormal joint orientations the positive meridian words have the same normal closure as all
meridian words. Every relative interior point of a joint in an open region is the centroid of
such a positive meridian. Evaluation on arbitrary group labels is independent of the path in a
convex open region exactly when it kills that region's meridian words.

Adapted from `Filling/Joint.lean`, `Filling/Regular.lean` and `Star.lean` under
`Mei/Geometry/Convex/PolyhedralComplex/` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original authors: Claude and Codex.
-/

public section

open Set TauCeti.WallComplement

namespace TauCeti.FinitePolyhedralComplex

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i} {C : FinitePolyhedralComplex h}

variable (C)

/-- The crossing words of admissible triangular meridians filled inside `U`. -/
def jointMeridianWords (ν : C.walls → V →ₗ[ℝ] ℝ) (U : Set V) : Set (FreeGroup C.walls) :=
  {w | ∃ (J : C.joints) (x y z : WallComplement (fun P : C.walls => (P : Set V)))
      (e : x ⟶ y) (f : y ⟶ z) (r : z ⟶ x),
      C.IsJointMeridian J x.val y.val z.val ∧ convexHull ℝ {x.val, y.val, z.val} ⊆ U ∧
        w = ((e.toPath.cons f).cons r).crossingWord ν}

/-- A word in the region's meridian relations has an admissible triangular witness. -/
theorem mem_jointMeridianWords {ν : C.walls → V →ₗ[ℝ] ℝ} {U : Set V} {w : FreeGroup C.walls} :
    w ∈ C.jointMeridianWords ν U ↔
      ∃ (J : C.joints) (x y z : WallComplement (fun P : C.walls => (P : Set V)))
        (e : x ⟶ y) (f : y ⟶ z) (r : z ⟶ x),
        C.IsJointMeridian J x.val y.val z.val ∧ convexHull ℝ {x.val, y.val, z.val} ⊆ U ∧
          w = ((e.toPath.cons f).cons r).crossingWord ν := Iff.rfl

/-- Enlarging the region retains its meridian relations. -/
theorem jointMeridianWords_mono {ν : C.walls → V →ₗ[ℝ] ℝ} {U U' : Set V} (hU : U ⊆ U') :
    C.jointMeridianWords ν U ⊆ C.jointMeridianWords ν U' := by
  intro w hw
  obtain ⟨J, x, y, z, e, f, r, hJ, hsub, rfl⟩ := C.mem_jointMeridianWords.mp hw
  exact C.mem_jointMeridianWords.mpr ⟨J, x, y, z, e, f, r, hJ, hsub.trans hU, rfl⟩

/-- Meridian words whose ordered edge frames evaluate positively on representatives of the
supplied rays. For conormal rays, this is positivity for the corresponding joint orientations. -/
def positiveJointMeridianWords (ν : C.walls → V →ₗ[ℝ] ℝ) (U : Set V)
    (o : C.joints → Module.Ray ℝ (V [⋀^Fin 2]→ₗ[ℝ] ℝ)) : Set (FreeGroup C.walls) :=
  {w | ∃ (J : C.joints) (x y z : WallComplement (fun P : C.walls => (P : Set V)))
      (e : x ⟶ y) (f : y ⟶ z) (r : z ⟶ x),
      C.IsJointMeridian J x.val y.val z.val ∧ convexHull ℝ {x.val, y.val, z.val} ⊆ U ∧
        0 < (o J).someVector ![y.val - x.val, z.val - x.val] ∧
        w = ((e.toPath.cons f).cons r).crossingWord ν}

/-- Membership in the positive meridian relations is witnessed by an admissible meridian
whose ordered edge frame evaluates positively on the supplied ray's representative. -/
theorem mem_positiveJointMeridianWords {ν : C.walls → V →ₗ[ℝ] ℝ} {U : Set V}
    {o : C.joints → Module.Ray ℝ (V [⋀^Fin 2]→ₗ[ℝ] ℝ)} {w : FreeGroup C.walls} :
    w ∈ C.positiveJointMeridianWords ν U o ↔
      ∃ (J : C.joints) (x y z : WallComplement (fun P : C.walls => (P : Set V)))
        (e : x ⟶ y) (f : y ⟶ z) (r : z ⟶ x),
        C.IsJointMeridian J x.val y.val z.val ∧ convexHull ℝ {x.val, y.val, z.val} ⊆ U ∧
          0 < (o J).someVector ![y.val - x.val, z.val - x.val] ∧
          w = ((e.toPath.cons f).cons r).crossingWord ν := Iff.rfl

/-- Enlarging the region retains its positive meridian relations. -/
theorem positiveJointMeridianWords_mono {ν : C.walls → V →ₗ[ℝ] ℝ} {U U' : Set V}
    {o : C.joints → Module.Ray ℝ (V [⋀^Fin 2]→ₗ[ℝ] ℝ)} (hU : U ⊆ U') :
    C.positiveJointMeridianWords ν U o ⊆ C.positiveJointMeridianWords ν U' o := by
  intro w hw
  obtain ⟨J, x, y, z, e, f, r, hJ, hsub, hpos, rfl⟩ := C.mem_positiveJointMeridianWords.mp hw
  exact C.mem_positiveJointMeridianWords.mpr ⟨J, x, y, z, e, f, r, hJ, hsub.trans hU, hpos, rfl⟩

/-- A positive meridian word is a meridian word in the same region. -/
theorem positiveJointMeridianWords_subset_jointMeridianWords
    {ν : C.walls → V →ₗ[ℝ] ℝ} {U : Set V} {o : C.joints → Module.Ray ℝ (V [⋀^Fin 2]→ₗ[ℝ] ℝ)} :
    C.positiveJointMeridianWords ν U o ⊆ C.jointMeridianWords ν U := by
  intro w hw
  obtain ⟨J, x, y, z, e, f, r, hJ, hsub, -, rfl⟩ := C.mem_positiveJointMeridianWords.mp hw
  exact C.mem_jointMeridianWords.mpr ⟨J, x, y, z, e, f, r, hJ, hsub, rfl⟩

/-- Every relative interior point of a joint in an open region is the centroid of a positive
meridian filled in that region, for a conormal orientation of each joint. -/
theorem exists_centroid_eq_crossingWord_mem_positiveJointMeridianWords
    (ν : C.walls → V →ₗ[ℝ] ℝ) {U : Set V} (hU : IsOpen U)
    (o : C.joints → Module.Ray ℝ (V [⋀^Fin 2]→ₗ[ℝ] ℝ))
    (ho : ∀ J, (o J).IsConormal (affineSpan ℝ (J : Set V)).direction)
    (J : C.joints) {p : V} (hp : p ∈ intrinsicInterior ℝ (J : Set V)) (hpU : p ∈ U) :
    ∃ (x y z : WallComplement (fun P : C.walls => (P : Set V)))
      (e : x ⟶ y) (f : y ⟶ z) (r : z ⟶ x),
      Finset.univ.centroid ℝ ![x.val, y.val, z.val] = p ∧
        ((e.toPath.cons f).cons r).crossingWord ν ∈ C.positiveJointMeridianWords ν U o := by
  obtain ⟨T, hT⟩ := (affineSpan ℝ (J : Set V)).direction.exists_isCompl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU p hpU
  obtain ⟨s, x, y, z, e, f, r, hpos, hc, -, hsub, -, hmer, hpoints, hx, hy, hz⟩ :=
    C.exists_positive_isolating_joint_triangle_with_admissible_boundary J.property hp hT (o J)
      (ho J) hε
  have hs : s.points = ![x.val, y.val, z.val] := by
    ext j
    fin_cases j <;> simp [hx, hy, hz]
  have hframe : (fun j : Fin 2 => s.points j.succ - s.points 0) =
      ![y.val - x.val, z.val - x.val] := by
    ext j
    fin_cases j <;> simp [hx, hy, hz]
  refine ⟨x, y, z, e, f, r, hs ▸ hc, C.mem_positiveJointMeridianWords.mpr
    ⟨J, x, y, z, e, f, r, hmer, hpoints ▸ hsub.trans hball, hframe ▸ hpos, rfl⟩⟩

variable {C} {ν : C.walls → V →ₗ[ℝ] ℝ}
  (hν : ∀ P, (ν P).ker ≤ (affineSpan ℝ (P : Set V)).direction)

/-- The reverse of a triangular boundary is the boundary traversing the reversed edges. -/
private theorem reverse_triangle_boundary {x y z : WallComplement (fun P : C.walls => (P : Set V))}
    (e : x ⟶ y) (f : y ⟶ z) (r : z ⟶ x) :
    ((e.toPath.cons f).cons r).reverse =
      ((Quiver.reverse r).toPath.cons (Quiver.reverse f)).cons (Quiver.reverse e) := by
  simp only [← Quiver.Path.comp_toPath_eq_cons, Quiver.Path.reverse_comp,
    Quiver.Path.reverse_toPath, Quiver.Path.comp_assoc]

include hν in
private theorem inv_mem_jointMeridianWords_of_mem {U : Set V} {w : FreeGroup C.walls}
    (hw : w ∈ C.jointMeridianWords ν U) : w⁻¹ ∈ C.jointMeridianWords ν U := by
  obtain ⟨J, x, y, z, e, f, r, hJ, hsub, rfl⟩ := C.mem_jointMeridianWords.mp hw
  refine C.mem_jointMeridianWords.mpr ⟨J, x, z, y, Quiver.reverse r, Quiver.reverse f,
    Quiver.reverse e, hJ.swap, ?_, ?_⟩
  · rwa [pair_comm z.val y.val]
  · rw [← reverse_triangle_boundary, Quiver.Path.crossingWord_reverse _ ν hν]

include hν in
/-- If each wall functional's kernel lies in its wall direction, the meridian words of a region
are closed under inversion: the inverse is the word of the same triangle traversed with its last
two vertices exchanged. -/
theorem inv_mem_jointMeridianWords {U : Set V} {w : FreeGroup C.walls} :
    w⁻¹ ∈ C.jointMeridianWords ν U ↔ w ∈ C.jointMeridianWords ν U :=
  ⟨fun hw => inv_inv w ▸ inv_mem_jointMeridianWords_of_mem hν hw,
    inv_mem_jointMeridianWords_of_mem hν⟩

include hν in
/-- If each wall functional's kernel lies in its wall direction and the chosen joint
orientations are conormal, the positive meridian words and all meridian words of a region have
equal normal closures. A meridian with negative orientation is the inverse of the positive one
obtained by exchanging its last two vertices. -/
theorem normalClosure_positiveJointMeridianWords_eq_normalClosure_jointMeridianWords {U : Set V}
    (o : C.joints → Module.Ray ℝ (V [⋀^Fin 2]→ₗ[ℝ] ℝ))
    (ho : ∀ J, (o J).IsConormal (affineSpan ℝ (J : Set V)).direction) :
    Subgroup.normalClosure (C.positiveJointMeridianWords ν U o) =
      Subgroup.normalClosure (C.jointMeridianWords ν U) := by
  apply le_antisymm
  · exact Subgroup.normalClosure_mono C.positiveJointMeridianWords_subset_jointMeridianWords
  · apply Subgroup.normalClosure_le_normal
    intro w hw
    obtain ⟨J, x, y, z, e, f, r, hJ, hsub, rfl⟩ := C.mem_jointMeridianWords.mp hw
    have hne := hJ.conormal_apply_ne_zero (ho J)
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hswap : ![z.val - x.val, y.val - x.val] =
          ![y.val - x.val, z.val - x.val] ∘ Equiv.swap (0 : Fin 2) 1 :=
        (Matrix.cons_cons_comp_swap_zero_one _ _ ![]).symm
      have hp : 0 < (o J).someVector ![z.val - x.val, y.val - x.val] := by
        rw [hswap, (o J).someVector.map_swap _ (by decide : (0 : Fin 2) ≠ 1)]
        exact neg_pos.mpr hneg
      have hsub' : convexHull ℝ {x.val, z.val, y.val} ⊆ U := by
        rwa [pair_comm z.val y.val]
      have hrev : ((e.toPath.cons f).cons r).reverse.crossingWord ν ∈
          C.positiveJointMeridianWords ν U o := by
        rw [reverse_triangle_boundary]
        exact C.mem_positiveJointMeridianWords.mpr ⟨J, x, z, y, _, _, _, hJ.swap, hsub', hp, rfl⟩
      have hmem := (Subgroup.normalClosure (C.positiveJointMeridianWords ν U o)).inv_mem
        (Subgroup.subset_normalClosure hrev)
      apply SetLike.mem_coe.mpr
      simpa only [Quiver.Path.crossingWord_reverse _ ν hν, inv_inv] using hmem
    · exact Subgroup.subset_normalClosure (C.mem_positiveJointMeridianWords.mpr
        ⟨J, x, y, z, e, f, r, hJ, hsub, hpos, rfl⟩)

include hν in
private theorem exists_ball_crossingWord_mem_normalClosure_jointMeridianWords
    {U : Set V} (hU : IsOpen U) {q : V} (hq : q ∈ U)
    (h3 : q ∉ (C.wallSubcomplex.codimensionGE 3).support) :
    ∃ ρ > 0, ∀ {x : WallComplement (fun P : C.walls => (P : Set V))}
      (p : AdmissiblePLPath x x), (∀ u ∈ p.vertices, u.val ∈ Metric.ball q ρ) →
        p.crossingWord ν ∈ Subgroup.normalClosure (C.jointMeridianWords ν U) := by
  by_cases hs : q ∈ singularSupport (fun P : C.walls => (P : Set V))
  · obtain ⟨J, hJ, hqJ⟩ := C.exists_joint_of_mem_singularSupport hs h3
    obtain ⟨hJ', P, hP, hJP⟩ := C.mem_joints_wallSubcomplex.mp hJ
    obtain ⟨ρ, hρ, hskel, hmeridian⟩ :=
      C.exists_ball_admissible_triangle_inter_joint hJ' (P := ⟨P, hP⟩) hJP hqJ
    obtain ⟨s, hs, hsU⟩ := Metric.isOpen_iff.mp hU q hq
    have hsmall := Metric.ball_subset_ball (min_le_left ρ s) (x := q)
    have hball : Metric.ball q (min ρ s) ⊆ U :=
      (Metric.ball_subset_ball (min_le_right ρ s)).trans hsU
    refine ⟨min ρ s, lt_min hρ hs, fun p hp => ?_⟩
    refine Subgroup.normalClosure_le_normal (fun w hw => ?_)
      (p.crossingWord_mem_normalClosure_transverseTriangleWords ν hν Metric.isOpen_ball
        (convex_ball _ _) hp)
    obtain ⟨x, y, z, e, f, r, hT, -, -, rfl⟩ := C.mem_transverseTriangleWords.mp hw
    have hT' := hT.trans hsmall
    rcases (convexHull ℝ {x.val, y.val, z.val} ∩ J).eq_empty_or_nonempty with hempty | hmeet
    · have hreg : Disjoint (convexHull ℝ {x.val, y.val, z.val})
          (singularSupport (fun P : C.walls => (P : Set V))) :=
        (disjoint_iff_inter_eq_empty.mpr ((Set.inter_eq_inter_mono_left hskel hT').trans hempty))
          |>.mono_right C.singularSupport_walls_subset_support_codimensionGE
      rw [C.crossingWord_triangle_eq_one_of_disjoint_singularSupport ν hν e f r hreg]
      exact one_mem _
    · exact Subgroup.subset_normalClosure (C.mem_jointMeridianWords.mpr
        ⟨⟨J, hJ'⟩, x, y, z, e, f, r, hmeridian e f r hT' hmeet, hT.trans hball, rfl⟩)
  · obtain ⟨ρ, hρ, hloop⟩ := C.exists_ball_crossingWord_loop_eq_one ν hν hs
    exact ⟨ρ, hρ, fun p hp => (hloop p hp).symm ▸ one_mem _⟩

include hν in
/-- A triangle with admissible boundary filled in an open region has word in the normal
closure of the region's joint meridians if the filling avoids the codimension-at-least-three
skeleton of the wall subcomplex and each wall functional's kernel lies in its wall direction. -/
theorem crossingWord_triangle_mem_normalClosure_jointMeridianWords
    {U : Set V} (hU : IsOpen U) {x y z : WallComplement (fun P : C.walls => (P : Set V))}
    (e : x ⟶ y) (f : y ⟶ z) (r : z ⟶ x)
    (hsub : convexHull ℝ {x.val, y.val, z.val} ⊆ U)
    (havoid : Disjoint (convexHull ℝ {x.val, y.val, z.val})
      (C.wallSubcomplex.codimensionGE 3).support) :
    ((e.toPath.cons f).cons r).crossingWord ν ∈
      Subgroup.normalClosure (C.jointMeridianWords ν U) := by
  choose ρ hρ hlocal using fun q : convexHull ℝ {x.val, y.val, z.val} =>
    exists_ball_crossingWord_mem_normalClosure_jointMeridianWords hν hU (hsub q.property)
      (havoid.notMem_of_mem_left q.property)
  exact C.crossingWord_triangle_mem_of_cover ν hν _ e f r (fun q => Metric.ball q.val (ρ q))
    (fun q hq => ⟨⟨q, hq⟩, Metric.ball_mem_nhds _ (hρ ⟨q, hq⟩)⟩)
    (fun q _ p hp => hlocal q p hp)

end TauCeti.FinitePolyhedralComplex

namespace Quiver.Path

open TauCeti (AdmissiblePLPath FinitePolyhedralComplex WallComplement)

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : TauCeti.Toric.IsIntegralLattice i} {C : FinitePolyhedralComplex h}
  {x y : WallComplement (fun P : C.walls => (P : Set V))}
  {ν : C.walls → V →ₗ[ℝ] ℝ} (hν : ∀ P, (ν P).ker ≤ (affineSpan ℝ (P : Set V)).direction)

include hν in
/-- The crossing word of an admissible loop in a convex open set reduces to the words of
isolating triangular meridians filled in that set when each wall functional's kernel lies
in its wall direction. -/
theorem crossingWord_mem_normalClosure_jointMeridianWords (p : AdmissiblePLPath x x)
    {U : Set V} (hU : IsOpen U) (hUc : Convex ℝ U) (hp : ∀ u ∈ p.vertices, u.val ∈ U) :
    p.crossingWord ν ∈ Subgroup.normalClosure (C.jointMeridianWords ν U) := by
  refine Subgroup.normalClosure_le_normal (fun w hw => ?_)
    (p.crossingWord_mem_normalClosure_transverseTriangleWords ν hν hU hUc hp)
  obtain ⟨x, y, z, e, f, r, hinside, havoid, -, rfl⟩ := C.mem_transverseTriangleWords.mp hw
  exact FinitePolyhedralComplex.crossingWord_triangle_mem_normalClosure_jointMeridianWords
    hν hU e f r hinside havoid

include hν in
/-- Paths homotopic relative to their endpoints inside an open region have equal crossing
words modulo the normal closure of the meridians filled inside that region when each wall
functional's kernel lies in its wall direction. -/
theorem inv_crossingWord_mul_crossingWord_mem_normalClosure_jointMeridianWords
    (p q : AdmissiblePLPath x y) (F : p.toContinuousPath.Homotopy q.toContinuousPath)
    {U : Set V} (hU : IsOpen U) (hF : range F ⊆ U) :
    (p.crossingWord ν)⁻¹ * q.crossingWord ν ∈
      Subgroup.normalClosure (C.jointMeridianWords ν U) := by
  choose ρ hρ hball using fun z => Metric.isOpen_iff.mp hU (F z) (hF (mem_range_self z))
  apply p.inv_crossingWord_mul_crossingWord_mem_of_homotopy q ν hν _ F
    (fun z => Metric.ball (F z) (ρ z)) (fun z => ⟨z, Metric.ball_mem_nhds _ (hρ z)⟩)
  intro z a r hr
  exact Subgroup.normalClosure_mono (C.jointMeridianWords_mono (hball z))
    (r.crossingWord_mem_normalClosure_jointMeridianWords hν Metric.isOpen_ball (convex_ball _ _) hr)

end Quiver.Path

namespace TauCeti.FinitePolyhedralComplex

variable {N V G : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V] [Group G]
  {i : N →+ V} {h : Toric.IsIntegralLattice i} {C : FinitePolyhedralComplex h}
  {ν : C.walls → V →ₗ[ℝ] ℝ} (hν : ∀ P, (ν P).ker ≤ (affineSpan ℝ (P : Set V)).direction)
  (label : C.walls → G)

include hν in
/-- In a convex open region, evaluation on arbitrary group labels depends only on the
endpoints exactly when it kills the region's meridian words, provided each wall
functional's kernel lies in its wall direction. -/
theorem lift_crossingWord_eq_iff_jointMeridianWords_subset_ker_of_isOpen_convex
    {U : Set V} (hU : IsOpen U) (hUc : Convex ℝ U) :
    (∀ ⦃x y : WallComplement (fun P : C.walls => (P : Set V))⦄ (p q : AdmissiblePLPath x y),
      (∀ u ∈ p.vertices, u.val ∈ U) → (∀ u ∈ q.vertices, u.val ∈ U) →
      FreeGroup.lift label (p.crossingWord ν) = FreeGroup.lift label (q.crossingWord ν)) ↔
      C.jointMeridianWords ν U ⊆ (FreeGroup.lift label).ker := by
  constructor
  · intro h w hw
    obtain ⟨J, x, y, z, e, f, r, -, hsub, rfl⟩ := C.mem_jointMeridianWords.mp hw
    have hx : x.val ∈ U := hsub (subset_convexHull ℝ _ (by simp))
    have hy : y.val ∈ U := hsub (subset_convexHull ℝ _ (by simp))
    have hz : z.val ∈ U := hsub (subset_convexHull ℝ _ (by simp))
    apply MonoidHom.mem_ker.mpr
    simpa only [Quiver.Path.crossingWord_nil, map_one] using
      h ((e.toPath.cons f).cons r) .nil (by
        simp [Quiver.Path.vertices_cons, Quiver.Path.vertices_toPath, hx, hy, hz])
        (by simpa using hx)
  · intro hm x y p q hp hq
    have hp' : ∀ u ∈ p.reverse.vertices, u.val ∈ U := by
      simpa only [Quiver.Path.vertices_reverse, List.mem_reverse] using hp
    have hloop := (q.comp p.reverse).crossingWord_mem_normalClosure_jointMeridianWords hν hU hUc
      (fun u hu => ((Quiver.Path.mem_vertices_comp _ _).mp hu).elim (hq u) (hp' u))
    have he := MonoidHom.mem_ker.mp (Subgroup.normalClosure_le_normal hm hloop)
    simpa only [Quiver.Path.crossingWord_comp, Quiver.Path.crossingWord_reverse _ _ hν,
      map_mul, map_inv, inv_mul_eq_one] using he

include hν in
/-- In the whole space, evaluation on arbitrary group labels is independent of the path
exactly when it kills every meridian word, provided each wall functional's kernel lies
in its wall direction. -/
theorem lift_crossingWord_eq_iff_jointMeridianWords_subset_ker :
    (∀ ⦃x y : WallComplement (fun P : C.walls => (P : Set V))⦄ (p q : AdmissiblePLPath x y),
      FreeGroup.lift label (p.crossingWord ν) = FreeGroup.lift label (q.crossingWord ν)) ↔
      C.jointMeridianWords ν Set.univ ⊆ (FreeGroup.lift label).ker := by
  simpa only [mem_univ, implies_true, true_implies] using
    lift_crossingWord_eq_iff_jointMeridianWords_subset_ker_of_isOpen_convex hν label
      isOpen_univ (convex_univ : Convex ℝ (Set.univ : Set V))

include hν in
/-- Cooriented wall transport is consistent exactly when evaluation on the labels kills
every meridian word. Wall labels on a common affine span must commute, and each wall
functional's kernel must lie in its wall direction. -/
theorem isConsistent_iff_jointMeridianWords_subset_ker
    (hcomm : ∀ P Q : C.walls, affineSpan ℝ (P : Set V) = affineSpan ℝ (Q : Set V) →
      Commute (label P) (label Q)) :
    WallComplement.IsConsistent ν label hcomm ↔
      C.jointMeridianWords ν Set.univ ⊆ (FreeGroup.lift label).ker := by
  simpa only [WallComplement.isConsistent_iff, Quiver.Path.lift_crossingWord _ ν label hcomm] using
    lift_crossingWord_eq_iff_jointMeridianWords_subset_ker hν label

include hν in
/-- For conormal joint orientations it suffices to check positive meridians for consistent
wall transport. Wall labels on a common affine span must commute, and each wall functional's
kernel must lie in its wall direction. -/
theorem isConsistent_iff_positiveJointMeridianWords_subset_ker
    (hcomm : ∀ P Q : C.walls, affineSpan ℝ (P : Set V) = affineSpan ℝ (Q : Set V) →
      Commute (label P) (label Q))
    (o : C.joints → Module.Ray ℝ (V [⋀^Fin 2]→ₗ[ℝ] ℝ))
    (ho : ∀ J, (o J).IsConormal (affineSpan ℝ (J : Set V)).direction) :
    WallComplement.IsConsistent ν label hcomm ↔
      C.positiveJointMeridianWords ν Set.univ o ⊆ (FreeGroup.lift label).ker := by
  rw [isConsistent_iff_jointMeridianWords_subset_ker hν label hcomm,
    Subgroup.normalClosure_subset_iff, Subgroup.normalClosure_subset_iff,
    normalClosure_positiveJointMeridianWords_eq_normalClosure_jointMeridianWords hν o ho]

end TauCeti.FinitePolyhedralComplex
