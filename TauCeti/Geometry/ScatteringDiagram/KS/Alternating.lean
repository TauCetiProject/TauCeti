/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Combinatorics.Quiver.Vertices

public import TauCeti.Geometry.Convex.PolyhedralComplex.HyperplanePair
public import TauCeti.Geometry.ScatteringDiagram.KS.Completion
import TauCeti.Algebra.Order.Ring.Basic
import TauCeti.Topology.Algebra.Indicator
import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.LocalProduct

/-!
# Completed diagrams whose complexes alternate

Fix nonzero allowed degrees `a` and `b` and a completed BCH group element `x` whose every
cutoff projection lies in the label subgroup of `{θ | s.evaluation θ b = 0}`. Cut the dual
space by that hyperplane at even cutoffs and by both `{θ | s.evaluation θ b = 0}` and
`{θ | s.evaluation θ a = 0}` at odd cutoffs, placing the order-`k` projection of `x` on walls
inside `{θ | s.evaluation θ b = 0}` and `1` on the remaining walls.

On both stages, admissible path products are ratios of negative half-space indicators at
the endpoints (`pathProduct_stageKS`). Hence every level is consistent,
successive levels satisfy the compatibility axiom (`CompletedDiagram.alternating`), and chamber
transport recovers `x` (`transport_alternating`). Whenever some point annihilates `b` but not
`a`, the sequence of complexes does not stabilize (`not_eventually_alternatingComplex_eq`),
yielding `exists_completedDiagram_not_eventually_eq_orthant` on the two-dimensional orthant.

## References

* T. Bridgeland, *Scattering diagrams, Hall algebras and stability conditions*, Definition 2.3,
  [arXiv:1603.00416v4](https://arxiv.org/abs/1603.00416v4).
* Adapted from `Mei/Geometry/ScatteringDiagram/HyperplanePair.lean` and
  `Mei/Geometry/ScatteringDiagram/KS/Completion/Alternating.lean` in
  [yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
  `89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0).
  Original copyright (c) 2026 Mei contributors. Original author: Claude.
-/

public section

noncomputable section

open Set Filter Topology
open TauCeti.CompletedGroup (projection)
open TauCeti.FinitePolyhedralComplex TauCeti.WallComplement

namespace TauCeti.CompletedDiagram

section Stage

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : (N →+ ℤ) →+ V} {h : Toric.IsIntegralLattice i}

open KSSpace

/-- The complex of a stage: `ker (s.normal b)` for `true`, and both `ker (s.normal b)` and
`ker (s.normal a)` for `false`. -/
def stageComplex (s : KSSpace h) (a b : N) : Bool → FinitePolyhedralComplex h
  | true => hyperplaneComplex (normalCLM s b) (isRationalFunctional_normalCLM s b)
  | false => hyperplanePairComplex (normalCLM s b) (normalCLM s a)
      (isRationalFunctional_normalCLM s b) (isRationalFunctional_normalCLM s a)

theorem stageComplex_true (s : KSSpace h) (a b : N) :
    stageComplex s a b true =
      hyperplaneComplex (normalCLM s b) (isRationalFunctional_normalCLM s b) := (rfl)

theorem stageComplex_false (s : KSSpace h) (a b : N) :
    stageComplex s a b false = hyperplanePairComplex (normalCLM s b) (normalCLM s a)
      (isRationalFunctional_normalCLM s b) (isRationalFunctional_normalCLM s a) := (rfl)

/-- The complex at cutoff `k`: one hyperplane at even cutoffs and two at odd ones. -/
def alternatingComplex (s : KSSpace h) (a b : N) (k : ℕ) : FinitePolyhedralComplex h :=
  stageComplex s a b (decide (Even k))

theorem alternatingComplex_def (s : KSSpace h) (a b : N) (k : ℕ) :
    alternatingComplex s a b k = stageComplex s a b (decide (Even k)) := (rfl)

/-- At even cutoffs the alternating complex is the one-hyperplane stage. -/
@[simp] theorem alternatingComplex_two_mul (s : KSSpace h) (a b : N) (m : ℕ) :
    alternatingComplex s a b (2 * m) = stageComplex s a b true := by simp [alternatingComplex]

/-- At odd cutoffs the alternating complex is the two-hyperplane stage. -/
@[simp] theorem alternatingComplex_two_mul_add_one (s : KSSpace h) (a b : N) (m : ℕ) :
    alternatingComplex s a b (2 * m + 1) = stageComplex s a b false := by simp [alternatingComplex]

/-- Every wall of the one-hyperplane stage is `ker (s.normal b)`. -/
theorem eq_ker_of_mem_stageComplex_true_walls {s : KSSpace h} {a b : N} {P : Set V}
    (hP : P ∈ (stageComplex s a b true).walls) : P = {θ | s.evaluation θ b = 0} := by
  rw [stageComplex_true] at hP
  simpa only [normalCLM_apply] using eq_ker_of_mem_hyperplaneComplex_walls _ hP

/-- When `s.normal b ≠ 0`, `ker (s.normal b)` is the unique wall of the one-hyperplane stage. -/
theorem mem_stageComplex_true_walls_iff {s : KSSpace h} {a b : N} (hb : s.normal b ≠ 0)
    {P : Set V} : P ∈ (stageComplex s a b true).walls ↔ P = {θ | s.evaluation θ b = 0} := by
  rw [stageComplex_true]
  simpa only [normalCLM_apply] using
    mem_hyperplaneComplex_walls_iff (isRationalFunctional_normalCLM s b) (normalCLM_ne_zero hb)

/-- Every wall of the two-hyperplane stage lies in `ker (s.normal b)` or `ker (s.normal a)`. -/
theorem subset_ker_or_subset_ker_of_mem_stageComplex_false_walls {s : KSSpace h} {a b : N}
    {P : Set V}
    (hP : P ∈ (stageComplex s a b false).walls) :
    P ⊆ {θ | s.evaluation θ b = 0} ∨ P ⊆ {θ | s.evaluation θ a = 0} := by
  rw [stageComplex_false] at hP
  simpa only [normalCLM_apply] using
    subset_ker_or_subset_ker_of_mem_hyperplanePairComplex_walls _ _ hP

/-- When `s.normal b ≠ 0`, every point of `ker (s.normal b)` belongs to a wall of the
two-hyperplane stage contained in `ker (s.normal b)`. -/
theorem exists_mem_stageComplex_false_walls_subset_ker {s : KSSpace h} {a b : N}
    (hb : s.normal b ≠ 0) {θ : V} (hθ : s.evaluation θ b = 0) :
    ∃ P ∈ (stageComplex s a b false).walls, θ ∈ P ∧ P ⊆ {v | s.evaluation v b = 0} := by
  rw [stageComplex_false]
  obtain ⟨P, hP, hθP, hPb⟩ := exists_mem_hyperplanePairComplex_walls_subset_ker_left
    (isRationalFunctional_normalCLM s b) (isRationalFunctional_normalCLM s a)
    (normalCLM_ne_zero hb) ((normalCLM_apply s b θ).trans hθ)
  exact ⟨P, hP, hθP, fun v hv => (normalCLM_apply s b v).symm.trans (hPb hv)⟩

/-- The alternating sequence of complexes never stabilizes when some point annihilates `b` but
not `a`. -/
theorem not_eventually_alternatingComplex_eq {s : KSSpace h} {a b : N}
    (hab : ∃ θ : V, s.evaluation θ b = 0 ∧ s.evaluation θ a ≠ 0) :
    ¬ ∃ K, ∀ k ≥ K, alternatingComplex s a b k = alternatingComplex s a b K := by
  rintro ⟨K, hK⟩
  obtain ⟨θ₀, hθb, hθa⟩ := hab
  have heq : stageComplex s a b true = stageComplex s a b false := by
    rw [← alternatingComplex_two_mul s a b K, ← alternatingComplex_two_mul_add_one s a b K,
      hK (2 * K) (by omega), hK (2 * K + 1) (by omega)]
  exact hyperplaneComplex_ne_hyperplanePairComplex _ _
    ((normalCLM_apply s b θ₀).trans hθb) (fun h0 => hθa ((normalCLM_apply s a θ₀).symm.trans h0))
    heq

end Stage

end TauCeti.CompletedDiagram

namespace TauCeti.CompletedDiagram

open WallComplement

section Diagram

variable {N V R L : Type*} [AddCommGroup N] [DecidableEq N]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CommRing R] [SMul ℚ R]
  [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  {i : (N →+ ℤ) →+ V} {h : Toric.IsIntegralLattice i}
  (s : KSSpace h) (d : PositiveDegrees N) (ℒ : N → Submodule R L)
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ] {a b : N}

open scoped Classical in
/-- The order-`k` KS complex of a stage: walls inside `ker (s.normal b)` carry `g` and are
cooriented by `b`, while the remaining walls of the two-hyperplane stage carry `1` and are
cooriented by `a`. -/
def stageKS (hb : b ∈ d.monoid) (hb0 : b ≠ 0) (ha : a ∈ d.monoid) (ha0 : a ≠ 0) {k : ℕ}
    (g : BCHGroup (d.truncatedLie ℒ k))
    (hg : g ∈ s.labelSubgroup d ℒ {θ | s.evaluation θ b = 0} k) :
    ∀ t : Bool, KSComplex s d ℒ (stageComplex s a b t) k
  | true =>
    { isConical := isConical_hyperplaneComplex _
      degree _ := ⟨b, hb, hb0⟩
      normal_eq_zero P _ hθ := by simpa [eq_ker_of_mem_stageComplex_true_walls P.property] using hθ
      label _ := g
      label_mem P := by rw [eq_ker_of_mem_stageComplex_true_walls P.property]; exact hg }
  | false =>
    { isConical := isConical_hyperplanePairComplex _ _
      degree Q := if (Q : Set V) ⊆ {θ | s.evaluation θ b = 0} then ⟨b, hb, hb0⟩ else ⟨a, ha, ha0⟩
      normal_eq_zero Q _ hθ := by
        by_cases hQ : (Q : Set V) ⊆ {θ | s.evaluation θ b = 0}
        · simpa [hQ] using hQ hθ
        · simpa [hQ] using
            ((subset_ker_or_subset_ker_of_mem_stageComplex_false_walls
              Q.property).resolve_left hQ) hθ
      label Q := if (Q : Set V) ⊆ {θ | s.evaluation θ b = 0} then g else 1
      label_mem Q := by
        by_cases hQ : (Q : Set V) ⊆ {θ | s.evaluation θ b = 0}
        · simpa only [hQ, ↓reduceIte] using s.labelSubgroup_antitone d ℒ k hQ hg
        · simpa only [hQ, ↓reduceIte] using one_mem _ }

section StageKS

variable (hb : b ∈ d.monoid) (hb0 : b ≠ 0) (ha : a ∈ d.monoid) (ha0 : a ≠ 0) {k : ℕ}
  (g : BCHGroup (d.truncatedLie ℒ k))
  (hg : g ∈ s.labelSubgroup d ℒ {θ | s.evaluation θ b = 0} k)

/-- At the one-hyperplane stage, every wall has degree `b`. -/
@[simp] theorem stageKS_true_degree (P : (stageComplex s a b true).walls) :
    ((stageKS s d ℒ hb hb0 ha ha0 g hg true).degree P : N) = b := (rfl)

/-- At the two-hyperplane stage, walls inside `ker (s.normal b)` have degree `b`. -/
@[simp] theorem stageKS_false_degree_of_subset {Q : (stageComplex s a b false).walls}
    (hQ : (Q : Set V) ⊆ {θ | s.evaluation θ b = 0}) :
    ((stageKS s d ℒ hb hb0 ha ha0 g hg false).degree Q : N) = b := by classical simp [stageKS, hQ]

/-- At the two-hyperplane stage, walls outside `ker (s.normal b)` have degree `a`. -/
@[simp] theorem stageKS_false_degree_of_not_subset {Q : (stageComplex s a b false).walls}
    (hQ : ¬ (Q : Set V) ⊆ {θ | s.evaluation θ b = 0}) :
    ((stageKS s d ℒ hb hb0 ha ha0 g hg false).degree Q : N) = a := by classical simp [stageKS, hQ]

/-- At the one-hyperplane stage, every wall carries `g`. -/
@[simp] theorem stageKS_true_label (P : (stageComplex s a b true).walls) :
    (stageKS s d ℒ hb hb0 ha ha0 g hg true).label P = g := (rfl)

/-- At the two-hyperplane stage, walls inside `ker (s.normal b)` carry `g`. -/
@[simp] theorem stageKS_false_label_of_subset {Q : (stageComplex s a b false).walls}
    (hQ : (Q : Set V) ⊆ {θ | s.evaluation θ b = 0}) :
    (stageKS s d ℒ hb hb0 ha ha0 g hg false).label Q = g := by classical simp [stageKS, hQ]

/-- At the two-hyperplane stage, walls outside `ker (s.normal b)` carry `1`. -/
@[simp] theorem stageKS_false_label_of_not_subset {Q : (stageComplex s a b false).walls}
    (hQ : ¬ (Q : Set V) ⊆ {θ | s.evaluation θ b = 0}) :
    (stageKS s d ℒ hb hb0 ha ha0 g hg false).label Q = 1 := by classical simp [stageKS, hQ]

/-- The label of a wall contained in the distinguished kernel at either stage. -/
theorem stageKS_label_of_subset (t : Bool) {P : (stageComplex s a b t).walls}
    (hP : (P : Set V) ⊆ {θ | s.evaluation θ b = 0}) :
    (stageKS s d ℒ hb hb0 ha ha0 g hg t).label P = g := by
  cases t
  · exact stageKS_false_label_of_subset _ _ _ _ _ _ _ _ _ hP
  · exact stageKS_true_label ..

/-- The label of a wall not contained in the distinguished kernel at either stage. -/
theorem stageKS_label_of_not_subset (t : Bool) {P : (stageComplex s a b t).walls}
    (hP : ¬ (P : Set V) ⊆ {θ | s.evaluation θ b = 0}) :
    (stageKS s d ℒ hb hb0 ha ha0 g hg t).label P = 1 := by
  cases t
  · exact stageKS_false_label_of_not_subset _ _ _ _ _ _ _ _ _ hP
  · exact (hP (eq_ker_of_mem_stageComplex_true_walls P.property).le).elim

/-- The degree of a wall contained in the distinguished kernel at either stage. -/
theorem stageKS_degree_of_subset (t : Bool) {P : (stageComplex s a b t).walls}
    (hP : (P : Set V) ⊆ {θ | s.evaluation θ b = 0}) :
    ((stageKS s d ℒ hb hb0 ha ha0 g hg t).degree P : N) = b := by
  cases t
  · exact stageKS_false_degree_of_subset _ _ _ _ _ _ _ _ _ hP
  · exact stageKS_true_degree ..

/-- The degree of a wall not contained in the distinguished kernel at either stage. -/
theorem stageKS_degree_of_not_subset (t : Bool) {P : (stageComplex s a b t).walls}
    (hP : ¬ (P : Set V) ⊆ {θ | s.evaluation θ b = 0}) :
    ((stageKS s d ℒ hb hb0 ha ha0 g hg t).degree P : N) = a := by
  cases t
  · exact stageKS_false_degree_of_not_subset _ _ _ _ _ _ _ _ _ hP
  · exact (hP (eq_ker_of_mem_stageComplex_true_walls P.property).le).elim

omit [DecidableEq N] in
private theorem evaluation_ne_zero_of_notMem_stageComplex_walls (hb_ne : s.normal b ≠ 0) (t : Bool)
    {θ : V} (hθ : ∀ P : (stageComplex s a b t).walls, θ ∉ (P : Set V)) : s.evaluation θ b ≠ 0 := by
  intro h0
  cases t
  · obtain ⟨P, hP, hθP, -⟩ := exists_mem_stageComplex_false_walls_subset_ker (a := a) hb_ne h0
    exact hθ ⟨P, hP⟩ hθP
  · exact hθ ⟨{v | s.evaluation v b = 0}, (mem_stageComplex_true_walls_iff hb_ne).mpr rfl⟩ h0

private theorem crossingLetter_stageKS_of_subset (t : Bool) {P : (stageComplex s a b t).walls}
    (hP : (P : Set V) ⊆ {θ | s.evaluation θ b = 0})
    (u v : WallComplement (fun Q : (stageComplex s a b t).walls => (Q : Set V)))
    {r : ℝ} (hr : (P, r) ∈ crossings u v) :
    FreeGroup.lift (stageKS s d ℒ hb hb0 ha ha0 g hg t).label
        ((stageComplex s a b t).crossingLetter
          (fun Q => s.normal ((stageKS s d ℒ hb hb0 ha ha0 g hg t).degree Q)) u v P) =
      {v | s.normal b v < 0}.mulIndicator (fun _ => g) v.val *
        ({v | s.normal b v < 0}.mulIndicator (fun _ => g) u.val)⁻¹ := by
  have hu : s.normal b u.val ≠ 0 := (s.normal_apply b _).symm ▸
    evaluation_ne_zero_of_notMem_stageComplex_walls s (s.normal_ne_zero d hb hb0) t u.notMem
  have hrI := mem_Ioo_of_mem_crossings hr
  have hz : (1 - r) * s.normal b u.val + r * s.normal b v.val = 0 := by
    have hmem : s.normal b (AffineMap.lineMap u.val v.val r) = 0 :=
      (s.normal_apply b _).trans (hP ((mem_crossings u v P r).mp hr).2)
    simpa only [AffineMap.lineMap_apply_module, map_add, map_smul, smul_eq_mul] using hmem
  have hdeg := stageKS_degree_of_subset s d ℒ hb hb0 ha ha0 g hg t hP
  have hlab := stageKS_label_of_subset s d ℒ hb hb0 ha ha0 g hg t hP
  rw [FinitePolyhedralComplex.crossingLetter_def, hdeg, map_sub]
  rcases opposite_signs_of_convex_combination_eq_zero hrI hu hz with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have hpos := sub_pos.mpr (h₁.trans h₂)
    rw [ite_eq_left hpos, map_inv, FreeGroup.lift_apply_of, hlab,
      Set.mulIndicator_of_notMem (show v.val ∉ {w | s.normal b w < 0} from h₂.le.not_gt),
      Set.mulIndicator_of_mem (show u.val ∈ {w | s.normal b w < 0} from h₁), one_mul]
  · have hneg := sub_neg.mpr (h₂.trans h₁)
    rw [ite_eq_right hneg.asymm, FreeGroup.lift_apply_of, hlab,
      Set.mulIndicator_of_mem (show v.val ∈ {w | s.normal b w < 0} from h₂),
      Set.mulIndicator_of_notMem (show u.val ∉ {w | s.normal b w < 0} from h₁.le.not_gt),
      inv_one, mul_one]

/-- Each stage computes the negative half-space indicator at the target divided by its
value at the source. -/
theorem pathProduct_stageKS (t : Bool)
    {x y : WallComplement (fun P : (stageComplex s a b t).walls => (P : Set V))}
    (p : AdmissiblePLPath x y) :
    (stageKS s d ℒ hb hb0 ha ha0 g hg t).toFiniteWallDiagram.pathProduct p =
      {v | s.normal b v < 0}.mulIndicator (fun _ => g) y.val *
        ({v | s.normal b v < 0}.mulIndicator (fun _ => g) x.val)⁻¹ := by
  have hb_ne := s.normal_ne_zero d hb hb0
  rw [KSComplex.pathProduct_toFiniteWallDiagram]
  let := h.finiteDimensional
  have hc : Continuous (s.normal b) := (s.normal b).continuous_of_finiteDimensional
  refine p.lift_crossingWord_eq_mul_inv_of_local _ _
    (fun θ hθ => hc.continuousAt.eventually_mulIndicator_neg_eq g
      (by simpa only [KSSpace.normal_apply] using
        evaluation_ne_zero_of_notMem_stageComplex_walls s hb_ne t hθ)) fun P θ hθP hreg => ?_
  by_cases hP : (P : Set V) ⊆ {v | s.evaluation v b = 0}
  · exact ⟨1, one_pos, fun u v _ _ ⟨r, hr⟩ =>
      crossingLetter_stageKS_of_subset s d ℒ hb hb0 ha ha0 g hg t hP u v hr⟩
  · cases t with
    | true => exact (hP (eq_ker_of_mem_stageComplex_true_walls P.property).le).elim
    | false =>
      have hθb : s.evaluation θ b ≠ 0 := fun h0 => by
        obtain ⟨Q, hQ, hθQ, hQb⟩ :=
          exists_mem_stageComplex_false_walls_subset_ker (a := a) hb_ne h0
        have hQP : Q = (P : Set V) := congrArg Subtype.val <|
          (stageComplex s a b false).eq_of_mem_wall_of_notMem_singularSupport
            (P := ⟨Q, hQ⟩) hθQ hθP hreg
        exact hP (hQP ▸ hQb)
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
        (hc.continuousAt.eventually_mulIndicator_neg_eq g
          (by simpa only [KSSpace.normal_apply] using hθb : s.normal b θ ≠ 0))
      refine ⟨ε, hε, fun u v hu hv _ => ?_⟩
      rw [hball hu, hball hv, FinitePolyhedralComplex.crossingLetter_eq_zpow]
      simp only [map_zpow, FreeGroup.lift_apply_of,
        stageKS_false_label_of_not_subset s d ℒ hb hb0 ha ha0 g hg hP, one_zpow, mul_inv_cancel]

/-- Both stages are consistent finite KS complexes. -/
theorem isConsistent_stageKS (t : Bool) :
    (stageKS s d ℒ hb hb0 ha ha0 g hg t).toFiniteWallDiagram.IsConsistent :=
  (FiniteWallDiagram.isConsistent_iff_pathProduct_eq_one _).mpr fun _ p => by
    rw [pathProduct_stageKS, mul_inv_cancel]

end StageKS

section Alternating

variable (hb : b ∈ d.monoid) (hb0 : b ≠ 0) (ha : a ∈ d.monoid) (ha0 : a ≠ 0)
  (x : d.completedBCHGroup ℒ)
  (hx : ∀ k, projection k x ∈ s.labelSubgroup d ℒ {θ | s.evaluation θ b = 0} k)

/-- The completed diagram alternating between `ker (s.normal b)` at even cutoffs and both
`ker (s.normal b)` and `ker (s.normal a)` at odd cutoffs, carrying the projections of `x` on
walls inside `ker (s.normal b)` and `1` on the remaining walls. -/
def alternating : CompletedDiagram s d ℒ where
  complex k := stageComplex s a b (decide (Even k))
  level k := stageKS s d ℒ hb hb0 ha ha0 (projection k x) (hx k) (decide (Even k))
  compatible k x₀ y₀ x₁ y₁ p q hpq := by
    have hx₀ := Quiver.Path.map_start_eq_of_map_vertices_eq hpq
    have hy₀ := Quiver.Path.map_end_eq_of_map_vertices_eq hpq
    let g₁ : BCHGroup (d.truncatedLie ℒ (k + 1)) := projection (k + 1) x
    let g₀ : BCHGroup (d.truncatedLie ℒ k) := projection k x
    have hq := pathProduct_stageKS s d ℒ hb hb0 ha ha0 g₁ (hx (k + 1)) (decide (Even (k + 1))) q
    have hp := pathProduct_stageKS s d ℒ hb hb0 ha ha0 g₀ (hx k) (decide (Even k)) p
    rw [KSComplex.pathProduct_truncate (D := stageKS s d ℒ hb hb0 ha ha0 g₁ (hx (k + 1))
      (decide (Even (k + 1)))) (Nat.le_succ k) q, hq, hp]
    rw [map_mul, map_inv, map_mulIndicator, map_mulIndicator]
    have he : BCHGroup.truncationMap d ℒ (Nat.le_succ k) ∘ (fun _ : V => g₁) =
        (fun _ => g₀) := funext fun _ => BCHGroup.truncationMap_projection d ℒ _ x
    rw [he, hx₀, hy₀]

/-- The alternating completed diagram uses `alternatingComplex` at every cutoff. -/
@[simp] theorem alternating_complex (k : ℕ) :
    (alternating s d ℒ hb hb0 ha ha0 x hx).complex k = alternatingComplex s a b k := (rfl)

/-- At cutoff `k` the parity of `k` selects the finite diagram. -/
theorem alternating_level (k : ℕ) :
    (alternating s d ℒ hb hb0 ha ha0 x hx).level k =
      ((alternating_complex s d ℒ hb hb0 ha ha0 x hx k).trans
        (alternatingComplex_def s a b k)).symm ▸
      stageKS s d ℒ hb hb0 ha ha0 (projection k x) (hx k) (decide (Even k)) := (rfl)

@[simp] theorem alternating_level_label_of_subset (k : ℕ)
    {P : ((alternating s d ℒ hb hb0 ha ha0 x hx).complex k).walls}
    (hP : (P : Set V) ⊆ {θ | s.evaluation θ b = 0}) :
    ((alternating s d ℒ hb hb0 ha ha0 x hx).level k).label P = projection k x := by
  rw [alternating_level]
  exact stageKS_label_of_subset s d ℒ hb hb0 ha ha0 _ (hx k) _ hP

@[simp] theorem alternating_level_label_of_not_subset (k : ℕ)
    {P : ((alternating s d ℒ hb hb0 ha ha0 x hx).complex k).walls}
    (hP : ¬ (P : Set V) ⊆ {θ | s.evaluation θ b = 0}) :
    ((alternating s d ℒ hb hb0 ha ha0 x hx).level k).label P = 1 := by
  rw [alternating_level]
  exact stageKS_label_of_not_subset s d ℒ hb hb0 ha ha0 _ (hx k) _ hP

@[simp] theorem alternating_level_degree_of_subset (k : ℕ)
    {P : ((alternating s d ℒ hb hb0 ha ha0 x hx).complex k).walls}
    (hP : (P : Set V) ⊆ {θ | s.evaluation θ b = 0}) :
    (((alternating s d ℒ hb hb0 ha ha0 x hx).level k).degree P : N) = b := by
  rw [alternating_level]
  exact stageKS_degree_of_subset s d ℒ hb hb0 ha ha0 _ (hx k) _ hP

@[simp] theorem alternating_level_degree_of_not_subset (k : ℕ)
    {P : ((alternating s d ℒ hb hb0 ha ha0 x hx).complex k).walls}
    (hP : ¬ (P : Set V) ⊆ {θ | s.evaluation θ b = 0}) :
    (((alternating s d ℒ hb hb0 ha ha0 x hx).level k).degree P : N) = a := by
  rw [alternating_level]
  exact stageKS_degree_of_not_subset s d ℒ hb hb0 ha ha0 _ (hx k) _ hP

/-- The alternating completed diagram is consistent. -/
theorem isConsistent_alternating : (alternating s d ℒ hb hb0 ha ha0 x hx).IsConsistent :=
  (CompletedDiagram.isConsistent_iff _).mpr fun k =>
    isConsistent_stageKS s d ℒ hb hb0 ha ha0 (projection k x) (hx k) (decide (Even k))

/-- Positive-to-negative chamber transport of the alternating completed diagram recovers `x`. -/
@[simp] theorem transport_alternating :
    (isConsistent_alternating s d ℒ hb hb0 ha ha0 x hx).transport
      (alternating s d ℒ hb hb0 ha ha0 x hx).degreePoint
      (alternating s d ℒ hb hb0 ha ha0 x hx).negDegreePoint = x := by
  apply CompletedGroup.ext
  intro k
  obtain ⟨p, _⟩ := (alternating s d ℒ hb hb0 ha ha0 x hx).exists_path_length_eq_two _ _
  rw [(isConsistent_alternating s d ℒ hb hb0 ha ha0 x hx).projection_transport k
    ((CommonWallComplement.projectPrefunctor k).mapPath p)]
  have hpos : 0 < s.normal b (s.degreePoint d) := s.normal_degreePoint_pos d hb hb0
  have hneg : s.normal b (-s.degreePoint d) < 0 := by simpa only [map_neg, neg_lt_zero] using hpos
  let g₀ : BCHGroup (d.truncatedLie ℒ k) := projection k x
  have hprod := pathProduct_stageKS s d ℒ hb hb0 ha ha0 g₀ (hx k) (decide (Even k))
    ((CommonWallComplement.projectPrefunctor k).mapPath p)
  simp only [CommonWallComplement.projectPrefunctor_obj, CommonWallComplement.project_val,
    CompletedDiagram.degreePoint_val, CompletedDiagram.negDegreePoint_val] at hprod
  rw [Set.mulIndicator_of_mem (show -s.degreePoint d ∈ {w | s.normal b w < 0} from hneg),
    Set.mulIndicator_of_notMem (show s.degreePoint d ∉ {w | s.normal b w < 0} from hpos.le.not_gt)]
    at hprod
  rw [alternating_level]
  simp only [inv_one, mul_one] at hprod
  exact hprod

end Alternating

end Diagram

section Orthant

variable {V R L : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CommRing R] [SMul ℚ R]
  [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  {i : ((Fin 2 → ℤ) →+ ℤ) →+ V} {h : Toric.IsIntegralLattice i}
  (s : KSSpace h) (ℒ : (Fin 2 → ℤ) → Submodule R L) [GradedLieAlgebra ℒ]
  [IsPositiveGrading (PositiveDegrees.orthant (Fin 2)) ℒ]

/-- On `N = ℤ²` with `P = ℕ²`, any completed BCH element `x` whose projections lie in the label
subgroup of `e₂⊥` is realized by a consistent `CompletedDiagram` whose even complexes are cut out
by `e₂⊥`, whose odd complexes are cut out by `e₁⊥` and `e₂⊥`, whose chamber transport is `x`, and
whose complexes do not eventually stabilize. -/
theorem exists_completedDiagram_not_eventually_eq_orthant
    (x : (PositiveDegrees.orthant (Fin 2)).completedBCHGroup ℒ)
    (hx : ∀ k, projection k x ∈ s.labelSubgroup (PositiveDegrees.orthant (Fin 2)) ℒ
      {θ | s.evaluation θ (Pi.single 1 1) = 0} k) :
    ∃ (D : CompletedDiagram s (PositiveDegrees.orthant (Fin 2)) ℒ) (hD : D.IsConsistent),
      (∀ m, D.complex (2 * m) = stageComplex s (Pi.single 0 1) (Pi.single 1 1) true) ∧
      (∀ m, D.complex (2 * m + 1) = stageComplex s (Pi.single 0 1) (Pi.single 1 1) false) ∧
      hD.transport D.degreePoint D.negDegreePoint = x ∧
      ¬ ∃ K, ∀ k ≥ K, D.complex k = D.complex K := by
  have hmem (j : Fin 2) :
      (Pi.single j 1 : Fin 2 → ℤ) ∈ (PositiveDegrees.orthant (Fin 2)).monoid :=
    PositiveDegrees.mem_orthant_monoid.mpr fun j' => by by_cases hj : j' = j <;> simp [hj]
  have hne (j : Fin 2) : (Pi.single j 1 : Fin 2 → ℤ) ≠ 0 := by simp [Pi.single_eq_zero_iff]
  refine ⟨alternating s _ ℒ (hmem 1) (hne 1) (hmem 0) (hne 0) x hx,
    isConsistent_alternating s _ ℒ (hmem 1) (hne 1) (hmem 0) (hne 0) x hx,
    fun m => alternatingComplex_two_mul s _ _ m,
    fun m => alternatingComplex_two_mul_add_one s _ _ m,
    transport_alternating s _ ℒ (hmem 1) (hne 1) (hmem 0) (hne 0) x hx,
    not_eventually_alternatingComplex_eq
      ⟨s.evaluation.symm ((Int.castAddHom ℝ).comp (Pi.evalAddMonoidHom (fun _ : Fin 2 => ℤ) 0)),
        by simp, by simp⟩⟩

end Orthant

end TauCeti.CompletedDiagram
