/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.MetricSpace.Polish
public import TauCeti.Topology.MetricSpace.CodedTree

/-!
# Admissible codes for the Brownian snake and descent to the coded tree

In the Brownian snake, a contour `g ∈ C(I, ℝ)` encodes the lifetime of the stopped path along
the exploration interval `I = [0, 1]`, and a function `z ∈ C(I, X)` records the tip labels. A
contour is a **good contour** (`GoodContour g`) if `g ≥ 0` everywhere and `g 0 = g 1 = 0`. A label
function `z` is **compatible** with `g` (`Compatible g z`) if `codingDist g s t = 0` implies
`z s = z t` for all `s, t ∈ I`; such labels are precisely the continuous functions on the coded
real tree `CodedTree g` pulled back along `CodedTree.proj g` (`compatible_iff_exists_label`,
`Compatible.existsUnique_label`).

The space `SnakeCode` consists of all pairs `(g, z) ∈ C(I, ℝ) × C(I, ℝ)` with `GoodContour g`
and `Compatible g z`, equipped with the subspace topology of uniform convergence. Because the
compatibility locus need not be closed (e.g. `(q / k, q) → (0, q)` for `q(t) = min t (1 - t)`),
the key regularity statement is that compatibility cuts out a `Gδ` subset of `C(I, ℝ) × C(I, X)`
for any metrizable space `X` (`isGδ_compatible`). Together with `isClosed_goodContour`, this makes
`SnakeCode` a Polish space (`instPolishSpaceSnakeCode`), giving a standard measurable space for
probability laws of Brownian snake codes.

## Main definitions

* `TauCeti.BrownianSnake.GoodContour`: `g ≥ 0` and `g 0 = g 1 = 0`.
* `TauCeti.BrownianSnake.Compatible`: `codingDist g s t = 0 → z s = z t` for all `s, t ∈ I`.
* `TauCeti.BrownianSnake.SnakeCode`: the subtype of pairs `(g, z)` satisfying both conditions.

## Main results

* `TauCeti.BrownianSnake.isClosed_goodContour`: `GoodContour` is closed under uniform convergence.
* `TauCeti.BrownianSnake.isGδ_compatible`: for a metrizable space `X`, the compatible pairs form
  a `Gδ` subset of `C(I, ℝ) × C(I, X)`.
* `TauCeti.BrownianSnake.isGδ_snakeCode`: `SnakeCode` is a `Gδ` set in `C(I, ℝ) × C(I, ℝ)`.
* `TauCeti.BrownianSnake.instPolishSpaceSnakeCode`: `SnakeCode` is Polish.
* `TauCeti.BrownianSnake.Compatible.existsUnique_label`: compatible labels descend uniquely to
  continuous functions on `CodedTree g`.
* `TauCeti.BrownianSnake.compatible_iff_exists_label`: `z` is compatible with `g` if and only if
  it factors through `CodedTree.proj g` via a continuous function on `CodedTree g`.

## References

* C. Abraham and J.-F. Le Gall, *Excursion theory for Brownian motion indexed by the Brownian
  tree*, §2.2, Proposition 8, pp. 9–10.
* J.-F. Le Gall, *Spatial branching processes, random snakes and partial differential equations*,
  Birkhäuser (1999), Chapter IV, §4, pp. 55–57 (background on the stopped-path space).
-/

public noncomputable section

open Topology
open scoped unitInterval

namespace TauCeti.BrownianSnake

/-- A continuous contour function on `[0, 1]` that is nonnegative and vanishes at both
endpoints. -/
def GoodContour (g : C(I, ℝ)) : Prop :=
  (∀ s : I, 0 ≤ g s) ∧ g 0 = 0 ∧ g 1 = 0

/-- The defining characterization of `GoodContour`. -/
theorem goodContour_iff {g : C(I, ℝ)} :
    GoodContour g ↔ (∀ s : I, 0 ≤ g s) ∧ g 0 = 0 ∧ g 1 = 0 :=
  Iff.rfl

/-- A label function `z` is compatible with a contour `g` if all visits to the same vertex of
`CodedTree g` carry the same label. -/
def Compatible {X : Type*} [TopologicalSpace X] (g : C(I, ℝ)) (z : C(I, X)) : Prop :=
  ∀ s t : I, codingDist g s t = 0 → z s = z t

/-- The defining characterization of `Compatible`. -/
theorem compatible_iff {X : Type*} [TopologicalSpace X] {g : C(I, ℝ)} {z : C(I, X)} :
    Compatible g z ↔ ∀ s t : I, codingDist g s t = 0 → z s = z t :=
  Iff.rfl

/-- Admissible lifetime and tip codes, with the subspace topology of uniform convergence. -/
abbrev SnakeCode :=
  {p : C(I, ℝ) × C(I, ℝ) // GoodContour p.1 ∧ Compatible p.1 p.2}

/-- The contour constraints are closed under uniform convergence. -/
theorem isClosed_goodContour : IsClosed {g : C(I, ℝ) | GoodContour g} := by
  have hnonneg : IsClosed {g : C(I, ℝ) | ∀ s : I, 0 ≤ g s} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun s ↦ isClosed_le continuous_const (continuous_eval_const s)
  exact hnonneg.inter ((isClosed_eq (continuous_eval_const (0 : I)) continuous_const).inter
    (isClosed_eq (continuous_eval_const (1 : I)) continuous_const))

/-- For a metrizable space `X`, the pairs `(g, z)` with `z` compatible with `g` form a `Gδ` subset
of `C(I, ℝ) × C(I, X)`. -/
theorem isGδ_compatible {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] :
    IsGδ {p : C(I, ℝ) × C(I, X) | Compatible p.1 p.2} := by
  let := TopologicalSpace.metrizableSpaceMetric X
  let B : ℕ → Set ((C(I, ℝ) × C(I, X)) × (I × I)) := fun k ↦
    {q | codingDist q.1.1 q.2.1 q.2.2 = 0 ∧
      (1 : ℝ) / (k + 1 : ℕ) ≤ dist (q.1.2 q.2.1) (q.1.2 q.2.2)}
  have hB_closed : ∀ k : ℕ, IsClosed (B k) := fun k ↦ by
    have hcd : Continuous fun q : (C(I, ℝ) × C(I, X)) × (I × I) ↦
        codingDist q.1.1 q.2.1 q.2.2 :=
      Continuous.codingDist (continuous_fst.comp continuous_fst)
        (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)
    have hz1 : Continuous fun q : (C(I, ℝ) × C(I, X)) × (I × I) ↦ q.1.2 q.2.1 :=
      Continuous.eval (continuous_snd.comp continuous_fst) (continuous_fst.comp continuous_snd)
    have hz2 : Continuous fun q : (C(I, ℝ) × C(I, X)) × (I × I) ↦ q.1.2 q.2.2 :=
      Continuous.eval (continuous_snd.comp continuous_fst) (continuous_snd.comp continuous_snd)
    exact (isClosed_eq hcd continuous_const).inter (isClosed_le continuous_const (hz1.dist hz2))
  have hopen : ∀ k : ℕ, IsOpen (Prod.fst '' B k)ᶜ := fun k ↦
    (isClosedMap_fst_of_compactSpace (B k) (hB_closed k)).isOpen_compl
  have heq : {p : C(I, ℝ) × C(I, X) | Compatible p.1 p.2} =
      ⋂ k : ℕ, (Prod.fst '' B k)ᶜ := by
    ext ⟨g, z⟩
    simp only [Set.mem_ofPred_eq, compatible_iff, Set.mem_iInter, Set.mem_compl_iff,
      Set.mem_image, Prod.exists, not_exists, not_and, B]
    constructor
    · intro h k g' z' s t ⟨hcd, hge⟩ hp'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp'
      have hzero : z' s = z' t := h s t hcd
      rw [hzero, dist_self] at hge
      have hpos : (0 : ℝ) < (1 : ℝ) / (k + 1 : ℕ) := by positivity
      linarith
    · intro h s t hcd
      by_contra hne
      have hpos : 0 < dist (z s) (z t) := dist_pos.2 hne
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
      exact h k g z s t ⟨hcd, by simpa [Nat.cast_add, Nat.cast_one] using hk.le⟩ rfl
  rw [heq]
  exact IsGδ.iInter_of_isOpen hopen

/-- The domain of admissible snake codes is a `Gδ` subset of `C(I, ℝ) × C(I, ℝ)`. -/
theorem isGδ_snakeCode :
    IsGδ {p : C(I, ℝ) × C(I, ℝ) | GoodContour p.1 ∧ Compatible p.1 p.2} :=
  (isClosed_goodContour.isGδ.preimage continuous_fst).inter (isGδ_compatible (X := ℝ))

/-- The space of admissible snake codes is Polish in its subspace topology. -/
instance instPolishSpaceSnakeCode : PolishSpace SnakeCode :=
  isGδ_snakeCode.polishSpace

/-- Every compatible label function descends uniquely to a continuous function on `CodedTree g`. -/
theorem Compatible.existsUnique_label {X : Type*} [TopologicalSpace X]
    {g : C(I, ℝ)} {z : C(I, X)} (hz : Compatible g z) :
    ∃! f : C(CodedTree g, X), ∀ s : I, f (CodedTree.proj g s) = z s := by
  refine ⟨⟨CodedTree.lift g z hz, CodedTree.continuous_lift g hz z.continuous⟩,
    fun s ↦ CodedTree.lift_proj g z hz s, fun f' hf' ↦ ?_⟩
  ext x
  exact congrFun (CodedTree.lift_unique g z hz hf') x

/-- A continuous label function `z` is compatible with `g` if and only if it is the pullback of a
continuous function on the coded tree `CodedTree g` along `CodedTree.proj g`. -/
theorem compatible_iff_exists_label {X : Type*} [TopologicalSpace X]
    {g : C(I, ℝ)} {z : C(I, X)} :
    Compatible g z ↔ ∃ f : C(CodedTree g, X), ∀ s : I, f (CodedTree.proj g s) = z s := by
  refine ⟨fun hz ↦ hz.existsUnique_label.exists, fun ⟨f, hf⟩ s t hst ↦ ?_⟩
  rw [← hf s, ← hf t, (CodedTree.proj_eq_proj_iff g s t).mpr hst]

end TauCeti.BrownianSnake
