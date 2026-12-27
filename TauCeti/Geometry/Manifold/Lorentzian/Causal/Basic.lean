/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Curve.Lipschitz.Basic
public import TauCeti.Geometry.Manifold.PiecewisePath.Endpoint

/-!
# Chronological and causal futures and pasts

Let `τ` be a time orientation of a Lorentzian metric `g` of any class `C^k`, continuous metrics
included. The *chronological future* `I⁺(p)` of a point `p` is the set of endpoints of the
future-directed timelike piecewise `C¹` curves starting at `p`, and the *causal future* `J⁺(p)` is
`p` together with the endpoints of the future-directed causal curves starting at `p`, the locally
Lipschitz curves with future-directed causal velocity almost everywhere. The pasts are
`I⁻(q) = {p | q ∈ I⁺(p)}` and `J⁻(q) = {p | q ∈ J⁺(p)}`.

The chronological future uses piecewise `C¹` curves: for a merely continuous metric the endpoints
of future-directed timelike *Lipschitz* curves from a point need not form an open set
(Grant–Kunzinger–Sämann–Steinbauer, Example 3.1), whereas `I⁺(p)` is open.

We prove that `I⁺(p) ⊆ J⁺(p)`, that both relations are transitive, and that the pasts of `τ` are
the futures of the opposite orientation `-τ`, by reversing curves. On a manifold without boundary,
`I⁺(p)` is open, as are `I⁻(q)` and the chronological future `⋃ p ∈ S, I⁺(p)` of any set `S`: the
future-directed timelike vectors form an open set of tangent vectors, and near the endpoint of a
timelike curve the final piece can be replaced by a straight segment in a chart.

## Main definitions

* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.chronologicalFuture` and
  `TauCeti.Manifold.LorentzianMetric.TimeOrientation.chronologicalPast`: `I⁺(p)` and `I⁻(q)`.
* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.causalFuture` and
  `TauCeti.Manifold.LorentzianMetric.TimeOrientation.causalPast`: `J⁺(p)` and `J⁻(q)`.

## Main results

* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.chronologicalFuture_subset_causalFuture`:
  `I⁺(p) ⊆ J⁺(p)`.
* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.mem_chronologicalFuture_trans` and
  `TauCeti.Manifold.LorentzianMetric.TimeOrientation.mem_causalFuture_trans`: transitivity.
* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.chronologicalFuture_neg` and
  `TauCeti.Manifold.LorentzianMetric.TimeOrientation.causalFuture_neg`: the futures of `-τ` are the
  pasts of `τ`.
* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.isOpen_chronologicalFuture`: `I⁺(p)` is open
  on a manifold without boundary, and
  `TauCeti.Manifold.LorentzianMetric.TimeOrientation.isOpen_biUnion_chronologicalFuture`: so is
  the chronological future of any set.

## References

* E. Minguzzi, *Lorentzian causality theory*, Living Rev. Relativ. **22** (2019), §2.
* J. Sbierski, *The `C⁰`-inextendibility of the Schwarzschild spacetime and the spacelike diameter
  in Lorentzian geometry*, J. Differential Geom. **108** (2018), Proposition 2.6.
* J. D. E. Grant, M. Kunzinger, C. Sämann, R. Steinbauer, *The future is not always open*, Lett.
  Math. Phys. **110** (2020), Example 3.1.
-/

public section

open Set
open scoped ContDiff

namespace TauCeti.Manifold.LorentzianMetric.TimeOrientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ∞ω}
  {g : LorentzianMetric I M k} {τ : g.TimeOrientation} {γ : ℝ → M} {a b : ℝ} {p q r : M}

/-- The *chronological future* `I⁺(p)` of a point `p`: the endpoints of the future-directed
timelike piecewise `C¹` curves starting at `p`. -/
def chronologicalFuture (τ : g.TimeOrientation) (p : M) : Set M :=
  {q | ∃ γ a b, γ a = p ∧ γ b = q ∧ τ.IsFutureTimelikeCurve γ a b}

/-- The *causal future* `J⁺(p)` of a point `p`: the point `p` itself together with the endpoints of
the future-directed causal curves starting at `p`. -/
def causalFuture (τ : g.TimeOrientation) (p : M) : Set M :=
  insert p {q | ∃ γ a b, γ a = p ∧ γ b = q ∧ τ.IsFutureCausalCurve γ a b}

/-- The *chronological past* `I⁻(q)` of a point `q`: the points `p` with `q ∈ I⁺(p)`. -/
def chronologicalPast (τ : g.TimeOrientation) (q : M) : Set M :=
  {p | q ∈ τ.chronologicalFuture p}

/-- The *causal past* `J⁻(q)` of a point `q`: the points `p` with `q ∈ J⁺(p)`. -/
def causalPast (τ : g.TimeOrientation) (q : M) : Set M :=
  {p | q ∈ τ.causalFuture p}

/-- A point `q` lies in `I⁺(p)` iff it is the endpoint of a future-directed timelike curve from
`p`. -/
theorem mem_chronologicalFuture_iff :
    q ∈ τ.chronologicalFuture p ↔ ∃ γ a b, γ a = p ∧ γ b = q ∧ τ.IsFutureTimelikeCurve γ a b :=
  Iff.rfl

/-- A point `q` lies in `J⁺(p)` iff it is `p` or the endpoint of a future-directed causal curve
from `p`. -/
theorem mem_causalFuture_iff :
    q ∈ τ.causalFuture p ↔ q = p ∨ ∃ γ a b, γ a = p ∧ γ b = q ∧ τ.IsFutureCausalCurve γ a b :=
  Iff.rfl

/-- `p ∈ I⁻(q)` iff `q ∈ I⁺(p)`. -/
@[simp]
theorem mem_chronologicalPast_iff : p ∈ τ.chronologicalPast q ↔ q ∈ τ.chronologicalFuture p :=
  Iff.rfl

/-- `p ∈ J⁻(q)` iff `q ∈ J⁺(p)`. -/
@[simp]
theorem mem_causalPast_iff : p ∈ τ.causalPast q ↔ q ∈ τ.causalFuture p :=
  Iff.rfl

/-- Every point lies in its own causal future. -/
@[simp]
theorem mem_causalFuture_self : p ∈ τ.causalFuture p :=
  mem_insert p _

/-- Every point lies in its own causal past. -/
theorem mem_causalPast_self : p ∈ τ.causalPast p :=
  mem_causalFuture_self

/-- The endpoint of a future-directed timelike curve lies in the chronological future of its
starting point. -/
theorem IsFutureTimelikeCurve.mem_chronologicalFuture (h : τ.IsFutureTimelikeCurve γ a b) :
    γ b ∈ τ.chronologicalFuture (γ a) :=
  ⟨γ, a, b, rfl, rfl, h⟩

/-- The endpoint of a future-directed causal curve lies in the causal future of its starting
point. -/
theorem IsFutureCausalCurve.mem_causalFuture (h : τ.IsFutureCausalCurve γ a b) :
    γ b ∈ τ.causalFuture (γ a) :=
  mem_insert_of_mem _ ⟨γ, a, b, rfl, rfl, h⟩

/-- `I⁺(p) ⊆ J⁺(p)`: a future-directed timelike curve is a future-directed causal curve. -/
theorem chronologicalFuture_subset_causalFuture :
    τ.chronologicalFuture p ⊆ τ.causalFuture p := by
  rintro _ ⟨γ, a, b, rfl, rfl, h⟩
  exact h.isFutureTimelikeLipschitzCurve.isFutureCausalCurve.mem_causalFuture

/-- `I⁻(q) ⊆ J⁻(q)`. -/
theorem chronologicalPast_subset_causalPast : τ.chronologicalPast q ⊆ τ.causalPast q :=
  fun _ hp ↦ chronologicalFuture_subset_causalFuture hp

/-! ### Transitivity -/

omit [TopologicalSpace M] in
/-- Concatenating a curve `γ` on `[a, b]` with a curve `δ` on `[c, d]` whose parameter is translated
so that it starts at time `b`: if the concatenation has the property `P` on `[a, b + (d - c)]`,
then some curve with the property `P` runs from `γ a` to `δ d`. -/
private theorem exists_of_if_le_comp_add {P : (ℝ → M) → ℝ → ℝ → Prop} {δ : ℝ → M} {c d : ℝ}
    (hab : a ≤ b) (hcd : c < d)
    (h : P (fun t ↦ if t ≤ b then γ t else δ (t + (c - b))) a (b + (d - c))) :
    ∃ η a' b', η a' = γ a ∧ η b' = δ d ∧ P η a' b' := by
  refine ⟨_, a, b + (d - c), ?_, ?_, h⟩
  · simp [hab]
  · simp only [show ¬b + (d - c) ≤ b by linarith, ite_false]
    exact congrArg δ (by ring)

/-- **The chronological relation is transitive**: if `q ∈ I⁺(p)` and `r ∈ I⁺(q)`, then
`r ∈ I⁺(p)`. -/
theorem mem_chronologicalFuture_trans (hq : q ∈ τ.chronologicalFuture p)
    (hr : r ∈ τ.chronologicalFuture q) : r ∈ τ.chronologicalFuture p := by
  obtain ⟨γ, a, b, rfl, rfl, hγ⟩ := hq
  obtain ⟨δ, c, d, hδc, rfl, hδ⟩ := hr
  -- Translate the parameter of `δ` so that it starts where `γ` ends.
  have hδ' : τ.IsFutureTimelikeCurve (fun t ↦ δ (t + (c - b))) b (b + (d - c)) :=
    (isFutureTimelikeCurve_comp_add_right_iff _).2 (by convert hδ using 2 <;> ring)
  exact exists_of_if_le_comp_add hγ.lt.le hδ.lt (hγ.if_le hδ' (by simp [hδc]))

/-- **The causal relation is transitive**: if `q ∈ J⁺(p)` and `r ∈ J⁺(q)`, then `r ∈ J⁺(p)`. -/
theorem mem_causalFuture_trans (hq : q ∈ τ.causalFuture p) (hr : r ∈ τ.causalFuture q) :
    r ∈ τ.causalFuture p := by
  rcases hr with rfl | ⟨δ, c, d, hδc, rfl, hδ⟩
  · exact hq
  rcases hq with rfl | ⟨γ, a, b, rfl, rfl, hγ⟩
  · exact mem_insert_of_mem _ ⟨δ, c, d, hδc, rfl, hδ⟩
  -- Translate the parameter of `δ` so that it starts where `γ` ends.
  have hδ' : τ.IsFutureCausalCurve (fun t ↦ δ (t + (c - b))) b (b + (d - c)) :=
    (isFutureCausalCurve_comp_add_right_iff _).2 (by convert hδ using 2 <;> ring)
  exact mem_insert_of_mem _ <|
    exists_of_if_le_comp_add hγ.lt.le hδ.lt (hγ.if_le hδ' (by simp [hδc]))

/-! ### Reversal: the pasts are the futures of the opposite orientation -/

/-- The chronological future for the opposite time orientation is the chronological past. -/
@[simp]
theorem chronologicalFuture_neg : (-τ).chronologicalFuture p = τ.chronologicalPast p := by
  ext q
  constructor
  · rintro ⟨γ, a, b, rfl, rfl, h⟩
    exact ⟨fun t ↦ γ (-t), -b, -a, by simp, by simp,
      by simpa using (isFutureTimelikeCurve_neg_comp_neg_iff (τ := -τ)).2 h⟩
  · rintro ⟨γ, a, b, rfl, rfl, h⟩
    exact ⟨fun t ↦ γ (-t), -b, -a, by simp, by simp, isFutureTimelikeCurve_neg_comp_neg_iff.2 h⟩

/-- The chronological past for the opposite time orientation is the chronological future. -/
@[simp]
theorem chronologicalPast_neg : (-τ).chronologicalPast p = τ.chronologicalFuture p := by
  rw [← chronologicalFuture_neg (τ := -τ), neg_neg]

/-- The causal future for the opposite time orientation is the causal past. -/
@[simp]
theorem causalFuture_neg : (-τ).causalFuture p = τ.causalPast p := by
  ext q
  constructor
  · rintro (rfl | ⟨γ, a, b, rfl, rfl, h⟩)
    · exact mem_causalPast_self
    · exact mem_insert_of_mem _ ⟨fun t ↦ γ (-t), -b, -a, by simp, by simp,
        by simpa using (isFutureCausalCurve_neg_comp_neg_iff (τ := -τ)).2 h⟩
  · rintro (rfl | ⟨γ, a, b, rfl, rfl, h⟩)
    · exact mem_causalFuture_self
    · exact mem_insert_of_mem _
        ⟨fun t ↦ γ (-t), -b, -a, by simp, by simp, isFutureCausalCurve_neg_comp_neg_iff.2 h⟩

/-- The causal past for the opposite time orientation is the causal future. -/
@[simp]
theorem causalPast_neg : (-τ).causalPast p = τ.causalFuture p := by
  rw [← causalFuture_neg (τ := -τ), neg_neg]

/-! ### Openness of the chronological future -/

section Open

variable [I.Boundaryless]

variable (τ) in
/-- **The chronological future of a point is open** on a manifold without boundary, for a metric
of any class `C^k`, continuous metrics included. -/
theorem isOpen_chronologicalFuture (p : M) : IsOpen (τ.chronologicalFuture p) := by
  have h : τ.chronologicalFuture p = {q | ∃ γ a b, γ a = p ∧ γ b = q ∧
      IsPiecewiseC1CurveWithVelocityIn {v : TangentBundle I M | τ.IsFutureTimelike v.snd}
        γ a b} := by
    ext q
    simp only [mem_chronologicalFuture_iff,
      isFutureTimelikeCurve_iff_isPiecewiseC1CurveWithVelocityIn, mem_ofPred_eq]
  rw [h]
  exact isOpen_setOf_exists_isPiecewiseC1CurveWithVelocityIn τ.isOpen_setOf_isFutureTimelike p

variable (τ) in
/-- **The chronological past of a point is open** on a manifold without boundary. -/
theorem isOpen_chronologicalPast (q : M) : IsOpen (τ.chronologicalPast q) := by
  rw [← chronologicalFuture_neg]
  exact isOpen_chronologicalFuture _ q

variable (τ) in
/-- **The chronological future `⋃ p ∈ S, I⁺(p)` of a set `S` is open** on a manifold without
boundary. -/
theorem isOpen_biUnion_chronologicalFuture (S : Set M) :
    IsOpen (⋃ p ∈ S, τ.chronologicalFuture p) :=
  isOpen_biUnion fun p _ ↦ τ.isOpen_chronologicalFuture p

variable (τ) in
/-- **The chronological past `⋃ q ∈ S, I⁻(q)` of a set `S` is open** on a manifold without
boundary. -/
theorem isOpen_biUnion_chronologicalPast (S : Set M) :
    IsOpen (⋃ q ∈ S, τ.chronologicalPast q) :=
  isOpen_biUnion fun q _ ↦ τ.isOpen_chronologicalPast q

end Open

end TauCeti.Manifold.LorentzianMetric.TimeOrientation
