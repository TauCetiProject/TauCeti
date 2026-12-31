/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.NNRat.Encodable
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Probability.BrownianMotion.Vector.InnerProduct
import TauCeti.Probability.BrownianMotion.Vector.HausdorffDimension
import TauCeti.Topology.Instances.NNRat
import TauCeti.Topology.MetricSpace.HausdorffDimension

/-!
# Examples for the dimension of the Brownian range

In the plane, almost surely every arc `W([s, t])`, `s < t`, of a Brownian motion has Hausdorff
dimension `2`, and so has the range of the whole path.

The hypotheses of the dimension theorems are needed. On the line, `W([0, 1])` is an interval, of
dimension `1` and not `2 dimH [0, 1] = 2`, so McKean's theorem fails without the condition
`2 dimH A ≤ d`, and the uniform bound `dimH W(A) ≤ 2 dimH A` is not sharp. A countable set of times
has a countable image, of dimension `0`. So the image of the rational times in `[0, 1]`, a dense
set of times, has dimension `0` in every space, and the theorem on time sets with nonempty interior
does not extend to dense ones. The same holds for the closed set `{0} ∪ {1 / n}`, where both
sides of McKean's theorem are `0`.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {W : ℝ≥0 → Ω → E}

/-- In the plane, almost surely every arc of a Brownian path has Hausdorff dimension `2`. -/
example (hE : Module.finrank ℝ E = 2) (hW : IsBrownian W P) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s < t → dimH ((W · ω) '' Icc s t) = 2 := by
  filter_upwards [hW.ae_forall_dimH_image_eq_two hE.ge] with ω hω s t hst
  exact hω _ ((nonempty_Ioo.2 hst).mono (interior_maximal Ioo_subset_Icc_self isOpen_Ioo))

/-- In the plane, the range of the whole path has Hausdorff dimension `2`: the set of times need not
be bounded. -/
example (hE : Module.finrank ℝ E = 2) (hW : IsBrownian W P) :
    ∀ᵐ ω ∂P, dimH (range (W · ω)) = 2 := by
  filter_upwards [hW.ae_forall_dimH_image_eq_two hE.ge] with ω hω
  exact image_univ ▸ hω univ (by simp)

/-- On the line, the image of `[0, 1]` has dimension `1`. -/
example (hE : Module.finrank ℝ E = 1) (hW : IsBrownian W P) :
    ∀ᵐ ω ∂P, dimH ((W · ω) '' Icc 0 1) = 1 := by
  filter_upwards [hW.ae_forall_dimH_image_eq_min] with ω hω
  simpa [hE] using hω (Icc 0 1)
    ((nonempty_Ioo.2 zero_lt_one).mono (interior_maximal Ioo_subset_Icc_self isOpen_Ioo))

/-- On the line, the conclusion of McKean's theorem fails for `A = [0, 1]`, where its hypothesis
`2 * dimH A ≤ 1` fails. -/
example (hE : Module.finrank ℝ E = 1) (hW : IsBrownian W P) :
    ∀ᵐ ω ∂P, dimH ((W · ω) '' Icc 0 1) < 2 * dimH (Icc (0 : ℝ≥0) 1) := by
  filter_upwards [hW.ae_forall_dimH_image_eq_min] with ω hω
  have h : (interior (Icc (0 : ℝ≥0) 1)).Nonempty :=
    (nonempty_Ioo.2 zero_lt_one).mono (interior_maximal Ioo_subset_Icc_self isOpen_Ioo)
  rw [hω _ h, h.dimH_eq_one_of_interior, hE]
  simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For a countable set of times, both sides of McKean's theorem are `0`, for every path. -/
example {A : Set ℝ≥0} (hA : A.Countable) (ω : Ω) :
    dimH ((W · ω) '' A) = 0 ∧ 2 * dimH A = 0 := by
  simp [dimH_countable (hA.image _), dimH_countable hA]

/-- The set `{0} ∪ {1 / (n + 1)}` of times is closed and infinite, and its image has dimension
`0`. -/
example (ω : Ω) :
    let A : Set ℝ≥0 := insert 0 (range fun n : ℕ ↦ 1 / ((n : ℝ≥0) + 1))
    IsClosed A ∧ A.Infinite ∧ dimH ((W · ω) '' A) = 0 := by
  refine ⟨(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).isCompact_insert_range.isClosed, ?_,
    dimH_countable (((countable_range _).insert _).image _)⟩
  refine (infinite_range_of_injective fun m n h ↦ ?_).mono (subset_insert _ _)
  simpa using h

/-- The rational times in `[0, 1]` are dense there, but their image has dimension `0`. So the
nonempty interior in the theorem on the dimension of the range cannot be weakened to density. -/
example (ω : Ω) :
    let A : Set ℝ≥0 := Icc 0 1 ∩ range ((↑) : ℚ≥0 → ℝ≥0)
    Icc 0 1 ⊆ closure A ∧ dimH ((W · ω) '' A) = 0 := by
  refine ⟨?_, dimH_countable (((countable_range _).mono inter_subset_right).image _)⟩
  refine (closure_Ioo zero_ne_one).symm.subset.trans (closure_minimal ?_ isClosed_closure)
  exact (NNRat.denseRange_cast_nnreal.open_subset_closure_inter isOpen_Ioo).trans
    (closure_mono (inter_subset_inter_left _ Ioo_subset_Icc_self))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- In dimension zero, every image has dimension `0`. -/
example [Subsingleton E] (A : Set ℝ≥0) (ω : Ω) : dimH ((W · ω) '' A) = 0 :=
  dimH_subsingleton subsingleton_of_subsingleton
