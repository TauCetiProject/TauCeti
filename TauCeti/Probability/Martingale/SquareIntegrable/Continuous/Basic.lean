/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.SquareIntegrable.Space
public import TauCeti.Topology.Order.HasNoJumps
import TauCeti.Probability.Martingale.SquareIntegrable.Complete

/-!
# Square-integrable martingales without jumps

The square-integrable martingales with values in a Banach space `E` whose paths almost surely have
no jumps form a subspace `ℳ²_c(E)` of the space `ℳ²(E)`. On the time set `[0, ∞)` these are the
martingales with almost surely continuous paths. On `ℕ` they are the martingales constant in time,
since the jump at a time with an immediate predecessor is the increment from it (see
`TauCeti.HasNoJumps`).

A sequence converging in `ℳ²(E)` has a subsequence which converges almost surely, uniformly in time,
so the subspace `ℳ²_c(E)` is closed. For values in a Hilbert space, the orthogonal projection onto
it gives the decomposition of a square-integrable martingale into its continuous and purely
discontinuous parts (see `TauCeti.Probability.Martingale.SquareIntegrable.Continuous.Part`).

## Main declarations

* `TauCeti.continuousSquareIntegrable E P 𝓕`: the subspace `ℳ²_c(E)` of the martingales whose paths
  almost surely have no jumps.
* `TauCeti.IsAESquareIntegrable.exists_forall_hasNoJumps`: for a filtration containing the null
  sets, an element of `ℳ²_c(E)` is represented by a square-integrable martingale none of whose
  paths has a jump.
* `TauCeti.isClosed_continuousSquareIntegrable`: `ℳ²_c(E)` is closed in `ℳ²(E)`, for a finite
  measure.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §17.
* S.-W. He, J.-G. Wang, J.-A. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press
  and CRC Press, 1992, Chapter VI.

## Provenance

The subspace `continuousSquareIntegrable` is that of brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0: file
`BrownianMotion/StochasticIntegral/ContinuousSquareIntegrable.lean` by Etienne Marion. There, an
element of the subspace is required to have a representative none of whose paths has a jump; for a
filtration containing the null sets this is equivalent to the definition here, by
`mem_continuousSquareIntegrable_iff_exists`. The proofs are independent of that file.
-/

public section

open Filter MeasureTheory ProbabilityTheory

namespace TauCeti

section Preorder

variable {ι Ω E : Type*} [Preorder ι] [TopologicalSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {𝓕 : Filtration ι mΩ} {X Y : ι → Ω → E}

/-- Whether the paths of a process almost surely have no jumps depends only on the process up to
indistinguishability. -/
theorem _root_.ProbabilityTheory.Indistinguishable.ae_hasNoJumps_congr [TopologicalSpace E]
    (h : X ≡ᵐ[P] Y) : (∀ᵐ ω ∂P, HasNoJumps (X · ω)) ↔ ∀ᵐ ω ∂P, HasNoJumps (Y · ω) :=
  eventually_congr <| h.mono fun _ hω ↦ by simp only [hω]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Let `X` be indistinguishable from a square-integrable martingale, with paths which almost surely
have no jumps. If the filtration contains the null sets, then `X` is indistinguishable from a
square-integrable martingale none of whose paths has a jump. -/
theorem IsAESquareIntegrable.exists_forall_hasNoJumps [CompleteSpace E] [𝓕.IsComplete P]
    (hX : IsAESquareIntegrable X 𝓕 P) (h : ∀ᵐ ω ∂P, HasNoJumps (X · ω)) :
    ∃ Y, IsSquareIntegrable Y 𝓕 P ∧ (∀ ω, HasNoJumps (Y · ω)) ∧ X ≡ᵐ[P] Y := by
  classical
  obtain ⟨Z, hZ, hXZ⟩ := isAESquareIntegrable_def.1 hX
  have hZ0 : ∀ᵐ ω ∂P, HasNoJumps (Z · ω) := hXZ.ae_hasNoJumps_congr.1 h
  -- The null set where a path of `Z` has a jump belongs to every `𝓕 t`: put `Y = 0` there.
  let Y (t : ι) (ω : Ω) : E := if HasNoJumps (Z · ω) then Z t ω else 0
  have hZY : Z ≡ᵐ[P] Y := hZ0.mono fun ω hω t ↦ by simp [Y, hω]
  have hYj (ω : Ω) : HasNoJumps (Y · ω) := by
    by_cases hω : HasNoJumps (Z · ω) <;> simp [Y, hω]
  refine ⟨Y, hZ.congr (fun t ↦ ?_) (fun ω ↦ (hYj ω).continuous.isCadlag) hZY.ae_eq_eval, hYj,
    hXZ.trans hZY⟩
  have hN : MeasurableSet[𝓕 t] {ω | HasNoJumps (Z · ω)} :=
    .of_compl (Filtration.IsComplete.measurableSet_of_null (ae_iff.1 hZ0) t)
  exact (hZ.martingale.stronglyAdapted t).ite hN stronglyMeasurable_zero

variable [CompleteSpace E]

variable (E P 𝓕) in
/-- The subspace `ℳ²_c(E)` of `ℳ²(E)` of the square-integrable martingales whose paths almost surely
have no jumps. -/
def continuousSquareIntegrable : Submodule ℝ (SquareIntegrable E P 𝓕) where
  carrier := {X | ∀ᵐ ω ∂P, HasNoJumps (X · ω)}
  add_mem' {X Y} hX hY := (SquareIntegrable.coeFn_add X Y).ae_hasNoJumps_congr.2 <| by
    filter_upwards [hX, hY] with ω hω hω' using hω.add hω'
  zero_mem' := SquareIntegrable.coeFn_zero.ae_hasNoJumps_congr.2 <|
    ae_of_all _ fun _ ↦ hasNoJumps_const 0
  smul_mem' c X hX := (SquareIntegrable.coeFn_smul c X).ae_hasNoJumps_congr.2 <| by
    filter_upwards [hX] with ω hω using hω.const_smul c

/-- An element of `ℳ²(E)` is in `ℳ²_c(E)` if and only if its paths almost surely have no jumps. -/
theorem mem_continuousSquareIntegrable {X : SquareIntegrable E P 𝓕} :
    X ∈ continuousSquareIntegrable E P 𝓕 ↔ ∀ᵐ ω ∂P, HasNoJumps (X · ω) :=
  Iff.rfl

/-- The class of `X` is in `ℳ²_c(E)` if and only if the paths of `X` almost surely have no jumps. -/
@[simp]
theorem mk_mem_continuousSquareIntegrable (hX : IsAESquareIntegrable X 𝓕 P) :
    SquareIntegrable.mk X hX ∈ continuousSquareIntegrable E P 𝓕 ↔ ∀ᵐ ω ∂P, HasNoJumps (X · ω) :=
  (SquareIntegrable.coeFn_mk X hX).ae_hasNoJumps_congr

/-- For a filtration containing the null sets, `ℳ²_c(E)` consists of the classes of the
square-integrable martingales none of whose paths has a jump. -/
theorem mem_continuousSquareIntegrable_iff_exists [𝓕.IsComplete P] {X : SquareIntegrable E P 𝓕} :
    X ∈ continuousSquareIntegrable E P 𝓕 ↔
      ∃ Y, IsSquareIntegrable Y 𝓕 P ∧ (∀ ω, HasNoJumps (Y · ω)) ∧ X ≡ᵐ[P] Y :=
  ⟨X.isSquareIntegrable.isAESquareIntegrable.exists_forall_hasNoJumps,
    fun ⟨_, _, hY, hXY⟩ ↦ hXY.ae_hasNoJumps_congr.2 (ae_of_all _ hY)⟩

end Preorder

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ι mΩ} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **The subspace `ℳ²_c(E)` of the square-integrable martingales without jumps is closed** in
`ℳ²(E)`, for a finite measure. -/
theorem isClosed_continuousSquareIntegrable :
    IsClosed (continuousSquareIntegrable E P 𝓕 : Set (SquareIntegrable E P 𝓕)) :=
  SquareIntegrable.isClosed_setOf_ae fun _ _ hf h ↦
    h.tendstoLocallyUniformly.hasNoJumps (.of_forall hf)

/-- For a finite measure and a filtration containing the null sets, `ℳ²_c(E)` is complete. -/
instance instCompleteSpaceContinuousSquareIntegrable [𝓕.IsComplete P] :
    CompleteSpace (continuousSquareIntegrable E P 𝓕) :=
  isClosed_continuousSquareIntegrable.completeSpace_coe

end TauCeti
