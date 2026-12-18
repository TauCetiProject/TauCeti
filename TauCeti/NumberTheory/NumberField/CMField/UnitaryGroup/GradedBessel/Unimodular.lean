/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Compact
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GradedBessel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GradedBessel.Cocompact

/-!
# The adelic Bessel group is unimodular

Let `Y` be a grading of the hermitian space `V = (J, x)` over a CM field `E`, with constant
`N ≠ 0`. The adelic Bessel group `R(𝔸) ⊆ G(s)` is a closed subgroup of `G(s)`, hence locally
compact, and its rational points `R(E)` form a discrete subgroup. Since `R(E)` is cocompact in
`R(𝔸)` (`TauCeti.FramedHermitianSpace.exists_isCompact_forall_exists_besselRationalPoints_mul_mem`),
the measure `Γ.cutoffMeasure μ` computing integrals over `[R] = R(E) \ R(𝔸)` is finite for every
left Haar measure `μ` on `R(𝔸)`, and `R(𝔸)` is unimodular: `μ` is also right invariant.

## Main results

* `TauCeti.FramedHermitianSpace.exists_isCompact_besselRationalPoints_mul_eq_univ`: a compact set
  `C ⊆ R(𝔸)` with `R(E) C = R(𝔸)`.
* `TauCeti.FramedHermitianSpace.isFiniteMeasure_cutoffMeasure_besselRationalPoints`: the measure of
  `[R]` is finite.
* `TauCeti.FramedHermitianSpace.isMulRightInvariant_besselGroup`: every left Haar measure on
  `R(𝔸)` is right invariant.

## Attribution

Adapted from `New.Grading.isCocompact_ratBessel`, `New.Grading.besselMeasure`,
`New.Grading.isFiniteMeasure_besselMeasure` and `New.Grading.isMulRightInvariant_haar_besselGroup`
in `src/Lib/Weil/Periods/BesselIntegral.lean` of leanprover-community/riemann-hypothesis at commit
`bc0e48a9c6` (Apache 2.0, Copyright 2026 Anthropic, PBC), which descends from
https://github.com/lsernau/grh-lean. There the quotient measure is a cutoff measure of
`src/Lib/Adelic/QuotientMeasure/Basic.lean`; here it is `Subgroup.cutoffMeasure`.
-/

public section
noncomputable section

open MeasureTheory Measure Set NumberField TauCeti
open scoped Pointwise

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s) {X : Type*} [Fintype X]
  [DecidableEq X] {m : ℕ} {N c : E} (Y : V.gram.Grading X m N c)

/-- The adelic Bessel group `R(𝔸)` is second countable, as a subspace of `G(s)`. -/
instance : SecondCountableTopology (V.besselGroup Y) :=
  TopologicalSpace.Subtype.secondCountableTopology _

/-- The adelic Bessel group `R(𝔸)` is locally compact, as a closed subgroup of `G(s)`. -/
instance : LocallyCompactSpace (V.besselGroup Y) :=
  (V.isClosed_besselGroup Y).isClosedEmbedding_subtypeVal.locallyCompactSpace

/-- The rational points `R(E)`, viewed as a subgroup of `R(𝔸)`, are discrete. -/
instance : DiscreteTopology ((V.besselRationalPoints Y).subgroupOf (V.besselGroup Y)) :=
  .of_continuous_injective (f := fun g ↦ (⟨g.val.val, g.property⟩ : V.besselRationalPoints Y))
    (by fun_prop) fun _ _ h ↦ Subtype.ext <| Subtype.ext <|
      congrArg (fun x : V.besselRationalPoints Y ↦ (x : adelicUnitaryGroup E s)) h

/-- For `N ≠ 0`, the rational points `R(E)` are cocompact in `R(𝔸)`: some compact `C ⊆ R(𝔸)`
satisfies `R(E) C = R(𝔸)`. -/
theorem exists_isCompact_besselRationalPoints_mul_eq_univ (hN : N ≠ 0) :
    ∃ C : Set (V.besselGroup Y), IsCompact C ∧
      ((V.besselRationalPoints Y).subgroupOf (V.besselGroup Y) : Set (V.besselGroup Y)) * C =
        univ := by
  obtain ⟨K, hK, hKmem⟩ := V.exists_isCompact_forall_exists_besselRationalPoints_mul_mem Y hN
  refine ⟨Subtype.val ⁻¹' K,
    (V.isClosed_besselGroup Y).isClosedEmbedding_subtypeVal.isCompact_preimage hK,
    eq_univ_of_forall fun g ↦ ?_⟩
  obtain ⟨γ, hγ, hγg⟩ := hKmem g g.property
  let γ' : V.besselGroup Y := ⟨γ, V.besselRationalPoints_le_besselGroup Y hγ⟩
  exact ⟨γ'⁻¹, Subgroup.inv_mem _ (Subgroup.mem_subgroupOf.2 hγ), γ' * g, hγg,
    inv_mul_cancel_left γ' g⟩

variable [MeasurableSpace (V.besselGroup Y)] [BorelSpace (V.besselGroup Y)]
  (μ : Measure (V.besselGroup Y)) [μ.IsHaarMeasure]

/-- For `N ≠ 0`, the quotient `[R] = R(E) \ R(𝔸)` has finite volume: the measure computing
integrals over `[R]` from a left Haar measure `μ` on `R(𝔸)` is finite. -/
theorem isFiniteMeasure_cutoffMeasure_besselRationalPoints (hN : N ≠ 0) :
    IsFiniteMeasure (((V.besselRationalPoints Y).subgroupOf (V.besselGroup Y)).cutoffMeasure μ) :=
  have ⟨_, hC, hΓC⟩ := V.exists_isCompact_besselRationalPoints_mul_eq_univ Y hN
  Subgroup.isFiniteMeasure_cutoffMeasure_of_isCompact _ hC hΓC

/-- **The adelic Bessel group is unimodular.** For `N ≠ 0`, every left Haar measure on `R(𝔸)`
is right invariant. -/
theorem isMulRightInvariant_besselGroup (hN : N ≠ 0) : μ.IsMulRightInvariant :=
  have := V.isFiniteMeasure_cutoffMeasure_besselRationalPoints Y μ hN
  Subgroup.isMulRightInvariant_of_isFiniteMeasure_cutoffMeasure
    ((V.besselRationalPoints Y).subgroupOf (V.besselGroup Y))

end TauCeti.FramedHermitianSpace
