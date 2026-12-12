/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Local
import TauCeti.MeasureTheory.Function.StronglyMeasurable.AEScalarTests

/-!
# Measurability of limits of scalar tests in measure

Let `fᵢ` be functions into a real Banach space `E`, each agreeing almost everywhere with a
function that is strongly measurable for a σ-algebra `m`, for instance a sub-σ-algebra of the
ambient one. Suppose a candidate limit `g` is almost everywhere strongly measurable for the
ambient σ-algebra, and that for every continuous linear functional `l` the scalar functions
`l ∘ fᵢ` converge to `l ∘ g` in measure on every set of finite measure. On a σ-finite measure
space, `g` then agrees almost everywhere with an `m`-strongly measurable function
(`TauCeti.aestronglyMeasurable_of_tendstoInMeasure_restrict_strongDual`). The exceptional null
set of a scalar test may depend on the functional, and the functions need not be integrable or
form a martingale.

For a sequence adapted to a filtration `F`, take `m = ⨆ n, F n`: a candidate limit identified
only through scalar convergence has a version measurable for the terminal σ-algebra. This is the
measurability step in Itô–Nisio type theorems for Banach-valued martingales, where convergence
of the scalar martingales `l ∘ fₙ` is upgraded to almost everywhere convergence in norm.

Ambient a.e. strong measurability of `g` cannot be omitted. In a nonseparable Hilbert space with
an uncountable orthonormal family `(e_t)` indexed by `t ∈ [0, 1]`, take `fₙ = 0` and `g t = e_t`.
Each functional is nonzero on at most countably many `e_t`, so every scalar test of `g` vanishes
almost everywhere, while `g` is not essentially separably valued.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Theorem 1.1.20 (Pettis measurability theorem) and §3.3, pp. 207–211 (the
  Itô–Nisio theorem for martingales).
-/

public section

open Filter MeasureTheory

namespace TauCeti

/-- **Scalar convergence in measure determines measurability for a smaller σ-algebra.** On a
σ-finite measure space, let each `f i` agree a.e. with an `m`-strongly measurable function, and
let `g` be a.e. strongly measurable. If, for every continuous linear functional `l`, the scalar
functions `l ∘ f i` converge to `l ∘ g` in measure along a countably generated filter on every
measurable set of finite measure, then `g` agrees a.e. with an `m`-strongly measurable function.
The σ-algebra `m` need not be related to the ambient σ-algebra. -/
theorem aestronglyMeasurable_of_tendstoInMeasure_restrict_strongDual
    {Ω E ι : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [SigmaFinite μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u : Filter ι} [u.NeBot] [u.IsCountablyGenerated] {f : ι → Ω → E} {g : Ω → E}
    (hf : ∀ i, AEStronglyMeasurable[m] (f i) μ) (hg : AEStronglyMeasurable g μ)
    (hlim : ∀ l : StrongDual ℝ E, ∀ A, MeasurableSet A → μ A < ⊤ →
      TendstoInMeasure (μ.restrict A) (fun i ω ↦ l (f i ω)) u fun ω ↦ l (g ω)) :
    AEStronglyMeasurable[m] g μ := by
  refine aestronglyMeasurable_iff_aestronglyMeasurable_scalar_tests.2
    ⟨((aestronglyMeasurable_iff_scalar_tests (𝕜 := ℝ)).1 hg).1, fun l ↦ ?_⟩
  -- Local convergence in `μ`-measure is convergence in measure for the equivalent finite
  -- measure `μ.toFinite`, so the tests converge almost everywhere along a sequence in `u`.
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_forall_restrict
    (toFinite_absolutelyContinuous μ) (hlim l)).exists_seq_tendsto_ae'
  rw [ae_toFinite] at hns
  exact MeasureTheory.aestronglyMeasurable_of_tendsto_ae'
    (fun n ↦ l.continuous.comp_aestronglyMeasurable (hf (ns n))) hns

end TauCeti
