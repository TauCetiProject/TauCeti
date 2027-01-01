/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Basic
public import TauCeti.Analysis.Sobolev.BesselPotential.ImaginaryOrder
import TauCeti.Analysis.Fourier.Multiplier.TemperedDistribution
import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion

/-!
# Bessel potentials from bounded imaginary powers

For a complex Banach target, a multiplier bound at order `i im w` controls the
order shift by `J^w` on every Bessel-potential space. When `re w ≤ 0`, the contractive
inclusion into `Lᵖ` gives the same bound on `Lᵖ`. This separates the construction of
the operators from the estimates for imaginary powers on particular targets.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.5–5.6.
-/

public section

open MeasureTheory TemperedDistribution BesselPotentialSpace
open scoped ENNReal NNReal SchwartzMap BesselPotentialSpace

namespace TauCeti

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A multiplier bound for the imaginary order gives the same operator norm bound for
`J^w` from `H^{s,p}` to `H^{s - re w,p}`, for every real Sobolev order `s`. -/
theorem FourierMultiplierBound.exists_besselPotentialCLM (ht : p ≠ ∞) {w : ℂ} {A : ℝ≥0}
    (h : FourierMultiplierBound p (fun ξ : E ↦
      japaneseBracketCpow (w.im * Complex.I) ξ • ContinuousLinearMap.id ℂ X) A) (s : ℝ) :
    ∃ S : H^{s, p}(E, X) →L[ℂ] H^{s - w.re, p}(E, X),
      (∀ u, (S u).toDistr = fourierMultiplierCLM X (japaneseBracketCpow w) u.toDistr) ∧
        ‖S‖ ≤ A := by
  let M := fourierMultiplierCLM X (japaneseBracketCpow (E := E) w)
  have hM (u : H^{s, p}(E, X)) :
      ∃ g : Lp X p (volume : Measure E),
        besselPotential E X (s - w.re) (M u.toDistr) = g ∧ ‖g‖ ≤ A * ‖u‖ := by
    dsimp only [M]
    rw [besselPotential_fourierMultiplierCLM_japaneseBracketCpow, u.bessel_toDistr_eq_toLp,
      ← norm_toLp_eq u]
    exact h.exists_fourierMultiplierCLM_eq_and_norm_le ht u.toLp
  have hmem (u : H^{s, p}(E, X)) : MemSobolev (s - w.re) p (M u.toDistr) :=
    (hM u).imp fun _ hg ↦ hg.1
  let S := mapCLM M hmem
  have hact (u : H^{s, p}(E, X)) : (S u).toDistr = M u.toDistr := toDistr_mapCLM M hmem u
  refine ⟨S, hact, ContinuousLinearMap.opNorm_le_bound _ A.coe_nonneg fun u ↦ ?_⟩
  obtain ⟨g, hg, hgu⟩ := hM u
  have he : (S u).toLp = g := by
    apply Lp.toTemperedDistribution_injective
    beta_reduce
    rw [← (S u).bessel_toDistr_eq_toLp, hact, hg]
  rw [← norm_toLp_eq, he]
  exact hgu

/-- For `re w ≤ 0`, a multiplier bound for the imaginary order gives the same operator
norm bound for `J^w` on `Lᵖ`. -/
theorem FourierMultiplierBound.exists_besselPotentialLpCLM (ht : p ≠ ∞)
    {w : ℂ} (hw : w.re ≤ 0) {A : ℝ≥0}
    (h : FourierMultiplierBound p (fun ξ : E ↦
      japaneseBracketCpow (w.im * Complex.I) ξ • ContinuousLinearMap.id ℂ X) A) :
    ∃ T : Lp X p (volume : Measure E) →L[ℂ] Lp X p (volume : Measure E),
      (∀ f, (T f : 𝓢'(E, X)) = fourierMultiplierCLM X (japaneseBracketCpow w) (f : 𝓢'(E, X))) ∧
        ‖T‖ ≤ A := by
  obtain ⟨S, hact, hS⟩ := h.exists_besselPotentialCLM ht (w := w) 0
  let e := (toLpₗᵢ E X 0 p).symm
  have hr : 0 ≤ 0 - w.re := sub_nonneg.mpr hw
  refine ⟨inclusionLp hr ∘L S ∘L e.toContinuousLinearEquiv.toContinuousLinearMap, fun f ↦ ?_,
    ContinuousLinearMap.opNorm_le_bound _ A.coe_nonneg fun f ↦ ?_⟩
  · exact (toTemperedDistribution_inclusionLp hr (S (e f))).trans
      ((hact (e f)).trans (congrArg _ (toDistr_toLpₗᵢ_zero_symm_apply f)))
  · exact (norm_inclusionLp_apply_le hr (S (e f))).trans
      ((S.le_of_opNorm_le hS (e f)).trans_eq (by rw [e.norm_map]))

end TauCeti
