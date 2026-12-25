/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.Jet.Series
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Combination
public import TauCeti.RingTheory.MvPolynomial.JetPairing.Rename
public import TauCeti.Analysis.HeisenbergModel.Fock.GaussianGrowth
public import TauCeti.Analysis.MvPolynomial.ConjugateGrowth

/-!
# Archimedean bounds for the conjugates of jets

Let `W` be Weil data for a CM type `Φ` of a CM field `E`, `𝒮(V)` the space of data of rank `#n`
with signs `s`, `θ` a continuous linear form on it, and `J_a(F) = W.jetSeries θ a F` the
jet series of `F` at scale `a`, so that the jet `Q(∂) J_a(F)(0)` along a polynomial `Q` is
`jetPairing Q (J_a F)`. Let `σ` be an automorphism of `ℂ`.

This file bounds the conjugates by `σ` of such jets, given that the conjugated jet series is again
a jet series and that the theta values of the conjugated vector are bounded. Both are hypotheses
here. The estimate controls the size of all conjugates of jets of theta functions, as needed to
bound the scale of theta kernels modulo an ideal.

* `TauCeti.WeilData.norm_map_jetPairing_jetSeries_le`: suppose the conjugate by `σ` of `J_a(F)` is
  `J_t(F')` with the variables renamed, and the theta values `θ(ϱ(realVec y) F')` are bounded by
  `M`. If `‖σ c‖ ^ 2 ‖t‖ ^ 2 ≤ T` and `Q` has conjugate growth `(T, L, w, A)`
  (`MvPolynomial.HasConjugateGrowth`), then
  `‖σ (Q(∂) J_{c a}(F)(0))‖ ≤ M A e^w (2 L + 2) ^ (#Φ · #n)`.
* `TauCeti.WeilData.norm_map_jetPairing_jetSeries_le_of_isVacuumCombination`: the same bound,
  multiplied by `B`, for `ω F` with `F` a vacuum combination of size `B`
  (`TauCeti.WeilData.IsVacuumCombination`) and `ω` a linear operator, when the hypotheses hold for
  the image under `ω` of each translate of the integral vacuum.

The proof writes the jet as a Gaussian integral (`TauCeti.WeilData.jetPairing_jetSeries`,
`TauCeti.WeilData.map_realIntegrated_eq_integral_realVec`): after conjugation and renaming, the
jet is `∫ e(y) Q'(ζ(y)) θ(ϱ(realVec y) F') dμ(y)` with `|ζ(y)| = |y|` and `e(y) = exp(-|y|²/2)`.
The polynomial `Q'` grows at most like `A e^w exp (L |y|² / (2 L + 2))`
(`MvPolynomial.HasConjugateGrowth.norm_eval_rescale_rename_map_rescale_le`), and the Gaussian
integral of such a function is at most `M A e^w (2 L + 2) ^ (#Φ · #n)`
(`TauCeti.Fock.norm_integral_gaussian_smul_le_of_growth`).

## Provenance

Adapted from `New.Parameters.jet_jetSeries_mul`, `New.Parameters.map_jet_eq_integral`,
`New.Parameters.norm_jet_translate_le` and `New.Parameters.norm_jet_le_of_isVacuumCombination` in
`src/New/UpperBound/Kernels/JetConjugatesAndBounds.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the conjugation of jets is given by a
semilinear map built from the fixed parameters, and the values are bounded through it; here both
are hypotheses, for any Weil data, and the operator `ω` is any linear operator.
-/

public section
noncomputable section

open Complex MeasureTheory MvPolynomial NumberField IsDedekindDomain.FiniteAdeleRing
open scoped ComplexConjugate NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n] [DecidableEq (InfinitePlace E)]

/-- **Cauchy estimate for a conjugate of a jet.** Let `σ` be an automorphism of `ℂ`, and let the
jet series of `F` at scale `a`, with coefficients conjugated by `σ`, be the jet series of `F'` at
scale `t` with the variables renamed by `e`. If the theta values `θ(ϱ(realVec y) F')` are bounded
by `M`, `‖σ c‖ ^ 2 * ‖t‖ ^ 2 ≤ T` and `Q` has conjugate growth `(T, L, w, A)` for `σ`, then the
conjugate by `σ` of the jet of `F` along `Q` at scale `c * a` has norm at most
`M * A * exp w * (2 L + 2) ^ (#Φ · #n)`. -/
theorem norm_map_jetPairing_jetSeries_le {s : n → ℤˣ}
    (θ : W.spaceOfData s →L[ℂ] ℂ) {F F' : W.spaceOfData s} (σ : ℂ ≃+* ℂ)
    (e : InfinitePlace E × n ≃ InfinitePlace E × n) {a t : ℂ}
    (hconj : MvPowerSeries.map (σ : ℂ →+* ℂ) (W.jetSeries θ a F) =
      MvPowerSeries.rename e (W.jetSeries θ t F'))
    {M : ℝ} (hM : ∀ y, ‖θ (W.dataHeisenbergRep s (W.realVec y) F')‖ ≤ M)
    {T : ℝ} {c : ℂ} (hT : ‖σ c‖ ^ 2 * ‖t‖ ^ 2 ≤ T)
    {Q : MvPolynomial (InfinitePlace E × n) ℂ} {L : ℕ} {w A : ℝ}
    (hQ : Q.HasConjugateGrowth (σ : ℂ →+* ℂ) T L w A) :
    ‖σ (jetPairing Q (W.jetSeries θ (c * a) F))‖ ≤
      M * A * Real.exp w * (2 * L + 2) ^ Fintype.card (InfinitePlace E × n) := by
  set Q' : MvPolynomial (InfinitePlace E × n) ℂ :=
    rescale (fun _ ↦ t) (rename e.symm (map (σ : ℂ →+* ℂ) (rescale (fun _ ↦ c) Q)))
  set ζ := Fock.holomorphicCoord (Fock.blockSign (InfinitePlace E) s)
  have hL : (0 : ℝ) < 2 * L + 2 := by positivity
  -- The jet is a Gaussian integral of `Q'` against the values of `F'`.
  have h_jet : σ (jetPairing Q (W.jetSeries θ (c * a) F)) =
      ∫ y, Fock.gaussian (InfinitePlace E × n) y •
        (eval (ζ y) Q' • θ (W.dataHeisenbergRep s (W.realVec y) F'))
          ∂Fock.measure (InfinitePlace E × n) := by
    have h_scale : jetPairing Q (W.jetSeries θ (c * a) F) =
        jetPairing (rescale (fun _ ↦ c) Q) (W.jetSeries θ a F) := by
      rw [jetPairing_jetSeries, jetPairing_jetSeries, rescale_rescale, Pi.mul_def]
    rw [h_scale]
    refine (MvPolynomial.map_jetPairing (σ : ℂ →+* ℂ) _ _).trans ?_
    rw [hconj, jetPairing_rename_right, jetPairing_jetSeries,
      map_realIntegrated_eq_integral_realVec]
    simp only [Fock.polyVector_apply, Q', ζ, smul_smul, mul_comm]
  have ha : (L / (2 * L + 2) : ℝ) < 1 / 2 := by
    rw [div_lt_iff₀ hL]
    linarith
  have hb : (1 / 2 - L / (2 * L + 2) : ℝ)⁻¹ = 2 * L + 2 := by
    rw [show (1 / 2 - L / (2 * L + 2) : ℝ) = (2 * L + 2 : ℝ)⁻¹ by
      field_simp; ring, inv_inv]
  rw [h_jet, ← hb]
  refine Fock.norm_integral_gaussian_smul_le_of_growth ha (.of_forall fun y ↦ ?_)
  have h : ‖eval (ζ y) Q'‖ ≤ A * Real.exp w * Real.exp (L / (2 * L + 2) * ∑ i, ‖y i‖ ^ 2) := by
    simpa only [ζ, Fock.norm_holomorphicCoord_apply] using
      hQ.norm_eval_rescale_rename_map_rescale_le e hT (ζ y)
  rw [norm_smul, mul_comm, mul_assoc M, mul_assoc M]
  exact mul_le_mul (hM y) h (norm_nonneg _) ((norm_nonneg _).trans (hM y))

/-- **Conjugates of jets of moved vacuum combinations.** Let `ω` be a linear
operator of the space of data and `F` a vacuum combination of size `B` for the scale `c₀`. Suppose
that for each translate `ϱ_f(x) vac°` the jet series of `ω (ϱ_f(x) vac°)` at scale `a`, conjugated
by `σ`, is the jet series at scale `t` of a vector `Λ x` with the variables renamed by `e`, and that
the theta values of every `Λ x` are bounded by `M`. If `‖σ c‖ ^ 2 * ‖t‖ ^ 2 ≤ T` and `Q` has
conjugate growth `(T, L, w, A)` for `σ`, then the conjugate by `σ` of the jet of `ω F` along `Q`
at scale `c * a` has norm at most
`B * (M * A * exp w * (2 L + 2) ^ (#Φ · #n))`. -/
theorem norm_map_jetPairing_jetSeries_le_of_isVacuumCombination {s : n → ℤˣ}
    (θ : W.spaceOfData s →L[ℂ] ℂ) (σ : ℂ ≃+* ℂ)
    (e : InfinitePlace E × n ≃ InfinitePlace E × n) {c₀ a t : ℂ}
    (ω : W.spaceOfData s →ₗ[ℂ] W.spaceOfData s)
    (Λ : (n → 𝔸ᶠ[E]) → W.spaceOfData s)
    (hconj : ∀ x, MvPowerSeries.map (σ : ℂ →+* ℂ)
      (W.jetSeries θ a (ω (W.finHeisenbergOp s x (W.integralVacuum c₀ s)))) =
        MvPowerSeries.rename e (W.jetSeries θ t (Λ x)))
    {M : ℝ} (hM : ∀ x y, ‖θ (W.dataHeisenbergRep s (W.realVec y) (Λ x))‖ ≤ M)
    {T : ℝ} {c : ℂ} (hT : ‖σ c‖ ^ 2 * ‖t‖ ^ 2 ≤ T)
    {Q : MvPolynomial (InfinitePlace E × n) ℂ} {L : ℕ} {w A : ℝ}
    (hQ : Q.HasConjugateGrowth (σ : ℂ →+* ℂ) T L w A) {B : ℝ}
    {F : W.spaceOfData s} (hF : W.IsVacuumCombination c₀ s B F) :
    ‖σ (jetPairing Q (W.jetSeries θ (c * a) (ω F)))‖ ≤
      B * (M * A * Real.exp w * (2 * L + 2) ^ Fintype.card (InfinitePlace E × n)) := by
  set K := M * A * Real.exp w * (2 * L + 2) ^ Fintype.card (InfinitePlace E × n)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 0)
  have hA : 0 ≤ A := hQ.nonneg
  have hK : 0 ≤ K := by positivity
  obtain ⟨r, hr, rfl⟩ := W.isVacuumCombination_iff.1 hF
  have hterm (x : n → 𝔸ᶠ[E]) : ‖σ (jetPairing Q (W.jetSeries θ (c * a)
      (ω (W.finHeisenbergOp s x (W.integralVacuum c₀ s)))))‖ ≤ K :=
    W.norm_map_jetPairing_jetSeries_le θ σ e (hconj x) (hM x) hT hQ
  rw [Finsupp.linearCombination_apply, map_finsuppSum, map_finsuppSum, map_finsuppSum,
    map_finsuppSum]
  calc ‖r.sum fun x b ↦ σ (jetPairing Q (W.jetSeries θ (c * a)
        (ω (b • W.finHeisenbergOp s x (W.integralVacuum c₀ s)))))‖
      ≤ r.sum fun x b ↦ ‖σ (jetPairing Q (W.jetSeries θ (c * a)
        (ω (b • W.finHeisenbergOp s x (W.integralVacuum c₀ s)))))‖ := norm_sum_le _ _
    _ ≤ r.sum fun _ b ↦ ‖σ b‖ * K := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        dsimp only
        rw [map_smul, map_smul, map_smul, smul_eq_mul, map_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left (hterm x) (norm_nonneg _)
    _ = (r.sum fun _ b ↦ ‖σ b‖) * K := by rw [Finsupp.sum, Finsupp.sum, Finset.sum_mul]
    _ ≤ B * K := mul_le_mul_of_nonneg_right (hr σ) hK

end TauCeti.WeilData

