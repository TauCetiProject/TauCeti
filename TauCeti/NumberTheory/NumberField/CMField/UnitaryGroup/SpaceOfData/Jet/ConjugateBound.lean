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
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.RealTheta

/-!
# Archimedean bounds for the conjugates of jets

Let `W` be Weil data for a CM type `Φ` of a CM field `E`, `𝒮(V)` the space of data of rank `#n`
with signs all `+1`, `θ` a continuous linear form on it, and `J_a(F) = W.jetSeries θ a F` the jet
series of `F` at scale `a`, so that the jet `Q(∂) J_a(F)(0)` along a polynomial `Q` is
`jetPairing Q (J_a F)`. Let `σ` be an automorphism of `ℂ`.

A polynomial `Q` has *conjugate growth* `(T, L, w, A)` for `σ`
(`MvPolynomial.HasConjugateGrowth`) if `‖σ (Q z)‖ ≤ A * exp (w + L R)` whenever
`∑ ‖σ (z i)‖ ^ 2 ≤ T (2 L + 2) R`.

* `TauCeti.WeilData.norm_map_jetPairing_jetSeries_le`: suppose the conjugate by `σ` of `J_a(F)` is
  `J_t(F')` with the variables renamed, where `‖t‖ ^ 2 = Ω⁻¹`, and the theta values
  `θ(ϱ(realVec y) F')` are bounded by `M`. If `‖σ c‖ ^ 2 / Ω ≤ T` and `Q` has conjugate growth
  `(T, L, w, A)`, then `‖σ (Q(∂) J_{c a}(F)(0))‖ ≤ M A e^w (2 L + 2) ^ (#Φ · #n)`.
* `TauCeti.WeilData.norm_map_jetPairing_jetSeries_le_of_isVacuumCombination`: the same bound,
  multiplied by `B`, for `ω F` with `F` a vacuum combination of size `B`
  (`TauCeti.WeilData.IsVacuumCombination`) and `ω` a linear operator, when the hypotheses hold for
  the image under `ω` of each translate of the integral vacuum.

The proof writes the jet as a Gaussian integral (`TauCeti.WeilData.jetPairing_jetSeries`,
`TauCeti.WeilData.map_realIntegrated_eq_integral_realVec`): after conjugation and renaming, the
jet is `∫ Q'(ζ(y)) e(y) θ(ϱ(realVec y) F') dμ(y)` with `ζ(y) = conj y` and `e(y) = exp(-|y|²/2)`,
and `Q'(ζ(y)) = σ (Q z)` for `z = c σ⁻¹(t ζ(e⁻¹ ·))`
(`MvPolynomial.eval_rescale_rename_map_rescale`). With `R = |y|² / (2 L + 2)` the growth of `Q`
and the Gaussian multiply to `A e^w exp (-|y|² / (2 L + 2))`
(`MvPolynomial.HasConjugateGrowth.norm_eval_rescale_rename_map_rescale_mul_exp_le`), whose
integral is `A e^w (2 L + 2) ^ (#Φ · #n)` (`TauCeti.Fock.integral_exp_neg_mul_sum_norm_sq`).

This is part (b) of `ShortGRH/ThetaLiftChainsAndTheSeesawIdentity` §1.4, with the conjugation of
jets (§1.3) and the bound for the values of the conjugated vacuum (§1.4 (a)) as hypotheses.

## Provenance

Adapted from `New.Parameters.HasConjugateGrowth`, `New.Parameters.jet_jetSeries_mul`,
`New.Parameters.map_jet_eq_integral`, `New.Parameters.norm_eval_rename_map_aeval_mul_realVac_le`,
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

namespace MvPolynomial

/-- A polynomial `Q` has **conjugate growth** `(T, L, w, A)` for a ring endomorphism `σ` of `ℂ`
if `‖σ (Q z)‖ ≤ A * exp (w + L * R)` whenever `∑ᵢ ‖σ (z i)‖ ^ 2 ≤ T * (2 L + 2) * R`. -/
def HasConjugateGrowth {ι : Type*} [Fintype ι] (σ : ℂ →+* ℂ) (Q : MvPolynomial ι ℂ) (T : ℝ)
    (L : ℕ) (w A : ℝ) : Prop :=
  ∀ (z : ι → ℂ) (R : ℝ), ∑ i, ‖σ (z i)‖ ^ 2 ≤ T * (2 * L + 2) * R →
    ‖σ (eval z Q)‖ ≤ A * Real.exp (w + L * R)

/-- Evaluating `Q` rescaled by `c`, with coefficients conjugated by `σ`, variables renamed by
`e.symm` and rescaled by `t`, at `ζ` gives `σ` of `Q` at `i ↦ c * σ⁻¹ (t * ζ (e.symm i))`. -/
theorem eval_rescale_rename_map_rescale {ι : Type*} (σ : ℂ ≃+* ℂ) (e : ι ≃ ι) (c t : ℂ)
    (Q : MvPolynomial ι ℂ) (ζ : ι → ℂ) :
    eval ζ (rescale (fun _ ↦ t) (rename e.symm (map (σ : ℂ →+* ℂ) (rescale (fun _ ↦ c) Q)))) =
      σ (eval (fun i ↦ c * σ.symm (t * ζ (e.symm i))) Q) := by
  have h1 := MvPolynomial.aeval_rescale (S := ℂ) (fun _ : ι ↦ t) ζ
    (rename e.symm (map (σ : ℂ →+* ℂ) (rescale (fun _ ↦ c) Q)))
  have h2 := MvPolynomial.aeval_rescale (S := ℂ) (fun _ : ι ↦ c)
    (fun i ↦ σ.symm (t * ζ (e.symm i))) Q
  calc eval ζ (rescale (fun _ ↦ t) (rename e.symm (map (σ : ℂ →+* ℂ) (rescale (fun _ ↦ c) Q))))
      = eval (fun i ↦ t * ζ (e.symm i)) (map (σ : ℂ →+* ℂ) (rescale (fun _ ↦ c) Q)) := by
        refine h1.trans ?_
        rw [aeval_rename]
        rfl
    _ = σ (eval (fun i ↦ σ.symm (t * ζ (e.symm i))) (rescale (fun _ ↦ c) Q)) := by
        rw [eval_map, MvPolynomial.eval, coe_eval₂Hom, ← RingEquiv.coe_toRingHom, hom_eval₂]
        congr 1
        ext i
        simp
    _ = σ (eval (fun i ↦ c * σ.symm (t * ζ (e.symm i))) Q) := by
        exact congrArg σ h2

/-- **A polynomial of conjugate growth against the Gaussian.** If `Q` has conjugate growth
`(T, L, w, A)` for `σ`, `‖t‖ ^ 2 = Ω⁻¹` and `‖σ c‖ ^ 2 / Ω ≤ T`, then the polynomial obtained from
`Q` by rescaling by `c`, conjugating the coefficients by `σ`, renaming by `e.symm` and rescaling by
`t`, times the Gaussian `exp (-|ζ|² / 2)`, is bounded at `ζ` by
`A * exp w * exp (-|ζ|² / (2 L + 2))`. -/
theorem HasConjugateGrowth.norm_eval_rescale_rename_map_rescale_mul_exp_le {ι : Type*}
    [Fintype ι] {σ : ℂ ≃+* ℂ} {Q : MvPolynomial ι ℂ} {T : ℝ} {L : ℕ} {w A : ℝ}
    (hQ : Q.HasConjugateGrowth (σ : ℂ →+* ℂ) T L w A) (e : ι ≃ ι) {c t : ℂ} {Ω : ℝ}
    (ht : ‖t‖ ^ 2 = Ω⁻¹) (hT : ‖σ c‖ ^ 2 / Ω ≤ T) (ζ : ι → ℂ) :
    ‖eval ζ (rescale (fun _ ↦ t) (rename e.symm (map (σ : ℂ →+* ℂ) (rescale (fun _ ↦ c) Q))))‖ *
        Real.exp (-(∑ i, ‖ζ i‖ ^ 2) / 2) ≤
      A * Real.exp w * Real.exp (-(2 * L + 2 : ℝ)⁻¹ * ∑ i, ‖ζ i‖ ^ 2) := by
  set N : ℝ := ∑ i, ‖ζ i‖ ^ 2
  set z : ι → ℂ := fun i ↦ c * σ.symm (t * ζ (e.symm i))
  have hz : ∑ i, ‖(σ : ℂ →+* ℂ) (z i)‖ ^ 2 ≤ T * (2 * L + 2) * (N / (2 * L + 2)) := by
    have hterm (i : ι) : ‖(σ : ℂ →+* ℂ) (z i)‖ ^ 2 = ‖σ c‖ ^ 2 / Ω * ‖ζ (e.symm i)‖ ^ 2 := by
      rw [show (σ : ℂ →+* ℂ) (z i) = σ c * (t * ζ (e.symm i)) by
        change σ (c * σ.symm (t * ζ (e.symm i))) = _
        rw [map_mul σ c, RingEquiv.apply_symm_apply]]
      rw [norm_mul, norm_mul, mul_pow, mul_pow, ht, div_eq_mul_inv]
      ring
    have h_eq : ∑ i, ‖(σ : ℂ →+* ℂ) (z i)‖ ^ 2 = ‖σ c‖ ^ 2 / Ω * N := by
      simp_rw [hterm]
      rw [← Finset.mul_sum, Equiv.sum_comp e.symm (fun i ↦ ‖ζ i‖ ^ 2)]
    rw [h_eq]
    calc ‖σ c‖ ^ 2 / Ω * N ≤ T * N := by gcongr
      _ = T * (2 * L + 2) * (N / (2 * L + 2)) := by field_simp
  rw [eval_rescale_rename_map_rescale]
  calc ‖(σ : ℂ →+* ℂ) (eval z Q)‖ * Real.exp (-N / 2)
      ≤ A * Real.exp (w + L * (N / (2 * L + 2))) * Real.exp (-N / 2) :=
        mul_le_mul_of_nonneg_right (hQ z _ hz) (Real.exp_pos _).le
    _ = A * Real.exp w * Real.exp (-(2 * L + 2 : ℝ)⁻¹ * N) := by
        rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
        congr 2
        field_simp
        ring

end MvPolynomial

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n] [DecidableEq (InfinitePlace E)]

/-- **Cauchy estimate for a conjugate of a jet.** Let `σ` be an automorphism of `ℂ` and let the
jet series of `F` at scale `a`, with coefficients conjugated by `σ`, be the jet series of `F'` at
scale `t` with the variables renamed by `e`, where `‖t‖ ^ 2 = Ω⁻¹`. If the theta values
`θ(ϱ(realVec y) F')` are bounded by `M`, `‖σ c‖ ^ 2 / Ω ≤ T` and `Q` has conjugate growth
`(T, L, w, A)` for `σ`, then the conjugate by `σ` of the jet of `F` along `Q` at scale `c * a` has
norm at most `M * A * exp w * (2 L + 2) ^ (#Φ · #n)`. -/
theorem norm_map_jetPairing_jetSeries_le (θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ)
    {F F' : W.spaceOfData (1 : n → ℤˣ)} (σ : ℂ ≃+* ℂ)
    (e : InfinitePlace E × n ≃ InfinitePlace E × n)
    {a t : ℂ} (hconj : MvPowerSeries.map (σ : ℂ →+* ℂ) (W.jetSeries θ a F) =
      MvPowerSeries.rename e (W.jetSeries θ t F'))
    {M : ℝ} (hM : ∀ y, ‖θ (W.dataHeisenbergRep 1 (W.realVec y) F')‖ ≤ M)
    {Ω T : ℝ} (ht : ‖t‖ ^ 2 = Ω⁻¹) {c : ℂ} (hT : ‖σ c‖ ^ 2 / Ω ≤ T)
    {Q : MvPolynomial (InfinitePlace E × n) ℂ} {L : ℕ} {w A : ℝ}
    (hQ : Q.HasConjugateGrowth (σ : ℂ →+* ℂ) T L w A) :
    ‖σ (jetPairing Q (W.jetSeries θ (c * a) F))‖ ≤
      M * A * Real.exp w * (2 * L + 2) ^ Fintype.card (InfinitePlace E × n) := by
  set Q' : MvPolynomial (InfinitePlace E × n) ℂ :=
    rescale (fun _ ↦ t) (rename e.symm (map (σ : ℂ →+* ℂ) (rescale (fun _ ↦ c) Q)))
  have hL : (0 : ℝ) < 2 * L + 2 := by positivity
  -- The jet is an integral of `Q'` against the values of `F'`.
  have h_jet : σ (jetPairing Q (W.jetSeries θ (c * a) F)) =
      ∫ y, (eval (Fock.holomorphicCoord (Fock.blockSign (InfinitePlace E) (1 : n → ℤˣ)) y) Q' *
        Fock.gaussian (InfinitePlace E × n) y) • θ (W.dataHeisenbergRep 1 (W.realVec y) F')
          ∂Fock.measure (InfinitePlace E × n) := by
    have h_scale : jetPairing Q (W.jetSeries θ (c * a) F) =
        jetPairing (rescale (fun _ ↦ c) Q) (W.jetSeries θ a F) := by
      rw [jetPairing_jetSeries, jetPairing_jetSeries, rescale_rescale]
      congr 4
    rw [h_scale]
    refine (MvPolynomial.map_jetPairing (σ : ℂ →+* ℂ) _ _).trans ?_
    rw [hconj, jetPairing_rename_right, jetPairing_jetSeries,
      map_realIntegrated_eq_integral_realVec]
    simp only [Fock.polyVector_apply, Q']
  -- The integrand is bounded by a Gaussian.
  have h_bound (y : InfinitePlace E × n → ℂ) :
      ‖(eval (Fock.holomorphicCoord (Fock.blockSign (InfinitePlace E) (1 : n → ℤˣ)) y) Q' *
        Fock.gaussian (InfinitePlace E × n) y) • θ (W.dataHeisenbergRep 1 (W.realVec y) F')‖ ≤
        M * (A * Real.exp w * Real.exp (-(2 * L + 2 : ℝ)⁻¹ * ∑ i, ‖y i‖ ^ 2)) := by
    have hζ : ∑ i, ‖Fock.holomorphicCoord (Fock.blockSign (InfinitePlace E) (1 : n → ℤˣ)) y i‖ ^ 2 =
        ∑ i, ‖y i‖ ^ 2 := by
      simp [Fock.holomorphicCoord_apply_of_eq_one]
    have h := hQ.norm_eval_rescale_rename_map_rescale_mul_exp_le e ht hT
      (Fock.holomorphicCoord (Fock.blockSign (InfinitePlace E) (1 : n → ℤˣ)) y)
    rw [hζ] at h
    rw [norm_smul, norm_mul, Fock.norm_gaussian, mul_comm]
    exact mul_le_mul (hM y) h (by positivity) ((norm_nonneg _).trans (hM y))
  have hint : Integrable (fun y : InfinitePlace E × n → ℂ ↦
      M * (A * Real.exp w * Real.exp (-(2 * L + 2 : ℝ)⁻¹ * ∑ i, ‖y i‖ ^ 2)))
        (Fock.measure (InfinitePlace E × n)) := by
    refine ((Integrable.of_integral_ne_zero ?_).const_mul _).const_mul _
    rw [Fock.integral_exp_neg_mul_sum_norm_sq (inv_pos.2 hL)]
    positivity
  rw [h_jet]
  refine (norm_integral_le_of_norm_le hint (.of_forall h_bound)).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_const_mul, Fock.integral_exp_neg_mul_sum_norm_sq (inv_pos.2 hL),
    inv_inv]
  ring

/-- **Conjugates of jets of moved vacuum combinations.** Let `ω` be a linear
operator of the space of data and `F` a vacuum combination of size `B` for the scale `c₀`. Suppose
that for each translate `ϱ_f(x) vac°` the jet series of `ω (ϱ_f(x) vac°)` at scale `a`, conjugated
by `σ`, is the jet series at scale `t` of a vector `Λ x` with the variables renamed by `e`, where
`‖t‖ ^ 2 = Ω⁻¹`, and that the theta values of every `Λ x` are bounded by `M`. If
`‖σ c‖ ^ 2 / Ω ≤ T` and `Q` has conjugate growth `(T, L, w, A)` for `σ`, then the
conjugate by `σ` of the jet of `ω F` along `Q` at scale `c * a` has norm at most
`B * (M * A * exp w * (2 L + 2) ^ (#Φ · #n))`. -/
theorem norm_map_jetPairing_jetSeries_le_of_isVacuumCombination
    (θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ) (σ : ℂ ≃+* ℂ)
    (e : InfinitePlace E × n ≃ InfinitePlace E × n) {c₀ a t : ℂ}
    (ω : W.spaceOfData (1 : n → ℤˣ) →ₗ[ℂ] W.spaceOfData (1 : n → ℤˣ))
    (Λ : (n → 𝔸ᶠ[E]) → W.spaceOfData (1 : n → ℤˣ))
    (hconj : ∀ x, MvPowerSeries.map (σ : ℂ →+* ℂ)
      (W.jetSeries θ a (ω (W.finHeisenbergOp 1 x (W.integralVacuum c₀ 1)))) =
        MvPowerSeries.rename e (W.jetSeries θ t (Λ x)))
    {M : ℝ} (hM : ∀ x y, ‖θ (W.dataHeisenbergRep 1 (W.realVec y) (Λ x))‖ ≤ M)
    {Ω T : ℝ} (ht : ‖t‖ ^ 2 = Ω⁻¹) {c : ℂ} (hT : ‖σ c‖ ^ 2 / Ω ≤ T)
    {Q : MvPolynomial (InfinitePlace E × n) ℂ} {L : ℕ} {w A : ℝ}
    (hQ : Q.HasConjugateGrowth (σ : ℂ →+* ℂ) T L w A) {B : ℝ}
    {F : W.spaceOfData (1 : n → ℤˣ)} (hF : W.IsVacuumCombination c₀ 1 B F) :
    ‖σ (jetPairing Q (W.jetSeries θ (c * a) (ω F)))‖ ≤
      B * (M * A * Real.exp w * (2 * L + 2) ^ Fintype.card (InfinitePlace E × n)) := by
  set K := M * A * Real.exp w * (2 * L + 2) ^ Fintype.card (InfinitePlace E × n)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 0)
  have hA : 0 ≤ A := by
    have h := (norm_nonneg _).trans (hQ 0 0 (by simp))
    exact nonneg_of_mul_nonneg_left h (Real.exp_pos _)
  have hK : 0 ≤ K := by positivity
  obtain ⟨r, hr, rfl⟩ := W.isVacuumCombination_iff.1 hF
  have hterm (x : n → 𝔸ᶠ[E]) : ‖σ (jetPairing Q (W.jetSeries θ (c * a)
      (ω (W.finHeisenbergOp 1 x (W.integralVacuum c₀ 1)))))‖ ≤ K :=
    W.norm_map_jetPairing_jetSeries_le θ σ e (hconj x) (hM x) ht hT hQ
  rw [Finsupp.linearCombination_apply, map_finsuppSum, map_finsuppSum, map_finsuppSum,
    map_finsuppSum]
  calc ‖r.sum fun x b ↦ σ (jetPairing Q (W.jetSeries θ (c * a)
        (ω (b • W.finHeisenbergOp 1 x (W.integralVacuum c₀ 1)))))‖
      ≤ r.sum fun x b ↦ ‖σ (jetPairing Q (W.jetSeries θ (c * a)
        (ω (b • W.finHeisenbergOp 1 x (W.integralVacuum c₀ 1)))))‖ := norm_sum_le _ _
    _ ≤ r.sum fun _ b ↦ ‖σ b‖ * K := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        dsimp only
        rw [map_smul, map_smul, map_smul, smul_eq_mul, map_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left (hterm x) (norm_nonneg _)
    _ = (r.sum fun _ b ↦ ‖σ b‖) * K := by rw [Finsupp.sum, Finsupp.sum, Finset.sum_mul]
    _ ≤ B * K := mul_le_mul_of_nonneg_right (hr σ) hK

end TauCeti.WeilData

