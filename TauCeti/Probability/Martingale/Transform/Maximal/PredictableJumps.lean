/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Transform.Maximal.Lp
public import TauCeti.Probability.Martingale.PaleyWalsh.FiniteFiltration
import TauCeti.Probability.Martingale.PaleyWalsh.JumpNorm
import TauCeti.Probability.Martingale.MaximalInequality.Weighted

/-!
# Extrapolation for martingales with predictable jump norms

When the norm of every jump is measurable at the preceding level, the jumps themselves
supply the predictable majorant in the good-λ estimate. Its maximum is at most twice the
maximum of the original path. Consequently the maximal transform has a bound
`2 ^ (1 / p + 1 / q + 1) * (3 * exp 1 + 1) * (1 + p / q) * K` from the maximal
input norm at exponent `p`, given a weak Hardy bound `K` at exponent `q` and the
coefficient bound `L ≤ 2 ^ (1 / q) * K`. This avoids the additional loss from a
Davis decomposition.

Martingales on a finite binary filtration (`TauCeti.BinaryFiltrationThrough`), in particular
Paley–Walsh martingales, have predictable jump norms through the horizon. The binary
specialization below includes the initial value and all positive finite exponents in the
maximal estimate.
For `p > 1`, Doob's inequality gives the terminal estimate with one further factor `p'`.
The constants are independent of the horizon and of the Banach spaces.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, proof of Theorem 3.5.4 and Lemma 3.5.15, pp. 223–234.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω 𝕜 E Y : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [Semiring 𝕜] [Module 𝕜 E] [Module 𝕜 Y]
  {F : Filtration ℤ m} [SigmaFiniteFiltration μ F]
  {v : ℤ → Ω → E →L[𝕜] Y} {p q : ℝ≥0∞} {K L : ℝ≥0}

/-- Predictable jump norms give a maximal transform bound directly from the maximal
input norm, without a Davis decomposition. Predictability is only required inside the
observation window, and is understood up to null sets. -/
theorem MartingaleOnCover.eLpNorm_iSup_transform_le_of_predictable_norm
    (hq₀ : q ≠ 0) (hq : q ≠ ∞) (hp₀ : p ≠ 0) (hp : p ≠ ∞)
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃u : ℤ → Ω → E⦄, MartingaleOnCover u F μ →
      (∀ j ≤ a, u j = 0) → (∀ j, b ≤ j → u j = u b) → MemLp (u b) q μ →
      eLorentzNorm (fun ω ↦ ∑ j ∈ Ioc a b, v j ω (u j ω - u (j - 1) ω)) q ∞ μ ≤
        K * eLpNorm (runningMax u b) q μ)
    (hLK : (L : ℝ) ≤ 2 ^ q.toReal⁻¹ * K)
    {a b : ℤ} {f : ℤ → Ω → E} (hf : MartingaleOnCover f F μ) {g : ℤ → Ω → Y}
    (hg : ∀ j ∈ Icc a b, StronglyMeasurable[F j] (g j))
    (hga : ∀ᵐ ω ∂μ, ‖g a ω‖ ≤ L * ‖f a ω‖)
    (hgv : ∀ j ∈ Ioc a b, ∀ᵐ ω ∂μ,
      g j ω - g (j - 1) ω = v j ω (f j ω - f (j - 1) ω))
    (hvL : ∀ j ∈ Ioc a b, ∀ᵐ ω ∂μ,
      ‖v j ω (f j ω - f (j - 1) ω)‖ ≤ L * ‖f j ω - f (j - 1) ω‖)
    (hpred : ∀ j ∈ Ioc a b,
      AEStronglyMeasurable[F (j - 1)] (fun ω ↦ ‖f j ω - f (j - 1) ω‖) μ) :
    eLpNorm (fun ω ↦ ⨆ j ∈ Icc a b, ‖g j ω‖ₑ) p μ ≤
      ENNReal.ofReal (2 ^ (p.toReal⁻¹ + q.toReal⁻¹ + 1) * (3 * Real.exp 1 + 1) *
        (1 + p.toReal / q.toReal)) * K *
          eLpNorm (fun ω ↦ ⨆ j ∈ Icc a b, ‖f j ω‖ₑ) p μ := by
  classical
  have hnn (j : ℤ) (hj : j ∈ Ioc a b) :=
    continuous_real_toNNReal.comp_aestronglyMeasurable (hpred j hj)
  let w (j : ℤ) : Ω → ℝ≥0 := if hj : j ∈ Ioc a b then
    (hnn j hj).mk (fun ω ↦ ‖f j ω - f (j - 1) ω‖.toNNReal) else 0
  have hw (j : ℤ) (hj : j ∈ Ioc a b) : StronglyMeasurable[F (j - 1)] (w j) := by
    simpa only [w, dite_eq_left hj] using (hnn j hj).stronglyMeasurable_mk
  have heq (j : ℤ) (hj : j ∈ Ioc a b) :
      (fun ω ↦ (w j ω : ℝ≥0∞)) =ᵐ[μ] fun ω ↦ ‖f j ω - f (j - 1) ω‖ₑ := by
    filter_upwards [(hnn j hj).ae_eq_mk] with ω hω
    simp only [w, dite_eq_left hj, ← hω, ← ofReal_norm, ENNReal.ofReal]
  have hmax : ∀ᵐ ω ∂μ,
      max (⨆ j ∈ Icc a b, ‖f j ω‖ₑ) (⨆ j ∈ Ioc a b, (w j ω : ℝ≥0∞)) ≤
        2 * ⨆ j ∈ Icc a b, ‖f j ω‖ₑ := by
    filter_upwards [(eventually_all_finset _).2 heq] with ω hω
    set M := ⨆ j ∈ Icc a b, ‖f j ω‖ₑ
    refine max_le (le_mul_of_one_le_left (zero_le : 0 ≤ M) (by norm_num)) (iSup₂_le fun j hj ↦ ?_)
    rw [hω j hj, two_mul]
    exact (eNorm_sub_le).trans (add_le_add
      (le_iSup₂_of_le j (Ioc_subset_Icc_self hj) le_rfl)
      (le_iSup₂_of_le (j - 1) (mem_Icc.mpr (by have := mem_Ioc.mp hj; omega)) le_rfl))
  have ht := hf.eLpNorm_iSup_transform_le_of_le hq₀ hq hp₀ hp hK hLK hg hga hgv hvL hw
    (fun j hj ↦ (heq j hj).mono fun _ h ↦ h.symm.le)
  have hm := measurable_iSup_enorm (a := a) (b := b) (ℱ := F) fun j _ ↦ hf.stronglyAdapted j
  have hwm : Measurable (fun ω ↦ ⨆ j ∈ Ioc a b, (w j ω : ℝ≥0∞)) :=
    Measurable.biSup _ (Ioc a b).countable_toSet fun j hj ↦
      ((hw j hj).mono (F.le (j - 1))).measurable.coe_nnreal_ennreal
  have hnorm := eLpNorm_mono_eNorm_ae (g := fun ω ↦ (2 : ℝ≥0∞) * ⨆ j ∈ Icc a b, ‖f j ω‖ₑ)
    (hm.max hwm).aestronglyMeasurable
    (by simpa only [eNorm_eq_self] using hmax) (p := p)
  rw [eLpNorm_const_mul_ennreal_of_pos (pos_iff_ne_zero.mpr hp₀)] at hnorm
  have hC : (2 : ℝ) ^ (p.toReal⁻¹ + q.toReal⁻¹ + 1) * (3 * Real.exp 1 + 1) *
      (1 + p.toReal / q.toReal) = 2 ^ (p.toReal⁻¹ + q.toReal⁻¹) * (3 * Real.exp 1 + 1) *
        (1 + p.toReal / q.toReal) * 2 := by
    rw [Real.rpow_add two_pos, Real.rpow_one]
    ring
  refine ht.trans (le_of_le_of_eq (mul_le_mul_right hnorm _) ?_)
  rw [hC, ENNReal.ofReal_mul (q := 2) (by positivity), ENNReal.ofReal_ofNat]
  ring

namespace BinaryFiltrationThrough

omit [SigmaFiniteFiltration μ F] in
/-- Binary martingales satisfy the maximal extrapolation estimate with no decomposition
loss, on a window up to the horizon of a finite binary filtration. The initial value may be
nonzero, and `p` and `q` may be any positive finite exponents. -/
theorem eLpNorm_iSup_transform_le {n : ℕ} (hF : BinaryFiltrationThrough μ F n)
    (hq₀ : q ≠ 0) (hq : q ≠ ∞) (hp₀ : p ≠ 0) (hp : p ≠ ∞)
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃u : ℤ → Ω → E⦄, MartingaleOnCover u F μ →
      (∀ j ≤ a, u j = 0) → (∀ j, b ≤ j → u j = u b) → MemLp (u b) q μ →
      eLorentzNorm (fun ω ↦ ∑ j ∈ Ioc a b, v j ω (u j ω - u (j - 1) ω)) q ∞ μ ≤
        K * eLpNorm (runningMax u b) q μ)
    (hLK : (L : ℝ) ≤ 2 ^ q.toReal⁻¹ * K)
    {f : ℤ → Ω → E} (hf : MartingaleOnCover f F μ) {g : ℤ → Ω → Y}
    (hg : ∀ j ∈ Icc 0 (n : ℤ), StronglyMeasurable[F j] (g j))
    (hg₀ : ∀ᵐ ω ∂μ, ‖g 0 ω‖ ≤ L * ‖f 0 ω‖)
    (hgv : ∀ j ∈ Ioc 0 (n : ℤ), ∀ᵐ ω ∂μ,
      g j ω - g (j - 1) ω = v j ω (f j ω - f (j - 1) ω))
    (hvL : ∀ j ∈ Ioc 0 (n : ℤ), ∀ᵐ ω ∂μ,
      ‖v j ω (f j ω - f (j - 1) ω)‖ ≤ L * ‖f j ω - f (j - 1) ω‖) :
    eLpNorm (fun ω ↦ ⨆ j ∈ Icc 0 (n : ℤ), ‖g j ω‖ₑ) p μ ≤
      ENNReal.ofReal (2 ^ (p.toReal⁻¹ + q.toReal⁻¹ + 1) * (3 * Real.exp 1 + 1) *
        (1 + p.toReal / q.toReal)) * K *
          eLpNorm (fun ω ↦ ⨆ j ∈ Icc 0 (n : ℤ), ‖f j ω‖ₑ) p μ := by
  have := hF.isProbabilityMeasure
  refine hf.eLpNorm_iSup_transform_le_of_predictable_norm
    hq₀ hq hp₀ hp hK hLK hg hg₀ hgv hvL fun j hj ↦
      hF.aestronglyMeasurable_norm_sub hf (mem_Ioc.mp hj).2

omit [SigmaFiniteFiltration μ F] in
/-- On a finite binary filtration, a weak Hardy bound at `q` controls the terminal transform
at the horizon at every real exponent `p > 1`. The coefficient is the direct binary maximal
estimate times Doob's factor `p / (p - 1)`, and includes a transformed initial value. -/
theorem eLpNorm_transform_le {n : ℕ} (hF : BinaryFiltrationThrough μ F n)
    (hq₀ : q ≠ 0) (hq : q ≠ ∞) {p : ℝ} (hp : 1 < p)
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃u : ℤ → Ω → E⦄, MartingaleOnCover u F μ →
      (∀ j ≤ a, u j = 0) → (∀ j, b ≤ j → u j = u b) → MemLp (u b) q μ →
      eLorentzNorm (fun ω ↦ ∑ j ∈ Ioc a b, v j ω (u j ω - u (j - 1) ω)) q ∞ μ ≤
        K * eLpNorm (runningMax u b) q μ)
    (hLK : (L : ℝ) ≤ 2 ^ q.toReal⁻¹ * K)
    {f : ℤ → Ω → E} (hf : MartingaleOnCover f F μ) {g : ℤ → Ω → Y}
    (hg : ∀ j ∈ Icc 0 (n : ℤ), StronglyMeasurable[F j] (g j))
    (hg₀ : ∀ᵐ ω ∂μ, ‖g 0 ω‖ ≤ L * ‖f 0 ω‖)
    (hgv : ∀ j ∈ Ioc 0 (n : ℤ), ∀ᵐ ω ∂μ,
      g j ω - g (j - 1) ω = v j ω (f j ω - f (j - 1) ω))
    (hvL : ∀ j ∈ Ioc 0 (n : ℤ), ∀ᵐ ω ∂μ,
      ‖v j ω (f j ω - f (j - 1) ω)‖ ≤ L * ‖f j ω - f (j - 1) ω‖) :
    eLpNorm (g n) (.ofReal p) μ ≤
      ENNReal.ofReal (2 ^ (p⁻¹ + q.toReal⁻¹ + 1) * (3 * Real.exp 1 + 1) *
        (1 + p / q.toReal) * (p / (p - 1))) * K * eLpNorm (f n) (.ofReal p) μ := by
  have := hF.isProbabilityMeasure
  have ht := hF.eLpNorm_iSup_transform_le (p := .ofReal p) hq₀ hq
    (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top hK hLK hf hg hg₀ hgv hvL
  rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ p)] at ht
  have hfm := measurable_iSup_enorm (a := 0) (b := n) (ℱ := F) fun j _ ↦ hf.stronglyAdapted j
  calc
    _ ≤ eLpNorm (fun ω ↦ ⨆ j ∈ Icc 0 (n : ℤ), ‖g j ω‖ₑ) (.ofReal p) μ :=
      eLpNorm_mono_eNorm ((hg n (right_mem_Icc.mpr (Int.natCast_nonneg n))).mono
        (F.le n)).aestronglyMeasurable fun ω ↦ by
          rw [eNorm_eq_self]
          exact le_iSup₂_of_le (n : ℤ) (right_mem_Icc.mpr (Int.natCast_nonneg n)) le_rfl
    _ ≤ _ := ht
    _ ≤ ENNReal.ofReal (2 ^ (p⁻¹ + q.toReal⁻¹ + 1) * (3 * Real.exp 1 + 1) *
        (1 + p / q.toReal)) * K *
          (ENNReal.ofReal (p / (p - 1)) * eLpNorm (f n) (.ofReal p) μ) := by
      gcongr
      exact (eLpNorm_mono_eNorm hfm.aestronglyMeasurable fun ω ↦ by
        simp only [eNorm_eq_self]
        exact biSup_mono fun j hj ↦ (mem_Icc.mp hj).2).trans
          (hf.eLpNorm_biSup_eNorm_le hp)
    _ = _ := by
      rw [ENNReal.ofReal_mul (p := 2 ^ (p⁻¹ + q.toReal⁻¹ + 1) * (3 * Real.exp 1 + 1) *
        (1 + p / q.toReal)) (by positivity)]
      ring

end BinaryFiltrationThrough

end TauCeti
