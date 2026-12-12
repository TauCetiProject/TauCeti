/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Burkholder.Concavity
public import TauCeti.Probability.Martingale.PaleyWalsh.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Differential subordination on a finite binary tree

Two Paley–Walsh paths, possibly in different real inner product spaces, satisfy the
Burkholder terminal estimate with coefficient `max p (Real.conjExponent p) - 1` when
their initial values and amplitudes are norm-subordinate. No completeness is needed.
Only the bits and amplitudes through the terminal time are constrained.

The radial Burkholder payoff has decreasing expectation along the pair of paths.
Its power majorization gives the `Lᵖ` bound for every `1 < p < ∞`. In particular,
predictable scalar contractions on a real or complex Hilbert space have this same
bound. Complex spaces use their underlying real inner product structure.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.5, Theorem 4.5.14 and Propositions 4.5.18–4.5.22.
* D. L. Burkholder, *Boundary value problems and sharp inequalities for martingale
  transforms*, Ann. Probab. **12** (1984), 647–702.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω H K : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {r : ℕ → Ω → Bool}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

private theorem condExp_burkholderU_binaryStep_le [IsProbabilityMeasure μ]
    {p : ℝ} (hp : 1 < p) (n : ℕ) (hr : Measurable (bitPrefix r n))
    (hn : Measurable (r n)) (hind : IndepFun (bitPrefix r n) (r n) μ)
    (hfair : ∀ b, μ (r n ⁻¹' {b}) = 2⁻¹)
    (x v : (Fin n → Bool) → H) (y w : (Fin n → Bool) → K)
    (hw : ∀ e, ‖w e‖ ≤ ‖v e‖) :
    μ[(fun ω ↦ burkholderU p
      ‖x (bitPrefix r n ω) + if r n ω then v (bitPrefix r n ω) else -v (bitPrefix r n ω)‖
      ‖y (bitPrefix r n ω) + if r n ω then w (bitPrefix r n ω) else -w (bitPrefix r n ω)‖) |
      MeasurableSpace.comap (bitPrefix r n) inferInstance] ≤ᵐ[μ]
      fun ω ↦ burkholderU p ‖x (bitPrefix r n ω)‖ ‖y (bitPrefix r n ω)‖ := by
  let φ : (Fin (n + 1) → Bool) → ℝ := fun e ↦ burkholderU p
    ‖x (Fin.init e) + if e (Fin.last n) then v (Fin.init e) else -v (Fin.init e)‖
    ‖y (Fin.init e) + if e (Fin.last n) then w (Fin.init e) else -w (Fin.init e)‖
  have heq : (fun ω ↦ burkholderU p
      ‖x (bitPrefix r n ω) + if r n ω then v (bitPrefix r n ω) else -v (bitPrefix r n ω)‖
      ‖y (bitPrefix r n ω) + if r n ω then w (bitPrefix r n ω) else -w (bitPrefix r n ω)‖) =
      φ ∘ bitPrefix r (n + 1) := by
    ext ω
    simp [φ, bitPrefix_succ]
  rw [heq]
  filter_upwards [condExp_comap_bitPrefix_succ_ae_eq n hr hn hind hfair φ] with ω hω
  rw [hω]
  have h := (concaveOn_burkholderU_norm_add_smul hp (x (bitPrefix r n ω))
    (v (bitPrefix r n ω)) (y (bitPrefix r n ω)) (w (bitPrefix r n ω))
    (hw _)).2 (x := (1 : ℝ)) (Set.mem_univ _) (y := (-1 : ℝ)) (Set.mem_univ _)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simpa [φ, smul_eq_mul, one_div, mul_add] using h

/-- The expected radial Burkholder payoff decreases along any finite pair of
Paley–Walsh paths with norm-subordinate amplitudes. The initial values are arbitrary. -/
theorem integral_burkholderU_paleyWalshProcess_le {p : ℝ} (hp : 1 < p) {n : ℕ}
    (hr : ∀ i : Fin n, Measurable (r i)) (hind : iIndepFun (fun i : Fin n ↦ r i) μ)
    (hfair : ∀ (i : Fin n) b, μ (r i ⁻¹' {b}) = 2⁻¹) (x : H) (y : K)
    (v : (k : ℕ) → (Fin k → Bool) → H) (w : (k : ℕ) → (Fin k → Bool) → K)
    (hw : ∀ k < n, ∀ e, ‖w k e‖ ≤ ‖v k e‖) :
    ∫ ω, burkholderU p ‖paleyWalshProcess r x v n ω‖ ‖paleyWalshProcess r y w n ω‖ ∂μ ≤
      burkholderU p ‖x‖ ‖y‖ := by
  have := hind.isProbabilityMeasure
  induction n with
  | zero => simp
  | succ n ih =>
    have hpref : Measurable (bitPrefix r n) := measurable_bitPrefix (fun i ↦ hr i.castSucc)
    obtain ⟨X, hX⟩ := exists_paleyWalshProcess_natCast_eq_comp_bitPrefix r x v n
    obtain ⟨Y, hY⟩ := exists_paleyWalshProcess_natCast_eq_comp_bitPrefix r y w n
    have hstep := condExp_burkholderU_binaryStep_le hp n hpref (hr (Fin.last n))
      (indepFun_bitPrefix hr hind (Fin.last n)) (hfair (Fin.last n)) X (v n) Y (w n)
      (hw n (by omega))
    have hint : Integrable (fun ω ↦ burkholderU p ‖X (bitPrefix r n ω)‖
        ‖Y (bitPrefix r n ω)‖) μ :=
      Integrable.comp_measurable (g := fun e ↦ burkholderU p ‖X e‖ ‖Y e‖)
        Integrable.of_finite hpref
    have hle := integral_mono_ae integrable_condExp hint hstep
    rw [integral_condExp hpref.comap_le] at hle
    refine le_trans ?_ (ih (fun i ↦ hr i.castSucc) (hind.precomp (Fin.castSucc_injective n))
      (fun i ↦ hfair i.castSucc) (fun k hk ↦ hw k (by omega)))
    simpa only [Nat.cast_add, Nat.cast_one, paleyWalshProcess_natCast_add_one, hX, hY,
      Function.comp_apply] using hle

/-- **Finite binary differential subordination.** For `1 < p < ∞`, norm-subordination
of the initial values and amplitudes bounds the subordinate terminal `Lᵖ` seminorm by
`max p (Real.conjExponent p) - 1` times the dominating terminal seminorm. The two
inner product spaces may differ, and neither must be complete. -/
theorem eLpNorm_paleyWalshProcess_le_of_differential_subordination {p : ℝ} (hp : 1 < p)
    {n : ℕ} (hr : ∀ i : Fin n, Measurable (r i))
    (hind : iIndepFun (fun i : Fin n ↦ r i) μ)
    (hfair : ∀ (i : Fin n) b, μ (r i ⁻¹' {b}) = 2⁻¹) (x : H) (y : K)
    (hy : ‖y‖ ≤ ‖x‖) (v : (k : ℕ) → (Fin k → Bool) → H)
    (w : (k : ℕ) → (Fin k → Bool) → K) (hw : ∀ k < n, ∀ e, ‖w k e‖ ≤ ‖v k e‖) :
    eLpNorm (paleyWalshProcess r y w n) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (max p (Real.conjExponent p) - 1) *
        eLpNorm (paleyWalshProcess r x v n) (ENNReal.ofReal p) μ := by
  have := hind.isProbabilityMeasure
  have hp₀ : 0 < p := lt_trans zero_lt_one hp
  have hpref : AEMeasurable (bitPrefix r (n : ℤ).toNat) μ := by
    simpa only [Int.toNat_natCast] using (measurable_bitPrefix hr).aemeasurable
  let b := max p (Real.conjExponent p) - 1
  have hb : 0 ≤ b := by dsimp [b]; linarith [le_max_left p (Real.conjExponent p)]
  let f := paleyWalshProcess r x v n
  let g := paleyWalshProcess r y w n
  have hf := memLp_paleyWalshProcess x v n (ENNReal.ofReal p) hpref
  have hg := memLp_paleyWalshProcess y w n (ENNReal.ofReal p) hpref
  have hfi : Integrable (fun ω ↦ ‖f ω‖ ^ p) μ := by
    simpa only [ENNReal.toReal_ofReal hp₀.le] using
      hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp₀).ne' ENNReal.ofReal_ne_top
  have hgi : Integrable (fun ω ↦ ‖g ω‖ ^ p) μ := by
    simpa only [ENNReal.toReal_ofReal hp₀.le] using
      hg.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp₀).ne' ENNReal.ofReal_ne_top
  have hUi := integrable_comp_paleyWalshProcess (fun a z ↦ burkholderU p ‖a‖ ‖z‖)
    x y v w n hpref
  have hmoment : (∫ ω, ‖g ω‖ ^ p ∂μ) ≤ b ^ p * ∫ ω, ‖f ω‖ ^ p ∂μ := by
    have hle := integral_mono (hgi.sub (hfi.const_mul _)) hUi
      (fun ω ↦ rpow_sub_mul_rpow_le_burkholderU hp (norm_nonneg (f ω)) (norm_nonneg (g ω)))
    simp only [Pi.sub_apply] at hle
    rw [integral_sub hgi (hfi.const_mul _), integral_const_mul] at hle
    have hterminal := integral_burkholderU_paleyWalshProcess_le hp hr hind hfair x y v w hw
    exact sub_nonpos.mp (hle.trans (hterminal.trans
      (burkholderU_nonpos hp (norm_nonneg x) (norm_nonneg y) hy)))
  apply (ENNReal.rpow_le_rpow_iff hp₀).mp
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀.le]
  have hf' := hf.eLpNorm_rpow_toReal_eq_enorm_integral (𝕜 := ℝ)
    (ENNReal.ofReal_pos.mpr hp₀).ne' ENNReal.ofReal_ne_top
  have hg' := hg.eLpNorm_rpow_toReal_eq_enorm_integral (𝕜 := ℝ)
    (ENNReal.ofReal_pos.mpr hp₀).ne' ENNReal.ofReal_ne_top
  simp only [ENNReal.toReal_ofReal hp₀.le] at hf' hg'
  rw [hg', hf']
  simpa [Real.eNorm_eq_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    ENNReal.ofReal_mul (Real.rpow_nonneg hb _), ← ENNReal.ofReal_rpow_of_nonneg hb hp₀.le,
    b, f, g] using ENNReal.ofReal_le_ofReal hmoment

end TauCeti
