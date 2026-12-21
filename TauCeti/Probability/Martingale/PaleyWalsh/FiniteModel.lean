/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.PaleyWalsh.Basic
public import TauCeti.Probability.Martingale.BinaryModel

/-!
# Paley–Walsh representation of finite binary models

A finite binary model only specifies fair bits through its terminal generation. It need not
admit an infinite independent sequence on its original probability space. Nevertheless its
values through that generation have a Paley–Walsh representation: each difference is the new
sign times an amplitude depending on the preceding bits.

The representation transports finite scalar combinations of the path to any independent
fair-bit sequence without changing their Lᵖ seminorms. In particular it preserves the terminal
value and deterministic martingale transforms, with or without the initial value. This connects
finite binary approximation with estimates stated for Paley–Walsh processes.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I:
  Martingales and Littlewood–Paley Theory*, Springer, 2016, §§3.1, 3.6 and 4.2.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace TauCeti

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [IsProbabilityMeasure μ]
  {N : ℕ} {g : ℕ → Ω → E}

private theorem BinaryModel.exists_prefix_values (hg : BinaryModel μ univ N g) :
    ∃ (b : ℕ → Ω → Bool) (A : (j : ℕ) → (Fin j → Bool) → E),
      (∀ i, Measurable (b i)) ∧
      (∀ j ≤ N, ∀ e, μ (bitPrefix b j ⁻¹' {e}) = 2⁻¹ ^ j) ∧
      (∀ j ≤ N, g j =ᵐ[μ] fun ω ↦ A j (bitPrefix b j ω)) ∧
      ∀ k, ∀ e, A (k + 1) (Fin.snoc e true) + A (k + 1) (Fin.snoc e false) =
        (2 : ℝ) • A k e := by
  -- The set-integral splitting lemma needs completeness of the codomain.
  have : CompleteSpace E := (binaryModel_iff.mp hg).1
  obtain ⟨b, hb, hcell, havg⟩ := hg.exists_bit_ae_eq_indicator_setAverage
  have hmass (j : ℕ) (hj : j ≤ N) (e : Fin j → Bool) :
      μ (bitPrefix b j ⁻¹' {e}) = 2⁻¹ ^ j := by
    simpa [bitPrefix_preimage_singleton, ENNReal.inv_pow] using hcell j hj e
  let A (j : ℕ) (e : Fin j → Bool) : E :=
    (2 ^ j : ℝ) • ∫ ω in bitPrefix b j ⁻¹' {e}, g N ω ∂μ
  have hav (j : ℕ) (hj : j ≤ N) : g j =ᵐ[μ] fun ω ↦ A j (bitPrefix b j ω) := by
    filter_upwards [havg j hj] with ω hω
    rw [indicator_univ, univ_inter, ← bitPrefix_preimage_singleton, setAverage_eq,
      measureReal_def, hmass j hj] at hω
    have hprefix : (fun i : Fin j ↦ b i ω) = bitPrefix b j ω :=
      funext fun i ↦ (bitPrefix_apply b j ω i).symm
    rw [hprefix] at hω
    simpa [A] using hω
  have hint : Integrable (g N) μ :=
    (Integrable.comp_measurable (g := A N) Integrable.of_finite
      (measurable_bitPrefix (n := N) fun i ↦ hb i)).congr (hav N le_rfl).symm
  refine ⟨b, A, hb, hmass, hav, fun k e ↦ ?_⟩
  simp only [A, ← smul_add, ← setIntegral_bitPrefix_preimage_singleton_eq_add hb k e hint,
    pow_succ, smul_smul]
  congr 1
  ring

/-- Every finite binary model on a probability space has a Paley–Walsh representation
through its horizon. The witnessing bits are fair through that horizon; no infinite
independent sequence on the original space is required. -/
theorem BinaryModel.exists_bit_ae_eq_paleyWalshProcess (hg : BinaryModel μ univ N g) :
    ∃ (b : ℕ → Ω → Bool) (x : E) (v : (k : ℕ) → (Fin k → Bool) → E),
      (∀ i, Measurable (b i)) ∧
      (∀ j ≤ N, ∀ e, μ (bitPrefix b j ⁻¹' {e}) = 2⁻¹ ^ j) ∧
      ∀ j ≤ N, g j =ᵐ[μ] paleyWalshProcess b x v j := by
  obtain ⟨b, A, hb, hmass, hav, hmean⟩ := hg.exists_prefix_values
  let x := A 0 (fun i ↦ Fin.elim0 i)
  let v (k : ℕ) (e : Fin k → Bool) := A (k + 1) (Fin.snoc e true) - A k e
  have hrepr (j : ℕ) (hj : j ≤ N) (ω : Ω) :
      paleyWalshProcess b x v j ω = A j (bitPrefix b j ω) := by
    induction j with
    | zero => simp [x, Subsingleton.elim (bitPrefix b 0 ω) (fun i ↦ Fin.elim0 i)]
    | succ k ih =>
      rw [Nat.cast_succ, paleyWalshProcess_natCast_add_one, ih (by omega), bitPrefix_succ]
      have hm := hmean k (bitPrefix b k ω)
      cases b k ω <;> simp only [Bool.false_eq_true, ↓reduceIte, v]
      · simp only [two_smul] at hm
        calc
          _ = (A k (bitPrefix b k ω) + A k (bitPrefix b k ω)) -
              A (k + 1) (Fin.snoc (bitPrefix b k ω) true) := by abel
          _ = _ := by rw [← hm]; abel
      · abel
  exact ⟨b, x, v, hb, hmass, fun j hj ↦ (hav j hj).trans (ae_of_all μ fun ω ↦
    (hrepr j hj ω).symm)⟩

/-- A finite binary model and a Paley–Walsh process driven by any bits with uniform
prefix laws through the horizon have exactly the same Lᵖ seminorms for every deterministic
scalar transform. In particular the target bits may be any independent fair sequence.
The coefficient `c₀` acts on the initial value and may be zero to omit it. The same amplitudes
work simultaneously for all coefficients, horizons and exponents, including infinity. -/
theorem BinaryModel.exists_eLpNorm_transform_eq_eLpNorm_paleyWalshProcess
    {Ω' 𝕂 : Type*} [MeasurableSpace Ω'] [DistribSMul 𝕂 E]
    {ν : Measure Ω'} {r : ℕ → Ω' → Bool} (hg : BinaryModel μ univ N g)
    (hr : ∀ i, Measurable (r i))
    (hfair : ∀ j ≤ N, ∀ e : Fin j → Bool, ν (bitPrefix r j ⁻¹' {e}) = 2⁻¹ ^ j) :
    ∃ (x : E) (v : (k : ℕ) → (Fin k → Bool) → E),
      ∀ n ≤ N, ∀ (c₀ : 𝕂) (c : ℕ → 𝕂) (p : ℝ≥0∞),
        eLpNorm (fun ω ↦ c₀ • g 0 ω + ∑ k ∈ Finset.range n,
          c k • (g (k + 1) ω - g k ω)) p μ =
        eLpNorm (paleyWalshProcess r (c₀ • x) (fun k e ↦ c k • v k e) n) p ν := by
  obtain ⟨b, x, v, hb, hmass, hrepr⟩ := hg.exists_bit_ae_eq_paleyWalshProcess
  refine ⟨x, v, fun n hn c₀ c p ↦ ?_⟩
  have heq : (fun ω ↦ c₀ • g 0 ω + ∑ k ∈ Finset.range n,
      c k • (g (k + 1) ω - g k ω)) =ᵐ[μ]
      paleyWalshProcess b (c₀ • x) (fun k e ↦ c k • v k e) n := by
    filter_upwards [ae_all_iff.2 fun j : Fin (N + 1) ↦
      hrepr j (Nat.le_of_lt_succ j.isLt)] with ω hω
    rw [paleyWalshProcess_apply, Int.toNat_natCast,
      hω ⟨0, by omega⟩, paleyWalshProcess_of_nonpos (by simp)]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k < n := Finset.mem_range.mp hk
    rw [hω ⟨k + 1, by omega⟩, hω ⟨k, by omega⟩,
      Nat.cast_add_one, paleyWalshProcess_natCast_add_one, add_sub_cancel_left,
      paleyWalshIncrement_apply]
    split <;> simp
  have hlaw : IdentDistrib (bitPrefix b n) (bitPrefix r n) μ ν :=
    ⟨(measurable_bitPrefix (n := n) fun i ↦ hb i).aemeasurable,
      (measurable_bitPrefix (n := n) fun i ↦ hr i).aemeasurable,
      (map_bitPrefix_eq_uniformOn_of_measure_preimage_singleton hb (hmass n hn)).trans
        (map_bitPrefix_eq_uniformOn_of_measure_preimage_singleton hr (hfair n hn)).symm⟩
  rw [eLpNorm_congr_ae heq]
  exact eLpNorm_paleyWalshProcess_eq_of_identDistrib_bitPrefix _ _ n p (by simpa using hlaw)

end TauCeti
