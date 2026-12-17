/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.PaleyWalsh.Basic
public import TauCeti.MeasureTheory.Function.LpSeminorm.Rademacher

/-!
# Deterministic and randomized Paley–Walsh bounds

For each finite Paley–Walsh difference sequence, compare the Lᵖ seminorm `D` of its sum
with the seminorm `R` after independent fair real randomization. A uniform deterministic
real-sign bound `C` gives, for `p ≠ 0`, both `R ≤ C D` and `D ≤ C R`. Conversely, uniform bounds
`R ≤ A D` and `D ≤ B R` give the deterministic real-sign bound `B * A`.

The randomization uses a separate sign cube, and fixed real signs preserve its seminorm.
Only closure of the amplitude families under deterministic signs is needed: the bit
realization can be arbitrary, and no martingale or independence hypotheses are used in
these comparisons. On independent fair bits they give the two one-sided dyadic UMD tests.
They do not identify either one-sided dyadic test with its general-filtration counterpart.
Independent randomization also equals replacement of the current signs by independent
copies while keeping their predictable amplitudes.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I:
  Martingales and Littlewood–Paley Theory*, Springer, 2016, §4.2, pp. 282–286.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
  (r : ℕ → Ω → Bool) (n : ℕ) (p : ℝ≥0∞) (μ : Measure Ω)

/-- Independently randomizing Paley–Walsh increments has the same seminorm as replacing
their current signs by independent fair signs and keeping their predictable amplitudes.
The original bits need not be independent or fair. -/
theorem rademacherELpNorm_paleyWalshIncrement_eq_eLpNorm_decoupled [SFinite μ]
    (hr : ∀ k, Measurable (r k)) (v : (k : ℕ) → (Fin k → Bool) → E) :
    rademacherELpNorm (fun i : Fin n ↦ paleyWalshIncrement r v i) p μ =
      eLpNorm (fun z : (Fin n → ℤˣ) × Ω ↦
        ∑ i : Fin n, z.1 i • v i (bitPrefix r i z.2)) p
          ((ProbabilityTheory.uniformOn Set.univ).prod μ) := by
  have hv (i : Fin n) : AEStronglyMeasurable (fun ω ↦ v i (bitPrefix r i ω)) μ :=
    StronglyMeasurable.of_discrete.comp_measurable (measurable_bitPrefix (fun j ↦ hr j))
      |>.aestronglyMeasurable
  have hd (i : Fin n) : AEStronglyMeasurable (paleyWalshIncrement r v i) μ := by
    rw [paleyWalshIncrement_eq_comp_bitPrefix]
    exact (StronglyMeasurable.of_discrete.comp_measurable
      (measurable_bitPrefix (fun j ↦ hr j))).aestronglyMeasurable
  rw [rademacherELpNorm_eq_of_ae_eq_or_eq_neg
    (fun (i : Fin n) ω ↦ v i (bitPrefix r i ω)) p μ hv hd
    (Filter.Eventually.of_forall fun ω i ↦ by
      simp only [paleyWalshIncrement_apply]
      split <;> simp)]
  exact rademacherELpNorm_eq_eLpNorm_prod _ _ _ hv

/-- An admissible upper randomized constant, uniform over every depth and amplitude family
for the bit realization `r` and measure `μ`. On independent fair bits this is the dyadic
upper test. -/
def PaleyWalshRandomUpperBound (A : ℝ≥0∞) : Prop :=
  ∀ (n : ℕ) (v : (k : ℕ) → (Fin k → Bool) → E),
    rademacherELpNorm (fun k : Fin n ↦ paleyWalshIncrement r v k) p μ ≤
      A * eLpNorm (fun ω ↦ ∑ k : Fin n, paleyWalshIncrement r v k ω) p μ

/-- An admissible lower randomized constant in multiplied form, uniform over every depth
and amplitude family. On independent fair bits this is the dyadic lower test. -/
def PaleyWalshRandomLowerBound (B : ℝ≥0∞) : Prop :=
  ∀ (n : ℕ) (v : (k : ℕ) → (Fin k → Bool) → E),
    eLpNorm (fun ω ↦ ∑ k : Fin n, paleyWalshIncrement r v k ω) p μ ≤
      B * rademacherELpNorm (fun k : Fin n ↦ paleyWalshIncrement r v k) p μ

/-- Characterization of the upper randomized admissibility test. -/
theorem paleyWalshRandomUpperBound_iff (A : ℝ≥0∞) :
    PaleyWalshRandomUpperBound (E := E) r p μ A ↔
      ∀ (n : ℕ) (v : (k : ℕ) → (Fin k → Bool) → E),
        rademacherELpNorm (fun k : Fin n ↦ paleyWalshIncrement r v k) p μ ≤
          A * eLpNorm (fun ω ↦ ∑ k : Fin n, paleyWalshIncrement r v k ω) p μ := (Iff.rfl)

/-- Characterization of the lower randomized admissibility test. -/
theorem paleyWalshRandomLowerBound_iff (B : ℝ≥0∞) :
    PaleyWalshRandomLowerBound (E := E) r p μ B ↔
      ∀ (n : ℕ) (v : (k : ℕ) → (Fin k → Bool) → E),
        eLpNorm (fun ω ↦ ∑ k : Fin n, paleyWalshIncrement r v k ω) p μ ≤
          B * rademacherELpNorm (fun k : Fin n ↦ paleyWalshIncrement r v k) p μ := (Iff.rfl)

omit [MeasurableSpace Ω] in
/-- The finite list of Paley–Walsh differences is closed under deterministic real signs.
Amplitudes beyond the specified horizon can be chosen to vanish. -/
private theorem exists_signed_amplitudes (v : (k : ℕ) → (Fin k → Bool) → E)
    (δ : Fin n → ℤˣ) :
    ∃ w : (k : ℕ) → (Fin k → Bool) → E,
      (fun (k : Fin n) ω ↦ paleyWalshIncrement r w k ω) =
        fun k ω ↦ δ k • paleyWalshIncrement r v k ω := by
  let c : ℕ → ℤ := Function.extend Fin.val (fun i ↦ (δ i : ℤ)) 0
  refine ⟨fun k e ↦ c k • v k e, ?_⟩
  funext k ω
  rw [paleyWalshIncrement_smul]
  simp [c, Fin.val_injective.extend_apply, Units.smul_def]

/-- A common deterministic real-sign bound gives both randomized inequalities with the
same constant, for each fixed depth and every amplitude family, provided `p ≠ 0`. -/
theorem paleyWalsh_randomized_bounds_of_sign_bound (hp : p ≠ 0) {C : ℝ≥0∞}
    (h : ∀ (v : (k : ℕ) → (Fin k → Bool) → E) (ε : Fin n → ℤˣ),
      eLpNorm (fun ω ↦ ∑ k : Fin n, ε k • paleyWalshIncrement r v k ω) p μ ≤
        C * eLpNorm (fun ω ↦ ∑ k : Fin n, paleyWalshIncrement r v k ω) p μ)
    (v : (k : ℕ) → (Fin k → Bool) → E) :
    rademacherELpNorm (fun k : Fin n ↦ paleyWalshIncrement r v k) p μ ≤
        C * eLpNorm (fun ω ↦ ∑ k : Fin n, paleyWalshIncrement r v k ω) p μ ∧
      eLpNorm (fun ω ↦ ∑ k : Fin n, paleyWalshIncrement r v k ω) p μ ≤
        C * rademacherELpNorm (fun k : Fin n ↦ paleyWalshIncrement r v k) p μ := by
  let S : Set (Fin n → Ω → E) :=
    {d | ∃ v, d = fun k : Fin n ↦ paleyWalshIncrement r v k}
  have hS : ∀ d ∈ S, ∀ ε : Fin n → ℤˣ, (fun k ω ↦ ε k • d k ω) ∈ S := by
    rintro d ⟨w, rfl⟩ ε
    obtain ⟨w', hw'⟩ := exists_signed_amplitudes r n w ε
    exact ⟨w', hw'.symm⟩
  exact rademacherELpNorm_bounds_of_sign_bound _ p μ hp hS
    (by rintro d ⟨w, rfl⟩ ε; exact h w ε) ⟨v, rfl⟩

/-- The product of the lower and upper randomized bounds controls every deterministic
real-sign transform, with no change in exponent. -/
theorem paleyWalsh_sign_bound_of_randomized_bounds {A B : ℝ≥0∞}
    (h : ∀ v : (k : ℕ) → (Fin k → Bool) → E,
      rademacherELpNorm (fun k : Fin n ↦ paleyWalshIncrement r v k) p μ ≤
          A * eLpNorm (fun ω ↦ ∑ k : Fin n, paleyWalshIncrement r v k ω) p μ ∧
        eLpNorm (fun ω ↦ ∑ k : Fin n, paleyWalshIncrement r v k ω) p μ ≤
          B * rademacherELpNorm (fun k : Fin n ↦ paleyWalshIncrement r v k) p μ)
    (v : (k : ℕ) → (Fin k → Bool) → E) (ε : Fin n → ℤˣ) :
    eLpNorm (fun ω ↦ ∑ k : Fin n, ε k • paleyWalshIncrement r v k ω) p μ ≤
      (B * A) * eLpNorm (fun ω ↦ ∑ k : Fin n, paleyWalshIncrement r v k ω) p μ := by
  obtain ⟨w, hw⟩ := exists_signed_amplitudes r n v ε
  apply eLpNorm_sum_units_smul_le_mul_of_rademacherELpNorm_bounds _ p μ ε (h v).1
  have hw' (k : Fin n) (ω : Ω) :
      paleyWalshIncrement r w k ω = ε k • paleyWalshIncrement r v k ω :=
    congrFun (congrFun hw k) ω
  simpa only [hw, hw'] using (h w).2

/-- A finite deterministic real-sign bound uniform over all depths exists exactly when
both one-sided randomized bounds do, provided `p ≠ 0`. Each constant is uniform over all
amplitudes and depths. -/
theorem paleyWalsh_exists_sign_bound_iff_randomized_bounds (hp : p ≠ 0) :
    (∃ C : ℝ≥0, ∀ (n : ℕ) (v : (k : ℕ) → (Fin k → Bool) → E) (ε : Fin n → ℤˣ),
      eLpNorm (fun ω ↦ ∑ k : Fin n, ε k • paleyWalshIncrement r v k ω) p μ ≤
        C * eLpNorm (fun ω ↦ ∑ k : Fin n, paleyWalshIncrement r v k ω) p μ) ↔
    ∃ A B : ℝ≥0, PaleyWalshRandomUpperBound (E := E) r p μ A ∧
      PaleyWalshRandomLowerBound (E := E) r p μ B := by
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨C, C,
      fun n v ↦ (paleyWalsh_randomized_bounds_of_sign_bound r n p μ hp (hC n) v).1,
      fun n v ↦ (paleyWalsh_randomized_bounds_of_sign_bound r n p μ hp (hC n) v).2⟩
  · rintro ⟨A, B, hupper, hlower⟩
    refine ⟨B * A, ?_⟩
    intro n v ε
    simpa only [ENNReal.coe_mul] using
      paleyWalsh_sign_bound_of_randomized_bounds r n p μ
        (fun w ↦ ⟨hupper n w, hlower n w⟩) v ε

end TauCeti
