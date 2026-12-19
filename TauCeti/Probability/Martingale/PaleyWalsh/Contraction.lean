/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.PaleyWalsh.Basic
public import TauCeti.MeasureTheory.Function.LpSeminorm.PhaseContraction

/-!
# Contraction of Paley–Walsh transforms

For `1 ≤ p ≤ ∞`, a bound for all phase transforms of a finite Paley–Walsh
path is also a bound for every transform with coefficients in the closed
scalar unit disk, with the same grouping of coefficients by nodes. This includes both
deterministic and fully predictable coefficients. The bound is unchanged, over both real and
complex scalars. In particular
one may suppress arbitrary differences. Combining the bound equivalence with the independent
first-sign reduction also covers transforms of the initial value.

The bits only need to be a.e. measurable on a finite measure space; their independence and
fairness are unnecessary for contraction. The proof uses the phase contraction theorem
for finite families in `Lᵖ`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.2, pp. 281–285.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {Ω 𝕂 E : Type*} [MeasurableSpace Ω] [RCLike 𝕂]
  [NormedAddCommGroup E] [NormedSpace 𝕂 E] {μ : Measure Ω} [IsFiniteMeasure μ]
  {r : ℕ → Ω → Bool}

/-- A common bound for phase transforms of a fixed finite zero-start Paley–Walsh path also
bounds every transform with coefficients in the closed unit disk, with no change in constant.
Only a.e. measurability of the bits before the fixed depth is needed, with no independence
or fairness assumption. Coefficients are indexed by finite groups of nodes: a constant `q`
recovers deterministic coefficients, and `q k = id` gives arbitrary predictable ones. -/
theorem eLpNorm_paleyWalshProcess_le_of_forall_norm_eq_one
    {ι : ℕ → Type*} [∀ k, Finite (ι k)]
    (q : (k : ℕ) → (Fin k → Bool) → ι k) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (v : (k : ℕ) → (Fin k → Bool) → E) (n : ℕ)
    (hr : ∀ i < n, AEMeasurable (r i) μ) {B : ℝ≥0∞}
    (hB : ∀ c : (k : ℕ) → ι k → 𝕂, (∀ k e, ‖c k e‖ = 1) →
      eLpNorm (paleyWalshProcess r 0 (fun k e ↦ c k (q k e) • v k e) n) p μ ≤ B)
    {a : (k : ℕ) → ι k → 𝕂} (ha : ∀ k < n, ∀ e, ‖a k e‖ ≤ 1) :
    eLpNorm (paleyWalshProcess r 0 (fun k e ↦ a k (q k e) • v k e) n) p μ ≤ B := by
  classical
  let (k : ℕ) : Fintype (ι k) := Fintype.ofFinite _
  let f (i : Σ k : Fin n, ι k) : Ω → E :=
    fun ω ↦ if q i.1 (bitPrefix r i.1 ω) = i.2 then paleyWalshIncrement r v i.1 ω else 0
  have heq (b : (k : ℕ) → ι k → 𝕂) :
      paleyWalshProcess r 0 (fun k e ↦ b k (q k e) • v k e) n =
        ∑ i : (Σ k : Fin n, ι k), b i.1 i.2 • f i := by
    ext ω
    simp only [paleyWalshProcess_apply, Int.toNat_natCast, zero_add,
      ← Fin.sum_univ_eq_sum_range, Fintype.sum_sigma, Finset.sum_apply, Pi.smul_apply, f]
    apply Finset.sum_congr rfl
    intro k _
    simp only [smul_ite, smul_zero]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    simp only [paleyWalshIncrement_apply]
    split <;> simp [smul_neg]
  have hmem (i : Σ k : Fin n, ι k) : MemLp (f i) p μ := by
    have hprefix (j : ℕ) (hj : j ≤ n) : AEMeasurable (bitPrefix r j) μ :=
      AEMeasurable.of_eval fun k ↦ by
        simpa only [bitPrefix_apply] using hr k (lt_of_lt_of_le k.isLt hj)
    have hi : MemLp (paleyWalshIncrement r v i.1) p μ := by
      rw [paleyWalshIncrement_eq_comp_bitPrefix]
      exact MemLp.of_discrete.comp_of_map (hprefix _ (Nat.succ_le_of_lt i.1.isLt))
    convert hi.indicator ((hprefix _ (Nat.le_of_lt i.1.isLt)).nullMeasurable
      (s := {e | q i.1 e = i.2}) .of_discrete) using 1
    ext ω
    simp only [f, Set.indicator_apply, Set.mem_preimage, Set.mem_ofPred_eq]
  rw [heq]
  refine (eLpNorm_sum_const_smul_le_of_forall_norm_eq_one hp
    (s := Finset.univ) (fun i _ ↦ hmem i) (C := B) (t := 1)
    (a := fun i ↦ a i.1 i.2) ?_ ?_).trans_eq (by simp)
  · intro ε hε
    let c (k : ℕ) (e : ι k) : 𝕂 :=
      if h : k < n then ε ⟨⟨k, h⟩, e⟩ else 1
    have hc (k : ℕ) (e : ι k) : ‖c k e‖ = 1 := by
      dsimp [c]
      split <;> simp [hε]
    have h := hB c hc
    rw [heq] at h
    simpa [c] using h
  · exact fun i _ ↦ ha i.1 i.1.isLt i.2

/-- Testing predictable phase coefficients or predictable coefficients in the closed
unit disk gives the same bound on all finite zero-start Paley–Walsh paths. The map `q`
groups nodes whose coefficients must agree; singleton groups give predictable tests, and
a single group at each depth gives deterministic tests. -/
theorem paleyWalshProcess_transform_bound_unitSphere_iff_unitClosedBall
    {ι : ℕ → Type*} [∀ k, Finite (ι k)]
    (q : (k : ℕ) → (Fin k → Bool) → ι k) (hr : ∀ i, AEMeasurable (r i) μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (C : ℝ≥0∞) :
    (∀ (n : ℕ) (v : (k : ℕ) → (Fin k → Bool) → E) (c : (k : ℕ) → ι k → 𝕂),
      (∀ k e, ‖c k e‖ = 1) →
      eLpNorm (paleyWalshProcess r 0 (fun k e ↦ c k (q k e) • v k e) n) p μ ≤
        C * eLpNorm (paleyWalshProcess r 0 v n) p μ) ↔
    (∀ (n : ℕ) (v : (k : ℕ) → (Fin k → Bool) → E) (c : (k : ℕ) → ι k → 𝕂),
      (∀ k e, ‖c k e‖ ≤ 1) →
      eLpNorm (paleyWalshProcess r 0 (fun k e ↦ c k (q k e) • v k e) n) p μ ≤
        C * eLpNorm (paleyWalshProcess r 0 v n) p μ) := by
  constructor
  · intro h n v c hc
    exact eLpNorm_paleyWalshProcess_le_of_forall_norm_eq_one q hp v n (fun i _ ↦ hr i) (h n v)
      (fun k _ e ↦ hc k e)
  · intro h n v c hc
    exact h n v c (fun k e ↦ (hc k e).le)

end TauCeti
