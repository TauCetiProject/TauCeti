/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Analytic.OfScalars
public import TauCeti.Analysis.ODE.Complex.LinearSystem
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Instances.Matrix

/-!
# All-order nonresonant Frobenius convergence

This file develops normalized Frobenius solutions for a scalar Euler equation

`θ^s y + ∑ j : Fin s, u_j θ^j y = 0`, where `θ = q d/dq`.

Unlike the second-order regular-singular theory, the order is arbitrary.  The coefficient
recursion is defined before any convergence hypothesis is imposed; convergence will follow from
analytic bounds for the coefficients and polynomial growth of the indicial denominator.
-/

public noncomputable section

open Complex Filter Finset FormalMultilinearSeries Topology
open scoped BigOperators ENNReal NNReal

namespace TauCeti

/-- The `n`-fold iterate of the Euler derivative `θ f(q) = q f'(q)`. -/
def iteratedEulerDeriv : ℕ → (ℂ → ℂ) → ℂ → ℂ
  | 0, f => f
  | n + 1, f => fun q => q * deriv (iteratedEulerDeriv n f) q

/-- Iteration of the shifted Euler operator `α + θ`, acting on the holomorphic Frobenius
factor after `q^α` has been removed. -/
@[expose] def shiftedIteratedEulerDeriv (α : ℂ) : ℕ → (ℂ → ℂ) → ℂ → ℂ
  | 0, f => f
  | n + 1, f => fun q ↦
      α * shiftedIteratedEulerDeriv α n f q +
        q * deriv (shiftedIteratedEulerDeriv α n f) q

/-- A monic scalar Euler differential operator of order `s`. -/
def scalarEulerOperator (s : ℕ) (u : Fin s → ℂ → ℂ) (f : ℂ → ℂ) (q : ℂ) : ℂ :=
  iteratedEulerDeriv s f q + ∑ j : Fin s, u j q * iteratedEulerDeriv j f q

/-- The vector of Euler jets of orders strictly below `s`. -/
@[expose] def eulerJet (s : ℕ) (f : ℂ → ℂ) (q : ℂ) : Fin s → ℂ :=
  fun d ↦ iteratedEulerDeriv d f q

@[simp]
theorem eulerJet_apply (s : ℕ) (f : ℂ → ℂ) (q : ℂ) (d : Fin s) :
    eulerJet s f q d = iteratedEulerDeriv d f q := rfl

/-- The constant shift part of the ordinary first-order system for Euler jets. -/
noncomputable def eulerJetShift (s : ℕ) : (Fin s → ℂ) →L[ℂ] (Fin s → ℂ) :=
  ({ toFun := fun v d ↦ if h : d.val + 1 < s then v ⟨d.val + 1, h⟩ else 0,
      map_add' := by
        intro v w
        ext d
        simp only [Pi.add_apply]
        split_ifs <;> simp,
      map_smul' := by
        intro c v
        ext d
        simp only [Pi.smul_apply, smul_eq_mul]
        split_ifs <;> simp } : (Fin s → ℂ) →ₗ[ℂ] (Fin s → ℂ)).toContinuousLinearMap

/-- The constant map inserting one coordinate into the final Euler-jet slot. -/
noncomputable def eulerJetLast (s : ℕ) (j : Fin s) :
    (Fin s → ℂ) →L[ℂ] (Fin s → ℂ) :=
  ({ toFun := fun v d ↦ if d.val + 1 = s then v j else 0,
      map_add' := by
        intro v w
        ext d
        simp only [Pi.add_apply]
        split_ifs <;> simp,
      map_smul' := by
        intro c v
        ext d
        simp only [Pi.smul_apply, smul_eq_mul]
        split_ifs <;> simp } : (Fin s → ℂ) →ₗ[ℂ] (Fin s → ℂ)).toContinuousLinearMap

/-- On the ordinary locus `q ≠ 0`, the scalar Euler equation is the first-order system on Euler
jets with this companion operator. -/
noncomputable def eulerCompanionSystem (s : ℕ) (u : Fin s → ℂ → ℂ) (q : ℂ) :
    (Fin s → ℂ) →L[ℂ] (Fin s → ℂ) :=
  q⁻¹ • eulerJetShift s + ∑ j : Fin s, (-q⁻¹ * u j q) • eulerJetLast s j

@[simp]
theorem eulerCompanionSystem_apply_of_lt {s : ℕ} {u : Fin s → ℂ → ℂ} {q : ℂ}
    (v : Fin s → ℂ) (d : Fin s) (hd : d.val + 1 < s) :
    eulerCompanionSystem s u q v d = q⁻¹ * v ⟨d.val + 1, hd⟩ := by
  classical
  simp [eulerCompanionSystem, eulerJetShift, eulerJetLast, hd, Nat.ne_of_lt hd]

@[simp]
theorem eulerCompanionSystem_apply_last {s : ℕ} {u : Fin s → ℂ → ℂ} {q : ℂ}
    (v : Fin s → ℂ) (d : Fin s) (hd : d.val + 1 = s) :
    eulerCompanionSystem s u q v d = -q⁻¹ * ∑ j : Fin s, u j q * v j := by
  classical
  simp [eulerCompanionSystem, eulerJetShift, eulerJetLast, hd, Finset.mul_sum]
  ring_nf

/-- Analytic scalar coefficients give an analytic companion system at every ordinary point. -/
theorem analyticAt_eulerCompanionSystem {s : ℕ} {u : Fin s → ℂ → ℂ} {q : ℂ}
    (hq : q ≠ 0) (hu : ∀ j, AnalyticAt ℂ (u j) q) :
    AnalyticAt ℂ (eulerCompanionSystem s u) q := by
  apply ((analyticAt_id.inv hq).smul analyticAt_const).add
  exact Finset.analyticAt_fun_sum Finset.univ fun j _ ↦
    ((analyticAt_id.inv hq).neg.mul (hu j)).smul analyticAt_const

/-- At an ordinary point, a scalar Euler solution has Euler jets satisfying the companion
first-order system. -/
theorem hasDerivAt_eulerJet_of_scalarEulerOperator_eq_zero {s : ℕ} {u : Fin s → ℂ → ℂ}
    {f : ℂ → ℂ} {q : ℂ} (hq : q ≠ 0)
    (hdiff : ∀ d : Fin s, DifferentiableAt ℂ (iteratedEulerDeriv d f) q)
    (heq : scalarEulerOperator s u f q = 0) :
    HasDerivAt (eulerJet s f) (eulerCompanionSystem s u q (eulerJet s f q)) q := by
  rw [hasDerivAt_pi]
  intro d
  by_cases hd : d.val + 1 < s
  · rw [eulerCompanionSystem_apply_of_lt _ _ hd]
    apply (hdiff d).hasDerivAt.congr_deriv
    change deriv (iteratedEulerDeriv d f) q = q⁻¹ * iteratedEulerDeriv (d.val + 1) f q
    rw [iteratedEulerDeriv, ← mul_assoc, inv_mul_cancel₀ hq, one_mul]
  · have hdlast : d.val + 1 = s := by omega
    rw [eulerCompanionSystem_apply_last _ _ hdlast]
    apply (hdiff d).hasDerivAt.congr_deriv
    have hleading : iteratedEulerDeriv s f q = -∑ j : Fin s,
        u j q * iteratedEulerDeriv j f q := by
      rw [scalarEulerOperator] at heq
      linear_combination heq
    change deriv (iteratedEulerDeriv d f) q =
      -q⁻¹ * ∑ j : Fin s, u j q * iteratedEulerDeriv j f q
    calc
      deriv (iteratedEulerDeriv d f) q =
          q⁻¹ * iteratedEulerDeriv (d.val + 1) f q := by
        rw [iteratedEulerDeriv, ← mul_assoc, inv_mul_cancel₀ hq, one_mul]
      _ = q⁻¹ * iteratedEulerDeriv s f q := by rw [hdlast]
      _ = -q⁻¹ * ∑ j : Fin s, u j q * iteratedEulerDeriv j f q := by
        rw [hleading]
        ring

/-- Euler jets are differentiable on a domain when every scalar jet coordinate is. -/
theorem differentiableOn_eulerJet {s : ℕ} {f : ℂ → ℂ} {Ω : Set ℂ}
    (hf : ∀ d : Fin s, DifferentiableOn ℂ (iteratedEulerDeriv d f) Ω) :
    DifferentiableOn ℂ (eulerJet s f) Ω := by
  exact differentiableOn_pi.mpr hf

/-- On an open preconnected ordinary domain, two scalar Euler solutions with the same initial
Euler jets agree everywhere.  This is the scalar-to-system adapter consuming the native complex
linear-system uniqueness theorem. -/
theorem eqOn_of_scalarEulerOperator_eq_zero {s : ℕ} (hs : 0 < s)
    {u : Fin s → ℂ → ℂ} {f g : ℂ → ℂ} {Ω : Set ℂ} {q₀ : ℂ}
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hq₀ : q₀ ∈ Ω)
    (hordinary : ∀ q ∈ Ω, q ≠ 0) (hu : ∀ j, AnalyticAt ℂ (u j) q₀)
    (hf : ∀ d : Fin s, DifferentiableOn ℂ (iteratedEulerDeriv d f) Ω)
    (hg : ∀ d : Fin s, DifferentiableOn ℂ (iteratedEulerDeriv d g) Ω)
    (hfeq : ∀ q ∈ Ω, scalarEulerOperator s u f q = 0)
    (hgeq : ∀ q ∈ Ω, scalarEulerOperator s u g q = 0)
    (hjet : eulerJet s f q₀ = eulerJet s g q₀) :
    Set.EqOn f g Ω := by
  have hfode : ∀ᶠ q in 𝓝 q₀,
      HasDerivAt (eulerJet s f) (eulerCompanionSystem s u q (eulerJet s f q)) q :=
    Filter.eventually_of_mem (hΩ.mem_nhds hq₀) fun q hq ↦
      hasDerivAt_eulerJet_of_scalarEulerOperator_eq_zero (hordinary q hq)
        (fun d ↦ (hf d q hq).differentiableAt (hΩ.mem_nhds hq)) (hfeq q hq)
  have hgode : ∀ᶠ q in 𝓝 q₀,
      HasDerivAt (eulerJet s g) (eulerCompanionSystem s u q (eulerJet s g q)) q :=
    Filter.eventually_of_mem (hΩ.mem_nhds hq₀) fun q hq ↦
      hasDerivAt_eulerJet_of_scalarEulerOperator_eq_zero (hordinary q hq)
        (fun d ↦ (hg d q hq).differentiableAt (hΩ.mem_nhds hq)) (hgeq q hq)
  have hfode' : ∀ᶠ q in 𝓝 q₀, HasDerivAt (eulerJet s f)
      (eulerCompanionSystem s u q (eulerJet s f q) + (fun _ : ℂ ↦ (0 : Fin s → ℂ)) q) q :=
    hfode.mono fun q hq ↦ by simpa using hq
  have hgode' : ∀ᶠ q in 𝓝 q₀, HasDerivAt (eulerJet s g)
      (eulerCompanionSystem s u q (eulerJet s g q) + (fun _ : ℂ ↦ (0 : Fin s → ℂ)) q) q :=
    hgode.mono fun q hq ↦ by simpa using hq
  have hjets := eqOn_of_hasDerivAt_clm_apply_add hΩ hΩc hq₀
    (analyticAt_eulerCompanionSystem (hordinary q₀ hq₀) hu)
    (differentiableOn_eulerJet hf) (differentiableOn_eulerJet hg)
    hfode' hgode' hjet
  intro q hq
  have hzero := congrFun (hjets hq) (⟨0, hs⟩ : Fin s)
  simpa [eulerJet, iteratedEulerDeriv] using hzero

/-- The indicial polynomial of a monic scalar Euler operator, expressed using the constant Taylor
coefficients of its lower-order terms. -/
@[expose] def eulerIndicial (s : ℕ) (u : Fin s → ℕ → ℂ) (z : ℂ) : ℂ :=
  z ^ s + ∑ j : Fin s, u j 0 * z ^ (j : ℕ)

/-- Evaluate the indicial polynomial from its lower-order coefficient family. -/
theorem eulerIndicial_apply (s : ℕ) (u : Fin s → ℕ → ℂ) (z : ℂ) :
    eulerIndicial s u z = z ^ s + ∑ j : Fin s, u j 0 * z ^ (j : ℕ) :=
  rfl

/-- A family of exponents is nonresonant when the difference of two distinct exponents is never
an integer. -/
def PairwiseNonintegral (α : Fin s → ℂ) : Prop :=
  ∀ i j, i ≠ j → ∀ k : ℤ, α i - α j ≠ (k : ℂ)

/-- The pointwise form of pairwise nonintegrality, exposed for importing consumers. -/
theorem pairwiseNonintegral_iff_sub_ne_int {α : Fin s → ℂ} :
    PairwiseNonintegral α ↔
      ∀ i j, i ≠ j → ∀ k : ℤ, α i - α j ≠ (k : ℂ) :=
  Iff.rfl

/-- A complete indexed family of roots of the monic indicial polynomial. -/
def IsIndicialRootFamily (s : ℕ) (u : Fin s → ℕ → ℂ) (α : Fin s → ℂ) : Prop :=
  ∀ z, eulerIndicial s u z = ∏ i, (z - α i)

/-- The polynomial identity form of a complete indicial root family, exposed for importing
consumers. -/
theorem isIndicialRootFamily_iff_eq_prod {u : Fin s → ℕ → ℂ} {α : Fin s → ℂ} :
    IsIndicialRootFamily s u α ↔
      ∀ z, eulerIndicial s u z = ∏ i, (z - α i) :=
  Iff.rfl

/-- Positive natural shifts of one exponent cannot equal any exponent in a nonresonant family. -/
theorem add_nat_ne_of_pairwiseNonintegral {α : Fin s → ℂ} (hα : PairwiseNonintegral α)
    {i j : Fin s} {n : ℕ} (hn : 0 < n) :
    α i + n ≠ α j := by
  intro h
  by_cases hij : i = j
  · subst j
    have hn0 : (n : ℂ) = 0 := by linear_combination h
    exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)) hn0
  · apply hα i j hij (-(n : ℤ))
    calc
      α i - α j = -(n : ℂ) := by rw [← h]; ring
      _ = ((-(n : ℤ) : ℤ) : ℂ) := by norm_num

/-- Every positive shift of an indicial root is away from all indicial roots, so its indicial
denominator is nonzero. -/
theorem eulerIndicial_add_nat_ne_zero {s : ℕ} {u : Fin s → ℕ → ℂ} {α : Fin s → ℂ}
    (hroots : IsIndicialRootFamily s u α) (hnr : PairwiseNonintegral α)
    (i : Fin s) {n : ℕ} (hn : 0 < n) :
    eulerIndicial s u (α i + n) ≠ 0 := by
  rw [hroots]
  exact Finset.prod_ne_zero_iff.mpr fun j _ ↦
    sub_ne_zero.mpr (add_nat_ne_of_pairwiseNonintegral hnr hn)

/-- A quantitative lower bound for every factor of the shifted indicial polynomial. -/
private theorem half_nat_le_norm_root_factor {α : Fin s → ℂ} {i : Fin s} {B : ℝ} {n : ℕ}
    (hB : ∀ j, ‖α i - α j‖ ≤ B) (hn : 2 * B ≤ n) (j : Fin s) :
    (n : ℝ) / 2 ≤ ‖α i + n - α j‖ := by
  have hrev : (n : ℝ) - ‖α i - α j‖ ≤ ‖(n : ℂ) + (α i - α j)‖ := by
    calc
      (n : ℝ) - ‖α i - α j‖ = ‖(n : ℂ)‖ - ‖-(α i - α j)‖ := by
        simp only [norm_neg, Complex.norm_natCast]
      _ ≤ ‖(n : ℂ) - (-(α i - α j))‖ := norm_sub_norm_le _ _
      _ = ‖(n : ℂ) + (α i - α j)‖ := by congr 1; ring
  calc
    (n : ℝ) / 2 ≤ (n : ℝ) - B := by linarith
    _ ≤ (n : ℝ) - ‖α i - α j‖ := sub_le_sub_left (hB j) _
    _ ≤ ‖(n : ℂ) + (α i - α j)‖ := hrev
    _ = ‖α i + n - α j‖ := by congr 1; ring

/-- **Polynomial denominator bound.** Beyond twice a common bound for the root differences, the
indicial denominator at `αᵢ + n` has norm at least `(n / 2)^s`. -/
theorem pow_half_nat_le_norm_eulerIndicial {s : ℕ} {u : Fin s → ℕ → ℂ}
    {α : Fin s → ℂ} (hroots : IsIndicialRootFamily s u α) (i : Fin s)
    {B : ℝ} (hB : ∀ j, ‖α i - α j‖ ≤ B) {n : ℕ} (hn : 2 * B ≤ n) :
    ((n : ℝ) / 2) ^ s ≤ ‖eulerIndicial s u (α i + n)‖ := by
  rw [hroots, Complex.norm_prod]
  calc
    ((n : ℝ) / 2) ^ s = ∏ _ : Fin s, ((n : ℝ) / 2) := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∏ j : Fin s, ‖α i + n - α j‖ :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
        (fun j _ ↦ half_nat_le_norm_root_factor hB hn j)

/-- The lower powers occurring in an order-`s` equation grow at most like `n^(s-1)`.
This is the one-power saving that makes the Frobenius majorant retain the full coefficient
radius rather than merely a smaller positive radius. -/
private theorem norm_add_nat_pow_fin_le {s : ℕ} (hs : 0 < s) (α : ℂ) (j : Fin s)
    {k n : ℕ} (hkn : k ≤ n) :
    ‖(α + k) ^ (j : ℕ)‖ ≤ ((‖α‖ + 1) * (n + 1)) ^ (s - 1) := by
  rw [norm_pow]
  have hbase : ‖α + k‖ ≤ (‖α‖ + 1) * (n + 1) := by
    calc
      ‖α + k‖ ≤ ‖α‖ + ‖(k : ℂ)‖ := norm_add_le _ _
      _ = ‖α‖ + k := by rw [Complex.norm_natCast]
      _ ≤ (‖α‖ + 1) * (n + 1) := by
        have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
        nlinarith [norm_nonneg α]
  calc
    ‖α + k‖ ^ (j : ℕ) ≤ ((‖α‖ + 1) * (n + 1)) ^ (j : ℕ) :=
      pow_le_pow_left₀ (norm_nonneg _) hbase _
    _ ≤ ((‖α‖ + 1) * (n + 1)) ^ (s - 1) :=
      pow_le_pow_right₀ (by nlinarith [norm_nonneg α]) (by omega)

/-- A single convolution summand, after multiplying by the radius weight, has the expected
`n^(s-1)` bound. -/
private theorem norm_frobenius_summand_mul_pow_le {s : ℕ} (hs : 0 < s) {u c : ℕ → ℂ}
    {α : ℂ} (j : Fin s) {t M D : ℝ} {k n : ℕ} (ht : 0 ≤ t)
    (hu : ∀ m, ‖u m‖ * t ^ m ≤ M) (hkn : k ≤ n)
    (hc : ‖c k‖ * t ^ k ≤ D) :
    ‖u (n + 1 - k) * (α + k) ^ (j : ℕ) * c k‖ * t ^ (n + 1) ≤
      M * ((‖α‖ + 1) * (n + 1)) ^ (s - 1) * D := by
  rw [← pow_sub_mul_pow t (by omega : k ≤ n + 1), norm_mul, norm_mul]
  calc
    ‖u (n + 1 - k)‖ * ‖(α + k) ^ (j : ℕ)‖ *
          ‖c k‖ *
        (t ^ (n + 1 - k) * t ^ k) =
        (‖u (n + 1 - k)‖ * t ^ (n + 1 - k)) * ‖(α + k) ^ (j : ℕ)‖ *
          (‖c k‖ * t ^ k) := by ring
    _ ≤ M * ((‖α‖ + 1) * (n + 1)) ^ (s - 1) * D := by
      have hM : 0 ≤ M := (by positivity : 0 ≤ ‖u 0‖ * t ^ 0).trans (hu 0)
      exact mul_le_mul
        (mul_le_mul (hu _) (norm_add_nat_pow_fin_le hs α j hkn) (norm_nonneg _) hM)
        hc (by positivity) (mul_nonneg hM (by positivity))

/-- Summing the preceding estimate over all lower Euler powers only sums their coefficient
bounds. -/
private theorem norm_sum_frobenius_summand_mul_pow_le {s : ℕ} (hs : 0 < s)
    {u : Fin s → ℕ → ℂ} {c : ℕ → ℂ} {M : Fin s → ℝ} {α : ℂ}
    {t D : ℝ} {k n : ℕ} (ht : 0 ≤ t) (hu : ∀ j m, ‖u j m‖ * t ^ m ≤ M j)
    (hkn : k ≤ n) (hc : ‖c k‖ * t ^ k ≤ D) :
    ‖∑ j : Fin s, u j (n + 1 - k) * (α + k) ^ (j : ℕ) * c k‖ * t ^ (n + 1) ≤
      (∑ j, M j) * ((‖α‖ + 1) * (n + 1)) ^ (s - 1) * D := by
  calc
    ‖∑ j : Fin s, u j (n + 1 - k) * (α + k) ^ (j : ℕ) * c k‖ * t ^ (n + 1)
        ≤ (∑ j : Fin s, ‖u j (n + 1 - k) * (α + k) ^ (j : ℕ) * c k‖) *
            t ^ (n + 1) :=
      mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
    _ = ∑ j : Fin s,
        ‖u j (n + 1 - k) * (α + k) ^ (j : ℕ) * c k‖ * t ^ (n + 1) := by
      rw [Finset.sum_mul]
    _ ≤ ∑ j : Fin s, M j * ((‖α‖ + 1) * (n + 1)) ^ (s - 1) * D :=
      Finset.sum_le_sum fun j _ ↦
        norm_frobenius_summand_mul_pow_le hs j ht (hu j) hkn hc
    _ = (∑ j, M j) * ((‖α‖ + 1) * (n + 1)) ^ (s - 1) * D := by
      rw [Finset.sum_mul, Finset.sum_mul]

/-- The binomial majorant absorbs a convolution whose coefficient is bounded by `m`. -/
private theorem mul_sum_mul_choose_le {C B : ℝ} {m n : ℕ} (hB : 0 ≤ B) (hm : C ≤ m) :
    C * ∑ k ∈ range (n + 1), B * ((k + m).choose m : ℝ) ≤
      (n + 1) * (B * ((n + 1 + m).choose m : ℝ)) := by
  have hbinom :
      (1 : ℝ) + m * ∑ k ∈ range (n + 1), ((k + m).choose m : ℝ) ≤
        (n + 1) * ((n + 1 + m).choose m : ℝ) := by
    have hnat :
        1 + m * ∑ k ∈ range (n + 1), (k + m).choose m ≤
          (n + 1) * (n + 1 + m).choose m := by
      rw [Nat.sum_range_add_choose]
      have h1 : 1 ≤ (n + m + 1).choose (m + 1) := Nat.choose_pos (by omega)
      have h2 : (n + m + 1).choose (m + 1) * (m + 1) =
          (n + 1) * (n + 1 + m).choose m := by
        rw [Nat.choose_succ_right_eq (n + m + 1) m, Nat.add_right_comm n m 1,
          Nat.add_sub_cancel, Nat.mul_comm]
      calc
        1 + m * (n + m + 1).choose (m + 1) ≤
            (n + m + 1).choose (m + 1) + m * (n + m + 1).choose (m + 1) :=
          Nat.add_le_add_right h1 _
        _ = (n + m + 1).choose (m + 1) * (m + 1) := by ring
        _ = (n + 1) * (n + 1 + m).choose m := h2
    exact_mod_cast hnat
  have hsum : 0 ≤ ∑ k ∈ range (n + 1), ((k + m).choose m : ℝ) := by positivity
  calc
    C * ∑ k ∈ range (n + 1), B * ((k + m).choose m : ℝ) =
        B * (C * ∑ k ∈ range (n + 1), ((k + m).choose m : ℝ)) := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ B * (m * ∑ k ∈ range (n + 1), ((k + m).choose m : ℝ)) := by
      gcongr
    _ ≤ B * (1 + m * ∑ k ∈ range (n + 1), ((k + m).choose m : ℝ)) := by
      gcongr
      linarith
    _ ≤ B * ((n + 1) * ((n + 1 + m).choose m : ℝ)) :=
      mul_le_mul_of_nonneg_left hbinom hB
    _ = (n + 1) * (B * ((n + 1 + m).choose m : ℝ)) := by ring

/-- The normalized formal Frobenius coefficients at an exponent `α`.

The successor clause is the recurrence from the task statement after the substitution
`k = n + 1 - m`; using `k : Fin (n + 1)` makes every recursive call structurally earlier.  No
summability or convergence assumption enters this definition. -/
def normalizedFrobeniusCoeff (s : ℕ) (u : Fin s → ℕ → ℂ) (α : ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 =>
      -(eulerIndicial s u (α + (n + 1 : ℕ)))⁻¹ *
        ∑ k : Fin (n + 1), ∑ j : Fin s,
          u j (n + 1 - (k : ℕ)) * (α + (k : ℕ)) ^ (j : ℕ) *
            normalizedFrobeniusCoeff s u α k

/-- The normalized Frobenius coefficient at index zero is one. -/
@[simp]
theorem normalizedFrobeniusCoeff_zero (s : ℕ) (u : Fin s → ℕ → ℂ) (α : ℂ) :
    normalizedFrobeniusCoeff s u α 0 = 1 := by
  rw [normalizedFrobeniusCoeff]

/-- Successor form of the normalized Frobenius recurrence. -/
theorem normalizedFrobeniusCoeff_succ (s : ℕ) (u : Fin s → ℕ → ℂ) (α : ℂ) (n : ℕ) :
    normalizedFrobeniusCoeff s u α (n + 1) =
      -(eulerIndicial s u (α + (n + 1 : ℕ)))⁻¹ *
        ∑ k : Fin (n + 1), ∑ j : Fin s,
          u j (n + 1 - (k : ℕ)) * (α + (k : ℕ)) ^ (j : ℕ) *
            normalizedFrobeniusCoeff s u α k := by
  rw [normalizedFrobeniusCoeff]

/-- Clearing the nonzero indicial denominator in the normalized recurrence gives an exact norm
identity. -/
private theorem norm_indicial_mul_norm_normalizedFrobeniusCoeff_succ {s : ℕ}
    {u : Fin s → ℕ → ℂ} {α : ℂ} {n : ℕ}
    (hI : eulerIndicial s u (α + (n + 1 : ℕ)) ≠ 0) :
    ‖eulerIndicial s u (α + (n + 1 : ℕ))‖ *
        ‖normalizedFrobeniusCoeff s u α (n + 1)‖ =
      ‖∑ k : Fin (n + 1), ∑ j : Fin s,
        u j (n + 1 - (k : ℕ)) * (α + (k : ℕ)) ^ (j : ℕ) *
          normalizedFrobeniusCoeff s u α k‖ := by
  rw [normalizedFrobeniusCoeff_succ, norm_mul, norm_neg, norm_inv]
  field_simp

/-- The normalized coefficients obey a binomial majorant once the indicial polynomial has its
degree-`s` lower bound. -/
private theorem norm_normalizedFrobeniusCoeff_mul_pow_le_mul_choose {s : ℕ} (hs : 0 < s)
    {u : Fin s → ℕ → ℂ} {α : ℂ} {t : ℝ} (ht : 0 ≤ t) {M : Fin s → ℝ}
    (hu : ∀ j n, ‖u j n‖ * t ^ n ≤ M j) {N : ℕ} (hN : 1 ≤ N)
    (hq : ∀ n, N ≤ n → ((n : ℝ) / 4) ^ s ≤ ‖eulerIndicial s u (α + n)‖)
    {m : ℕ} (hm : (4 : ℝ) ^ s * (∑ j, M j) * (‖α‖ + 1) ^ (s - 1) ≤ m)
    {B : ℝ} (hB : ∀ k < N, ‖normalizedFrobeniusCoeff s u α k‖ * t ^ k ≤ B)
    (n : ℕ) :
    ‖normalizedFrobeniusCoeff s u α n‖ * t ^ n ≤ B * ((n + m).choose m : ℝ) := by
  have hB0 : 0 ≤ B :=
    (by positivity : 0 ≤ ‖normalizedFrobeniusCoeff s u α 0‖ * t ^ 0).trans (hB 0 hN)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n N with hn | hn
    · exact (hB n hn).trans
        (le_mul_of_one_le_right hB0 (by exact_mod_cast Nat.choose_pos (by omega)))
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hq' := hq (n + 1) hn
    have hIpos : 0 < ‖eulerIndicial s u (α + (n + 1 : ℕ))‖ := by
      have : 0 < ((((n + 1 : ℕ) : ℝ) / 4) ^ s) := pow_pos (by positivity) s
      exact this.trans_le hq'
    have hI : eulerIndicial s u (α + (n + 1 : ℕ)) ≠ 0 := norm_pos_iff.mp hIpos
    have hden : ((n + 1 : ℕ) : ℝ) ^ s ≤
        (4 : ℝ) ^ s * ‖eulerIndicial s u (α + (n + 1 : ℕ))‖ := by
      calc
        ((n + 1 : ℕ) : ℝ) ^ s =
            (4 : ℝ) ^ s * (((n + 1 : ℕ) : ℝ) / 4) ^ s := by
          rw [← mul_pow]
          congr 1
          ring
        _ ≤ (4 : ℝ) ^ s * ‖eulerIndicial s u (α + (n + 1 : ℕ))‖ :=
          mul_le_mul_of_nonneg_left hq' (by positivity)
    have hsum :
        ‖∑ k : Fin (n + 1), ∑ j : Fin s,
            u j (n + 1 - (k : ℕ)) * (α + (k : ℕ)) ^ (j : ℕ) *
              normalizedFrobeniusCoeff s u α k‖ * t ^ (n + 1) ≤
          ∑ k ∈ range (n + 1), (∑ j, M j) *
            ((‖α‖ + 1) * (n + 1)) ^ (s - 1) *
              (B * ((k + m).choose m : ℝ)) := by
      calc
        ‖∑ k : Fin (n + 1), ∑ j : Fin s,
            u j (n + 1 - (k : ℕ)) * (α + (k : ℕ)) ^ (j : ℕ) *
              normalizedFrobeniusCoeff s u α k‖ * t ^ (n + 1) ≤
            (∑ k : Fin (n + 1), ‖∑ j : Fin s,
              u j (n + 1 - (k : ℕ)) * (α + (k : ℕ)) ^ (j : ℕ) *
                normalizedFrobeniusCoeff s u α k‖) * t ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
        _ = ∑ k : Fin (n + 1), ‖∑ j : Fin s,
              u j (n + 1 - (k : ℕ)) * (α + (k : ℕ)) ^ (j : ℕ) *
                normalizedFrobeniusCoeff s u α k‖ * t ^ (n + 1) := by
          rw [Finset.sum_mul]
        _ ≤ ∑ k : Fin (n + 1), (∑ j, M j) *
              ((‖α‖ + 1) * (n + 1)) ^ (s - 1) *
                (B * (((k : ℕ) + m).choose m : ℝ)) :=
          Finset.sum_le_sum fun k _ ↦ norm_sum_frobenius_summand_mul_pow_le hs ht hu
            (Nat.le_of_lt_succ k.isLt) ((ih k k.isLt).trans_eq rfl)
        _ = ∑ k ∈ range (n + 1), (∑ j, M j) *
              ((‖α‖ + 1) * (n + 1)) ^ (s - 1) *
                (B * ((k + m).choose m : ℝ)) := by
          simpa using (Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (∑ j, M j) *
            ((‖α‖ + 1) * (n + 1)) ^ (s - 1) *
              (B * ((k + m).choose m : ℝ))) (n + 1))
    have hbig :
        ((n + 1 : ℕ) : ℝ) ^ s *
            (‖normalizedFrobeniusCoeff s u α (n + 1)‖ * t ^ (n + 1)) ≤
          ((n + 1 : ℕ) : ℝ) ^ (s - 1) *
            ((n + 1) * (B * ((n + 1 + m).choose m : ℝ))) := by
      calc
        ((n + 1 : ℕ) : ℝ) ^ s *
              (‖normalizedFrobeniusCoeff s u α (n + 1)‖ * t ^ (n + 1)) ≤
            ((4 : ℝ) ^ s * ‖eulerIndicial s u (α + (n + 1 : ℕ))‖) *
              (‖normalizedFrobeniusCoeff s u α (n + 1)‖ * t ^ (n + 1)) :=
          mul_le_mul_of_nonneg_right hden (by positivity)
        _ = (4 : ℝ) ^ s *
              (‖∑ k : Fin (n + 1), ∑ j : Fin s,
                u j (n + 1 - (k : ℕ)) * (α + (k : ℕ)) ^ (j : ℕ) *
                  normalizedFrobeniusCoeff s u α k‖ * t ^ (n + 1)) := by
          have hclear := norm_indicial_mul_norm_normalizedFrobeniusCoeff_succ hI
          calc
            (4 : ℝ) ^ s * ‖eulerIndicial s u (α + (n + 1 : ℕ))‖ *
                (‖normalizedFrobeniusCoeff s u α (n + 1)‖ * t ^ (n + 1)) =
                (4 : ℝ) ^ s *
                  (‖eulerIndicial s u (α + (n + 1 : ℕ))‖ *
                    ‖normalizedFrobeniusCoeff s u α (n + 1)‖) * t ^ (n + 1) := by ring
            _ = (4 : ℝ) ^ s *
                (‖∑ k : Fin (n + 1), ∑ j : Fin s,
                  u j (n + 1 - (k : ℕ)) * (α + (k : ℕ)) ^ (j : ℕ) *
                    normalizedFrobeniusCoeff s u α k‖ * t ^ (n + 1)) := by
              rw [hclear, mul_assoc]
        _ ≤ (4 : ℝ) ^ s * ∑ k ∈ range (n + 1), (∑ j, M j) *
              ((‖α‖ + 1) * (n + 1)) ^ (s - 1) *
                (B * ((k + m).choose m : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = ((n + 1 : ℕ) : ℝ) ^ (s - 1) *
              (((4 : ℝ) ^ s * (∑ j, M j) * (‖α‖ + 1) ^ (s - 1)) *
                ∑ k ∈ range (n + 1), B * ((k + m).choose m : ℝ)) := by
          simp only [Nat.add_comm]
          rw [mul_pow, ← Finset.mul_sum]
          push_cast
          ring
        _ ≤ ((n + 1 : ℕ) : ℝ) ^ (s - 1) *
              ((n + 1) * (B * ((n + 1 + m).choose m : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_sum_mul_choose_le hB0 hm) (by positivity)
    have hpow : ((n + 1 : ℕ) : ℝ) ^ s =
        ((n + 1 : ℕ) : ℝ) ^ (s - 1) * ((n + 1 : ℕ) : ℝ) := by
      conv_lhs => rw [show s = s - 1 + 1 by omega, pow_succ]
    have hfac :
        (((n + 1 : ℕ) : ℝ) ^ (s - 1) * ((n + 1 : ℕ) : ℝ)) *
            (‖normalizedFrobeniusCoeff s u α (n + 1)‖ * t ^ (n + 1)) ≤
          (((n + 1 : ℕ) : ℝ) ^ (s - 1) * ((n + 1 : ℕ) : ℝ)) *
            (B * ((n + 1 + m).choose m : ℝ)) := by
      calc
        (((n + 1 : ℕ) : ℝ) ^ (s - 1) * ((n + 1 : ℕ) : ℝ)) *
              (‖normalizedFrobeniusCoeff s u α (n + 1)‖ * t ^ (n + 1)) =
            ((n + 1 : ℕ) : ℝ) ^ s *
              (‖normalizedFrobeniusCoeff s u α (n + 1)‖ * t ^ (n + 1)) := by rw [hpow]
        _ ≤ ((n + 1 : ℕ) : ℝ) ^ (s - 1) *
            ((n + 1) * (B * ((n + 1 + m).choose m : ℝ))) := hbig
        _ = (((n + 1 : ℕ) : ℝ) ^ (s - 1) * ((n + 1 : ℕ) : ℝ)) *
            (B * ((n + 1 + m).choose m : ℝ)) := by
          push_cast
          ring
    exact le_of_mul_le_mul_left hfac (by positivity)

/-- The coefficient of `q^n` after applying the Euler operator to
`q^α ∑ n, c_n q^n`. -/
def frobeniusEquationCoeff (s : ℕ) (u : Fin s → ℕ → ℂ) (α : ℂ)
    (c : ℕ → ℂ) (n : ℕ) : ℂ :=
  eulerIndicial s u (α + n) * c n +
    ∑ k : Fin n, ∑ j : Fin s,
      u j (n - (k : ℕ)) * (α + (k : ℕ)) ^ (j : ℕ) * c k

/-- The coefficient written as the full Cauchy products of the analytic lower-order
coefficients agrees with `frobeniusEquationCoeff`; the final Cauchy term is exactly the constant
coefficient contribution to the indicial polynomial. -/
private theorem shiftedEulerEquationCoeff_eq_frobeniusEquationCoeff
    (s : ℕ) (u : Fin s → ℕ → ℂ) (α : ℂ) (c : ℕ → ℂ) (n : ℕ) :
    (α + n) ^ s * c n + ∑ j : Fin s, ∑ k ∈ range (n + 1),
        u j (n - k) * ((α + k) ^ (j : ℕ) * c k) =
      frobeniusEquationCoeff s u α c n := by
  have htail : (∑ k : Fin n, ∑ j : Fin s,
      u j (n - (k : ℕ)) * (α + (k : ℕ)) ^ (j : ℕ) * c k) =
      ∑ k ∈ range n, ∑ j : Fin s,
        u j (n - k) * (α + k) ^ (j : ℕ) * c k :=
    by simpa only [mul_assoc] using (Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
      ∑ j : Fin s, u j (n - k) * (α + k) ^ (j : ℕ) * c k) n)
  rw [frobeniusEquationCoeff, eulerIndicial, add_mul, Finset.sum_mul, Finset.sum_comm]
  simp_rw [Finset.sum_range_succ, Nat.sub_self]
  rw [htail]
  ring_nf

/-- The zeroth coefficient equation is precisely the indicial equation. -/
theorem frobeniusEquationCoeff_zero {s : ℕ} {u : Fin s → ℕ → ℂ} {α : ℂ}
    (hα : eulerIndicial s u α = 0) :
    frobeniusEquationCoeff s u α (normalizedFrobeniusCoeff s u α) 0 = 0 := by
  simp [frobeniusEquationCoeff, hα]

/-- The normalized recurrence solves every positive-index coefficient equation whenever the
corresponding indicial denominator is nonzero. -/
theorem frobeniusEquationCoeff_succ {s : ℕ} {u : Fin s → ℕ → ℂ} {α : ℂ} {n : ℕ}
    (hI : eulerIndicial s u (α + (n + 1 : ℕ)) ≠ 0) :
    frobeniusEquationCoeff s u α (normalizedFrobeniusCoeff s u α) (n + 1) = 0 := by
  rw [frobeniusEquationCoeff, normalizedFrobeniusCoeff_succ]
  field_simp
  ring

/-- Every coefficient equation holds for the normalized series attached to a root in a complete
nonresonant root family. -/
theorem frobeniusEquationCoeff_normalized {s : ℕ} {u : Fin s → ℕ → ℂ}
    {α : Fin s → ℂ} (hroots : IsIndicialRootFamily s u α) (hnr : PairwiseNonintegral α)
    (i : Fin s) (n : ℕ) :
    frobeniusEquationCoeff s u (α i) (normalizedFrobeniusCoeff s u (α i)) n = 0 := by
  rcases n with _ | n
  · apply frobeniusEquationCoeff_zero
    rw [hroots]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (α i))
  · exact frobeniusEquationCoeff_succ
      (eulerIndicial_add_nat_ne_zero hroots hnr i (Nat.succ_pos n))

/-- Lower-order indicial terms have at most degree `s - 1`. -/
private theorem norm_lower_eulerIndicial_le {s : ℕ} {u : Fin s → ℕ → ℂ} {z : ℂ}
    (hz : 1 ≤ ‖z‖) :
    ‖∑ j : Fin s, u j 0 * z ^ (j : ℕ)‖ ≤
      (∑ j : Fin s, ‖u j 0‖) * ‖z‖ ^ (s - 1) := by
  calc
    ‖∑ j : Fin s, u j 0 * z ^ (j : ℕ)‖ ≤
        ∑ j : Fin s, ‖u j 0 * z ^ (j : ℕ)‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin s, ‖u j 0‖ * ‖z‖ ^ (s - 1) :=
      Finset.sum_le_sum fun j _ ↦ by
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hz (by omega)) (norm_nonneg _)
    _ = (∑ j : Fin s, ‖u j 0‖) * ‖z‖ ^ (s - 1) := by rw [Finset.sum_mul]

/-- Once the leading monomial dominates the lower terms, half its norm bounds the indicial
polynomial from below. -/
private theorem half_norm_pow_le_norm_eulerIndicial {s : ℕ} (hs : 0 < s)
    {u : Fin s → ℕ → ℂ} {z : ℂ} (hz1 : 1 ≤ ‖z‖)
    (hzC : 2 * (∑ j : Fin s, ‖u j 0‖) ≤ ‖z‖) :
    ‖z‖ ^ s / 2 ≤ ‖eulerIndicial s u z‖ := by
  have hlower := norm_lower_eulerIndicial_le (u := u) hz1
  have hlower_half : ‖∑ j : Fin s, u j 0 * z ^ (j : ℕ)‖ ≤ ‖z‖ ^ s / 2 := by
    apply hlower.trans
    have hC : (∑ j : Fin s, ‖u j 0‖) ≤ ‖z‖ / 2 := by linarith
    calc
      (∑ j : Fin s, ‖u j 0‖) * ‖z‖ ^ (s - 1) ≤
          (‖z‖ / 2) * ‖z‖ ^ (s - 1) := mul_le_mul_of_nonneg_right hC (by positivity)
      _ = ‖z‖ ^ s / 2 := by
        calc
          ‖z‖ / 2 * ‖z‖ ^ (s - 1) = (‖z‖ ^ (s - 1) * ‖z‖) / 2 := by ring
          _ = ‖z‖ ^ s / 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ s)]
  rw [eulerIndicial]
  calc
    ‖z‖ ^ s / 2 ≤ ‖z‖ ^ s - ‖∑ j : Fin s, u j 0 * z ^ (j : ℕ)‖ := by linarith
    _ = ‖z ^ s‖ - ‖-(∑ j : Fin s, u j 0 * z ^ (j : ℕ))‖ := by rw [norm_pow, norm_neg]
    _ ≤ ‖z ^ s - (-(∑ j : Fin s, u j 0 * z ^ (j : ℕ)))‖ := norm_sub_norm_le _ _
    _ = ‖z ^ s + ∑ j : Fin s, u j 0 * z ^ (j : ℕ)‖ := by
      congr 2
      ring

/-- A monic indicial polynomial has its degree-order lower bound along every translated natural
ray.  No choice or enumeration of its roots is needed. -/
private theorem exists_pow_quarter_nat_le_norm_eulerIndicial {s : ℕ} (hs : 0 < s)
    (u : Fin s → ℕ → ℂ) (β : ℂ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n, N ≤ n →
      ((n : ℝ) / 4) ^ s ≤ ‖eulerIndicial s u (β + n)‖ := by
  set C : ℝ := ∑ j : Fin s, ‖u j 0‖
  obtain ⟨N, hN⟩ := exists_nat_ge (max 2 (max (2 * ‖β‖) (4 * C)))
  have hN1 : 1 ≤ N := by
    exact_mod_cast (show (1 : ℝ) ≤ max 2 (max (2 * ‖β‖) (4 * C)) by simp)
      |>.trans hN
  refine ⟨N, hN1, fun n hn ↦ ?_⟩
  have hnmax : max 2 (max (2 * ‖β‖) (4 * C)) ≤ (n : ℝ) :=
    hN.trans (by exact_mod_cast hn)
  have hn2 : (2 : ℝ) ≤ n := (le_max_left _ _).trans hnmax
  have hnβ : 2 * ‖β‖ ≤ (n : ℝ) :=
    (le_max_left (2 * ‖β‖) (4 * C)).trans (le_max_right 2 _ |>.trans hnmax)
  have hnC : 4 * C ≤ (n : ℝ) :=
    (le_max_right (2 * ‖β‖) (4 * C)).trans (le_max_right 2 _ |>.trans hnmax)
  have hz : (n : ℝ) / 2 ≤ ‖β + (n : ℂ)‖ := by
    calc
      (n : ℝ) / 2 ≤ (n : ℝ) - ‖β‖ := by linarith
      _ = ‖(n : ℂ)‖ - ‖-β‖ := by simp only [norm_neg, Complex.norm_natCast]
      _ ≤ ‖(n : ℂ) - (-β)‖ := norm_sub_norm_le _ _
      _ = ‖β + (n : ℂ)‖ := by congr 1; ring
  have hmain := half_norm_pow_le_norm_eulerIndicial hs
    ((by linarith : (1 : ℝ) ≤ n / 2).trans hz)
    ((by linarith : 2 * C ≤ (n : ℝ) / 2).trans hz)
  have hpow2 : (2 : ℝ) ≤ 2 ^ s := by
    calc
      (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) hs
  calc
    ((n : ℝ) / 4) ^ s ≤ ((n : ℝ) / 2) ^ s / 2 := by
      rw [show (n : ℝ) / 2 = 2 * ((n : ℝ) / 4) by ring, mul_pow]
      have hx : 0 ≤ ((n : ℝ) / 4) ^ s := pow_nonneg (by positivity) s
      nlinarith [mul_le_mul_of_nonneg_right hpow2 hx]
    _ ≤ ‖β + (n : ℂ)‖ ^ s / 2 := by gcongr
    _ ≤ ‖eulerIndicial s u (β + n)‖ := hmain

/-- **Arbitrary-order Frobenius convergence.** The normalized series at every indexed indicial
root has at least the common convergence radius of the analytic operator
coefficients.  In particular, convergence of the solution series is a conclusion, not an input. -/
theorem le_radius_ofScalars_normalizedFrobeniusCoeff {s : ℕ}
    {u : Fin s → ℕ → ℂ} {α : Fin s → ℂ}
    {r : ℝ≥0∞} (hu : ∀ j, r ≤ (ofScalars ℂ (u j)).radius) (i : Fin s) :
    r ≤ (ofScalars ℂ (normalizedFrobeniusCoeff s u (α i))).radius := by
  have hs : 0 < s := (Nat.zero_le i.val).trans_lt i.isLt
  refine ENNReal.le_of_forall_nnreal_lt fun R hRr ↦ ?_
  rcases eq_or_ne R 0 with rfl | hR0
  · simp
  obtain ⟨t, hRt_coe, htr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hRr
  have hRt : (R : ℝ) < t := ENNReal.coe_lt_coe.mp hRt_coe
  have hRpos : (0 : ℝ) < R := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hR0)
  have ht : (0 : ℝ) < t := hRpos.trans hRt
  have hcoeff (j : Fin s) : ∃ M : ℝ, 0 < M ∧ ∀ n, ‖u j n‖ * (t : ℝ) ^ n ≤ M := by
    simpa only [ofScalars_norm] using
      (ofScalars ℂ (u j)).norm_mul_pow_le_of_lt_radius (htr.trans_le (hu j))
  choose M hMpos hM using hcoeff
  obtain ⟨N, hN1, hq⟩ := exists_pow_quarter_nat_le_norm_eulerIndicial hs u (α i)
  obtain ⟨m, hm⟩ := exists_nat_ge
    ((4 : ℝ) ^ s * (∑ j, M j) * (‖α i‖ + 1) ^ (s - 1))
  set B : ℝ := ∑ k ∈ range N,
    ‖normalizedFrobeniusCoeff s u (α i) k‖ * (t : ℝ) ^ k
  have hB (k : ℕ) (hk : k < N) :
      ‖normalizedFrobeniusCoeff s u (α i) k‖ * (t : ℝ) ^ k ≤ B := by
    rw [show B = ∑ l ∈ range N,
      ‖normalizedFrobeniusCoeff s u (α i) l‖ * (t : ℝ) ^ l from rfl]
    apply Finset.single_le_sum (s := range N)
      (f := fun l ↦ ‖normalizedFrobeniusCoeff s u (α i) l‖ * (t : ℝ) ^ l)
    · intro l hl
      positivity
    · exact Finset.mem_range.2 hk
  have hbound := norm_normalizedFrobeniusCoeff_mul_pow_le_mul_choose hs t.property hM hN1 hq hm hB
  set q : ℝ := R / t
  have hqnorm : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact (div_lt_one ht).mpr hRt
  apply FormalMultilinearSeries.le_radius_of_summable_norm
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((summable_choose_mul_geometric_of_norm_lt_one (R := ℝ) m hqnorm).mul_left B)
  rw [ofScalars_norm, show (R : ℝ) = t * q from (mul_div_cancel₀ _ ht.ne').symm, mul_pow,
    ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hbound n) (by positivity)

/-- Every ordinary derivative series of a normalized Frobenius factor converges normally on a
closed disc strictly inside the common coefficient radius.  The index `k` here is the reindexed
original coefficient `k + d`, so this is exactly the Weierstrass majorant for the `d`th
derivative. -/
theorem summable_descFactorial_norm_normalizedFrobeniusCoeff {s : ℕ}
    {u : Fin s → ℕ → ℂ} {α : Fin s → ℂ}
    {r : ℝ≥0∞} (hu : ∀ j, r ≤ (ofScalars ℂ (u j)).radius) (i : Fin s)
    (d : ℕ) {ρ : ℝ≥0} (hρ : (ρ : ℝ≥0∞) < r) :
    Summable (fun k : ℕ ↦ ((k + d).descFactorial d : ℝ) *
      ‖normalizedFrobeniusCoeff s u (α i) (k + d)‖ * (ρ : ℝ) ^ k) := by
  obtain ⟨t, hρt_coe, htr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hρ
  have hρt : (ρ : ℝ) < t := ENNReal.coe_lt_coe.mp hρt_coe
  have ht : (0 : ℝ) < t := (NNReal.zero_le_coe.trans_lt hρt)
  have hrad := le_radius_ofScalars_normalizedFrobeniusCoeff (α := α) hu i
  obtain ⟨C, hCpos, hC⟩ :=
    (ofScalars ℂ (normalizedFrobeniusCoeff s u (α i))).norm_mul_pow_le_of_lt_radius
      (htr.trans_le hrad)
  simp only [ofScalars_norm] at hC
  set q : ℝ := ρ / t
  have hqnorm : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact (div_lt_one ht).mpr hρt
  have hmajorant : Summable (fun k : ℕ ↦
      ((d.factorial : ℝ) * (C / (t : ℝ) ^ d)) * (((k + d).choose d : ℝ) * q ^ k)) :=
    (summable_choose_mul_geometric_of_norm_lt_one (R := ℝ) d hqnorm).mul_left
      ((d.factorial : ℝ) * (C / (t : ℝ) ^ d))
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hmajorant
  have hshift : ‖normalizedFrobeniusCoeff s u (α i) (k + d)‖ * (t : ℝ) ^ k ≤
      C / (t : ℝ) ^ d := by
    apply (le_div_iff₀ (pow_pos ht d)).2
    rw [mul_assoc, ← pow_add]
    exact hC (k + d)
  rw [show (ρ : ℝ) = t * q from (mul_div_cancel₀ _ ht.ne').symm, mul_pow,
    Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  calc
    (d.factorial : ℝ) * ((k + d).choose d : ℝ) *
          ‖normalizedFrobeniusCoeff s u (α i) (k + d)‖ * ((t : ℝ) ^ k * q ^ k) =
        ((d.factorial : ℝ) * ((k + d).choose d : ℝ) * q ^ k) *
          (‖normalizedFrobeniusCoeff s u (α i) (k + d)‖ * (t : ℝ) ^ k) := by ring
    _ ≤ ((d.factorial : ℝ) * ((k + d).choose d : ℝ) * q ^ k) *
        (C / (t : ℝ) ^ d) := mul_le_mul_of_nonneg_left hshift (by positivity)
    _ = (d.factorial : ℝ) * (C / (t : ℝ) ^ d) *
        (((k + d).choose d : ℝ) * q ^ k) := by ring

/-- The holomorphic factor of the normalized Frobenius solution. -/
@[expose] def frobeniusHolomorphicFactor (s : ℕ) (u : Fin s → ℕ → ℂ) (α : ℂ) (q : ℂ) : ℂ :=
  ∑' n : ℕ, normalizedFrobeniusCoeff s u α n * q ^ n

/-- The holomorphic Frobenius factor has its defining scalar power series on the full common
coefficient disc. -/
theorem hasFPowerSeriesOnBall_frobeniusHolomorphicFactor {s : ℕ}
    {u : Fin s → ℕ → ℂ} {α : Fin s → ℂ}
    {r : ℝ≥0∞} (hr : 0 < r) (hu : ∀ j, r ≤ (ofScalars ℂ (u j)).radius) (i : Fin s) :
    HasFPowerSeriesOnBall (frobeniusHolomorphicFactor s u (α i))
      (ofScalars ℂ (normalizedFrobeniusCoeff s u (α i))) 0 r := by
  exact hasFPowerSeriesOnBall_tsum_mul_pow _ hr
    (le_radius_ofScalars_normalizedFrobeniusCoeff hu i)

end TauCeti
open TauCeti

/-- Applying the Euler derivative `q d/dq` repeatedly multiplies the `n`th coefficient by
`n^d`, on the same convergence disc. -/
theorem HasFPowerSeriesOnBall.iteratedEulerDeriv_ofScalars {f : ℂ → ℂ} {c : ℕ → ℂ}
    {r : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f (ofScalars ℂ c) 0 r) (d : ℕ) :
    HasFPowerSeriesOnBall (iteratedEulerDeriv d f)
      (ofScalars ℂ fun n ↦ (n : ℂ) ^ d * c n) 0 r := by
  induction d with
  | zero => simpa [iteratedEulerDeriv] using hf
  | succ d ih =>
    let c' : ℕ → ℂ := fun n ↦ (n : ℂ) ^ (d + 1) * c n
    have hsum (z : ℂ) (hz : ‖z‖ₑ < r) :
        HasSum (fun n : ℕ ↦ c' n * z ^ n)
          (z * deriv (iteratedEulerDeriv d f) z) := by
      simpa only [c', pow_succ, mul_assoc, mul_left_comm] using
        ih.hasSum_mul_deriv_ofScalars hz
    have hrad : r ≤ (ofScalars ℂ c').radius := by
      apply FormalMultilinearSeries.le_radius_ofScalars_of_summable c'
      intro z hz0 hz
      exact (hsum z hz).summable
    have hp := hasFPowerSeriesOnBall_tsum_mul_pow c' ih.r_pos hrad
    apply hp.congr
    intro z hz
    rw [iteratedEulerDeriv]
    exact (hsum z (by simpa [eDist_eq_eNorm_sub] using hz)).tsum_eq

/-- The shifted Euler iterate `(α + θ)^d` multiplies the `n`th scalar coefficient by
`(α+n)^d`. -/
theorem HasFPowerSeriesOnBall.shiftedIteratedEulerDeriv_ofScalars {f : ℂ → ℂ} {c : ℕ → ℂ}
    {r : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f (ofScalars ℂ c) 0 r) (α : ℂ) (d : ℕ) :
    HasFPowerSeriesOnBall (shiftedIteratedEulerDeriv α d f)
      (ofScalars ℂ fun n ↦ (α + n) ^ d * c n) 0 r := by
  induction d with
  | zero => simpa [shiftedIteratedEulerDeriv] using hf
  | succ d ih =>
    have hθ := HasFPowerSeriesOnBall.iteratedEulerDeriv_ofScalars ih 1
    have h := ih.const_smul (c := α) |>.add hθ
    convert h using 1
    · ext q
      simp [shiftedIteratedEulerDeriv, iteratedEulerDeriv]
    · rw [← FormalMultilinearSeries.ofScalars_smul,
        ← FormalMultilinearSeries.ofScalars_add]
      congr 1
      funext n
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_succ]
      ring

namespace TauCeti

/-- The normalized holomorphic Frobenius factor solves the shifted Euler equation on the common
coefficient disc.  This is the analytic, rather than merely formal, form of the full collection
of coefficient equations. -/
theorem shiftedEulerOperator_frobeniusHolomorphicFactor_eq_zero {s : ℕ}
    {u : Fin s → ℕ → ℂ} {U : Fin s → ℂ → ℂ} {r : ℝ≥0∞} {a : Fin s → ℂ}
    (hroots : IsIndicialRootFamily s u a) (hnr : PairwiseNonintegral a)
    (hU : ∀ j, HasFPowerSeriesOnBall (U j) (ofScalars ℂ (u j)) 0 r)
    (i : Fin s) {q : ℂ} (hq : ‖q‖ₑ < r) :
    shiftedIteratedEulerDeriv (a i) s (frobeniusHolomorphicFactor s u (a i)) q +
        ∑ j : Fin s, U j q * shiftedIteratedEulerDeriv (a i) j
          (frobeniusHolomorphicFactor s u (a i)) q = 0 := by
  have hs : 0 < s := (Nat.zero_le i.val).trans_lt i.isLt
  let c : ℕ → ℂ := normalizedFrobeniusCoeff s u (a i)
  have hfactor : HasFPowerSeriesOnBall (frobeniusHolomorphicFactor s u (a i))
      (ofScalars ℂ c) 0 r :=
    hasFPowerSeriesOnBall_frobeniusHolomorphicFactor (α := a) (hU i).r_pos
      (fun j ↦ (hU j).r_le) i
  have hshift (d : ℕ) : HasFPowerSeriesOnBall
      (shiftedIteratedEulerDeriv (a i) d (frobeniusHolomorphicFactor s u (a i)))
      (ofScalars ℂ fun n ↦ (a i + n) ^ d * c n) 0 r :=
    HasFPowerSeriesOnBall.shiftedIteratedEulerDeriv_ofScalars hfactor (a i) d
  have hleading := (hshift s).hasSum_ofScalars hq
  have hproduct (j : Fin s) : HasSum
      (fun n : ℕ ↦ (∑ k ∈ range (n + 1),
        u j (n - k) * ((a i + k) ^ (j : ℕ) * c k)) * q ^ n)
      (U j q * shiftedIteratedEulerDeriv (a i) j
        (frobeniusHolomorphicFactor s u (a i)) q) := by
    have hc := summable_norm_mul_pow_of_lt_radius
      (fun n ↦ (a i + n) ^ (j : ℕ) * c n) (hq.trans_le (hshift j).r_le)
    have hu := summable_norm_mul_pow_of_lt_radius (u j) (hq.trans_le (hU j).r_le)
    have hC := hasSum_sum_range_mul_of_summable_norm hc hu
    rw [(hshift j).hasSum_ofScalars hq |>.tsum_eq, (hU j).hasSum_ofScalars hq |>.tsum_eq,
      mul_comm] at hC
    convert hC using 1
    ext n
    rw [mul_comm (∑ k ∈ range (n + 1),
      u j (n - k) * ((a i + k) ^ (j : ℕ) * c k)) (q ^ n), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := by simpa [Finset.mem_range] using hk
    have hpow : q ^ n = q ^ k * q ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkn]
    rw [hpow]
    ring
  have hlower : HasSum
      (fun n : ℕ ↦ ∑ j : Fin s, (∑ k ∈ range (n + 1),
        u j (n - k) * ((a i + k) ^ (j : ℕ) * c k)) * q ^ n)
      (∑ j : Fin s, U j q * shiftedIteratedEulerDeriv (a i) j
        (frobeniusHolomorphicFactor s u (a i)) q) := by
    exact hasSum_sum fun j _ ↦ hproduct j
  have htotal := hleading.add hlower
  apply htotal.unique
  apply hasSum_zero.congr_fun
  intro n
  rw [← Finset.sum_mul, ← add_mul, shiftedEulerEquationCoeff_eq_frobeniusEquationCoeff]
  exact mul_eq_zero_of_left (frobeniusEquationCoeff_normalized hroots hnr i n) _

/-- The derivative of a complex power times a holomorphic function, on the slit disc where the
chosen logarithm branch defines that power. -/
private theorem hasDerivAt_cpow_mul {a q : ℂ} {f : ℂ → ℂ}
    {p : FormalMultilinearSeries ℂ ℂ ℂ} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f p 0 r) (hqS : q ∈ slitPlane) (hqr : ‖q‖ₑ < r) :
    HasDerivAt (fun z ↦ z ^ a * f z)
      (a * q ^ (a - 1) * f q + q ^ a * deriv f q) q := by
  have hfd := (hf.differentiableOn.differentiableAt
    (Metric.isOpen_eball.mem_nhds (mem_eball_zero_iff.mpr hqr))).hasDerivAt
  simpa using ((hasDerivAt_id' q).cpow_const (c := a) hqS).fun_mul hfd

/-- Euler iteration through the Frobenius power: on the slit disc, `θ^d(q^a h)` is
`q^a (a+θ)^d h`. -/
theorem iteratedEulerDeriv_cpow_mul_eq_cpow_mul_shifted {a q : ℂ} {f : ℂ → ℂ}
    {c : ℕ → ℂ} {r : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f (ofScalars ℂ c) 0 r)
    (hqS : q ∈ slitPlane) (hqr : ‖q‖ₑ < r) (d : ℕ) :
    iteratedEulerDeriv d (fun z ↦ z ^ a * f z) q =
      q ^ a * shiftedIteratedEulerDeriv a d f q := by
  have hshift (e : ℕ) : HasFPowerSeriesOnBall (shiftedIteratedEulerDeriv a e f)
      (ofScalars ℂ fun n ↦ (a + n) ^ e * c n) 0 r :=
    HasFPowerSeriesOnBall.shiftedIteratedEulerDeriv_ofScalars hf a e
  induction d generalizing q with
  | zero => simp [iteratedEulerDeriv, shiftedIteratedEulerDeriv]
  | succ d ih =>
    have hOpen : IsOpen (slitPlane ∩ Metric.eball (0 : ℂ) r) :=
      isOpen_slitPlane.inter Metric.isOpen_eball
    have hqOpen : q ∈ slitPlane ∩ Metric.eball (0 : ℂ) r :=
      ⟨hqS, mem_eball_zero_iff.mpr hqr⟩
    have hlocal : iteratedEulerDeriv d (fun z ↦ z ^ a * f z) =ᶠ[𝓝 q]
        fun z ↦ z ^ a * shiftedIteratedEulerDeriv a d f z :=
      Filter.eventually_of_mem (hOpen.mem_nhds hqOpen) fun z hz ↦
        ih hz.1 (mem_eball_zero_iff.mp hz.2)
    simp only [iteratedEulerDeriv, shiftedIteratedEulerDeriv]
    rw [hlocal.deriv_eq, (hasDerivAt_cpow_mul (hshift d) hqS hqr).deriv]
    have hq0 : q ≠ 0 := slitPlane_ne_zero hqS
    have hpow : q ^ a = q * q ^ (a - 1) := by
      conv_lhs => rw [show a = 1 + (a - 1) by ring, cpow_add _ _ hq0, cpow_one]
    rw [hpow]
    ring

/-- The normalized Frobenius solution with the complex power taken on the standard slit-plane
branch. -/
@[expose] def frobeniusSlitSolution (s : ℕ) (u : Fin s → ℕ → ℂ) (a : ℂ) (q : ℂ) : ℂ :=
  q ^ a * frobeniusHolomorphicFactor s u a q

/-- On the slit part of the common coefficient disc, every normalized Frobenius series is an
actual solution of the original arbitrary-order scalar Euler equation. -/
theorem scalarEulerOperator_frobeniusSlitSolution_eq_zero {s : ℕ}
    {u : Fin s → ℕ → ℂ} {U : Fin s → ℂ → ℂ} {r : ℝ≥0∞} {a : Fin s → ℂ}
    (hroots : IsIndicialRootFamily s u a) (hnr : PairwiseNonintegral a)
    (hU : ∀ j, HasFPowerSeriesOnBall (U j) (ofScalars ℂ (u j)) 0 r)
    (i : Fin s) {q : ℂ} (hqS : q ∈ slitPlane) (hqr : ‖q‖ₑ < r) :
    scalarEulerOperator s U (frobeniusSlitSolution s u (a i)) q = 0 := by
  have hfactor : HasFPowerSeriesOnBall (frobeniusHolomorphicFactor s u (a i))
      (ofScalars ℂ (normalizedFrobeniusCoeff s u (a i))) 0 r :=
    hasFPowerSeriesOnBall_frobeniusHolomorphicFactor (α := a) (hU i).r_pos
      (fun j ↦ (hU j).r_le) i
  have hleading : iteratedEulerDeriv s (frobeniusSlitSolution s u (a i)) q =
      q ^ a i * shiftedIteratedEulerDeriv (a i) s
        (frobeniusHolomorphicFactor s u (a i)) q := by
    change iteratedEulerDeriv s
      (fun z ↦ z ^ a i * frobeniusHolomorphicFactor s u (a i) z) q = _
    exact iteratedEulerDeriv_cpow_mul_eq_cpow_mul_shifted
      (a := a i) hfactor hqS hqr s
  have hlower (j : Fin s) :
      U j q * iteratedEulerDeriv (j : ℕ) (frobeniusSlitSolution s u (a i)) q =
        q ^ a i * (U j q * shiftedIteratedEulerDeriv (a i) (j : ℕ)
          (frobeniusHolomorphicFactor s u (a i)) q) := by
    change U j q * iteratedEulerDeriv (j : ℕ)
      (fun z ↦ z ^ a i * frobeniusHolomorphicFactor s u (a i) z) q = _
    rw [iteratedEulerDeriv_cpow_mul_eq_cpow_mul_shifted
      (a := a i) hfactor hqS hqr]
    ring
  rw [scalarEulerOperator, hleading]
  simp_rw [hlower]
  rw [← Finset.mul_sum, ← mul_add,
    shiftedEulerOperator_frobeniusHolomorphicFactor_eq_zero hroots hnr hU i hqr,
    mul_zero]

/-- Every Euler jet of an actual Frobenius branch is holomorphic on the slit part of the common
coefficient disc. -/
theorem differentiableOn_iteratedEulerDeriv_frobeniusSlitSolution {s : ℕ}
    {u : Fin s → ℕ → ℂ} {U : Fin s → ℂ → ℂ} {r : ℝ≥0∞} {a : Fin s → ℂ}
    (hU : ∀ j, HasFPowerSeriesOnBall (U j) (ofScalars ℂ (u j)) 0 r)
    {Ω : Set ℂ} (hΩS : Ω ⊆ slitPlane) (hΩr : ∀ q ∈ Ω, ‖q‖ₑ < r)
    (i : Fin s) (d : ℕ) :
    DifferentiableOn ℂ (iteratedEulerDeriv d (frobeniusSlitSolution s u (a i))) Ω := by
  have hfactor : HasFPowerSeriesOnBall (frobeniusHolomorphicFactor s u (a i))
      (ofScalars ℂ (normalizedFrobeniusCoeff s u (a i))) 0 r :=
    hasFPowerSeriesOnBall_frobeniusHolomorphicFactor (α := a) (hU i).r_pos
      (fun j ↦ (hU j).r_le) i
  have hshift (e : ℕ) : HasFPowerSeriesOnBall
      (shiftedIteratedEulerDeriv (a i) e (frobeniusHolomorphicFactor s u (a i)))
      (ofScalars ℂ fun n ↦ (a i + n) ^ e * normalizedFrobeniusCoeff s u (a i) n) 0 r :=
    HasFPowerSeriesOnBall.shiftedIteratedEulerDeriv_ofScalars hfactor (a i) e
  intro q hq
  have hqS := hΩS hq
  have hqr := hΩr q hq
  have hopen : IsOpen (slitPlane ∩ Metric.eball (0 : ℂ) r) :=
    isOpen_slitPlane.inter Metric.isOpen_eball
  have hqopen : q ∈ slitPlane ∩ Metric.eball (0 : ℂ) r :=
    ⟨hqS, mem_eball_zero_iff.mpr hqr⟩
  have hlocal : iteratedEulerDeriv d (frobeniusSlitSolution s u (a i)) =ᶠ[𝓝 q]
      fun z ↦ z ^ a i * shiftedIteratedEulerDeriv (a i) d
        (frobeniusHolomorphicFactor s u (a i)) z :=
    Filter.eventually_of_mem (hopen.mem_nhds hqopen) fun z hz ↦ by
      change iteratedEulerDeriv d
        (fun w ↦ w ^ a i * frobeniusHolomorphicFactor s u (a i) w) z = _
      exact iteratedEulerDeriv_cpow_mul_eq_cpow_mul_shifted hfactor hz.1
        (mem_eball_zero_iff.mp hz.2) d
  exact ((hasDerivAt_cpow_mul (hshift d) hqS hqr).differentiableAt
    |>.congr_of_eventuallyEq hlocal).differentiableWithinAt

/-- The normalized holomorphic factor has constant coefficient one. -/
theorem frobeniusHolomorphicFactor_zero (s : ℕ) (u : Fin s → ℕ → ℂ) (a : ℂ) :
    frobeniusHolomorphicFactor s u a 0 = 1 := by
  rw [frobeniusHolomorphicFactor, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [hn]

/-- At the singular point, the `d`th shifted Euler jet of the normalized factor is `a^d`. -/
theorem shiftedIteratedEulerDeriv_frobeniusHolomorphicFactor_zero
    (s : ℕ) (u : Fin s → ℕ → ℂ) (a : ℂ) (d : ℕ) :
    shiftedIteratedEulerDeriv a d (frobeniusHolomorphicFactor s u a) 0 = a ^ d := by
  induction d with
  | zero => simp [shiftedIteratedEulerDeriv, frobeniusHolomorphicFactor_zero]
  | succ d ih =>
    simp only [shiftedIteratedEulerDeriv, zero_mul, add_zero, ih, pow_succ]
    ring

/-- The normalized Euler-jet matrix of the complete Frobenius family. -/
@[expose] def normalizedEulerJetMatrix (s : ℕ) (u : Fin s → ℕ → ℂ)
    (a : Fin s → ℂ) (q : ℂ) : Matrix (Fin s) (Fin s) ℂ :=
  fun i d ↦ shiftedIteratedEulerDeriv (a i) (d : ℕ)
    (frobeniusHolomorphicFactor s u (a i)) q

@[simp]
theorem normalizedEulerJetMatrix_apply (s : ℕ) (u : Fin s → ℕ → ℂ)
    (a : Fin s → ℂ) (q : ℂ) (i d : Fin s) :
    normalizedEulerJetMatrix s u a q i d =
      shiftedIteratedEulerDeriv (a i) (d : ℕ)
        (frobeniusHolomorphicFactor s u (a i)) q := rfl

/-- The normalized Euler-jet matrix at the singular point is exactly the Vandermonde matrix of
the indicial roots. -/
theorem normalizedEulerJetMatrix_zero (s : ℕ) (u : Fin s → ℕ → ℂ)
    (a : Fin s → ℂ) :
    normalizedEulerJetMatrix s u a 0 = Matrix.vandermonde a := by
  ext i d
  exact shiftedIteratedEulerDeriv_frobeniusHolomorphicFactor_zero s u (a i) d

/-- Nonresonance makes the normalized Euler jets nonsingular at the cusp. -/
theorem det_normalizedEulerJetMatrix_zero_ne_zero {s : ℕ} {u : Fin s → ℕ → ℂ}
    {a : Fin s → ℂ} (hnr : PairwiseNonintegral a) :
    (normalizedEulerJetMatrix s u a 0).det ≠ 0 := by
  rw [normalizedEulerJetMatrix_zero]
  apply Matrix.det_vandermonde_ne_zero_iff.mpr
  intro i j hij
  by_contra hne
  exact hnr i j hne 0 (by simp [hij])

/-- The normalized Euler-jet determinant is continuous at the cusp. -/
theorem continuousAt_det_normalizedEulerJetMatrix {s : ℕ}
    {u : Fin s → ℕ → ℂ} {U : Fin s → ℂ → ℂ} {r : ℝ≥0∞} {a : Fin s → ℂ}
    (hU : ∀ j, HasFPowerSeriesOnBall (U j) (ofScalars ℂ (u j)) 0 r) :
    ContinuousAt (fun q ↦ (normalizedEulerJetMatrix s u a q).det) 0 := by
  have hentry (i d : Fin s) : ContinuousAt
      (fun q ↦ shiftedIteratedEulerDeriv (a i) (d : ℕ)
        (frobeniusHolomorphicFactor s u (a i)) q) 0 := by
    have hf := hasFPowerSeriesOnBall_frobeniusHolomorphicFactor (α := a) (hU i).r_pos
      (fun j ↦ (hU j).r_le) i
    have hd := HasFPowerSeriesOnBall.shiftedIteratedEulerDeriv_ofScalars
      hf (a i) (d : ℕ)
    exact (hd.differentiableOn.differentiableAt
      (Metric.isOpen_eball.mem_nhds (by simpa using hd.r_pos))).continuousAt
  have hmatrix : ContinuousAt (normalizedEulerJetMatrix s u a) 0 := by
    refine continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun d ↦ ?_
    simpa only [normalizedEulerJetMatrix] using hentry i d
  exact continuous_id.matrix_det.continuousAt.comp' hmatrix

/-- Consequently, the normalized Euler-jet determinant stays nonzero on some entire disc about
the cusp. -/
theorem exists_norm_lt_det_normalizedEulerJetMatrix_ne_zero {s : ℕ}
    {u : Fin s → ℕ → ℂ} {U : Fin s → ℂ → ℂ} {r : ℝ≥0∞} {a : Fin s → ℂ}
    (hnr : PairwiseNonintegral a)
    (hU : ∀ j, HasFPowerSeriesOnBall (U j) (ofScalars ℂ (u j)) 0 r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : ℂ, ‖q‖ < ε → (normalizedEulerJetMatrix s u a q).det ≠ 0 := by
  have hne := det_normalizedEulerJetMatrix_zero_ne_zero (u := u) hnr
  have hev := (continuousAt_det_normalizedEulerJetMatrix hU).eventually_ne hne
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  refine ⟨ε, hε, fun q hq ↦ hball q ?_⟩
  show dist q 0 < ε
  simpa using hq

end TauCeti
