/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Coupling.Witness
public import TauCeti.RingTheory.MvPowerSeries.Rename
public import Mathlib.Data.Finsupp.Sigma

/-!
# Twelve copies: the valuation bound in its three cases

The assembly of §5.5 of the roadmap ShortGRH/DivisibilityOfThetaDerivatives, for any series `Θ`
over a normed `ℚ_p`-algebra: twelve copies of `Θ` have a coefficient witness at a degree `L` of
product at least `p ^ (-(R - v_p(L!)))`, that is `v_p(L!) + val₁₂(L) ≤ R`, in each case from the
witnesses of six copies and the arithmetic bound of the case.
* `TauCeti.IsCouplingFamily.hasCoeffNormProductGE_twelve_of_split`: at a split prime, from the
  rate of §5.2 with `ρ = 1 / (p - 1)` and `R ≥ 0`.
* `TauCeti.IsCouplingFamily.hasCoeffNormProductGE_twelve_of_inert`: at an inert prime above the
  rank, every place coupled with its partner `pr 1 τ` (a bijection), and the other six copies of
  norm at least one in every degree; the arithmetic is the output of
  `TauCeti.OneSidedBound.large_prime_coupling_budget_of_near_weights`.
* `TauCeti.IsCouplingFamily.hasCoeffNormProductGE_twelve_of_couplingFamily`: at a small prime,
  along a coupling family and with the rate of §5.2 for the remaining degree; the arithmetic is
  that of the near-pair budget of `TauCeti.OneSidedBound`,
  `Parameters.sum_multiplicity_factorial_add_gammaPrime_mul_sum_sub_le_sum_localPrimeSum_add`.

`MvPowerSeries.HasCoeffNormProductGE.exists_le_nnNorm_coeff_prod_rename` turns a witness into one
coefficient of the product of the multiplied copies, each in its own block of variables: the
first step of §5.6 (c).

Adapted from `New.Data.leastValLE_twelve_of_split`, `New.Data.leastValLE_twelve_of_lt`,
`New.Data.leastValLE_twelve_localPrimeSumTotal_of_le` in
`src/New/Derivatives/Sharpness/Cases.lean`, and `New.coeff_prod_rename_copyEmbedding` in
`src/New/Derivatives/Sharpness/BoundAttained.lean`, of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There `Θ` is the theta product along a tight
frame, the arithmetic is proved for admissible data, and least valuations replace norm products.
-/

@[expose] public section

open MvPowerSeries Finsupp Finset Function
open scoped NNReal

namespace TauCeti.IsCouplingFamily

variable {K Φ B : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]
  [Fintype Φ] [DecidableEq B] {p : ℕ}

/-- If the couplings of exponent one go to a bijective partner map, every place is a
lowest-exponent coupling among the odd exponents. -/
theorem isCouplingFamily_odd_one {pr : ℕ → Φ → Φ} (hbij : Bijective (pr 1)) :
    IsCouplingFamily {a : ℕ | Odd a} (fun k (i : (univ : Finset Φ)) ↦ pr k i) (fun _ ↦ 1) where
  mem _ := odd_one
  eq_of_exponent_le {i j k} hk hle hpr := by
    obtain rfl : k = 1 := le_antisymm hle (Nat.one_le_iff_ne_zero.2 fun h ↦ by
      simp [h] at hk)
    have : (j : Φ) = i := hbij.injective hpr
    rw [Subtype.ext this]

/-- The value of the source plus partner degree of the couplings `z_τ ^ p * z_(pr 1 τ)` of all
places, with multiplicities `j`, at `(τ, b)`: `p j τ + j (σ⁻¹ τ)` with `σ = pr 1`. -/
theorem couplingDegree_apply_of_bijective {pr : ℕ → Φ → Φ} (hbij : Bijective (pr 1)) (b : B)
    (j : Φ → ℕ) (x : Φ × B) :
    (couplingSourceDegree (fun i : (univ : Finset Φ) ↦ ((i : Φ), b)) (fun _ ↦ p ^ 1)
        (fun i ↦ j i) +
      couplingPartnerDegree (fun i : (univ : Finset Φ) ↦ (pr 1 i, b)) (fun i ↦ j i)) x =
      if x.2 = b then p * j x.1 + j ((Equiv.ofBijective _ hbij).symm x.1) else 0 := by
  classical
  obtain ⟨τ, c⟩ := x
  set σ := Equiv.ofBijective _ hbij
  have hσ (i : Φ) : pr 1 i = τ ↔ i = σ.symm τ := by
    rw [Equiv.eq_symm_apply]; rfl
  by_cases hc : c = b
  · subst hc
    simp [couplingSourceDegree_def, couplingPartnerDegree_def, Finsupp.single_apply, mul_comm]
    have hσ' (i : Φ) : (τ = pr 1 i) ↔ i = σ.symm τ := eq_comm.trans (hσ i)
    simp only [hσ', Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · simp [couplingSourceDegree_def, couplingPartnerDegree_def, hc]

omit [DecidableEq B] in
/-- **Twelve copies at an inert prime above the rank** (Divisibility §5.5, the case `k < p`).
Inside a normed `ℚ_p`-algebra with `p ≠ 2`, let `Θ(ϖ z) = W exp(ϖ ^ (p + 1) / p Ξ)` with `W` an
integral unit, `Ξ` the coupling series over odd exponents with `l 1 0` a unit, `‖ϖ‖ = p ^ (-ρ)`,
`ρ (p + 1) = 1 / (p - 1)`, and six integral rescalings of `Θ(ϖ z)`, and let six copies of `Θ` have
witnesses of norm at least one in every degree. Couple every place `τ` with `pr 1 τ`, a bijection,
`j τ` times. If the couplings fit in the degree `L` at the slice `b` and
`∑_x v_p(L x !) - ∑_τ j τ ≤ R`, twelve copies of `Θ` have witnesses at `L` of product at least
`p ^ (-(R - ∑_x v_p(L x !)))`: in valuations, `v_p(L!) + val₁₂(L) ≤ R`. -/
theorem hasCoeffNormProductGE_twelve_of_inert [Fintype B] [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [NormOneClass K] (hp2 : p ≠ 2) {pr : ℕ → Φ → Φ} (hbij : Bijective (pr 1))
    {l : ℕ → ℕ → Subring.unitClosedBall K} (hl : IsUnit (l 1 0))
    (W U : MvPowerSeries (Φ × B) (Subring.unitClosedBall K)) (hW : IsUnit W)
    (Θ : MvPowerSeries (Φ × B) K) (ϖ : K) (ρ : ℝ) (hϖ : ‖ϖ‖ = (p : ℝ) ^ (-ρ))
    (hρ : ρ * (p + 1) = 1 / (p - 1))
    (hΘ : rescale (fun _ ↦ ϖ) Θ = W.map (Subring.unitClosedBall K).subtype *
      (PowerSeries.exp K).subst ((ϖ ^ (p + 1) / p) •
        (couplingSum p {a : ℕ | Odd a} pr l).map (Subring.unitClosedBall K).subtype))
    (δ : Fin 6 → K) (c₀ : Fin 6) (hδ₀ : ‖δ c₀‖ = 1) (hδ : ∀ c, ‖δ c‖ ≤ 1)
    (hU : ∏ c : Fin 6, rescale (fun _ : Φ × B ↦ δ c) (rescale (fun _ ↦ ϖ) Θ) =
      U.map (Subring.unitClosedBall K).subtype)
    (T : Set (MvPowerSeries (Φ × B) K)) (hT : 1 ∈ T)
    (h0 : ∀ η, Θ.HasCoeffNormProductGE T 6 η 1) (b : B) (j : Φ → ℕ) (L : Φ × B →₀ ℕ)
    (hfit : ∀ τ, p * j τ + j ((Equiv.ofBijective _ hbij).symm τ) ≤ L (τ, b)) {R : ℝ}
    (hbudget : ∑ x, (multiplicity p (L x).factorial : ℝ) - ∑ τ, (j τ : ℝ) ≤ R) :
    Θ.HasCoeffNormProductGE T 12 L
      ((p : ℝ) ^ (-(R - ∑ x, (multiplicity p (L x).factorial : ℝ)))).toNNReal := by
  classical
  have hS : 0 ∉ {a : ℕ | Odd a} := by simp
  have h6 := (hasCoeffNormProductGE_couplingDegree_of_inert hp2 hS univ
    (isCouplingFamily_odd_one hbij) b (fun i ↦ j i) (fun _ _ ↦ hl) W U hW Θ ϖ ρ hϖ hρ hΘ δ c₀
    hδ₀ hδ hU T hT).1
  set ν := couplingSourceDegree (fun i : (univ : Finset Φ) ↦ ((i : Φ), b)) (fun _ ↦ p ^ 1)
      (fun i ↦ j i) +
    couplingPartnerDegree (fun i : (univ : Finset Φ) ↦ (pr 1 i, b)) (fun i ↦ j i) with hν
  have hle : ν ≤ L := fun x ↦ by
    rw [hν, couplingDegree_apply_of_bijective hbij b j x]
    split_ifs with hx
    · obtain ⟨τ, c⟩ := x
      simp only at hx
      subst hx
      exact hfit τ
    · exact Nat.zero_le _
  obtain ⟨η, hη⟩ := exists_add_of_le hle
  have h12 := h6.add (h0 η)
  rw [mul_one, ← hη] at h12
  refine h12.mono (Real.toNNReal_le_toNNReal ?_)
  have hp1 : (1 : ℝ) ≤ p := mod_cast (Fact.out : p.Prime).one_lt.le
  refine Real.rpow_le_rpow_of_exponent_le hp1 ?_
  have hsum : ((∑ i : (univ : Finset Φ), j i : ℕ) : ℝ) = ∑ τ, (j τ : ℝ) := by
    rw [Finset.sum_coe_sort univ (fun τ ↦ j τ)]
    push_cast
    rfl
  rw [hsum]
  linarith

omit [DecidableEq B] in
/-- **Twelve copies along a coupling family** (Divisibility §5.5, the case `p ≤ k`). In the
setting of `hasCoeffNormProductGE_couplingDegree_of_inert` with six rescalings, write `ν'`, `ν''`
for the source and partner degrees of a coupling family with multiplicities `j`, and
`γ = 1 / (p - 1) - ρ`. Suppose six copies of `Θ` have witnesses at every degree `η` of product
at least `p ^ (-(γ |η| - v_p(η!)))` (the rate of §5.2), the couplings fit in `L`, and for the
remaining degree `η` (with `ν' + ν'' + η = L`)
`v_p(L!) + γ |L| - |j| - v_p(ν'!) - v_p(ν''!) - v_p(η!) ≤ R`. Then twelve copies of `Θ` have
witnesses at `L` of product at least `p ^ (-(R - v_p(L!)))`. -/
theorem hasCoeffNormProductGE_twelve_of_couplingFamily [Fintype B] [Fact p.Prime]
    [NormedAlgebra ℚ_[p] K] [NormOneClass K] (hp2 : p ≠ 2) {S : Set ℕ} (hS : 0 ∉ S)
    {pr : ℕ → Φ → Φ} {l : ℕ → ℕ → Subring.unitClosedBall K} (s : Finset Φ) {e : s → ℕ}
    (he : IsCouplingFamily S (fun k (i : s) ↦ pr k i) e) (b : B) (j : s → ℕ)
    (hl : ∀ i : s, j i ≠ 0 → IsUnit (l (e i) 0))
    (W U : MvPowerSeries (Φ × B) (Subring.unitClosedBall K)) (hW : IsUnit W)
    (Θ : MvPowerSeries (Φ × B) K) (ϖ : K) (ρ : ℝ) (hϖ : ‖ϖ‖ = (p : ℝ) ^ (-ρ))
    (hρ : ρ * (p + 1) = 1 / (p - 1))
    (hΘ : rescale (fun _ ↦ ϖ) Θ = W.map (Subring.unitClosedBall K).subtype *
      (PowerSeries.exp K).subst ((ϖ ^ (p + 1) / p) •
        (couplingSum p S pr l).map (Subring.unitClosedBall K).subtype))
    (δ : Fin 6 → K) (c₀ : Fin 6) (hδ₀ : ‖δ c₀‖ = 1) (hδ : ∀ c, ‖δ c‖ ≤ 1)
    (hU : ∏ c : Fin 6, rescale (fun _ : Φ × B ↦ δ c) (rescale (fun _ ↦ ϖ) Θ) =
      U.map (Subring.unitClosedBall K).subtype)
    (T : Set (MvPowerSeries (Φ × B) K)) (hT : 1 ∈ T)
    (h52 : ∀ η : Φ × B →₀ ℕ, Θ.HasCoeffNormProductGE T 6 η ((p : ℝ) ^
      (-((1 / (p - 1) - ρ) * η.degree - ∑ x, (multiplicity p (η x).factorial : ℝ)))).toNNReal)
    (L : Φ × B →₀ ℕ)
    (hfit : couplingSourceDegree (fun i : s ↦ (i.val, b)) (fun i ↦ p ^ e i) j +
      couplingPartnerDegree (fun i : s ↦ (pr (e i) i, b)) j ≤ L) {R : ℝ}
    (hbudget : ∀ η : Φ × B →₀ ℕ,
      couplingSourceDegree (fun i : s ↦ (i.val, b)) (fun i ↦ p ^ e i) j +
        couplingPartnerDegree (fun i : s ↦ (pr (e i) i, b)) j + η = L →
      ∑ x, (multiplicity p (L x).factorial : ℝ) + (1 / (p - 1) - ρ) * L.degree -
        ((∑ i : s, j i : ℕ) : ℝ) -
        ∑ x, (multiplicity p
          (couplingSourceDegree (fun i : s ↦ (i.val, b)) (fun i ↦ p ^ e i) j x).factorial : ℝ) -
        ∑ x, (multiplicity p
          (couplingPartnerDegree (fun i : s ↦ (pr (e i) i, b)) j x).factorial : ℝ) -
        ∑ x, (multiplicity p (η x).factorial : ℝ) ≤ R) :
    Θ.HasCoeffNormProductGE T 12 L
      ((p : ℝ) ^ (-(R - ∑ x, (multiplicity p (L x).factorial : ℝ)))).toNNReal := by
  have h6 := (hasCoeffNormProductGE_couplingDegree_of_inert hp2 hS s he b j hl W U hW Θ ϖ ρ hϖ hρ
    hΘ δ c₀ hδ₀ hδ hU T hT).2
  obtain ⟨η, hη⟩ := exists_add_of_le hfit
  have h12 := h6.add (h52 η)
  rw [← hη, ← Real.toNNReal_mul (by positivity), ← Real.rpow_add
    (mod_cast (Fact.out : p.Prime).pos)] at h12
  refine h12.mono (Real.toNNReal_le_toNNReal ?_)
  have hp1 : (1 : ℝ) ≤ p := mod_cast (Fact.out : p.Prime).one_lt.le
  refine Real.rpow_le_rpow_of_exponent_le hp1 ?_
  have hb := hbudget η hη.symm
  have hdeg : (L.degree : ℝ) =
      ((couplingSourceDegree (fun i : s ↦ (i.val, b)) (fun i ↦ p ^ e i) j +
        couplingPartnerDegree (fun i : s ↦ (pr (e i) i, b)) j).degree : ℝ) + η.degree := by
    rw [hη, map_add, Nat.cast_add]
  rw [hdeg] at hb
  linarith

omit [DecidableEq B] [IsUltrametricDist K] [CharZero K] in
/-- **Twelve copies at a split prime** (Divisibility §5.5, the case `χ_K(p) = 1`). If six copies
of `Θ` have witnesses at `L` at the rate of §5.2 with `ρ = 1 / (p - 1)`, and six copies have
witnesses of norm at least one in degree `0`, then for every `R ≥ 0` twelve copies have witnesses
at `L` of product at least `p ^ (-(R - v_p(L!)))`. -/
theorem hasCoeffNormProductGE_twelve_of_split [Fintype B] [Fact p.Prime]
    (Θ : MvPowerSeries (Φ × B) K) (T : Set (MvPowerSeries (Φ × B) K)) (L : Φ × B →₀ ℕ) {ρ : ℝ}
    (hρ : ρ = 1 / (p - 1))
    (h6 : Θ.HasCoeffNormProductGE T 6 L ((p : ℝ) ^
      (-((1 / (p - 1) - ρ) * L.degree - ∑ x, (multiplicity p (L x).factorial : ℝ)))).toNNReal)
    (h0 : Θ.HasCoeffNormProductGE T 6 0 1) {R : ℝ} (hR : 0 ≤ R) :
    Θ.HasCoeffNormProductGE T 12 L
      ((p : ℝ) ^ (-(R - ∑ x, (multiplicity p (L x).factorial : ℝ)))).toNNReal := by
  have h12 := h6.add h0
  rw [add_zero, mul_one] at h12
  refine h12.mono (Real.toNNReal_le_toNNReal ?_)
  refine Real.rpow_le_rpow_of_exponent_le (mod_cast (Fact.out : p.Prime).one_lt.le) ?_
  rw [hρ, sub_self, zero_mul]
  linarith

end TauCeti.IsCouplingFamily

namespace MvPowerSeries

open scoped NNReal

/-- **A witness gives one coefficient of a product over blocks.** If `n` copies of `Θ`, multiplied
by elements of `T`, have coefficients at exponents `α b` adding up to `ν` whose norms have product
at least `r`, then the product over the blocks `b` of the series `H b Θ`, each in the variables of
its own block, has a coefficient of norm at least `r`, at the exponent with block `b` equal to
`α b`. -/
theorem HasCoeffNormProductGE.exists_le_nnNorm_coeff_prod_rename {σ K : Type*} [NormedField K]
    {Θ : MvPowerSeries σ K} {T : Set (MvPowerSeries σ K)} {n : ℕ} {ν : σ →₀ ℕ} {r : ℝ≥0}
    (h : Θ.HasCoeffNormProductGE T n ν r) :
    ∃ (H : Fin n → T) (α : Fin n → σ →₀ ℕ), ∑ b, α b = ν ∧
      r ≤ ‖coeff (∑ b, Finsupp.embSigma (k := b) (α b) : (Σ _ : Fin n, σ) →₀ ℕ)
        (∏ b, rename (Function.Embedding.sigmaMk b) ((H b : MvPowerSeries σ K) * Θ))‖₊ := by
  classical
  obtain ⟨H, α, hα, hr⟩ := hasCoeffNormProductGE_iff.mp h
  refine ⟨H, α, hα, ?_⟩
  have hsplit (b : Fin n) :
      (∑ c, Finsupp.embSigma (k := c) (α c) : (Σ _ : Fin n, σ) →₀ ℕ).split b = α b := by
    ext x
    rw [Finsupp.split_apply, _root_.sum_apply]
    rw [Finset.sum_eq_single b (fun c _ hc ↦ by
        rw [Finsupp.embSigma_apply]; exact dite_eq_right_iff.2 fun h ↦ absurd h.symm hc)
      (by simp), Finsupp.embSigma_apply_self]
  rw [coeff_prod_rename, nnNorm_prod]
  simpa only [hsplit] using hr

end MvPowerSeries

namespace TauCeti.IsCouplingFamily

end TauCeti.IsCouplingFamily
