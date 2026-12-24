/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Coupling.Witness

/-!
# Witnesses on two groups of copies along couplings

Let `Θ` be a power series over a normed `ℚ_p`-algebra whose rescaling has the exponential normal
form `Θ(ϖ z) = W exp(ϖ ^ (p + 1) / p Ξ)` with `‖ϖ‖ = p ^ (-ρ)` and `ρ (p + 1) = 1 / (p - 1)`. The
coupling witnesses of `TauCeti.IsCouplingFamily.hasCoeffNormProductGE_couplingDegree_of_mul_succ_eq`
on `n` copies of `Θ` combine with witnesses on `m` further copies into witnesses at a degree `L` on
`n + m` copies of product at least `p ^ (-(R - v_p(L!)))`, that is `v_p(L!) + val_(n+m)(L) ≤ R`,
whenever an arithmetic bound on `R` holds.
* `TauCeti.hasCoeffNormProductGE_add_of_bijective`: every place `τ` is coupled with exponent one
  to `pr 1 τ`, a bijection, and the further copies have witnesses of norm at least one in every
  degree. The arithmetic bound has the form of the output of
  `TauCeti.OneSidedBound.large_prime_coupling_budget_of_near_weights`.
* `TauCeti.IsCouplingFamily.hasCoeffNormProductGE_add_of_rate`: the couplings follow any coupling
  family, and the further copies have witnesses at the rate of
  `MvPowerSeries.HasCoeffNormProductGE.rpow_of_rate` in every degree.

The intended application is twelve copies, `n = m = 6`, at an inert prime: above the rank with
the bijective couplings, and at most the rank along a coupling family. The value of `ρ` is the one
at an inert prime, so neither theorem applies at a ramified prime. At a split prime the coupling
witnesses are not needed; see `MvPowerSeries.HasCoeffNormProductGE.add_zero_of_mul_degree_le`.

Adapted from `New.Data.leastValLE_twelve_of_lt` and
`New.Data.leastValLE_twelve_localPrimeSumTotal_of_le` in `src/New/Derivatives/Sharpness/Cases.lean`
of https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There `Θ` is the theta product along a tight
frame, the number of copies is twelve, the arithmetic is proved for admissible data, and least
valuations replace norm products.
-/

@[expose] public section

open MvPowerSeries Finsupp Finset Function
open scoped NNReal

namespace TauCeti

variable {K Φ B : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]
  [Fintype Φ] [Fintype B] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]

/-- The value of the source plus partner degree of the couplings `z_τ ^ p * z_(pr τ)` of all
places, with multiplicities `j`, at `(τ, b)`: `p j τ + j (σ⁻¹ τ)` with `σ = pr`. -/
private theorem couplingDegree_apply_of_bijective {Φ B : Type*} [Fintype Φ] [DecidableEq B]
    {pr : Φ → Φ} (hbij : Function.Bijective pr) (p : ℕ) (b : B) (j : Φ → ℕ) (x : Φ × B) :
    (couplingSourceDegree (fun i : (Finset.univ : Finset Φ) ↦ ((i : Φ), b)) (fun _ ↦ p ^ 1)
        (fun i ↦ j i) +
      couplingPartnerDegree (fun i : (Finset.univ : Finset Φ) ↦ (pr i, b)) (fun i ↦ j i)) x =
      if x.2 = b then p * j x.1 + j ((Equiv.ofBijective _ hbij).symm x.1) else 0 := by
  classical
  obtain ⟨τ, c⟩ := x
  have hσ (i : Φ) : τ = pr i ↔ i = (Equiv.ofBijective _ hbij).symm τ := by
    rw [eq_comm, Equiv.eq_symm_apply, Equiv.ofBijective_apply]
  by_cases hc : c = b
  · subst hc
    simp [couplingSourceDegree_def, couplingPartnerDegree_def, Finsupp.single_apply, hσ,
      Finset.sum_ite_eq', mul_comm]
  · simp [couplingSourceDegree_def, couplingPartnerDegree_def, hc]

/-- **Witnesses on `n + m` copies from bijective couplings of exponent one.** Inside a normed
`ℚ_p`-algebra with `p ≠ 2`, let `S` be a set of exponents containing `1` but not `0`, and let
`Θ(ϖ z) = W exp(ϖ ^ (p + 1) / p Ξ)` with `W` an integral unit, `Ξ` the coupling series over `S`
with `l 1 0` a unit, `‖ϖ‖ = p ^ (-ρ)` and `ρ (p + 1) = 1 / (p - 1)`. Let the product of `n`
rescalings `Θ(δ_c ϖ z)`, with `‖δ c‖ ≤ 1` and `‖δ c₀‖ = 1`, be integral, and let `m` copies of `Θ`
have witnesses of norm at least one in every degree. Couple every place `τ` with `pr 1 τ`, a
bijection, `j τ` times. If the couplings fit in the degree `L` at the slice `b` and
`∑_x v_p(L x !) - ∑_τ j τ ≤ R`, then `n + m` copies of `Θ` have witnesses at `L` of product at
least `p ^ (-(R - ∑_x v_p(L x !)))`: in valuations, `v_p(L!) + val_(n+m)(L) ≤ R`. -/
theorem hasCoeffNormProductGE_add_of_bijective (hp2 : p ≠ 2) {S : Set ℕ} (h1 : 1 ∈ S)
    (hS : 0 ∉ S) {pr : ℕ → Φ → Φ} (hbij : Bijective (pr 1))
    {l : ℕ → ℕ → Subring.unitClosedBall K} (hl : IsUnit (l 1 0))
    (W U : MvPowerSeries (Φ × B) (Subring.unitClosedBall K)) (hW : IsUnit W)
    (Θ : MvPowerSeries (Φ × B) K) (ϖ : K) (ρ : ℝ) (hϖ : ‖ϖ‖ = (p : ℝ) ^ (-ρ))
    (hρ : ρ * (p + 1) = 1 / (p - 1))
    (hΘ : rescale (fun _ ↦ ϖ) Θ = W.map (Subring.unitClosedBall K).subtype *
      (PowerSeries.exp K).subst ((ϖ ^ (p + 1) / p) •
        (couplingSum p S pr l).map (Subring.unitClosedBall K).subtype))
    {n m : ℕ} (δ : Fin n → K) (c₀ : Fin n) (hδ₀ : ‖δ c₀‖ = 1) (hδ : ∀ c, ‖δ c‖ ≤ 1)
    (hU : ∏ c : Fin n, rescale (fun _ : Φ × B ↦ δ c) (rescale (fun _ ↦ ϖ) Θ) =
      U.map (Subring.unitClosedBall K).subtype)
    (T : Set (MvPowerSeries (Φ × B) K)) (hT : 1 ∈ T)
    (h0 : ∀ η, Θ.HasCoeffNormProductGE T m η 1) (b : B) (j : Φ → ℕ) (L : Φ × B →₀ ℕ)
    (hfit : ∀ τ, p * j τ + j ((Equiv.ofBijective _ hbij).symm τ) ≤ L (τ, b)) {R : ℝ}
    (hbudget : ∑ x, (multiplicity p (L x).factorial : ℝ) - ∑ τ, (j τ : ℝ) ≤ R) :
    Θ.HasCoeffNormProductGE T (n + m) L
      ((p : ℝ) ^ (-(R - ∑ x, (multiplicity p (L x).factorial : ℝ)))).toNNReal := by
  classical
  have hn := (IsCouplingFamily.hasCoeffNormProductGE_couplingDegree_of_mul_succ_eq hp2 hS univ
    (IsCouplingFamily.of_injective h1 hS (hbij.injective.comp Subtype.val_injective)) b
    (fun i ↦ j i) (fun _ _ ↦ hl) W U hW Θ ϖ ρ hϖ hρ hΘ δ c₀ hδ₀ hδ hU T hT).1
  set ν := couplingSourceDegree (fun i : (univ : Finset Φ) ↦ ((i : Φ), b)) (fun _ ↦ p ^ 1)
      (fun i ↦ j i) +
    couplingPartnerDegree (fun i : (univ : Finset Φ) ↦ (pr 1 i, b)) (fun i ↦ j i) with hν
  have hle : ν ≤ L := fun x ↦ by
    rw [hν, couplingDegree_apply_of_bijective hbij p b j x]
    split_ifs with hx
    · obtain ⟨τ, c⟩ := x
      simp only at hx
      subst hx
      exact hfit τ
    · exact Nat.zero_le _
  obtain ⟨η, hη⟩ := exists_add_of_le hle
  have hnm := hn.add (h0 η)
  rw [mul_one, ← hη] at hnm
  refine hnm.mono (Real.toNNReal_le_toNNReal ?_)
  have hp1 : (1 : ℝ) ≤ p := mod_cast (Fact.out : p.Prime).one_lt.le
  refine Real.rpow_le_rpow_of_exponent_le hp1 ?_
  have hsum : ((∑ i : (univ : Finset Φ), j i : ℕ) : ℝ) = ∑ τ, (j τ : ℝ) := by
    rw [Finset.sum_coe_sort univ (fun τ ↦ j τ)]
    push_cast
    rfl
  rw [hsum]
  linarith

/-- **Witnesses on `n + m` copies along a coupling family.** In the setting of
`TauCeti.IsCouplingFamily.hasCoeffNormProductGE_couplingDegree_of_mul_succ_eq`, write `ν'`, `ν''`
for the source and partner degrees of a coupling family with multiplicities `j`, and
`γ = 1 / (p - 1) - ρ`. Suppose `m` further copies of `Θ` have witnesses at every degree `η` of
product at least `p ^ (-(γ |η| - v_p(η!)))`, the rate of
`MvPowerSeries.HasCoeffNormProductGE.rpow_of_rate`, the couplings fit in `L`, and for the
remaining degree `η` (with `ν' + ν'' + η = L`)
`v_p(L!) + γ |L| - |j| - v_p(ν'!) - v_p(ν''!) - v_p(η!) ≤ R`. Then `n + m` copies of `Θ` have
witnesses at `L` of product at least `p ^ (-(R - v_p(L!)))`. The hypothesis
`ρ (p + 1) = 1 / (p - 1)` fixes `ρ` at its value at an inert prime, so the theorem serves inert
primes; a ramified prime has a different `ρ` and is not covered. -/
theorem IsCouplingFamily.hasCoeffNormProductGE_add_of_rate (hp2 : p ≠ 2) {S : Set ℕ}
    (hS : 0 ∉ S) {pr : ℕ → Φ → Φ} {l : ℕ → ℕ → Subring.unitClosedBall K} (s : Finset Φ)
    {e : s → ℕ} (he : IsCouplingFamily S (fun k (i : s) ↦ pr k i) e) (b : B) (j : s → ℕ)
    (hl : ∀ i : s, j i ≠ 0 → IsUnit (l (e i) 0))
    (W U : MvPowerSeries (Φ × B) (Subring.unitClosedBall K)) (hW : IsUnit W)
    (Θ : MvPowerSeries (Φ × B) K) (ϖ : K) (ρ : ℝ) (hϖ : ‖ϖ‖ = (p : ℝ) ^ (-ρ))
    (hρ : ρ * (p + 1) = 1 / (p - 1))
    (hΘ : rescale (fun _ ↦ ϖ) Θ = W.map (Subring.unitClosedBall K).subtype *
      (PowerSeries.exp K).subst ((ϖ ^ (p + 1) / p) •
        (couplingSum p S pr l).map (Subring.unitClosedBall K).subtype))
    {n m : ℕ} (δ : Fin n → K) (c₀ : Fin n) (hδ₀ : ‖δ c₀‖ = 1) (hδ : ∀ c, ‖δ c‖ ≤ 1)
    (hU : ∏ c : Fin n, rescale (fun _ : Φ × B ↦ δ c) (rescale (fun _ ↦ ϖ) Θ) =
      U.map (Subring.unitClosedBall K).subtype)
    (T : Set (MvPowerSeries (Φ × B) K)) (hT : 1 ∈ T)
    (hrate : ∀ η : Φ × B →₀ ℕ, Θ.HasCoeffNormProductGE T m η ((p : ℝ) ^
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
    Θ.HasCoeffNormProductGE T (n + m) L
      ((p : ℝ) ^ (-(R - ∑ x, (multiplicity p (L x).factorial : ℝ)))).toNNReal := by
  have hn := (hasCoeffNormProductGE_couplingDegree_of_mul_succ_eq hp2 hS s he b j hl W U hW Θ ϖ ρ
    hϖ hρ hΘ δ c₀ hδ₀ hδ hU T hT).2
  obtain ⟨η, hη⟩ := exists_add_of_le hfit
  have hnm := hn.add (hrate η)
  rw [← hη, ← Real.toNNReal_mul (by positivity), ← Real.rpow_add
    (mod_cast (Fact.out : p.Prime).pos)] at hnm
  refine hnm.mono (Real.toNNReal_le_toNNReal ?_)
  have hp1 : (1 : ℝ) ≤ p := mod_cast (Fact.out : p.Prime).one_lt.le
  refine Real.rpow_le_rpow_of_exponent_le hp1 ?_
  have hb := hbudget η hη.symm
  have hdeg : (L.degree : ℝ) =
      ((couplingSourceDegree (fun i : s ↦ (i.val, b)) (fun i ↦ p ^ e i) j +
        couplingPartnerDegree (fun i : s ↦ (pr (e i) i, b)) j).degree : ℝ) + η.degree := by
    rw [hη, map_add, Nat.cast_add]
  rw [hdeg] at hb
  linarith

end TauCeti
