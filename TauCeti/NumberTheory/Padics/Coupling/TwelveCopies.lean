/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Coupling.Witness
import TauCeti.Data.Finsupp.Order

/-!
# Witnesses on two groups of copies along couplings

Let `p ≠ 2` and let `Θ` be a power series over a normed `ℚ_p`-algebra whose rescaling has the
exponential normal form `Θ(ϖ z) = W exp(ϖ ^ (p + 1) / p Ξ)` with `‖ϖ‖ = p ^ (-ρ)` and
`ρ (p + 1) = 1 / (p - 1)`. The coupling witnesses of
`TauCeti.IsCouplingFamily.hasCoeffNormProductGE_couplingDegree_of_mul_succ_eq`
on `n` copies of `Θ` combine with witnesses on `m` further copies into witnesses at a degree `L` on
`n + m` copies of product at least `p ^ (-(R - v_p(L!)))`, which gives `v_p(L!) + val_(n+m)(L) ≤ R`
in the least valuations `val_(n+m)` defined in the docstring of
`TauCeti.NumberTheory.Padics.Coupling.Witness`, whenever an arithmetic bound on `R` holds. Here
`v_p(L!)` is `multiplicity p (L.prod fun _ k ↦ k !)`.
* `TauCeti.hasCoeffNormProductGE_add_of_bijective`: every place `τ` is coupled with exponent one
  to `pr 1 τ`, a bijection, and the further copies have a witness of norm at least one in the
  degree left over by the couplings. The arithmetic bound has the form of the output of
  `TauCeti.OneSidedBound.large_prime_coupling_budget_of_near_weights`.
* `TauCeti.IsCouplingFamily.hasCoeffNormProductGE_add_of_rate`: the couplings follow any coupling
  family, and the further copies have a witness at the rate of
  `MvPowerSeries.HasCoeffNormProductGE.rpow_of_rate` in the degree left over by the couplings.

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

public section

open MvPowerSeries Finsupp Finset Function
open scoped NNReal

namespace TauCeti

variable {K Φ B : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]
  [Fintype Φ] [Fintype B] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]

/-- **Witnesses on `n + m` copies from bijective couplings of exponent one.** Inside a normed
`ℚ_p`-algebra with `p ≠ 2`, let `S` be a set of exponents containing `1` but not `0`, and let
`Θ(ϖ z) = W exp(ϖ ^ (p + 1) / p Ξ)` with `W` an integral unit, `Ξ` the coupling series over `S`
with `l 1 0` a unit, `‖ϖ‖ = p ^ (-ρ)` and `ρ (p + 1) = 1 / (p - 1)`. Let the product of `n`
rescalings `Θ(δ_c ϖ z)`, with `‖δ c‖ ≤ 1` and `‖δ c₀‖ = 1`, be integral. Fix a set `T` of
multipliers containing `1`, used for both groups of copies. Couple every place `τ` with `pr 1 τ`,
a bijection, `j τ` times, let the couplings fit in the degree `L` at the slice `b`, and let `m`
copies of `Θ` have a witness of norm at least one in the degree they leave over. If
`v_p(L!) - ∑_τ j τ ≤ R`, then `n + m` copies of `Θ` have witnesses at `L` of product at least
`p ^ (-(R - v_p(L!)))`, which gives `v_p(L!) + val_(n+m)(L) ≤ R` in the least valuations of the
module docstring. -/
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
    (T : Set (MvPowerSeries (Φ × B) K)) (hT : 1 ∈ T) (b : B) (j : Φ → ℕ) (L : Φ × B →₀ ℕ)
    (hfit : ∀ τ, p * j τ + j ((Equiv.ofBijective _ hbij).symm τ) ≤ L (τ, b))
    (h0 : ∀ η, ∑ τ, single (τ, b) (p * j τ + j ((Equiv.ofBijective _ hbij).symm τ)) + η = L →
      Θ.HasCoeffNormProductGE T m η 1) {R : ℝ}
    (hbudget : multiplicity p (L.prod fun _ k ↦ k.factorial) - ∑ τ, (j τ : ℝ) ≤ R) :
    Θ.HasCoeffNormProductGE T (n + m) L
      ((p : ℝ) ^ (-(R - multiplicity p (L.prod fun _ k ↦ k.factorial)))).toNNReal := by
  classical
  have hn := (IsCouplingFamily.hasCoeffNormProductGE_couplingDegree_of_mul_succ_eq hp2 hS univ
    (IsCouplingFamily.of_injective ⟨h1, fun k hk ↦ Nat.one_le_iff_ne_zero.2 fun h ↦ hS (h ▸ hk)⟩
      (hbij.injective.comp Subtype.val_injective)) b
    (fun i ↦ j i) (fun _ _ ↦ hl) W U hW Θ ϖ ρ hϖ hρ hΘ δ c₀ hδ₀ hδ hU T hT).1
  set ν := couplingSourceDegree (fun i : (univ : Finset Φ) ↦ ((i : Φ), b)) (fun _ ↦ p ^ 1)
      (fun i ↦ j i) +
    couplingPartnerDegree (fun i : (univ : Finset Φ) ↦ (pr 1 i, b)) (fun i ↦ j i) with hν
  set e := Equiv.ofBijective _ hbij
  have hνe : ν = ∑ τ, single (τ, b) (p * j τ + j (e.symm τ)) := calc
    ν = ∑ τ, single (τ, b) (p * j τ) + ∑ τ, single (pr 1 τ, b) (j τ) := by
        rw [hν, couplingSourceDegree_add_couplingPartnerDegree, Finset.sum_add_distrib,
          Finset.sum_coe_sort univ (fun τ ↦ single (τ, b) (p ^ 1 * j τ)),
          Finset.sum_coe_sort univ (fun τ ↦ single (pr 1 τ, b) (j τ)), pow_one]
    _ = ∑ τ, single (τ, b) (p * j τ) + ∑ τ, single (τ, b) (j (e.symm τ)) := by
        rw [← e.sum_comp (fun τ ↦ single (τ, b) (j (e.symm τ)))]
        simp [e]
    _ = ∑ τ, single (τ, b) (p * j τ + j (e.symm τ)) := by
        rw [← Finset.sum_add_distrib]
        simp only [Finsupp.single_add]
  have hle : ν ≤ L := hνe ▸ (sum_single_le_iff_of_injective (e := fun τ ↦ (τ, b))
    (Embedding.sectL Φ b).injective _ zero_le).2 hfit
  obtain ⟨η, hη⟩ := exists_add_of_le hle
  have hnm := hn.add (h0 η (hνe ▸ hη.symm))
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
`γ = 1 / (p - 1) - ρ`. Suppose the couplings fit in `L`, and for the remaining degree `η` (with
`ν' + ν'' + η = L`) `m` further copies of `Θ` have a witness at `η` of product at least
`p ^ (-(γ |η| - v_p(η!)))`, the rate of `MvPowerSeries.HasCoeffNormProductGE.rpow_of_rate`, and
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
    (T : Set (MvPowerSeries (Φ × B) K)) (hT : 1 ∈ T) (L : Φ × B →₀ ℕ)
    (hfit : couplingSourceDegree (fun i : s ↦ (i.val, b)) (fun i ↦ p ^ e i) j +
      couplingPartnerDegree (fun i : s ↦ (pr (e i) i, b)) j ≤ L)
    (hrate : ∀ η : Φ × B →₀ ℕ,
      couplingSourceDegree (fun i : s ↦ (i.val, b)) (fun i ↦ p ^ e i) j +
        couplingPartnerDegree (fun i : s ↦ (pr (e i) i, b)) j + η = L →
      Θ.HasCoeffNormProductGE T m η ((p : ℝ) ^ (-((1 / (p - 1) - ρ) * η.degree -
        multiplicity p (η.prod fun _ k ↦ k.factorial)))).toNNReal) {R : ℝ}
    (hbudget : ∀ η : Φ × B →₀ ℕ,
      couplingSourceDegree (fun i : s ↦ (i.val, b)) (fun i ↦ p ^ e i) j +
        couplingPartnerDegree (fun i : s ↦ (pr (e i) i, b)) j + η = L →
      (multiplicity p (L.prod fun _ k ↦ k.factorial) : ℝ) + (1 / (p - 1) - ρ) * L.degree -
        ((∑ i : s, j i : ℕ) : ℝ) -
        multiplicity p ((couplingSourceDegree (fun i : s ↦ (i.val, b)) (fun i ↦ p ^ e i) j).prod
          fun _ k ↦ k.factorial) -
        multiplicity p ((couplingPartnerDegree (fun i : s ↦ (pr (e i) i, b)) j).prod
          fun _ k ↦ k.factorial) -
        multiplicity p (η.prod fun _ k ↦ k.factorial) ≤ R) :
    Θ.HasCoeffNormProductGE T (n + m) L
      ((p : ℝ) ^ (-(R - multiplicity p (L.prod fun _ k ↦ k.factorial)))).toNNReal := by
  have hn := (hasCoeffNormProductGE_couplingDegree_of_mul_succ_eq hp2 hS s he b j hl W U hW Θ ϖ ρ
    hϖ hρ hΘ δ c₀ hδ₀ hδ hU T hT).2
  obtain ⟨η, hη⟩ := exists_add_of_le hfit
  have hnm := hn.add (hrate η hη.symm)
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
