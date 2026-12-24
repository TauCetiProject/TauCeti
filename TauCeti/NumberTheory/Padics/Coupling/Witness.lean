/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Coupling.Sharpness
public import TauCeti.RingTheory.MvPowerSeries.CoefficientWitness
import TauCeti.NumberTheory.Padics.Basic
import TauCeti.NumberTheory.Padics.Coupling.Scale
import TauCeti.NumberTheory.Padics.Factorial

/-!
# Coefficient witnesses along a coupling family

Let `Θ` be a power series over a normed field `K` whose rescaling has the exponential normal form
`Θ(ϖ z) = W exp(κ Ξ)`, with `W` an integral unit, `1 < ‖κ‖` and `Ξ` the coupling series of
`MvPowerSeries.couplingSum`, and let a product of rescalings `Θ(δ_c ϖ z)`, with `‖δ_c‖ ≤ 1` and
`‖δ_c₀‖ = 1` for some `c₀`, be integral. For a lowest-exponent coupling family with
multiplicities `j` and unit coefficients `l (e i) 0` of `Ξ` at the positive multiplicities, the
sharp coefficient of
`TauCeti.IsCouplingFamily.norm_prod_factorial_mul_norm_coeff_prod_copySubst_couplingSubst`, read
back in one copy of the variables, is a coefficient witness for `Θ` at the source plus partner
degree `ν = ν' + ν''`, of product at least `‖κ‖ ^ |j| / (‖ϖ‖ ^ |ν| ‖ν''!‖)`
(`TauCeti.IsCouplingFamily.hasCoeffNormProductGE_couplingDegree`).

Inside a normed `ℚ_p`-algebra with `p ≠ 2`, with `κ = ϖ ^ (p + 1) / p`, `‖ϖ‖ = p ^ (-ρ)` and
`ρ (p + 1) = 1 / (p - 1)` (the value of `ρ` at an inert prime), this gives in valuations
`val_n(ν) ≤ -|j|` and `v_p(ν'! ν''!) + val_n(ν) ≤ γ |ν| - |j|` with `γ = 1 / (p - 1) - ρ`
(`TauCeti.IsCouplingFamily.hasCoeffNormProductGE_couplingDegree_of_mul_succ_eq`).

Here `v_p(ν!)` is `multiplicity p (ν.prod fun _ k ↦ k !)`, and `val_n(ν)` is the least valuation
of `n` copies at `ν`: the infimum of the `c` such that `n` copies have a coefficient witness at
`ν` (`MvPowerSeries.HasCoeffNormProductGE T n ν`) of product at least `p ^ (-c)`. So a witness of
product at least `p ^ (-c)` gives `val_n(ν) ≤ c`, and the theorems state these witnesses.

Adapted from `New.CMLattice.leastValLE_partnerDegree_of_isCouplingFamily`,
`New.CMLattice.leastValLE_six_of_isCouplingFamily` and the private
`leastValLE_of_norm_coeff_pairExponent_rescale` in `src/New/Derivatives/Sharpness/Couplings.lean`
of https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There `Θ` is the theta product of a CM
lattice over `ℂ_[p]`, the number of copies is six, and least valuations replace the norm
products of `MvPowerSeries.HasCoeffNormProductGE`.
-/

public section

open MvPowerSeries Finsupp Finset Function
open scoped NNReal

namespace TauCeti.IsCouplingFamily

variable {K Φ B : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]
  [Fintype Φ] [Fintype B] {p : ℕ} {S : Set ℕ} {pr : ℕ → Φ → Φ}
  {l : ℕ → ℕ → Subring.unitClosedBall K}

/-- **A coefficient witness along a coupling family.** Suppose `1 < p`, `‖(p : K)‖ < 1` and all
admissible exponents are positive, and let `e` be a lowest-exponent family on `s` with
multiplicities `j`. Let `Θ(ϖ z) = W exp(κ Ξ)` with an integral unit `W`, `1 < ‖κ‖`, unit
coefficients `l (e i) 0` at positive multiplicities and `Ξ` the coupling series, and let the
product of the rescalings `Θ(δ_c ϖ z)`, `c < n`, be integral, with `‖δ c‖ ≤ 1` and `‖δ c₀‖ = 1`.
Then for any set of multipliers containing `1`, `n` copies of `Θ` have coefficients at
exponents adding up to `ν = ν' + ν''` whose norms have product at least
`‖κ‖ ^ |j| / (‖ϖ‖ ^ |ν| ‖ν''!‖)`, where `ν'` and `ν''` are the source and partner degrees. -/
theorem hasCoeffNormProductGE_couplingDegree (hp : 1 < p) (hpK : ‖(p : K)‖ < 1) (hS : 0 ∉ S)
    (s : Finset Φ) {e : s → ℕ} (he : IsCouplingFamily S (fun k (i : s) ↦ pr k i) e) (b : B)
    (j : s → ℕ) (hl : ∀ i : s, j i ≠ 0 → IsUnit (l (e i) 0)) (κ : K) (hκ : 1 < ‖κ‖)
    (W U : MvPowerSeries (Φ × B) (Subring.unitClosedBall K)) (hW : IsUnit W)
    (Θ : MvPowerSeries (Φ × B) K) (ϖ : K)
    (hΘ : rescale (fun _ ↦ ϖ) Θ = W.map (Subring.unitClosedBall K).subtype *
      (PowerSeries.exp K).subst (κ • (couplingSum p S pr l).map (Subring.unitClosedBall K).subtype))
    {n : ℕ} (δ : Fin n → K) (c₀ : Fin n) (hδ₀ : ‖δ c₀‖ = 1) (hδ : ∀ c, ‖δ c‖ ≤ 1)
    (hU : ∏ c : Fin n, rescale (fun _ : Φ × B ↦ δ c) (rescale (fun _ ↦ ϖ) Θ) =
      U.map (Subring.unitClosedBall K).subtype)
    (T : Set (MvPowerSeries (Φ × B) K)) (hT : 1 ∈ T) :
    Θ.HasCoeffNormProductGE T n
      (couplingSourceDegree (fun i : s ↦ (i.val, b)) (fun i ↦ p ^ e i) j +
        couplingPartnerDegree (fun i : s ↦ (pr (e i) i, b)) j)
      (‖κ‖ ^ (∑ i : s, j i) /
        (‖ϖ‖ ^ (couplingSourceDegree (fun i : s ↦ (i.val, b)) (fun i ↦ p ^ e i) j +
            couplingPartnerDegree (fun i : s ↦ (pr (e i) i, b)) j).degree *
          ‖(couplingPartnerDegree (fun i : s ↦ (pr (e i) i, b)) j).prod
            (fun _ n ↦ (n.factorial : K))‖)).toNNReal := by
  classical
  set γ := couplingPairDegree (fun i : s ↦ (i.val, b)) (fun i ↦ (pr (e i) i, b))
    (fun i ↦ p ^ e i) j with hγ
  set ν := couplingSourceDegree (fun i : s ↦ (i.val, b)) (fun i ↦ p ^ e i) j +
    couplingPartnerDegree (fun i : s ↦ (pr (e i) i, b)) j
  set fac := ‖(couplingPartnerDegree (fun i : s ↦ (pr (e i) i, b)) j).prod
    (fun _ n ↦ (n.factorial : K))‖
  have hγν : γ.mapDomain Prod.fst = ν := mapDomain_fst_couplingPairDegree _ _ _ _
  have hdeg : γ.degree = ν.degree := by rw [← hγν, degree_mapDomain]
  have h_main := he.norm_prod_factorial_mul_norm_coeff_prod_copySubst_couplingSubst hp hpK hS s b
    j hl κ hκ W U hW _ hΘ δ c₀ hδ₀ hU
  rw [← hγ, coeff_prod_copySubst_rescale univ (couplingSubst δ c₀) (fun _ ↦ Θ) ϖ γ, norm_mul,
    norm_pow, hdeg] at h_main
  have h_le : (‖κ‖ ^ (∑ i : s, j i) / (‖ϖ‖ ^ ν.degree * fac)).toNNReal ≤
      ‖coeff γ (∏ c ∈ univ, copySubst (couplingSubst δ c₀ c) ((fun _ : Fin n ↦ Θ) c))‖₊ := by
    rw [Real.toNNReal_le_iff_le_coe, coe_nnNorm]
    exact div_le_of_le_mul₀ (by positivity) (norm_nonneg _)
      (le_of_eq (by rw [← h_main]; simp only [fac]; ring))
  have hn : (univ : Finset (Fin n)).Nonempty := ⟨c₀, mem_univ _⟩
  obtain ⟨α, hα, hr⟩ := exists_le_prod_nnNorm_coeff_of_le_nnNorm_coeff_prod_copySubst
    (fun _ : Fin n ↦ Θ) hn (couplingSubst δ c₀)
    (fun c _ k ↦ nnNorm_couplingSubst_le_one (by simpa [← NNReal.coe_le_coe] using hδ c)
      (by simp) c₀ k) h_le
  refine hasCoeffNormProductGE_iff.mpr ⟨fun _ ↦ ⟨1, hT⟩, α, by rw [hα, hγν], ?_⟩
  simpa only [one_mul] using hr

section Inert

variable [Fact p.Prime] [NormedAlgebra ℚ_[p] K]

/-- **Coefficient witnesses along a coupling family, in powers of `p`.** In the setting of
`hasCoeffNormProductGE_couplingDegree`, inside a normed `ℚ_p`-algebra with `p ≠ 2`, let
`κ = ϖ ^ (p + 1) / p` with `‖ϖ‖ = p ^ (-ρ)` and `ρ (p + 1) = 1 / (p - 1)` (the value of `ρ` at an
inert prime). Write `ν'`, `ν''` for
the source and partner degrees, `ν = ν' + ν''` and `|j| = ∑ j i`. Then `n` copies of `Θ` have
coefficients at exponents adding up to `ν` whose norms have product at least `p ^ |j|`, and also
at least `p ^ (-(γ |ν| - |j| - v_p(ν'!) - v_p(ν''!)))` with `γ = 1 / (p - 1) - ρ`: in the
valuations `val_n` of the module docstring, `val_n(ν) ≤ -|j|` and
`v_p(ν'! ν''!) + val_n(ν) ≤ γ |ν| - |j|`. -/
theorem hasCoeffNormProductGE_couplingDegree_of_mul_succ_eq (hp2 : p ≠ 2) (hS : 0 ∉ S)
    (s : Finset Φ) {e : s → ℕ} (he : IsCouplingFamily S (fun k (i : s) ↦ pr k i) e) (b : B)
    (j : s → ℕ) (hl : ∀ i : s, j i ≠ 0 → IsUnit (l (e i) 0))
    (W U : MvPowerSeries (Φ × B) (Subring.unitClosedBall K)) (hW : IsUnit W)
    (Θ : MvPowerSeries (Φ × B) K) (ϖ : K) (ρ : ℝ) (hϖ : ‖ϖ‖ = (p : ℝ) ^ (-ρ))
    (hρ : ρ * (p + 1) = 1 / (p - 1))
    (hΘ : rescale (fun _ ↦ ϖ) Θ = W.map (Subring.unitClosedBall K).subtype *
      (PowerSeries.exp K).subst ((ϖ ^ (p + 1) / p) •
        (couplingSum p S pr l).map (Subring.unitClosedBall K).subtype))
    {n : ℕ} (δ : Fin n → K) (c₀ : Fin n) (hδ₀ : ‖δ c₀‖ = 1) (hδ : ∀ c, ‖δ c‖ ≤ 1)
    (hU : ∏ c : Fin n, rescale (fun _ : Φ × B ↦ δ c) (rescale (fun _ ↦ ϖ) Θ) =
      U.map (Subring.unitClosedBall K).subtype)
    (T : Set (MvPowerSeries (Φ × B) K)) (hT : 1 ∈ T) :
    Θ.HasCoeffNormProductGE T n
        (couplingSourceDegree (fun i : s ↦ (i.val, b)) (fun i ↦ p ^ e i) j +
          couplingPartnerDegree (fun i : s ↦ (pr (e i) i, b)) j)
        ((p : ℝ) ^ ((∑ i : s, j i : ℕ) : ℝ)).toNNReal ∧
      Θ.HasCoeffNormProductGE T n
        (couplingSourceDegree (fun i : s ↦ (i.val, b)) (fun i ↦ p ^ e i) j +
          couplingPartnerDegree (fun i : s ↦ (pr (e i) i, b)) j)
        ((p : ℝ) ^ (-((1 / (p - 1) - ρ) *
            ((couplingSourceDegree (fun i : s ↦ (i.val, b)) (fun i ↦ p ^ e i) j +
              couplingPartnerDegree (fun i : s ↦ (pr (e i) i, b)) j).degree : ℝ) -
          ((∑ i : s, j i : ℕ) : ℝ) -
          multiplicity p ((couplingSourceDegree (fun i : s ↦ (i.val, b)) (fun i ↦ p ^ e i) j).prod
            fun _ k ↦ k.factorial) -
          multiplicity p ((couplingPartnerDegree (fun i : s ↦ (pr (e i) i, b)) j).prod
            fun _ k ↦ k.factorial)))).toNNReal := by
  set ν' := couplingSourceDegree (fun i : s ↦ (i.val, b)) (fun i ↦ p ^ e i) j with hν'
  set ν'' := couplingPartnerDegree (fun i : s ↦ (pr (e i) i, b)) j with hν''
  set J : ℕ := ∑ i : s, j i with hJ
  have hp1 : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hp3 : (2 : ℝ) < p := mod_cast lt_of_le_of_ne (Fact.out : p.Prime).two_le (Ne.symm hp2)
  set a : ℝ := 1 - 1 / ((p : ℝ) - 1) with ha
  have hκ : ‖ϖ ^ (p + 1) / (p : K)‖ = (p : ℝ) ^ (1 - 1 / ((p : ℝ) - 1)) := by
    rw [← mul_one (ϖ ^ (p + 1) / (p : K)),
      TauCeti.norm_pow_succ_div_mul_eq_rpow (π := (1 : K)) (v := 0) hϖ (by simp), ← hρ]
    congr 1
    ring
  have hκ1 : 1 < ‖ϖ ^ (p + 1) / (p : K)‖ := by
    rw [hκ]
    exact Real.one_lt_rpow hp1 (by rw [sub_pos, div_lt_one (by linarith)]; linarith)
  have h := hasCoeffNormProductGE_couplingDegree (Fact.out : p.Prime).one_lt
    (by rw [TauCeti.norm_natCast_p (p := p)]; exact inv_lt_one_of_one_lt₀ hp1) hS s he b j hl _
    hκ1 W U hW Θ ϖ hΘ δ c₀ hδ₀ hδ hU T hT
  rw [← hν', ← hν'', ← hJ] at h
  set v' : ℝ := (multiplicity p (ν'.prod fun _ k ↦ k.factorial) : ℝ)
  set v'' : ℝ := (multiplicity p (ν''.prod fun _ k ↦ k.factorial) : ℝ)
  set N : ℕ := (ν' + ν'').degree with hNdef
  have hN : (N : ℝ) = ν'.degree + J := by
    rw [hNdef, map_add, hν'', degree_couplingPartnerDegree, Nat.cast_add]
  have hpJ : (p : ℝ) * J ≤ ν'.degree := mod_cast
    TauCeti.mul_sum_le_degree_couplingSourceDegree _ (fun i h0 ↦ hS (h0 ▸ he.mem i)) j
  have hρ0 : 0 < ρ := by nlinarith [one_div_pos.2 (sub_pos.2 hp1)]
  have hρN : 1 / ((p : ℝ) - 1) * J ≤ ρ * N := by
    rw [← hρ, hN, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hρ0.le
  have hR : ‖ϖ ^ (p + 1) / (p : K)‖ ^ J / (‖ϖ‖ ^ N * ‖ν''.prod (fun _ n ↦ (n.factorial : K))‖) =
      (p : ℝ) ^ (a * J + ρ * N + v'') := by
    rw [hκ, hϖ, TauCeti.norm_prod_factorial_eq_rpow p ν'', ← Real.rpow_mul_natCast hp0.le _ J,
      ← Real.rpow_mul_natCast hp0.le _ N, ← Real.rpow_add hp0, ← Real.rpow_sub hp0]
    congr 1
    ring
  have hv'' : 0 ≤ v'' := by positivity
  have hleg : v' ≤ (ν'.degree : ℝ) / (p - 1) := multiplicity_prod_factorial_le_degree_div p ν'
  rw [div_eq_mul_one_div, mul_comm] at hleg
  refine ⟨h.mono (Real.toNNReal_le_toNNReal ?_), h.mono (Real.toNNReal_le_toNNReal ?_)⟩
  · rw [hR]
    refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
    rw [ha]
    nlinarith
  · rw [hR]
    refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
    rw [ha, hN]
    nlinarith

end Inert

end TauCeti.IsCouplingFamily
