/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Coupling.Sharpness
public import TauCeti.RingTheory.MvPowerSeries.CoefficientWitness
public import TauCeti.RingTheory.MvPowerSeries.CopySubst
public import TauCeti.NumberTheory.Padics.Coupling.Degrees
public import Mathlib.NumberTheory.Padics.PadicNumbers
import TauCeti.NumberTheory.Padics.Basic
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Algebra.BigOperators.Field

/-!
# Coefficient witnesses along a coupling family

Let `Θ` be a power series over a normed field `K` whose rescaling has the exponential normal form
`Θ(ϖ z) = W exp(κ Ξ)`, with `W` an integral unit, `1 < ‖κ‖` and `Ξ` the coupling series of
`MvPowerSeries.couplingSum`, and let a product of rescalings `Θ(δ_c ϖ z)` be integral. For a
lowest-exponent coupling family with multiplicities `j`, the sharp coefficient of
`TauCeti.IsCouplingFamily.norm_prod_factorial_mul_norm_coeff_prod_copySubst_couplingSubst`, read
back in one copy of the variables, is a coefficient witness for `Θ` at the source plus partner
degree `ν = ν' + ν''`, of product at least `‖κ‖ ^ |j| / (‖ϖ‖ ^ |ν| ‖ν''!‖)`
(`TauCeti.IsCouplingFamily.hasCoeffNormProductGE_couplingDegree`).

Inside a normed `ℚ_p`-algebra, with `κ = ϖ ^ (p + 1) / p`, `‖ϖ‖ = p ^ (-ρ)` and
`ρ (p + 1) = 1 / (p - 1)` (the inert case), this gives in valuations `val_n(ν) ≤ -|j|` and
`v_p(ν'! ν''!) + val_n(ν) ≤ γ |ν| - |j|` with `γ = 1 / (p - 1) - ρ`
(`TauCeti.IsCouplingFamily.hasCoeffNormProductGE_couplingDegree_of_inert`), and the rate of
`PowerSeries.hasCoeffNormProductGE_of_padic_rescale_coeff` reads `p ^ (-(γ |d| - v_p(d!)))`
(`TauCeti.IsCouplingFamily.hasCoeffNormProductGE_rpow_of_rate`). These are §5.3 of the roadmap
ShortGRH/DivisibilityOfThetaDerivatives, with the theta product of a CM lattice replaced by any
series with the normal form.

Adapted from `New.CMLattice.leastValLE_partnerDegree_of_isCouplingFamily`,
`New.CMLattice.leastValLE_six_of_isCouplingFamily` and the private
`leastValLE_of_norm_coeff_pairExponent_rescale` in `src/New/Derivatives/Sharpness/Couplings.lean`
of https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There `Θ` is the theta product of a CM
lattice over `ℂ_[p]`, the number of copies is six, and least valuations replace the norm
products of `MvPowerSeries.HasCoeffNormProductGE`.
-/

@[expose] public section

open MvPowerSeries Finsupp Finset Function
open scoped NNReal

namespace TauCeti.IsCouplingFamily

variable {K Φ B : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]
  [Fintype Φ] [Fintype B] {p : ℕ} {S : Set ℕ} {pr : ℕ → Φ → Φ}
  {l : ℕ → ℕ → Subring.unitClosedBall K}

/-- The two copies of `couplingPairDegree` add up, in one copy of the variables, to the source
degree plus the partner degree. -/
theorem mapDomain_fst_couplingPairDegree {ι σ : Type*} [Fintype ι] (src dst : ι → σ)
    (q j : ι → ℕ) :
    (couplingPairDegree src dst q j).mapDomain Prod.fst =
      couplingSourceDegree src q j + couplingPartnerDegree dst j := by
  rw [couplingPairDegree_def, mapDomain_add, embDomain_eq_mapDomain, embDomain_eq_mapDomain,
    ← mapDomain_comp, ← mapDomain_comp]
  have h0 : (Prod.fst ∘ (Embedding.sectL σ (0 : Fin 2) : σ → σ × Fin 2)) = id := rfl
  have h1 : (Prod.fst ∘ (Embedding.sectL σ (1 : Fin 2) : σ → σ × Fin 2)) = id := rfl
  rw [h0, h1, mapDomain_id, mapDomain_id]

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
  have gen : ∀ {X f A Y : ℝ}, 0 ≤ A → f * (X * A) = Y → Y / (X * f) ≤ A := by
    intro X f A Y hA h
    rcases eq_or_ne (X * f) 0 with h0 | h0
    · rw [h0, div_zero]; exact hA
    · rw [← h, show f * (X * A) = (X * f) * A by ring, mul_div_cancel_left₀ _ h0]
  have h_le : (‖κ‖ ^ (∑ i : s, j i) / (‖ϖ‖ ^ ν.degree * fac)).toNNReal ≤
      ‖coeff γ (∏ c ∈ univ, copySubst (couplingSubst δ c₀ c) ((fun _ : Fin n ↦ Θ) c))‖₊ := by
    rw [Real.toNNReal_le_iff_le_coe, coe_nnNorm]
    exact gen (norm_nonneg _) h_main
  have hn : (univ : Finset (Fin n)).Nonempty := ⟨c₀, mem_univ _⟩
  obtain ⟨α, hα, hr⟩ := exists_le_prod_nnNorm_coeff_of_le_nnNorm_coeff_prod_copySubst
    (fun _ : Fin n ↦ Θ) hn (couplingSubst δ c₀)
    (fun c _ k ↦ nnNorm_couplingSubst_le_one (by simpa [← NNReal.coe_le_coe] using hδ c)
      (by simp) c₀ k) h_le
  refine hasCoeffNormProductGE_iff.mpr ⟨fun _ ↦ ⟨1, hT⟩, α, by rw [hα, hγν], ?_⟩
  simpa only [one_mul] using hr

/-- The partner degree has total degree `∑ j i`. -/
theorem degree_couplingPartnerDegree {ι σ : Type*} [Fintype ι] (dst : ι → σ) (j : ι → ℕ) :
    (couplingPartnerDegree dst j).degree = ∑ i, j i := by
  simp [couplingPartnerDegree_def, map_sum, Finsupp.degree_single]

/-- The source degree has total degree `∑ j i q i`. -/
theorem degree_couplingSourceDegree {ι σ : Type*} [Fintype ι] (src : ι → σ) (q j : ι → ℕ) :
    (couplingSourceDegree src q j).degree = ∑ i, j i * q i := by
  simp [couplingSourceDegree_def, map_sum, Finsupp.degree_single]

omit [Fintype Φ] [Fintype B] in
/-- If no admissible exponent is `0`, the source degree of a coupling family is at least `p`
times the total multiplicity. -/
theorem mul_sum_le_degree_couplingSourceDegree {S : Set ℕ} (hS : 0 ∉ S) {s : Finset Φ}
    {e : s → ℕ} (he : IsCouplingFamily S (fun k (i : s) ↦ pr k i) e) (b : B) (j : s → ℕ) :
    p * ∑ i : s, j i ≤
      (couplingSourceDegree (fun i : s ↦ (i.val, b)) (fun i ↦ p ^ e i) j).degree := by
  rw [degree_couplingSourceDegree, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.le_self_pow (fun h0 ↦ hS (h0 ▸ he.mem i)) p)

section Inert

variable [Fact p.Prime] [NormedAlgebra ℚ_[p] K] [NormOneClass K]

omit [IsUltrametricDist K] [CharZero K] in
variable (p) in
/-- In a normed `ℚ_p`-algebra with `‖1‖ = 1`, the product of the factorials of the values of a
multidegree on a finite type has norm `p ^ (-∑ v_p(ν x !))`, with `v_p = multiplicity p`. -/
theorem norm_prod_factorial_eq_rpow {X : Type*} [Fintype X] (ν : X →₀ ℕ) :
    ‖ν.prod (fun _ n ↦ (n.factorial : K))‖ =
      (p : ℝ) ^ (-∑ x, (multiplicity p (ν x).factorial : ℝ)) := by
  have hp : (0 : ℝ) < p := mod_cast (Fact.out : p.Prime).pos
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ by simp), norm_prod, ← Finset.sum_neg_distrib,
    Real.rpow_sum_of_pos hp]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [TauCeti.norm_natCast_eq_norm_padic (p := p),
    Padic.norm_natCast_eq_rpow (Nat.factorial_ne_zero _), Nat.padicValNat_def]

omit [Fact p.Prime] in
/-- Legendre's bound `(p - 1) v_p(n!) ≤ n`, summed over a multidegree. -/
theorem sum_multiplicity_factorial_le_degree_div [hp : Fact p.Prime] {X : Type*} [Fintype X]
    (ν : X →₀ ℕ) :
    ∑ x, (multiplicity p (ν x).factorial : ℝ) ≤ (ν.degree : ℝ) / (p - 1) := by
  have hp1 : (0 : ℝ) < p - 1 := by
    have : (1 : ℝ) < p := mod_cast hp.out.one_lt
    linarith
  rw [Finsupp.degree_eq_sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [le_div_iff₀ hp1, mul_comm]
  have h := hp.out.sub_one_mul_multiplicity_factorial (n := ν x)
  have hle : (p - 1) * multiplicity p (ν x).factorial ≤ ν x := h ▸ Nat.sub_le _ _
  have : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.out.one_lt.le, Nat.cast_one]
  rw [← this]
  exact_mod_cast hle

omit [IsUltrametricDist K] [CharZero K] in
/-- If `‖ϖ‖ = p ^ (-ρ)` and `ρ (p + 1) = 1 / (p - 1)`, then
`‖ϖ ^ (p + 1) / p‖ = p ^ (1 - 1 / (p - 1))` in a normed `ℚ_p`-algebra with `‖1‖ = 1`. -/
theorem norm_pow_succ_div_eq_rpow {ϖ : K} {ρ : ℝ} (hϖ : ‖ϖ‖ = (p : ℝ) ^ (-ρ))
    (hρ : ρ * (p + 1) = 1 / (p - 1)) :
    ‖ϖ ^ (p + 1) / (p : K)‖ = (p : ℝ) ^ (1 - 1 / ((p : ℝ) - 1)) := by
  have hp0 : (0 : ℝ) < p := mod_cast (Fact.out : p.Prime).pos
  rw [norm_div, norm_pow, hϖ, TauCeti.norm_natCast_p (p := p), div_inv_eq_mul, ← Real.rpow_natCast,
    ← Real.rpow_mul hp0.le, ← Real.rpow_add_one hp0.ne']
  congr 1
  push_cast
  rw [← hρ]; ring

/-- **Coefficient witnesses along a coupling family at an inert prime.** In the setting of
`hasCoeffNormProductGE_couplingDegree`, inside a normed `ℚ_p`-algebra with `p ≠ 2`, let
`κ = ϖ ^ (p + 1) / p` with `‖ϖ‖ = p ^ (-ρ)` and `ρ (p + 1) = 1 / (p - 1)`. Write `ν'`, `ν''` for
the source and partner degrees, `ν = ν' + ν''` and `|j| = ∑ j i`. Then `n` copies of `Θ` have
coefficients at exponents adding up to `ν` whose norms have product at least `p ^ |j|`, and also
at least `p ^ (-(γ |ν| - |j| - v_p(ν'!) - v_p(ν''!)))` with `γ = 1 / (p - 1) - ρ`: in valuations,
`val_n(ν) ≤ -|j|` and `v_p(ν'! ν''!) + val_n(ν) ≤ γ |ν| - |j|`. -/
theorem hasCoeffNormProductGE_couplingDegree_of_inert (hp2 : p ≠ 2) (hS : 0 ∉ S)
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
          ∑ x, (multiplicity p
            (couplingSourceDegree (fun i : s ↦ (i.val, b)) (fun i ↦ p ^ e i) j x).factorial : ℝ) -
          ∑ x, (multiplicity p
            (couplingPartnerDegree (fun i : s ↦ (pr (e i) i, b)) j x).factorial :
              ℝ)))).toNNReal := by
  set ν' := couplingSourceDegree (fun i : s ↦ (i.val, b)) (fun i ↦ p ^ e i) j with hν'
  set ν'' := couplingPartnerDegree (fun i : s ↦ (pr (e i) i, b)) j with hν''
  set J : ℕ := ∑ i : s, j i with hJ
  have hp1 : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hp3 : (2 : ℝ) < p := mod_cast lt_of_le_of_ne (Fact.out : p.Prime).two_le (Ne.symm hp2)
  set a : ℝ := 1 - 1 / ((p : ℝ) - 1) with ha
  have hκ := norm_pow_succ_div_eq_rpow (K := K) hϖ hρ
  have hκ1 : 1 < ‖ϖ ^ (p + 1) / (p : K)‖ := by
    rw [hκ]
    exact Real.one_lt_rpow hp1 (by rw [sub_pos, div_lt_one (by linarith)]; linarith)
  have h := hasCoeffNormProductGE_couplingDegree (Fact.out : p.Prime).one_lt
    (by rw [TauCeti.norm_natCast_p (p := p)]; exact inv_lt_one_of_one_lt₀ hp1) hS s he b j hl _
    hκ1 W U hW Θ ϖ hΘ δ c₀ hδ₀ hδ hU T hT
  rw [← hν', ← hν'', ← hJ] at h
  set v' : ℝ := ∑ x, (multiplicity p (ν' x).factorial : ℝ)
  set v'' : ℝ := ∑ x, (multiplicity p (ν'' x).factorial : ℝ)
  set N : ℕ := (ν' + ν'').degree with hNdef
  have hN : (N : ℝ) = ν'.degree + J := by
    rw [hNdef, map_add, hν'', degree_couplingPartnerDegree, Nat.cast_add]
  have hpJ : (p : ℝ) * J ≤ ν'.degree := mod_cast mul_sum_le_degree_couplingSourceDegree hS he b j
  have hρ0 : 0 < ρ := by
    have h1 : 0 < ρ * (p + 1) := by rw [hρ]; exact one_div_pos.2 (by linarith)
    exact (pos_iff_pos_of_mul_pos h1).2 (by linarith)
  have hρN : 1 / ((p : ℝ) - 1) * J ≤ ρ * N := by
    rw [← hρ, hN, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hρ0.le
  have hR : ‖ϖ ^ (p + 1) / (p : K)‖ ^ J / (‖ϖ‖ ^ N * ‖ν''.prod (fun _ n ↦ (n.factorial : K))‖) =
      (p : ℝ) ^ (a * J + ρ * N + v'') := by
    rw [hκ, hϖ, norm_prod_factorial_eq_rpow p ν'', ← Real.rpow_natCast, ← Real.rpow_mul hp0.le,
      ← Real.rpow_natCast, ← Real.rpow_mul hp0.le, ← Real.rpow_add hp0, ← Real.rpow_sub hp0]
    congr 1
    ring
  have hv'' : 0 ≤ v'' := by positivity
  have hleg : v' ≤ (ν'.degree : ℝ) / (p - 1) := sum_multiplicity_factorial_le_degree_div ν'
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

omit [IsUltrametricDist K] [CharZero K] in
/-- **The rate of §5.2 in powers of `p`.** If `‖ϖ‖ = p ^ (-ρ)`, a witness of product at least
`(p ^ (-1 / (p - 1)) / ‖ϖ‖) ^ |d| / ‖d!‖` (the bound of
`PowerSeries.hasCoeffNormProductGE_of_padic_rescale_coeff`) is a witness of product at least
`p ^ (-((1 / (p - 1) - ρ) |d| - v_p(d!)))`. -/
theorem hasCoeffNormProductGE_rpow_of_rate {σ : Type*} [Fintype σ] {Θ : MvPowerSeries σ K}
    {T : Set (MvPowerSeries σ K)} {n : ℕ} {d : σ →₀ ℕ} {ϖ : K} {ρ : ℝ}
    (hϖ : ‖ϖ‖ = (p : ℝ) ^ (-ρ))
    (h : Θ.HasCoeffNormProductGE T n d ((((p : ℝ) ^ (-1 / ((p : ℝ) - 1)) / ‖ϖ‖) ^ d.degree /
      ‖d.prod fun _ k ↦ (k.factorial : K)‖).toNNReal)) :
    Θ.HasCoeffNormProductGE T n d ((p : ℝ) ^
      (-((1 / (p - 1) - ρ) * d.degree - ∑ x, (multiplicity p (d x).factorial : ℝ)))).toNNReal := by
  have hp0 : (0 : ℝ) < p := mod_cast (Fact.out : p.Prime).pos
  convert h using 2
  rw [hϖ, norm_prod_factorial_eq_rpow p d, ← Real.rpow_sub hp0, ← Real.rpow_natCast,
    ← Real.rpow_mul hp0.le, ← Real.rpow_sub hp0]
  congr 1
  ring

end Inert

end TauCeti.IsCouplingFamily
