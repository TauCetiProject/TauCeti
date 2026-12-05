/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.AveragedTaylor
public import TauCeti.MeasureTheory.Integral.RieszPotential.Bounded
import TauCeti.Analysis.Calculus.BumpFunction.Normed
import TauCeti.Analysis.Sobolev.PolynomialApproximation.Remainder
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.ContinuousRepresentative.Basic

/-!
# Continuous representatives of `W^{k,p}` functions on domains star-shaped with respect to a ball

Let `Ω ⊆ ℝⁿ` be a bounded open set that is star-shaped with respect to every point of a ball of
radius `ρ > 0`, with chunkiness `diam Ω / ρ ≤ γ`, and let `k p > n`, or `p = 1` and `k ≥ n`
(`1 ≤ p ≤ ∞`, with `n / p = 0` at `p = ∞`). Following Brenner and Scott, this file proves that
every `u ∈ W^{k,p}(Ω)` agrees almost everywhere on `Ω` with a function that is continuous on `Ω`
and satisfies
`sup_Ω |u| ≤ C ∑_{j ≤ k} (diam Ω)^{j - n/p} |u|_{j,p}`,
where `|u|_{j,p}` is the Sobolev seminorm `TauCeti.Wkp.seminorm` and `C` depends only on `n`, `k`,
`p`, `γ` and the Haar measure, not on `Ω`, `ρ` or `u`. The constant is explicit for `n ≥ 1` and
`p < ∞`.

For a representative `f` of `u ∈ W^{m+1,p}(Ω)` that is `C^{m+1}` on `Ω`, the value `f x` splits
into the averaged Taylor polynomial `Q^m u (x)`, taken with respect to the normalized bump of the
ball, and the remainder `f x - Q^m u (x)`:

* the polynomial part is bounded by the seminorms of order at most `m`
  (`TauCeti.Wkp.norm_averagedTaylorPolynomialLp_value_apply_le`);
* the remainder is dominated by the Riesz potential of order `m + 1` of the top derivative
  (`TauCeti.eNorm_sub_averagedTaylorPolynomialLp_le_rieszPotential`), which the pointwise
  Riesz potential bound (`TauCeti.rieszPotential_restrict_natCast_le_of_mem_closure`) controls by
  `(diam Ω)^{m+1-n/p} |u|_{m+1,p}` exactly when `(m + 1) p > n`, or `p = 1` and `m + 1 ≥ n`.

For `p < ∞` the bound passes to every Sobolev function by Meyers–Serrin density, the
representatives of an approximating sequence converging uniformly on `Ω`
(`TauCeti.Wkp.exists_continuousOn_ae_eq_of_forall_contDiffOn_abs_le`). For `p = ∞` smooth
functions are not dense, and the finite exponent `r = n + 1` is used instead: lowering the exponent
from `∞` to `r` multiplies each diameter-weighted seminorm `(diam Ω)^{j - n/p} |u|_{j,p}` by at
most `μ(B₁)^{1/r}` (`TauCeti.Wkp.diam_rpow_mul_seminorm_ofExponentLEL_le`). In dimension zero,
`Ω` is empty or a point of positive mass.

## Main results

* `TauCeti.Wkp.norm_sub_averagedTaylorPolynomialLp_ballBump_le_of_contDiffOn`: the pointwise bound
  for the averaged Taylor remainder of a representative that is `C^{m+1}` on `Ω`.
* `TauCeti.Wkp.abs_le_sum_seminorm_of_contDiffOn`: the pointwise bound for such a representative.
* `TauCeti.Wkp.exists_continuousOn_ae_eq_abs_le_sum_seminorm`: for `n ≥ 1` and `p < ∞`, every
  `u ∈ W^{m+1,p}(Ω)` has a continuous representative with the same explicit bound.
* `TauCeti.Wkp.exists_continuous_representative`: the embedding `W^{k,p}(Ω) ⊆ C⁰(Ω)` with a
  constant depending only on `n, k, p, γ` and the measure, for all `1 ≤ p ≤ ∞` and all `n`.

## References

* S. C. Brenner, L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Proposition 4.2.8 and Lemmas 4.3.1 and 4.3.4.
-/

public section

noncomputable section

namespace TauCeti.Wkp

open _root_.MeasureTheory Set Metric TopologicalSpace
open scoped ENNReal Nat

variable {ι : Type*} [Fintype ι]

section Bounds

variable {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
  {Ω : Opens (EuclideanSpace ℝ ι)} {p : ℝ≥0∞} [Fact (1 ≤ p)] {x₀ : EuclideanSpace ℝ ι} {ρ γ : ℝ}

/-- **Pointwise bound for the averaged Taylor remainder.** Let `Ω ⊆ ℝⁿ`, `n ≥ 1`, be bounded and
open, star-shaped with respect to every point of the ball of radius `ρ > 0` about `x₀`, with
`diam Ω ≤ γ ρ`, and let `(m + 1) p > n`, or `p = 1` and `m + 1 ≥ n`. If `u ∈ W^{m+1,p}(Ω)` has a
representative `f` that is `C^{m+1}` on `Ω`, then at every `x ∈ Ω` the difference between `f x`
and the averaged Taylor polynomial of degree `m` of `u` with respect to the normalized bump of the
ball is at most
`4ⁿ / |B₁| * (γⁿ * rieszDiamConst μ (m + 1) p ∞ / n) * (diam Ω)^{m+1-n/p} * |u|_{m+1,p}`. -/
theorem norm_sub_averagedTaylorPolynomialLp_ballBump_le_of_contDiffOn [Nonempty ι]
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι))) (hρ : 0 < ρ)
    (hstar : ∀ y ∈ ball x₀ ρ, StarConvex ℝ y (Ω : Set (EuclideanSpace ℝ ι)))
    (hdiam : diam (Ω : Set (EuclideanSpace ℝ ι)) ≤ γ * ρ) {m : ℕ}
    (hkp : (Fintype.card ι : ℝ≥0∞) < (m + 1 : ℕ) * p ∨ (p = 1 ∧ Fintype.card ι ≤ m + 1))
    (u : Wkp μ Ω p (m + 1)) {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiffOn ℝ (m + 1) f Ω)
    (hu : (value (m + 1) u : EuclideanSpace ℝ ι → ℝ) =ᵐ[μ.restrict Ω] f)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ Ω) :
    ‖f x - (averagedTaylorPolynomialLp (μ.restrict Ω) p m ((ballBump x₀ hρ).normed μ)
      ((ballBump x₀ hρ).contDiff_normed) ((ballBump x₀ hρ).hasCompactSupport_normed)
      (value (m + 1) u) : EuclideanSpace ℝ ι → ℝ) x‖ ≤
      4 ^ Fintype.card ι / μ.real (ball 0 1) *
        (γ ^ Fintype.card ι * rieszDiamConst μ (m + 1 : ℕ) p ∞ / Fintype.card ι) *
        diam (Ω : Set (EuclideanSpace ℝ ι)) ^ ((m + 1 : ℕ) - Fintype.card ι / p.toReal) *
        seminorm (m + 1) (m + 1) le_rfl u := by
  set M : ℝ := 4 ^ Fintype.card ι / μ.real (ball 0 1) * ρ ^ (-(Fintype.card ι : ℝ))
  have hM : ∀ y, ‖(ballBump x₀ hρ).normed μ y‖ ≤ M := fun y => by
    simpa only [M, finrank_euclideanSpace, μ.addHaar_real_closedBall_eq_addHaar_real_ball]
      using norm_normed_ballBump_le μ x₀ hρ y
  have hmem := memLp_iteratedFDeriv_of_contDiffOn (m + 1) u hf hu (m + 1) le_rfl
  have hR := rieszPotential_restrict_natCast_le_of_mem_closure (μ := μ) hb (subset_closure hx)
    (Fact.out : 1 ≤ p) (by simpa only [finrank_euclideanSpace] using hkp)
    (iteratedFDeriv ℝ (m + 1) f)
  rw [← ofReal_lpNorm hmem, ← seminorm_eq_lpNorm_of_contDiffOn le_rfl u hf hu] at hR
  have h := eNorm_sub_averagedTaylorPolynomialLp_le_rieszPotential (μ := μ) Ω.isOpen hb hf
    ((ballBump x₀ hρ).contDiff_normed) ((ballBump x₀ hρ).hasCompactSupport_normed)
    (fun y hy => hstar y (tsupport_normed_ballBump_subset_ball μ x₀ hρ hy))
    ((ballBump x₀ hρ).integral_normed) (fun y _ => hM y) hu hx
  have hp : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hRnn := rieszDiamConst_natCast_top_nonneg μ hp
    (by simpa only [finrank_euclideanSpace] using hkp)
  have hγ : 0 ≤ γ := nonneg_of_mul_nonneg_left (diam_nonneg.trans hdiam) hρ
  -- The cutoff bound `ρ⁻ⁿ`, the diameter factor `(diam Ω)ⁿ` and `(m!)⁻¹` combine into `γⁿ`.
  have hkey : (ρ ^ Fintype.card ι)⁻¹ * diam (Ω : Set (EuclideanSpace ℝ ι)) ^ Fintype.card ι *
      (m ! : ℝ)⁻¹ ≤ γ ^ Fintype.card ι := by
    rw [← inv_pow, mul_comm _ (diam _ ^ _), ← mul_pow]
    refine (mul_le_of_le_one_right (by positivity)
      (inv_le_one_of_one_le₀ (by exact_mod_cast m.factorial_pos))).trans ?_
    exact pow_le_pow_left₀ (by positivity)
      ((div_eq_mul_inv _ ρ ▸ (div_le_iff₀ hρ).2 hdiam)) _
  push_cast [finrank_euclideanSpace] at hR hRnn ⊢
  rw [← ofReal_norm] at h
  have h2 := h.trans (mul_le_mul_of_nonneg_left hR zero_le)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  refine h2.trans ?_
  simp only [M, Real.rpow_neg hρ.le, Real.rpow_natCast, div_eq_mul_inv]
  calc _ = 4 ^ Fintype.card ι * (μ.real (ball 0 1))⁻¹ * rieszDiamConst μ (m + 1) p ∞ *
        (Fintype.card ι : ℝ)⁻¹ * ((ρ ^ Fintype.card ι)⁻¹ *
          diam (Ω : Set (EuclideanSpace ℝ ι)) ^ Fintype.card ι * (m ! : ℝ)⁻¹) *
        (diam (Ω : Set (EuclideanSpace ℝ ι)) ^ ((m : ℝ) + 1 - Fintype.card ι * p.toReal⁻¹) *
          seminorm (m + 1) (m + 1) le_rfl u) := by ring
    _ ≤ 4 ^ Fintype.card ι * (μ.real (ball 0 1))⁻¹ * rieszDiamConst μ (m + 1) p ∞ *
        (Fintype.card ι : ℝ)⁻¹ * γ ^ Fintype.card ι *
        (diam (Ω : Set (EuclideanSpace ℝ ι)) ^ ((m : ℝ) + 1 - Fintype.card ι * p.toReal⁻¹) *
          seminorm (m + 1) (m + 1) le_rfl u) := by
      gcongr
    _ = _ := by ring

/-- **Pointwise bound for smooth representatives** (compare Brenner–Scott, Lemma 4.3.4). Under the
hypotheses of `TauCeti.Wkp.norm_sub_averagedTaylorPolynomialLp_ballBump_le_of_contDiffOn`, a
representative `f` of `u ∈ W^{m+1,p}(Ω)` that is `C^{m+1}` on `Ω` satisfies at every `x ∈ Ω`
`|f x| ≤ 4ⁿ / |B₁| * (|B₁|^{1-1/p} γ^{n/p} + γⁿ * rieszDiamConst μ (m + 1) p ∞ / n) *
∑_{j ≤ m+1} (diam Ω)^{j-n/p} |u|_{j,p}`. -/
theorem abs_le_sum_seminorm_of_contDiffOn [Nonempty ι]
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι))) (hρ : 0 < ρ)
    (hstar : ∀ y ∈ ball x₀ ρ, StarConvex ℝ y (Ω : Set (EuclideanSpace ℝ ι)))
    (hdiam : diam (Ω : Set (EuclideanSpace ℝ ι)) ≤ γ * ρ) {m : ℕ}
    (hkp : (Fintype.card ι : ℝ≥0∞) < (m + 1 : ℕ) * p ∨ (p = 1 ∧ Fintype.card ι ≤ m + 1))
    (u : Wkp μ Ω p (m + 1)) {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiffOn ℝ (m + 1) f Ω)
    (hu : (value (m + 1) u : EuclideanSpace ℝ ι → ℝ) =ᵐ[μ.restrict Ω] f)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ Ω) :
    |f x| ≤ 4 ^ Fintype.card ι / μ.real (ball 0 1) *
      (μ.real (ball 0 1) ^ (1 - 1 / p.toReal) * γ ^ ((Fintype.card ι : ℝ) / p.toReal) +
        γ ^ Fintype.card ι * rieszDiamConst μ (m + 1 : ℕ) p ∞ / Fintype.card ι) *
      ∑ j : Fin (m + 2), diam (Ω : Set (EuclideanSpace ℝ ι)) ^
        ((j : ℝ) - Fintype.card ι / p.toReal) * seminorm (m + 1) j j.is_le u := by
  have hφs : tsupport ((ballBump x₀ hρ).normed μ) ⊆ Ω := fun y hy =>
    (hstar y (tsupport_normed_ballBump_subset_ball μ x₀ hρ hy)).mem ⟨x, hx⟩
  have hQ := norm_averagedTaylorPolynomialLp_value_apply_le hb (m := m)
    ((ballBump x₀ hρ).contDiff_normed) ((ballBump x₀ hρ).hasCompactSupport_normed) hφs hρ hdiam
    (subset_tsupport _ |>.trans <| (tsupport_normed_ballBump_subset_ball μ x₀ hρ).trans
      ball_subset_closedBall)
    (fun y _ => by
      simpa only [μ.addHaar_real_closedBall_eq_addHaar_real_ball]
        using norm_normed_ballBump_le μ x₀ hρ y)
    (toOrderL (Nat.le_add_right m 1) u) (subset_closure hx)
  rw [value_toOrderL] at hQ
  simp only [finrank_euclideanSpace] at hQ
  have hrem := norm_sub_averagedTaylorPolynomialLp_ballBump_le_of_contDiffOn hb hρ hstar hdiam hkp
    u hf hu hx
  have hγ : 0 ≤ γ := nonneg_of_mul_nonneg_left (diam_nonneg.trans hdiam) hρ
  have hR : 0 ≤ γ ^ Fintype.card ι * rieszDiamConst μ (m + 1 : ℕ) p ∞ / Fintype.card ι :=
    div_nonneg (mul_nonneg (pow_nonneg hγ _) (rieszDiamConst_natCast_top_nonneg μ Fact.out
      (by simpa only [finrank_euclideanSpace] using hkp))) (Nat.cast_nonneg _)
  -- The terms of order at most `m` come from the averaged Taylor polynomial, the term of
  -- order `m + 1` from the remainder.
  have hlow : ∑ j : Fin (m + 1), ((j : ℕ)! : ℝ)⁻¹ * diam (Ω : Set (EuclideanSpace ℝ ι)) ^
        ((j : ℝ) - Fintype.card ι / p.toReal) *
        seminorm m j j.is_le (toOrderL (Nat.le_add_right m 1) u) ≤
      ∑ j : Fin (m + 1), diam (Ω : Set (EuclideanSpace ℝ ι)) ^
        (((Fin.castSucc j : Fin (m + 2)) : ℝ) - Fintype.card ι / p.toReal) *
        seminorm (m + 1) (Fin.castSucc j) (Fin.castSucc j).is_le u :=
    Finset.sum_le_sum fun j _ => by
      rw [seminorm_toOrderL]
      simp only [Fin.val_castSucc]
      rw [mul_assoc]
      exact mul_le_of_le_one_left (by positivity)
        (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 (j : ℕ).factorial_pos))
  rw [Fin.sum_univ_castSucc, ← Real.norm_eq_abs]
  refine (norm_le_norm_add_norm_sub' _ _).trans ((add_le_add hQ hrem).trans ?_)
  simp only [Fin.val_last]
  have hc : 0 ≤ (4 : ℝ) ^ Fintype.card ι / μ.real (ball 0 1) := by positivity
  have hX : 0 ≤ μ.real (ball 0 1) ^ (1 - 1 / p.toReal) *
      γ ^ ((Fintype.card ι : ℝ) / p.toReal) := by positivity
  have hS : 0 ≤ ∑ j : Fin (m + 1), diam (Ω : Set (EuclideanSpace ℝ ι)) ^
      (((Fin.castSucc j : Fin (m + 2)) : ℝ) - Fintype.card ι / p.toReal) *
      seminorm (m + 1) (Fin.castSucc j) (Fin.castSucc j).is_le u :=
    Finset.sum_nonneg fun j _ => by positivity
  have ha : 0 ≤ diam (Ω : Set (EuclideanSpace ℝ ι)) ^
      ((m + 1 : ℕ) - Fintype.card ι / p.toReal) * seminorm (m + 1) (m + 1) le_rfl u := by
    positivity
  linear_combination mul_le_mul_of_nonneg_left hlow (mul_nonneg hc hX) +
    mul_nonneg (mul_nonneg hc hX) ha + mul_nonneg (mul_nonneg hc hR) hS

/-- **Continuous representatives for finite exponents.** Under the hypotheses of
`TauCeti.Wkp.abs_le_sum_seminorm_of_contDiffOn` and for `p < ∞`, every `u ∈ W^{m+1,p}(Ω)` agrees
almost everywhere on `Ω` with a function continuous on `Ω` that satisfies the same bound at every
point of `Ω`. -/
theorem exists_continuousOn_ae_eq_abs_le_sum_seminorm [Nonempty ι] (hp : p ≠ ∞)
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι))) (hρ : 0 < ρ)
    (hstar : ∀ y ∈ ball x₀ ρ, StarConvex ℝ y (Ω : Set (EuclideanSpace ℝ ι)))
    (hdiam : diam (Ω : Set (EuclideanSpace ℝ ι)) ≤ γ * ρ) {m : ℕ}
    (hkp : (Fintype.card ι : ℝ≥0∞) < (m + 1 : ℕ) * p ∨ (p = 1 ∧ Fintype.card ι ≤ m + 1))
    (u : Wkp μ Ω p (m + 1)) :
    ∃ f : EuclideanSpace ℝ ι → ℝ, ContinuousOn f Ω ∧
      (value (m + 1) u : EuclideanSpace ℝ ι → ℝ) =ᵐ[μ.restrict Ω] f ∧
      ∀ x ∈ Ω, |f x| ≤ 4 ^ Fintype.card ι / μ.real (ball 0 1) *
        (μ.real (ball 0 1) ^ (1 - 1 / p.toReal) * γ ^ ((Fintype.card ι : ℝ) / p.toReal) +
          γ ^ Fintype.card ι * rieszDiamConst μ (m + 1 : ℕ) p ∞ / Fintype.card ι) *
        ∑ j : Fin (m + 2), diam (Ω : Set (EuclideanSpace ℝ ι)) ^
          ((j : ℝ) - Fintype.card ι / p.toReal) * seminorm (m + 1) j j.is_le u :=
  exists_continuousOn_ae_eq_of_forall_contDiffOn_abs_le hp
    (continuous_const.mul (continuous_finsetSum _ fun j _ =>
      continuous_const.mul (continuous_seminorm _)))
    (fun v f hf hv x hx => abs_le_sum_seminorm_of_contDiffOn hb hρ hstar hdiam hkp v
      (hf.of_le (by exact_mod_cast le_top)) hv hx) u

/-- In dimension zero every Sobolev function is a constant on a point, bounded by its `Lᵖ` norm
divided by the `1/p`-th power of the mass of the point. -/
private theorem exists_continuousOn_ae_eq_abs_le_of_isEmpty [IsEmpty ι] (k : ℕ) :
    ∃ C : ℝ, ∀ (Ω : Opens (EuclideanSpace ℝ ι)) (u : Wkp μ Ω p k),
      ∃ f : EuclideanSpace ℝ ι → ℝ, ContinuousOn f Ω ∧
        (value k u : EuclideanSpace ℝ ι → ℝ) =ᵐ[μ.restrict Ω] f ∧
        ∀ x ∈ Ω, |f x| ≤ C * ∑ j : Fin (k + 1), diam (Ω : Set (EuclideanSpace ℝ ι)) ^
          ((j : ℝ) - Fintype.card ι / p.toReal) * seminorm k j j.is_le u := by
  refine ⟨((μ univ).toReal ^ (1 / p.toReal))⁻¹, fun Ω u => ⟨value k u,
    (continuous_of_const fun a b => by rw [Subsingleton.elim a b]).continuousOn, ae_eq_refl _,
    fun x hx => ?_⟩⟩
  have hΩ : (Ω : Set (EuclideanSpace ℝ ι)) = univ :=
    eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx
  have hμ0 : μ univ ≠ 0 := (isOpen_univ.measure_pos μ univ_nonempty).ne'
  have hμ : 0 < (μ univ).toReal ^ (1 / p.toReal) :=
    Real.rpow_pos_of_pos (ENNReal.toReal_pos hμ0 isCompact_univ.measure_lt_top.ne) _
  have hμΩ : μ Ω = μ univ := by rw [hΩ]
  have hg : (value k u : EuclideanSpace ℝ ι → ℝ) = fun _ => value k u x :=
    funext fun y => by rw [Subsingleton.elim y x]
  have hnorm : seminorm k 0 (Nat.zero_le k) u =
      |value k u x| * (μ univ).toReal ^ (1 / p.toReal) := by
    rw [seminorm_zero_apply, Lp.norm_def, hg, eLpNorm_const _ (zero_lt_one.trans_le Fact.out).ne'
      (by rwa [Ne, Measure.restrict_eq_zero, hμΩ]), Measure.restrict_apply_univ, hμΩ,
      ENNReal.toReal_mul, ENNReal.toReal_rpow, toReal_eNorm, Real.norm_eq_abs]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, CharP.cast_eq_zero, Fintype.card_eq_zero, zero_div, sub_zero,
    Real.rpow_zero, one_mul]
  rw [mul_add, hnorm, mul_comm |_| _, ← mul_assoc, inv_mul_cancel₀ hμ.ne', one_mul]
  exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.2 hμ.le)
    (Finset.sum_nonneg fun j _ => by positivity))

/-- The case `p = ∞` in positive dimension: smooth functions are not dense in `W^{k,∞}(Ω)`, so the
finite-exponent case is applied with the exponent `r = n + 1`, for which `k r > n`. -/
private theorem exists_continuousOn_ae_eq_abs_le_sum_seminorm_top [Nonempty ι] (m : ℕ) (γ : ℝ) :
    ∃ C : ℝ, ∀ (Ω : Opens (EuclideanSpace ℝ ι)) (x₀ : EuclideanSpace ℝ ι) (ρ : ℝ),
      Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι)) → 0 < ρ →
      (∀ y ∈ ball x₀ ρ, StarConvex ℝ y (Ω : Set (EuclideanSpace ℝ ι))) →
      diam (Ω : Set (EuclideanSpace ℝ ι)) ≤ γ * ρ →
      ∀ u : Wkp μ Ω ∞ (m + 1), ∃ f : EuclideanSpace ℝ ι → ℝ, ContinuousOn f Ω ∧
        (value (m + 1) u : EuclideanSpace ℝ ι → ℝ) =ᵐ[μ.restrict Ω] f ∧
        ∀ x ∈ Ω, |f x| ≤ C * ∑ j : Fin (m + 2), diam (Ω : Set (EuclideanSpace ℝ ι)) ^
          ((j : ℝ) - Fintype.card ι / (∞ : ℝ≥0∞).toReal) * seminorm (m + 1) j j.is_le u := by
  set r : ℝ≥0∞ := ((Fintype.card ι + 1 : ℕ) : ℝ≥0∞) with hr_def
  have : Fact (1 ≤ r) := ⟨by simp [r]⟩
  have hr : r ≠ ∞ := ENNReal.natCast_ne_top _
  have hkp : (Fintype.card ι : ℝ≥0∞) < (m + 1 : ℕ) * r := by
    rw [hr_def]
    exact_mod_cast (Nat.lt_succ_self _).trans_le (Nat.le_mul_of_pos_left _ m.succ_pos)
  obtain ⟨Cr, hCr_def⟩ : ∃ Cr : ℝ, Cr = 4 ^ Fintype.card ι / μ.real (ball 0 1) *
      (μ.real (ball 0 1) ^ (1 - 1 / r.toReal) * γ ^ ((Fintype.card ι : ℝ) / r.toReal) +
        γ ^ Fintype.card ι * rieszDiamConst μ (m + 1 : ℕ) r ∞ / Fintype.card ι) := ⟨_, rfl⟩
  refine ⟨|Cr| * μ.real (ball 0 1) ^ (1 / r.toReal), fun Ω x₀ ρ hb hρ hstar hdiam u => ?_⟩
  have : IsFiniteMeasure (μ.restrict Ω) := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  obtain ⟨f, hfc, hfu, hfb⟩ := exists_continuousOn_ae_eq_abs_le_sum_seminorm hr hb hρ hstar hdiam
    (Or.inl hkp) (ofExponentLEL le_top (m + 1) u)
  refine ⟨f, hfc, (value_ofExponentLEL_ae le_top (m + 1) u).symm.trans hfu, fun x hx => ?_⟩
  refine (hCr_def ▸ hfb x hx).trans ?_
  rw [mul_assoc |Cr|, Finset.mul_sum _ _ (μ.real (ball 0 1) ^ (1 / r.toReal))]
  refine (mul_le_mul_of_nonneg_right (le_abs_self Cr)
    (Finset.sum_nonneg fun j _ => by positivity)).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (abs_nonneg Cr))
  -- Lowering the exponent from `∞` to `r` costs the factor `μ(B₁)^(1/r)` in each term.
  simpa only [finrank_euclideanSpace, ENNReal.toReal_top, div_zero, sub_zero, mul_assoc] using
    diam_rpow_mul_seminorm_ofExponentLEL_le hb (le_top : r ≤ ∞) j.is_le u

end Bounds

/-- **`W^{k,p} ⊆ C⁰` on domains star-shaped with respect to a ball** (Brenner–Scott,
Lemma 4.3.4). Let `μ` be an additive Haar measure on `ℝⁿ`, `1 ≤ p ≤ ∞`, and suppose `n < k p`, or
`p = 1` and `n ≤ k`. Then there is a constant `C`, depending only on `n, k, p, γ` and `μ`, such
that for every bounded open `Ω` star-shaped with respect to every point of a ball of radius
`ρ > 0` with `diam Ω ≤ γ ρ`, every `u ∈ W^{k,p}(Ω)` agrees almost everywhere on `Ω` with a
function `f` continuous on `Ω` satisfying `|f x| ≤ C ∑_{j ≤ k} (diam Ω)^{j - n/p} |u|_{j,p}` at
every `x ∈ Ω`. At `p = ∞`, `p.toReal = 0` and `n / p.toReal = 0`. -/
theorem exists_continuous_representative (μ : Measure (EuclideanSpace ℝ ι)) [μ.IsAddHaarMeasure]
    (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (γ : ℝ)
    (hkp : (Fintype.card ι : ℝ≥0∞) < k * p ∨ (p = 1 ∧ Fintype.card ι ≤ k)) :
    ∃ C : ℝ, ∀ (Ω : Opens (EuclideanSpace ℝ ι)) (x₀ : EuclideanSpace ℝ ι) (ρ : ℝ),
      Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι)) → 0 < ρ →
      (∀ y ∈ ball x₀ ρ, StarConvex ℝ y (Ω : Set (EuclideanSpace ℝ ι))) →
      diam (Ω : Set (EuclideanSpace ℝ ι)) ≤ γ * ρ →
      ∀ u : Wkp μ Ω p k, ∃ f : EuclideanSpace ℝ ι → ℝ, ContinuousOn f Ω ∧
        (value k u : EuclideanSpace ℝ ι → ℝ) =ᵐ[μ.restrict Ω] f ∧
        ∀ x ∈ Ω, |f x| ≤ C * ∑ j : Fin (k + 1), diam (Ω : Set (EuclideanSpace ℝ ι)) ^
          ((j : ℝ) - Fintype.card ι / p.toReal) * seminorm k j j.is_le u := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · obtain ⟨C, hC⟩ := exists_continuousOn_ae_eq_abs_le_of_isEmpty (μ := μ) (p := p) k
    exact ⟨C, fun Ω _ _ _ _ _ _ => hC Ω⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero <| by
    rintro rfl
    rcases hkp with hk | ⟨-, hk⟩
    · simp at hk
    · exact Fintype.card_ne_zero (Nat.le_zero.1 hk)
  by_cases hp : p = ∞
  · subst hp
    exact exists_continuousOn_ae_eq_abs_le_sum_seminorm_top m γ
  exact ⟨_, fun Ω x₀ ρ hb hρ hstar hdiam u =>
    exists_continuousOn_ae_eq_abs_le_sum_seminorm hp hb hρ hstar hdiam hkp u⟩

end TauCeti.Wkp
