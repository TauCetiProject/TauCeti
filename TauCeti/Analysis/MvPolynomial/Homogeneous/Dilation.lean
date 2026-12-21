/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.RingTheory.MvPolynomial.LineRestriction

/-!
# Dilations of a multivariate polynomial

Let `P` be a multivariate polynomial over a normed field `𝕜` of total degree at most `m`. Along
the dilations `r • w` of a point `w`, the top component dominates:
`P(r • w) / r ^ m → P_m(w)` as `r → ∞`, where `P_m = homogeneousComponent m P`
(`MvPolynomial.tendsto_eval_smul_div_pow`). Indeed `r ↦ P(r • w)` is a polynomial of degree at
most `m` whose `k`-th coefficient is `P_k(w)`, so `P(r • w) / r ^ m` is its reflection in degree
`m` evaluated at `r⁻¹`, which tends to `P_m(w)` as `r⁻¹ → 0`.

Writing `P` of total degree `m` in the same way along lines gives a uniform bound on their zeros:
if `P_m(u) ≠ 0` for every direction `u` of a compact family, then the zeros `τ` of
`τ ↦ P(w + τ • u)` are bounded uniformly over the family
(`MvPolynomial.exists_forall_eval_add_smul_ne_zero_of_isCompact`), since
`P(w + τ • u) = τ ^ m Σₖ τ⁻¹ ^ (m - k) P_k(u + τ⁻¹ • w)`, where the sum depends continuously on
`τ⁻¹` and equals `P_m(u)` at `τ⁻¹ = 0`.
-/

public section

open Filter Topology Bornology

namespace MvPolynomial

variable {ι 𝕜 : Type*} [NormedField 𝕜]

/-- If `P` has total degree at most `m`, then `P(r • w) / r ^ m` tends to the degree-`m`
component `P_m(w)` as `r → ∞`. -/
theorem tendsto_eval_smul_div_pow {P : MvPolynomial ι 𝕜} {m : ℕ} (hm : P.totalDegree ≤ m)
    (w : ι → 𝕜) :
    Tendsto (fun r : 𝕜 ↦ eval (r • w) P / r ^ m) (cobounded 𝕜)
      (𝓝 (eval w (homogeneousComponent m P))) := by
  -- `R(r) = P(r • w)` has coefficients `P_k(w)`; its reflection `S` in degree `m` satisfies
  -- `S(r⁻¹) = P(r • w) / r ^ m` and `S(0) = P_m(w)`.
  set R := aeval (fun i ↦ Polynomial.C (w i) * Polynomial.X) P
  have hR : R.natDegree ≤ m := Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ by
    simp [R, homogeneousComponent_eq_zero k P (hm.trans_lt (by exact_mod_cast hk))]
  set S := Polynomial.reflect m R
  have hS0 : S.eval 0 = eval w (homogeneousComponent m P) := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_reflect,
      Polynomial.revAt_le (Nat.zero_le _), Nat.sub_zero, coeff_aeval_C_mul_X]
  have hSr : ∀ᶠ r : 𝕜 in cobounded 𝕜, S.eval r⁻¹ = eval (r • w) P / r ^ m := by
    filter_upwards [eventually_ne_cobounded 0] with r hr
    let : Invertible r := invertibleOfNonzero hr
    have := Polynomial.eval₂_reflect_mul_pow (RingHom.id 𝕜) r m R hR
    rw [invOf_eq_inv, Polynomial.eval₂_id, Polynomial.eval₂_id, eval_aeval_C_mul_X] at this
    rw [← this, mul_div_cancel_right₀ _ (pow_ne_zero m hr)]
  rw [← hS0]
  exact ((S.continuous.tendsto 0).comp tendsto_inv₀_cobounded).congr' hSr

/-- If `P` has total degree `m`, then `P(w + τ • u) = τ ^ m Σₖ τ⁻¹ ^ (m - k) P_k(u + τ⁻¹ • w)`
for `τ ≠ 0`, the sum running over the homogeneous components `P_k`, `k ≤ m`. -/
private theorem eval_add_smul_eq_pow_mul_sum (P : MvPolynomial ι 𝕜) (w u : ι → 𝕜) {τ : 𝕜}
    (hτ : τ ≠ 0) :
    eval (w + τ • u) P = τ ^ P.totalDegree *
      ∑ k ∈ Finset.range (P.totalDegree + 1),
        τ⁻¹ ^ (P.totalDegree - k) * eval (u + τ⁻¹ • w) (homogeneousComponent k P) := by
  have hpt : w + τ • u = τ • (u + τ⁻¹ • w) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hτ, one_smul, add_comm]
  conv_lhs => rw [hpt, ← sum_homogeneousComponent P, map_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk : k + (P.totalDegree - k) = P.totalDegree :=
    Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  rw [(homogeneousComponent_isHomogeneous k P).eval_smul, ← mul_assoc, ← hk, pow_add,
    Nat.add_sub_cancel_left, mul_assoc (τ ^ k), ← mul_pow, mul_inv_cancel₀ hτ, one_pow, mul_one]

/-- **Uniformly bounded zeros along lines.** Let `w` and `u` be continuous families of points,
indexed by a compact set `K`, such that the top homogeneous component `P_m` of `P` does not
vanish at any `u x`, `x ∈ K`. Then the zeros `τ` of `τ ↦ P(w x + τ • u x)` are bounded uniformly
in `x ∈ K`. -/
theorem exists_forall_eval_add_smul_ne_zero_of_isCompact {X : Type*} [TopologicalSpace X]
    {P : MvPolynomial ι 𝕜} {K : Set X} (hK : IsCompact K) {w u : X → ι → 𝕜} (hw : Continuous w)
    (hu : Continuous u) (h : ∀ x ∈ K, eval (u x) (homogeneousComponent P.totalDegree P) ≠ 0) :
    ∃ R : ℝ, ∀ x ∈ K, ∀ τ : 𝕜, R < ‖τ‖ → eval (w x + τ • u x) P ≠ 0 := by
  set m := P.totalDegree
  -- `H(r, x) = Σₖ r ^ (m - k) P_k(u x + r • w x)` is continuous, with `H(0, x) = P_m(u x)`.
  set H : 𝕜 × X → 𝕜 := fun q ↦ ∑ k ∈ Finset.range (m + 1),
    q.1 ^ (m - k) * eval (u q.2 + q.1 • w q.2) (homogeneousComponent k P)
  have hH : Continuous H := continuous_finsetSum _ fun k _ ↦
    (continuous_fst.pow _).mul ((continuous_eval _).comp (by fun_prop))
  have hH0 (x : X) : H (0, x) = eval (u x) (homogeneousComponent m P) := by
    simp only [H]
    rw [Finset.sum_eq_single_of_mem m (Finset.self_mem_range_succ m) fun k hk hkm ↦ ?_]
    · simp
    · rw [zero_pow (Nat.sub_ne_zero_of_lt (lt_of_le_of_ne
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) hkm)), zero_mul]
  have hev : ∀ᶠ r in 𝓝 (0 : 𝕜), ∀ x ∈ K, H (r, x) ≠ 0 :=
    hK.eventually_forall_of_forall_eventually fun x hx ↦
      (hH.continuousAt (x := ((0 : 𝕜), x))).eventually_ne ((hH0 x).trans_ne (h x hx))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ε⁻¹, fun x hx τ hτ ↦ ?_⟩
  have hτ0 : τ ≠ 0 := norm_pos_iff.1 ((inv_pos.2 hε).trans hτ)
  rw [eval_add_smul_eq_pow_mul_sum P (w x) (u x) hτ0]
  refine mul_ne_zero (pow_ne_zero _ hτ0) (hball ?_ x hx)
  rw [dist_zero_right, norm_inv]
  exact inv_lt_of_inv_lt₀ hε hτ

end MvPolynomial
