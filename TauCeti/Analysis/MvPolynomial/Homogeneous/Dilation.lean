/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.Topology.Compactness.Compact

/-!
# Dilations of a multivariate polynomial

Let `P` be a multivariate polynomial over a normed field `𝕜` of total degree at most `m`. Along
the dilations `r • w` of a point `w`, the top component dominates:
`P(r • w) / r ^ m → P_m(w)` as `r → ∞`, where `P_m = homogeneousComponent m P`
(`MvPolynomial.tendsto_eval_smul_div_pow`). The limit persists for varying directions and
translations converging to fixed vectors
(`MvPolynomial.tendsto_eval_add_smul_div_pow`).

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

/-- If `P` has total degree at most `m`, then
`P(w + τ • u) = τ ^ m Σₖ τ⁻¹ ^ (m - k) P_k(u + τ⁻¹ • w)`
for `τ ≠ 0`, the sum running over the homogeneous components `P_k`, `k ≤ m`. -/
private theorem eval_add_smul_eq_pow_mul_sum {P : MvPolynomial ι 𝕜} {m : ℕ}
    (hm : P.totalDegree ≤ m) (w u : ι → 𝕜) {τ : 𝕜}
    (hτ : τ ≠ 0) :
    eval (w + τ • u) P = τ ^ m *
      ∑ k ∈ Finset.range (m + 1),
        τ⁻¹ ^ (m - k) * eval (u + τ⁻¹ • w) (homogeneousComponent k P) := by
  have hpt : w + τ • u = τ • (u + τ⁻¹ • w) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hτ, one_smul, add_comm]
  conv_lhs => rw [hpt, ← sum_homogeneousComponent_of_totalDegree_le hm, map_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  rw [(homogeneousComponent_isHomogeneous k P).eval_smul, hj, Nat.add_sub_cancel_left, pow_add,
    mul_assoc, inv_pow, mul_inv_cancel_left₀ (pow_ne_zero j hτ)]

/-- The leading homogeneous component controls growth along dilations even when the direction
and the starting point vary. In particular the direction can approach a zero of that component. -/
theorem tendsto_eval_add_smul_div_pow {P : MvPolynomial ι 𝕜} {m : ℕ} (hm : P.totalDegree ≤ m)
    {α : Type*} {l : Filter α} {r : α → 𝕜} {w u : α → ι → 𝕜} {a b : ι → 𝕜}
    (hr : Tendsto r l (cobounded 𝕜)) (hw : Tendsto w l (𝓝 a)) (hu : Tendsto u l (𝓝 b)) :
    Tendsto (fun x ↦ eval (w x + r x • u x) P / r x ^ m) l
      (𝓝 (eval b (homogeneousComponent m P))) := by
  have hi := tendsto_inv₀_cobounded.comp hr
  have hv : Tendsto (fun x ↦ u x + (r x)⁻¹ • w x) l (𝓝 b) := by
    simpa using hu.add (hi.smul hw)
  have hsum : Tendsto (fun x ↦ ∑ k ∈ Finset.range (m + 1),
      (r x)⁻¹ ^ (m - k) * eval (u x + (r x)⁻¹ • w x) (homogeneousComponent k P)) l
      (𝓝 (∑ k ∈ Finset.range (m + 1),
        (0 : 𝕜) ^ (m - k) * eval b (homogeneousComponent k P))) :=
    tendsto_finsetSum _ fun k _ ↦ (hi.pow _).mul ((continuous_eval _).continuousAt.tendsto.comp hv)
  have hlower : ∑ k ∈ Finset.range m,
      (0 : 𝕜) ^ (m - k) * eval b (homogeneousComponent k P) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hk)), zero_mul]
  rw [Finset.sum_range_succ, hlower, Nat.sub_self, pow_zero, one_mul, zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [hr.eventually (eventually_ne_cobounded 0)] with x hx
  rw [eval_add_smul_eq_pow_mul_sum hm _ _ hx, mul_div_cancel_left₀ _ (pow_ne_zero _ hx)]

/-- If `P` has total degree at most `m`, then `P(r • w) / r ^ m` tends to the degree-`m`
component `P_m(w)` as `r → ∞`. -/
theorem tendsto_eval_smul_div_pow {P : MvPolynomial ι 𝕜} {m : ℕ} (hm : P.totalDegree ≤ m)
    (w : ι → 𝕜) :
    Tendsto (fun r : 𝕜 ↦ eval (r • w) P / r ^ m) (cobounded 𝕜)
      (𝓝 (eval w (homogeneousComponent m P))) := by
  simpa using tendsto_eval_add_smul_div_pow hm (tendsto_id (x := cobounded 𝕜))
    (tendsto_const_nhds (x := (0 : ι → 𝕜))) (tendsto_const_nhds (x := w))

/-- **Uniformly bounded zeros along lines.** Let `w` and `u` be continuous families of points,
indexed by a compact set `K`, such that the top homogeneous component `P_m` of `P` does not
vanish at any `u x`, `x ∈ K`. Then the zeros `τ` of `τ ↦ P(w x + τ • u x)` are bounded uniformly
in `x ∈ K`. -/
theorem exists_forall_eval_add_smul_ne_zero_of_isCompact {X : Type*} [TopologicalSpace X]
    {P : MvPolynomial ι 𝕜} {K : Set X} (hK : IsCompact K) {w u : X → ι → 𝕜} (hw : Continuous w)
    (hu : Continuous u) (h : ∀ x ∈ K, eval (u x) (homogeneousComponent P.totalDegree P) ≠ 0) :
    ∃ R : ℝ, ∀ x ∈ K, ∀ τ : 𝕜, R < ‖τ‖ → eval (w x + τ • u x) P ≠ 0 := by
  have hev : ∀ᶠ τ in cobounded 𝕜, ∀ x ∈ K, eval (w x + τ • u x) P ≠ 0 := by
    refine hK.eventually_forall_of_forall_eventually_prod fun x hx ↦ ?_
    have ht := tendsto_eval_add_smul_div_pow (P := P) le_rfl
      (tendsto_fst (f := cobounded 𝕜) (g := 𝓝 x))
      ((hw.tendsto x).comp tendsto_snd) ((hu.tendsto x).comp tendsto_snd)
    exact (ht.eventually_ne (h x hx)).mono fun _ hz ↦ (div_ne_zero_iff.mp hz).1
  obtain ⟨R, -, hR⟩ := hasBasis_cobounded_norm.eventually_iff.mp hev
  exact ⟨R, fun x hx τ hτ ↦ hR hτ.le x hx⟩

end MvPolynomial
