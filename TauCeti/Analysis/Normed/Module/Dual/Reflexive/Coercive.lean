/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import TauCeti.Analysis.LocallyConvex.WeakSpace.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact

/-!
# Coercivity of a positive quadratic form from weak compactness

Let `B` be a bounded bilinear form on a reflexive real normed space `X`, and `V` a closed subspace
of `X`. Suppose that the quadratic form `p ↦ B p p`

* is positive at every nonzero `p ∈ V`;
* is weakly sequentially lower semicontinuous along sequences in `V`;
* keeps a positive `liminf` along every sequence of unit vectors of `V` that tends weakly to `0`.

Then `B` is coercive on `V`: there is `c > 0` with `c ‖p‖ ^ 2 ≤ B p p` for every `p ∈ V`
(`TauCeti.exists_pos_mul_norm_sq_le_apply_self`).

The two semicontinuity conditions are designed for forms such as the second variation
`‖∇p‖₂² + ω ‖p‖₂² - ∫ W p²`, with `ω > 0`, of the action of a nonlinear Schrödinger equation at a
profile, where the potential `W` tends to `0` at infinity: the last term is weakly sequentially
continuous on `H¹`, and the rest is weakly lower semicontinuous and bounded below by a positive
multiple of the squared `H¹` norm. They are assumption (B3) of the abstract stability theory of
Grillakis, Shatah and Strauss in the form given by Ohta, where this lemma turns strict positivity of
the second variation under constraints into coercivity.

The proof is by contradiction: unit vectors `p_n ∈ V` with `B p_n p_n < 1 / (n + 1)` have a weakly
convergent subsequence, by reflexivity. A zero weak limit contradicts the third condition, and a
nonzero one, which lies in `V` because closed subspaces are weakly closed, contradicts the first
two.

## References

* M. Ohta, *Instability of bound states for abstract nonlinear Schrödinger equations*,
  J. Funct. Anal. 261 (2011), 90–110, assumption (B3).
* M. I. Weinstein, *Modulational stability of ground states of nonlinear Schrödinger equations*,
  SIAM J. Math. Anal. 16 (1985), 472–491, Proposition 2.7.
-/

public section

open Filter Function Set Topology NormedSpace

namespace TauCeti

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The `liminf` of a sequence `B (u n) (u n)` of unit vectors with `B (u n) (u n) < 1 / (n + 1)`
along a subsequence is nonpositive. -/
private theorem liminf_apply_self_nonpos {B : X →L[ℝ] X →L[ℝ] ℝ} {u : ℕ → X}
    (hu : ∀ n, ‖u n‖ = 1) (hB : ∀ n, B (u n) (u n) < 1 / (n + 1)) {σ : ℕ → ℕ}
    (hσ : StrictMono σ) :
    liminf (fun n ↦ B (u (σ n)) (u (σ n))) atTop ≤ 0 := by
  have hbdd : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ B (u (σ n)) (u (σ n))) := by
    refine isBoundedUnder_of ⟨-‖B‖, fun n ↦ ?_⟩
    have := B.le_opNorm₂ (u (σ n)) (u (σ n))
    rw [hu, mul_one, mul_one] at this
    exact neg_le_of_abs_le (Real.norm_eq_abs _ ▸ this)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  refine liminf_le_of_frequently_le (Eventually.frequently ?_) hbdd
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_ge_atTop N] with n hn
  refine (hB (σ n)).le.trans ((one_div_le_one_div_of_le (by positivity) ?_).trans hN.le)
  exact_mod_cast Nat.succ_le_succ (hn.trans (hσ.id_le n))

/-- **Coercivity from strict positivity and weak compactness.** Let `B` be a bounded bilinear form
on a reflexive real normed space and `V` a closed subspace. If `B p p > 0` for every nonzero
`p ∈ V`, if `p ↦ B p p` is weakly sequentially lower semicontinuous along sequences in `V`, and if
`liminf B (u n) (u n) > 0` for every sequence of unit vectors `u n ∈ V` tending weakly to `0`,
then there is `c > 0` with `c ‖p‖ ^ 2 ≤ B p p` for every `p ∈ V`. -/
theorem exists_pos_mul_norm_sq_le_apply_self
    (hX : Surjective (inclusionInDoubleDual ℝ X)) {B : X →L[ℝ] X →L[ℝ] ℝ} {V : Submodule ℝ X}
    (hV : IsClosed (V : Set X)) (hpos : ∀ p ∈ V, p ≠ 0 → 0 < B p p)
    (hlsc : ∀ (u : ℕ → X) (p : X), (∀ n, u n ∈ V) →
      Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X p)) →
        B p p ≤ liminf (fun n ↦ B (u n) (u n)) atTop)
    (hnull : ∀ u : ℕ → X, (∀ n, u n ∈ V) → (∀ n, ‖u n‖ = 1) →
      Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 0) →
        0 < liminf (fun n ↦ B (u n) (u n)) atTop) :
    ∃ c > 0, ∀ p ∈ V, c * ‖p‖ ^ 2 ≤ B p p := by
  by_contra! h
  -- Unit vectors `u n ∈ V` with `B (u n) (u n) < 1 / (n + 1)`.
  have hunit : ∀ n : ℕ, ∃ v ∈ V, ‖v‖ = 1 ∧ B v v < 1 / (n + 1) := by
    intro n
    obtain ⟨p, hpV, hp⟩ := h (1 / (n + 1)) (by positivity)
    have hp0 : p ≠ 0 := by
      rintro rfl
      simp at hp
    have hnorm : 0 < ‖p‖ := norm_pos_iff.mpr hp0
    refine ⟨‖p‖⁻¹ • p, V.smul_mem _ hpV, by simp [norm_smul, hnorm.ne'], ?_⟩
    have hsq : B (‖p‖⁻¹ • p) (‖p‖⁻¹ • p) = B p p / ‖p‖ ^ 2 := by
      simp only [map_smul, smul_apply, smul_eq_mul]
      field_simp
    rw [hsq, div_lt_iff₀ (by positivity)]
    exact hp
  choose u huV hu hBu using hunit
  -- A weakly convergent subsequence, with limit `p ∈ V`.
  have hbdd : Bornology.IsBounded (range u) :=
    isBounded_iff_forall_norm_le.mpr ⟨1, by simp [hu]⟩
  obtain ⟨p, σ, hσ, hlim⟩ := tendsto_subseq_toWeakSpace_of_isBounded hX hbdd
  have hpV : p ∈ V := by
    have hclosed := Convex.isClosed_toWeakSpace_image ℝ V.convex hV
    obtain ⟨q, hq, hqp⟩ := hclosed.mem_of_tendsto hlim
      (Eventually.of_forall fun n ↦ mem_image_of_mem _ (huV (σ n)))
    exact (toWeakSpace ℝ X).injective hqp ▸ hq
  have hle := liminf_apply_self_nonpos hu hBu hσ
  rcases eq_or_ne p 0 with rfl | hp0
  · exact (hnull (u ∘ σ) (fun n ↦ huV _) (fun n ↦ hu _) (by simpa using hlim)).not_ge hle
  · exact ((hpos p hpV hp0).trans_le
      ((hlsc (u ∘ σ) p (fun n ↦ huV _) hlim).trans hle)).false

end TauCeti
