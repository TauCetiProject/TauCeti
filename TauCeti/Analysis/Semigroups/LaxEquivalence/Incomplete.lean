/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Analysis.Semigroups.Identity
public import TauCeti.Analysis.Semigroups.LaxEquivalence.Basic

/-!
# Completeness is needed in the Lax equivalence theorem

On a Banach space a convergent scheme is stable (`IsConvergentScheme.isStableScheme`), and a
consistent scheme is convergent if and only if it is stable
(`isConvergentScheme_iff_isStableScheme`). Both use the Banach–Steinhaus theorem, and this file
shows that completeness cannot be dropped from either of them.

The space is `finitelySupportedSeq`, the finitely supported real sequences with the supremum
norm, as a subspace of `ℓ^∞`. The exact evolution is the identity semigroup, and the
scheme `farCoordinateScheme` is the rank-one perturbation of the identity
`C τ x = x + τ⁻¹ x_(k(τ)) e₀` with `k(τ) = ⌈τ⁻¹⌉₊`. For a fixed `x` the coordinate
`x_(k(τ))` vanishes once `k(τ)` passes the support of `x`, so `C τ x = x` for all small `τ`:
the scheme is consistent and convergent. But `‖C τ‖ ≥ τ⁻¹`, so it is not stable on any
`[0, T]` with `T > 0`.

## Main results

* `isConsistentScheme_farCoordinateScheme`, `isConvergentScheme_farCoordinateScheme`: the scheme
  is consistent with and convergent to the identity semigroup at every horizon.
* `not_isStableScheme_farCoordinateScheme`: the scheme is not stable at any positive horizon.
* `not_completeSpace_finitelySupportedSeq`: in particular, by the Lax equivalence theorem, the space
  of finitely supported sequences with the supremum norm is not complete.

## References

* P. D. Lax and R. D. Richtmyer, *Survey of the stability of linear finite difference equations*,
  Comm. Pure Appl. Math. 9 (1956), 267–293, where the equivalence theorem is stated on a Banach
  space.
-/

public section

noncomputable section

open Filter Topology NNReal ENNReal

namespace TauCeti

open Semigroups

/-! ### Finitely supported sequences -/

/-- The finitely supported real sequences with the supremum norm, as a subspace of `ℓ^∞`. -/
def finitelySupportedSeq : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞) where
  carrier := {x | Memℓp (⇑x) 0}
  add_mem' hx hy := hx.add hy
  zero_mem' := zero_memℓp
  smul_mem' c _ hx := hx.const_smul c

/-- An element of `ℓ^∞` lies in `finitelySupportedSeq` exactly when it has finitely many nonzero
coordinates. -/
theorem mem_finitelySupportedSeq_iff {x : lp (fun _ : ℕ ↦ ℝ) ∞} :
    x ∈ finitelySupportedSeq ↔ {k | x k ≠ 0}.Finite :=
  memℓp_zero_iff

/-- The sequence `lp.single ∞ i a`, equal to `a` at `i` and `0` elsewhere, is finitely
supported. -/
@[simp]
theorem single_mem_finitelySupportedSeq (i : ℕ) (a : ℝ) :
    lp.single ∞ i a ∈ finitelySupportedSeq :=
  mem_finitelySupportedSeq_iff.mpr <| (Set.finite_singleton i).subset fun k hk ↦ by
    by_contra hki
    exact hk (lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) ∞ i a hki)

/-! ### The scheme -/

/-- The scheme `C τ x = x + τ⁻¹ x_(⌈τ⁻¹⌉₊) e₀` on `finitelySupportedSeq`. It is consistent with
and convergent to the identity semigroup, but not stable at any positive horizon. -/
def farCoordinateScheme (τ : ℝ≥0) : finitelySupportedSeq →L[ℝ] finitelySupportedSeq :=
  1 + (τ : ℝ)⁻¹ • ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) ∞ ⌈(τ : ℝ)⁻¹⌉₊).comp
    finitelySupportedSeq.subtypeL).smulRight
      ⟨lp.single (E := fun _ : ℕ ↦ ℝ) ∞ 0 1, single_mem_finitelySupportedSeq 0 1⟩

/-- The scheme adds `τ⁻¹` times the coordinate of `x` at `⌈τ⁻¹⌉₊` to the coordinate `0` of `x`. -/
theorem farCoordinateScheme_apply (τ : ℝ≥0) (x : finitelySupportedSeq) :
    (farCoordinateScheme τ x : lp (fun _ : ℕ ↦ ℝ) ∞) =
      x + ((τ : ℝ)⁻¹ * (x : lp (fun _ : ℕ ↦ ℝ) ∞) ⌈(τ : ℝ)⁻¹⌉₊) •
        lp.single (E := fun _ : ℕ ↦ ℝ) ∞ 0 1 := by
  simp [farCoordinateScheme, lp.evalCLM, mul_smul]

/-- The operator norm of `farCoordinateScheme τ` is at least `τ⁻¹`. -/
theorem inv_le_norm_farCoordinateScheme (τ : ℝ≥0) : (τ : ℝ)⁻¹ ≤ ‖farCoordinateScheme τ‖ := by
  obtain rfl | hτ := eq_zero_or_pos τ
  · exact (inv_nonpos.mpr NNReal.coe_zero.le).trans (ContinuousLinearMap.opNorm_nonneg _)
  set k := ⌈(τ : ℝ)⁻¹⌉₊
  have hk : k ≠ 0 := by
    simpa [k, Nat.ceil_eq_zero, not_le] using hτ
  let e : finitelySupportedSeq :=
    ⟨lp.single (E := fun _ : ℕ ↦ ℝ) ∞ k 1, single_mem_finitelySupportedSeq k 1⟩
  have he : ‖e‖ = 1 := by
    rw [← Submodule.norm_coe, lp.norm_single ENNReal.zero_lt_top, norm_one]
  have hcoord : (farCoordinateScheme τ e : lp (fun _ : ℕ ↦ ℝ) ∞) 0 = (τ : ℝ)⁻¹ := by
    rw [farCoordinateScheme_apply]
    simp [e, k, hk.symm]
  calc (τ : ℝ)⁻¹ = |(farCoordinateScheme τ e : lp (fun _ : ℕ ↦ ℝ) ∞) 0| := by
        rw [hcoord, abs_of_nonneg (inv_nonneg.mpr τ.coe_nonneg)]
    _ ≤ ‖farCoordinateScheme τ e‖ := by
        rw [← Submodule.norm_coe, ← Real.norm_eq_abs]
        exact lp.norm_apply_le_norm ENNReal.top_ne_zero _ 0
    _ ≤ ‖farCoordinateScheme τ‖ * ‖e‖ := (farCoordinateScheme τ).le_opNorm e
    _ = ‖farCoordinateScheme τ‖ := by rw [he, mul_one]

/-- For each fixed `x`, the scheme leaves `x` unchanged at all sufficiently small positive steps:
the coordinate it reads lies beyond the support of `x`. -/
theorem eventually_farCoordinateScheme_apply (x : finitelySupportedSeq) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ≥0), farCoordinateScheme τ x = x := by
  have hcoe : Tendsto (fun τ : ℝ≥0 ↦ (τ : ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [Tendsto, NNReal.map_coe_nhdsGT, NNReal.coe_zero]
  have hk : Tendsto (fun τ : ℝ≥0 ↦ ⌈(τ : ℝ)⁻¹⌉₊) (𝓝[>] 0) atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_inv_nhdsGT_zero.comp hcoe)
  have hx : ∀ᶠ k in atTop, (x : lp (fun _ : ℕ ↦ ℝ) ∞) k = 0 := by
    rw [← Nat.cofinite_eq_atTop, eventually_cofinite]
    exact mem_finitelySupportedSeq_iff.mp x.property
  filter_upwards [hk.eventually hx] with τ hτ
  apply Subtype.ext
  rw [farCoordinateScheme_apply, hτ, mul_zero, zero_smul, add_zero]

/-- The powers of the scheme also leave `x` unchanged at all sufficiently small positive steps. -/
theorem eventually_farCoordinateScheme_pow_apply (x : finitelySupportedSeq) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ≥0), ∀ n : ℕ, (farCoordinateScheme τ ^ n) x = x := by
  filter_upwards [eventually_farCoordinateScheme_apply x] with τ hτ n
  rw [pow_apply_eq_iterate]
  exact Function.iterate_fixed hτ n

/-! ### Consistency and convergence without stability -/

/-- The scheme `farCoordinateScheme` is consistent with the identity semigroup at every horizon,
with the whole space as the dense set: its one-step error at `x` vanishes for small steps. -/
theorem isConsistentScheme_farCoordinateScheme (T : ℝ≥0) :
    IsConsistentScheme (StronglyContinuousSemigroup.id finitelySupportedSeq) farCoordinateScheme
      T := by
  refine isConsistentScheme_iff.mpr ⟨Set.univ, dense_univ, fun x _ ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hδx⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (eventually_farCoordinateScheme_apply x)
  refine ⟨δ, hδ, fun τ hτ hτδ t _ ↦ ?_⟩
  rw [StronglyContinuousSemigroup.id_apply_apply, StronglyContinuousSemigroup.id_apply_apply,
    hδx ⟨hτ, hτδ⟩, sub_self, norm_zero]
  exact mul_nonneg hε.le τ.coe_nonneg

/-- The scheme `farCoordinateScheme` converges to the identity semigroup at every horizon: along
any vanishing positive step sequence, its powers eventually fix each initial value. -/
theorem isConvergentScheme_farCoordinateScheme (T : ℝ≥0) :
    IsConvergentScheme (StronglyContinuousSemigroup.id finitelySupportedSeq) farCoordinateScheme
      T := by
  refine isConvergentScheme_iff.mpr fun x τ n t hτ hτ0 _ _ ↦ ?_
  have hτ' : Tendsto τ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hτ0, Eventually.of_forall hτ⟩
  rw [StronglyContinuousSemigroup.id_apply_apply]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hτ'.eventually (eventually_farCoordinateScheme_pow_apply x)] with j hj
  exact (hj (n j)).symm

/-- The scheme `farCoordinateScheme` is not stable at any positive horizon: its single steps are
already unbounded in norm as the step tends to zero. -/
theorem not_isStableScheme_farCoordinateScheme {T : ℝ≥0} (hT : 0 < T) :
    ¬ IsStableScheme farCoordinateScheme T := by
  rw [isStableScheme_iff]
  rintro ⟨τ₀, hτ₀, K, hK⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (max K (max (τ₀ : ℝ)⁻¹ (T : ℝ)⁻¹))
  have hτ₀m : (τ₀ : ℝ)⁻¹ < m := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hm)
  have hTm : (T : ℝ)⁻¹ < m := (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hm)
  have hm₀ : (0 : ℝ) < m := (inv_pos.mpr (NNReal.coe_pos.mpr hτ₀)).trans hτ₀m
  have hτ : 0 < (m : ℝ≥0)⁻¹ := inv_pos.mpr (by exact_mod_cast hm₀)
  have hτle : (m : ℝ≥0)⁻¹ ≤ τ₀ := by
    rw [← NNReal.coe_le_coe, NNReal.coe_inv, NNReal.coe_natCast]
    exact inv_le_of_inv_le₀ (NNReal.coe_pos.mpr hτ₀) hτ₀m.le
  have hτT : ((1 : ℕ) : ℝ≥0) * (m : ℝ≥0)⁻¹ ≤ T := by
    rw [Nat.cast_one, one_mul, ← NNReal.coe_le_coe, NNReal.coe_inv, NNReal.coe_natCast]
    exact inv_le_of_inv_le₀ (NNReal.coe_pos.mpr hT) hTm.le
  have hbound := hK _ hτ hτle 1 hτT
  rw [pow_one] at hbound
  have hnorm := inv_le_norm_farCoordinateScheme (m : ℝ≥0)⁻¹
  rw [NNReal.coe_inv, NNReal.coe_natCast, inv_inv] at hnorm
  exact absurd (hnorm.trans hbound) (not_le.mpr ((le_max_left _ _).trans_lt hm))

/-- The space `finitelySupportedSeq` of finitely supported sequences with the supremum norm is not
complete: it carries the convergent but unstable scheme `farCoordinateScheme`, which
`IsConvergentScheme.isStableScheme` rules out on a Banach space. -/
theorem not_completeSpace_finitelySupportedSeq : ¬ CompleteSpace finitelySupportedSeq := fun _ ↦
  not_isStableScheme_farCoordinateScheme one_pos
    (isConvergentScheme_farCoordinateScheme 1).isStableScheme

end TauCeti
