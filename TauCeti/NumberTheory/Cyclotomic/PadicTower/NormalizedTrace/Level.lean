/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.NormalizedTrace
public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.NumberTheory.Cyclotomic.PadicTower.Basic

import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.FieldTheory.Trace
import TauCeti.NumberTheory.Padics.AlgebraicClosure.Basic
import TauCeti.NumberTheory.Padics.NormedAlgebra
import TauCeti.RingTheory.RootsOfUnity.Ultrametric

/-!
# Tate's normalized traces at every level of the cyclotomic tower over `ℚ_p`

Let `Ω = PadicAlgCl p`, let `ρ n = compatibleCyclotomicRoot p Ω n` be the chosen compatible
primitive `p ^ (n + 1)`-th roots of unity, `K n = ℚ_p(ρ n)` the levels of the cyclotomic tower
(`TauCeti.padicCyclotomicField`) and `K_∞ = ℚ_p(μ_{p^∞})` their union. For each level `n`, Tate's
normalized trace `R_n : K_∞ → K n` is the restriction of `Algebra.normalizedTrace (K n) Ω`: on a
level `K m ⊇ K n` it is `[K m : K n]⁻¹ Tr_{K m / K n}`. This file proves the two estimates on
which Tate's decomposition `K̂_∞ = K n ⊕ ker R_n` of the completed tower rests.

*Uniform bounds.* On `K (m + 1)` the normalized trace to `K m` loses at most the factor
`p ^ (1 / p ^ (m + 1))` in norm. Indeed `K (m + 1)` has the relative `π`-adic expansion
`x = ∑_{i < p} bᵢ πⁱ`, `bᵢ ∈ K m`, in the uniformizer `π = ρ (m + 1) - 1`, whose terms have
distinct norms, and `R_m (πⁱ) = (-1) ^ i`. This is the relative form of the expansion over `ℚ_p`
used for `R_0` in `PadicAlgCl.norm_normalizedTrace_le`. Composing these steps,
`‖R_n x‖ ≤ p ^ (1 / (p ^ n (p - 1))) ‖x‖` on all of `K_∞`; the constant tends to `1`.

*The inverse of `γ - 1`.* Let `σ` be a `ℚ_p`-automorphism of `Ω` such that each `σ ^ p ^ k` fixes
`ρ (n + k)` but not `ρ (n + k + 1)`, a topological generator of `Gal(K_∞ / K n)`. A generator `τ`
of `Gal(K (m + 1) / K m)` satisfies `∑_{i < p} τ ^ i = p R_m` on `K (m + 1)`, so
`‖x‖ ≤ p ‖τ x - x‖` when `R_m x = 0`. An induction on the level then gives
`‖x‖ ≤ p ^ (1 + 1 / (p ^ (n + 1) (p - 1))) ‖σ x - x‖` for every `x ∈ K_∞` with `R_n x = 0`, so
`σ - 1` is injective on `ker R_n` with inverse bounded independently of `n`.

## Main results

* `TauCeti.padicCyclotomicField.norm_normalizedTrace_le_of_mem_succ`: the one-step bound.
* `TauCeti.padicCyclotomicField.norm_normalizedTrace_le_of_mem_cyclotomicTower`: Tate's uniform
  bound for `R_n` on `ℚ_p(μ_{p^∞})`.
* `TauCeti.padicCyclotomicField.sum_pow_apply_eq_mul_normalizedTrace`: the sum of the powers of a
  generator of `Gal(K (m + 1) / K m)` is `p R_m`.
* `TauCeti.padicCyclotomicField.norm_le_mul_norm_apply_sub_of_normalizedTrace_eq_zero`: the
  bounded inverse of `σ - 1` on the kernel of `R_n`.

## References

* J. Tate, *p-divisible groups*, Proceedings of a Conference on Local Fields (Driebergen, 1966),
  Springer, 1967, §3.1.
* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (2009), §14.1,
  Lemma 14.1.4 and Proposition 14.1.7.
* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois representations*, §4.3.
-/

public section

open Polynomial Algebra

namespace TauCeti

namespace padicCyclotomicField

variable (p : ℕ) [Fact p.Prime]

local notation "Ω" => PadicAlgCl p
local notation "K" => padicCyclotomicField p (PadicAlgCl p)

/-! ### The normalized trace on one step of the tower -/

/-- For `0 < k < p`, the normalized trace from `Ω` to `ℚ_p(ρ m)` kills `ρ (m + 1) ^ k`. -/
theorem normalizedTrace_compatibleCyclotomicRoot_succ_pow_eq_zero (m : ℕ) {k : ℕ} (hk0 : 0 < k)
    (hkp : k < p) :
    normalizedTrace (K m) Ω (compatibleCyclotomicRoot p Ω (m + 1) ^ k) = 0 := by
  set ζ : Ω := compatibleCyclotomicRoot p Ω (m + 1)
  -- `ξ = ζ m ^ (p ^ m)` is a primitive `p`-th root of unity in `ℚ_p(ρ m)`.
  set ξ : K m := root p Ω m ^ p ^ m
  have hξ : IsPrimitiveRoot ξ p :=
    (isPrimitiveRoot_root p Ω m).pow (pow_pos (Fact.out : p.Prime).pos _) (by ring)
  -- Some `K m`-automorphism `τ` of `Ω` sends `ζ` to `ζ ξ`, a root of `X ^ p - ζ m`.
  obtain ⟨τ, hτ⟩ : ∃ τ : Ω ≃ₐ[K m] Ω, τ ζ = ζ * ξ := minpoly.exists_algEquiv_of_root'
    (Algebra.IsAlgebraic.isAlgebraic ζ) (by
      rw [minpoly_compatibleCyclotomicRoot_succ]
      simp [ζ, mul_pow, ← SubmonoidClass.coe_pow, hξ.pow_eq_one])
  have h := normalizedTrace_map (K m) Ω (τ : Ω →ₐ[K m] Ω) (ζ ^ k)
  rw [AlgEquiv.coe_toAlgHom, map_pow, hτ, mul_pow, mul_comm (ζ ^ k),
    show ((ξ : Ω) ^ k) = algebraMap (K m) Ω (ξ ^ k) by simp, ← Algebra.smul_def, map_smul,
    smul_eq_mul] at h
  have hne : ξ ^ k ≠ 1 := hξ.pow_ne_one_of_pos_of_lt hk0.ne' hkp
  have : (ξ ^ k - 1) * normalizedTrace (K m) Ω (ζ ^ k) = 0 := by rw [sub_mul, h, one_mul, sub_self]
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)

/-- For `j < p`, the normalized trace from `Ω` to `ℚ_p(ρ m)` of `(ρ (m + 1) - 1) ^ j` is
`(-1) ^ j`. -/
theorem normalizedTrace_compatibleCyclotomicRoot_succ_sub_one_pow (m : ℕ) {j : ℕ} (hj : j < p) :
    normalizedTrace (K m) Ω ((compatibleCyclotomicRoot p Ω (m + 1) - 1) ^ j) = (-1) ^ j := by
  -- Expand `(ρ (m + 1) - 1) ^ j` in the powers `ρ (m + 1) ^ i`, `i < p`, with coefficients in
  -- `ℚ_p(ρ m)`; only the constant term `(-1) ^ j` survives the trace.
  have hdeg : ((X - C (1 : K m)) ^ j).natDegree < p := by
    rwa [natDegree_pow, natDegree_X_sub_C, mul_one]
  have h := aeval_eq_sum_range' hdeg (compatibleCyclotomicRoot p Ω (m + 1))
  rw [map_pow, map_sub, aeval_X, aeval_C, map_one] at h
  rw [h, map_sum, Finset.sum_eq_single 0 (fun i hi hi0 ↦ by
      rw [map_smul, normalizedTrace_compatibleCyclotomicRoot_succ_pow_eq_zero p m
        (Nat.pos_of_ne_zero hi0) (Finset.mem_range.mp hi), smul_zero])
    (fun h ↦ absurd (Finset.mem_range.mpr (Fact.out : p.Prime).pos) h)]
  rw [pow_zero, map_smul, ← map_one (algebraMap (K m) Ω), normalizedTrace_algebraMap_apply_eq_self,
    smul_eq_mul, mul_one, coeff_zero_eq_eval_zero]
  simp

/-- The norm of the uniformizer `ρ (m + 1) - 1` of `ℚ_p(ρ (m + 1))` satisfies
`‖ρ (m + 1) - 1‖ ^ (p ^ (m + 1) (p - 1)) = p⁻¹`. -/
theorem norm_compatibleCyclotomicRoot_succ_sub_one_pow (m : ℕ) :
    ‖compatibleCyclotomicRoot p Ω (m + 1) - 1‖ ^ (p ^ (m + 1) * (p - 1)) = (p : ℝ)⁻¹ := by
  rw [← Nat.totient_prime_pow_succ (Fact.out : p.Prime),
    (isPrimitiveRoot_compatibleCyclotomicRoot (m + 1)).norm'_sub_one_pow_totient_prime_pow,
    ← map_natCast (algebraMap ℚ_[p] Ω), PadicAlgCl.norm_extends, Padic.norm_p]

/-- The `p - 1`-st power of the norm of `ρ (m + 1) - 1` is `p ^ (-1 / p ^ (m + 1))`. -/
theorem norm_compatibleCyclotomicRoot_succ_sub_one_pow_sub_one (m : ℕ) :
    ‖compatibleCyclotomicRoot p Ω (m + 1) - 1‖ ^ (p - 1) = ((p : ℝ) ^ ((p : ℝ) ^ (m + 1))⁻¹)⁻¹ := by
  rw [← Real.pow_rpow_inv_natCast (pow_nonneg (norm_nonneg _) (p - 1))
    (pow_ne_zero (m + 1) (Fact.out : p.Prime).ne_zero), ← pow_mul, mul_comm (p - 1),
    norm_compatibleCyclotomicRoot_succ_sub_one_pow, Real.inv_rpow (Nat.cast_nonneg p), Nat.cast_pow]

/-- **The one-step estimate for the normalized trace.** On `ℚ_p(ρ (m + 1))` the normalized trace
to `ℚ_p(ρ m)`, which is `p⁻¹` times the relative trace, loses at most the factor
`p ^ (1 / p ^ (m + 1))` in norm. -/
theorem norm_normalizedTrace_le_of_mem_succ (m : ℕ) {x : Ω} (hx : x ∈ K (m + 1)) :
    ‖normalizedTrace (K m) Ω x‖ ≤ (p : ℝ) ^ ((p : ℝ) ^ (m + 1))⁻¹ * ‖x‖ := by
  classical
  obtain ⟨b, rfl⟩ := exists_sum_mul_compatibleCyclotomicRoot_succ_sub_one_pow_eq p Ω m hx
  set π : Ω := compatibleCyclotomicRoot p Ω (m + 1) - 1
  set C : ℝ := (p : ℝ) ^ ((p : ℝ) ^ (m + 1))⁻¹
  have hC : 0 < C := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
  have hπC : ‖π‖ ^ (p - 1) * C = 1 := by
    rw [norm_compatibleCyclotomicRoot_succ_sub_one_pow_sub_one, inv_mul_cancel₀ hC.ne']
  have hπ1 : ‖π‖ ≤ 1 :=
    (pow_le_one_iff_of_nonneg (norm_nonneg _) (Nat.mul_ne_zero (pow_ne_zero _
      (Fact.out : p.Prime).ne_zero) (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt))).mp
      (by rw [norm_compatibleCyclotomicRoot_succ_sub_one_pow]
          exact inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))
  -- The norm of `∑ bᵢ πⁱ` is the largest norm of its nonzero terms.
  have hπe : ‖π‖ ^ (Module.finrank ℚ_[p] (K m) * p) = (p : ℝ)⁻¹ := by
    rw [finrank, show p ^ m * (p - 1) * p = p ^ (m + 1) * (p - 1) by ring,
      norm_compatibleCyclotomicRoot_succ_sub_one_pow]
  rw [← Finset.sum_filter_ne_zero, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi ↦ ?_
  have hip := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have h_le : ‖(b i : Ω) * π ^ i‖ ≤
      ‖∑ j ∈ Finset.range p with (b j : Ω) * π ^ j ≠ 0, (b j : Ω) * π ^ j‖ := by
    rw [IsUltrametricDist.norm_sum_eq_sup'_of_pairwise_ne ⟨i, hi⟩
      (pairwise_norm_mul_pow_ne (c := p) (by exact_mod_cast (Fact.out : p.Prime).one_lt) hπe
        fun j hj ↦ ?_)]
    · exact Finset.le_sup' (fun j ↦ ‖(b j : Ω) * π ^ j‖) hi
    obtain ⟨hj, hj0⟩ := Finset.mem_filter.mp hj
    refine ⟨Finset.mem_range.mp hj, ?_⟩
    have hbj : b j ≠ 0 := fun h ↦ hj0 (by simp [h])
    exact_mod_cast exists_norm_pow_finrank_eq_zpow hbj
  rw [show (b i : Ω) * π ^ i = b i • π ^ i by
      rw [Algebra.smul_def, IntermediateField.algebraMap_apply], map_smul,
    normalizedTrace_compatibleCyclotomicRoot_succ_sub_one_pow p m hip, smul_eq_mul, norm_mul,
    norm_pow, norm_neg, norm_one, one_pow, mul_one]
  calc ‖b i‖ = ‖b i‖ * ‖π‖ ^ (p - 1) * C := by rw [mul_assoc, hπC, mul_one]
    _ ≤ ‖(b i : Ω) * π ^ i‖ * C := by
        rw [norm_mul, norm_pow, ← AddSubgroupClass.coe_norm]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (norm_nonneg _) hπ1 (Nat.le_sub_one_of_lt hip)) (norm_nonneg _))
          hC.le
    _ ≤ _ := by rw [mul_comm _ C]; gcongr

/-! ### Uniform bounds -/

/-- The exponents `1 / (p ^ j (p - 1))` telescope: each is `1 / p ^ (j + 1)` plus the next. -/
private theorem inv_pow_mul_sub_one_eq (j : ℕ) :
    ((p : ℝ) ^ j * ((p : ℝ) - 1))⁻¹ =
      ((p : ℝ) ^ (j + 1))⁻¹ + ((p : ℝ) ^ (j + 1) * ((p : ℝ) - 1))⁻¹ := by
  have h1 : (p : ℝ) - 1 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (Fact.out : p.Prime).one_lt.ne')
  have h2 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  field_simp
  ring

/-- **Tate's uniform bound for the normalized traces.** For every level `n` and every `x` in some
level `ℚ_p(ρ m)` of the cyclotomic tower, the normalized trace to `ℚ_p(ρ n)` satisfies
`‖R_n x‖ ≤ p ^ (1 / (p ^ n (p - 1))) ‖x‖`. The constant tends to `1` as `n` grows. -/
theorem norm_normalizedTrace_le_of_mem (n : ℕ) {m : ℕ} {x : Ω} (hx : x ∈ K m) :
    ‖normalizedTrace (K n) Ω x‖ ≤ (p : ℝ) ^ ((p : ℝ) ^ n * ((p : ℝ) - 1))⁻¹ * ‖x‖ := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  -- On the level `ℚ_p(ρ n)` itself the normalized trace is the identity.
  have h_base (n : ℕ) {x : Ω} (hx : x ∈ K n) :
      ‖normalizedTrace (K n) Ω x‖ ≤ (p : ℝ) ^ ((p : ℝ) ^ n * ((p : ℝ) - 1))⁻¹ * ‖x‖ := by
    rw [AddSubgroupClass.coe_norm _ (normalizedTrace (K n) Ω x),
      Algebra.normalizedTrace_eq_self_of_mem hx]
    exact le_mul_of_one_le_left (norm_nonneg _)
      (Real.one_le_rpow hp.le (inv_nonneg.mpr (by nlinarith [pow_pos (zero_lt_one.trans hp) n])))
  -- Induction on the distance `k` from `ℚ_p(ρ n)`, descending one level at a time.
  suffices h : ∀ k n {x : Ω}, x ∈ K (n + k) →
      ‖normalizedTrace (K n) Ω x‖ ≤ (p : ℝ) ^ ((p : ℝ) ^ n * ((p : ℝ) - 1))⁻¹ * ‖x‖ by
    rcases le_or_gt m n with hmn | hmn
    · exact h_base n (monotone p Ω hmn hx)
    · exact h (m - n) n (by rwa [Nat.add_sub_cancel' hmn.le])
  intro k
  induction k with
  | zero => exact fun n x hx ↦ h_base n hx
  | succ k ih =>
    intro n x hx
    have hx' : x ∈ K (n + 1 + k) := by rwa [show n + 1 + k = n + (k + 1) by omega]
    rw [← Algebra.normalizedTrace_normalizedTrace_of_le (le_succ p Ω n) x]
    refine (norm_normalizedTrace_le_of_mem_succ p n (SetLike.coe_mem _)).trans ?_
    rw [← AddSubgroupClass.coe_norm]
    calc _ ≤ (p : ℝ) ^ ((p : ℝ) ^ (n + 1))⁻¹ *
          ((p : ℝ) ^ ((p : ℝ) ^ (n + 1) * ((p : ℝ) - 1))⁻¹ * ‖x‖) := by
          gcongr
          exact ih (n + 1) hx'
      _ = _ := by
          rw [← mul_assoc, ← Real.rpow_add (zero_lt_one.trans hp), ← inv_pow_mul_sub_one_eq]

/-- Tate's uniform bound on the full cyclotomic tower `ℚ_p(μ_{p^∞})`. -/
theorem norm_normalizedTrace_le_of_mem_cyclotomicTower (n : ℕ) {x : Ω}
    (hx : x ∈ cyclotomicTower p ℚ_[p] Ω) :
    ‖normalizedTrace (K n) Ω x‖ ≤ (p : ℝ) ^ ((p : ℝ) ^ n * ((p : ℝ) - 1))⁻¹ * ‖x‖ :=
  have ⟨_, hm⟩ := (mem_cyclotomicTower_iff_exists_mem p Ω).mp hx
  norm_normalizedTrace_le_of_mem p n hm

/-! ### The inverse of `σ - 1` on the trace kernel -/

/-- A power `τ ^ N` of a `ℚ_p`-automorphism `τ` of `Ω` moves each point by at most as much as `τ`
does. -/
private theorem norm_pow_apply_sub_le (τ : Ω ≃ₐ[ℚ_[p]] Ω) (N : ℕ) (x : Ω) :
    ‖(τ ^ N) x - x‖ ≤ ‖τ x - x‖ := by
  rw [AlgEquiv.coe_pow]
  exact IsUltrametricDist.norm_iterate_sub_le τ.toAddEquiv.toAddMonoidHom
    (fun v ↦ (AlgEquiv.norm_apply τ v).le) N x

/-- A cyclotomic automorphism fixing the root at level `n` preserves the normalized
trace to that level. -/
theorem normalizedTrace_apply_eq_of_apply_compatibleCyclotomicRoot_eq_self
    (n : ℕ) {σ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hfix : σ (compatibleCyclotomicRoot p Ω n) = compatibleCyclotomicRoot p Ω n) (x : Ω) :
    normalizedTrace (K n) Ω (σ x) = normalizedTrace (K n) Ω x := by
  let σ' : Ω →ₐ[K n] Ω :=
    { toRingHom := σ.toRingHom
      commutes' := fun a ↦ apply_eq_self_of_mem p Ω hfix a.property }
  exact normalizedTrace_map (K n) Ω σ' x

/-- Subtracting the identity from a cyclotomic automorphism fixing the root at level `n`
gives trace zero to that level. -/
theorem normalizedTrace_apply_sub_eq_zero_of_apply_compatibleCyclotomicRoot_eq_self
    (n : ℕ) {σ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hfix : σ (compatibleCyclotomicRoot p Ω n) = compatibleCyclotomicRoot p Ω n) (x : Ω) :
    normalizedTrace (K n) Ω (σ x - x) = 0 := by
  rw [map_sub, normalizedTrace_apply_eq_of_apply_compatibleCyclotomicRoot_eq_self p n hfix,
    sub_self]

/-- If a `ℚ_p`-automorphism `τ` of `Ω` fixes `ρ m` but not `ρ (m + 1)`, then on
`ℚ_p(ρ (m + 1))` the sum of its first `p` powers is `p` times the normalized trace to
`ℚ_p(ρ m)`: `τ` generates `Gal(ℚ_p(ρ (m + 1)) / ℚ_p(ρ m))`, a group of order `p`. -/
theorem sum_pow_apply_eq_mul_normalizedTrace (m : ℕ) {τ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hfix : τ (compatibleCyclotomicRoot p Ω m) = compatibleCyclotomicRoot p Ω m)
    (hmove : τ (compatibleCyclotomicRoot p Ω (m + 1)) ≠ compatibleCyclotomicRoot p Ω (m + 1))
    {x : Ω} (hx : x ∈ K (m + 1)) :
    ∑ i ∈ Finset.range p, (τ ^ i) x = p * normalizedTrace (K m) Ω x := by
  classical
  have hp := (Fact.out : p.Prime)
  obtain ⟨b, rfl⟩ := exists_sum_mul_compatibleCyclotomicRoot_succ_pow_eq p Ω m hx
  set ζ : Ω := compatibleCyclotomicRoot p Ω (m + 1)
  obtain ⟨ω, hωm, hω, hτζ⟩ := exists_isPrimitiveRoot_apply_eq_mul p Ω m hfix hmove
  have hτi (i : ℕ) {c : Ω} (hc : c ∈ K m) : (τ ^ i) c = c := by
    rw [AlgEquiv.coe_pow]
    exact Function.iterate_fixed (apply_eq_self_of_mem p Ω hfix hc) i
  have hτζi (i j : ℕ) : (τ ^ i) (ζ ^ j) = (ω ^ j) ^ i * ζ ^ j := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, map_pow, map_pow,
        apply_eq_self_of_mem p Ω hfix hωm, hτζ]
      ring
  -- Both sides are `p b₀`: the powers `ζ ^ j`, `0 < j < p`, are eigenvectors for nontrivial
  -- `p`-th roots of unity and have normalized trace zero.
  have hR (j : ℕ) (hj : j ∈ Finset.range p) (hj0 : j ≠ 0) :
      normalizedTrace (K m) Ω ((b j : Ω) * ζ ^ j) = 0 := by
    rw [show (b j : Ω) * ζ ^ j = b j • ζ ^ j by
      rw [Algebra.smul_def, IntermediateField.algebraMap_apply], map_smul,
      normalizedTrace_compatibleCyclotomicRoot_succ_pow_eq_zero p m (Nat.pos_of_ne_zero hj0)
        (Finset.mem_range.mp hj), smul_zero]
  have hS (j : ℕ) (hj : j ∈ Finset.range p) (hj0 : j ≠ 0) :
      ∑ i ∈ Finset.range p, (ω ^ j) ^ i = 0 :=
    (hω.pow_of_coprime j ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
      (Nat.pos_of_ne_zero hj0) (Finset.mem_range.mp hj))).symm)).geom_sum_eq_zero hp.one_lt
  have hτb (i j : ℕ) : (τ ^ i) (b j : Ω) = b j := hτi i (b j).property
  simp_rw [map_sum, map_mul, hτb, hτζi]
  rw [Finset.sum_comm, Finset.sum_eq_single 0 (fun j hj hj0 ↦ by
      simp only [← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum, hS j hj hj0, mul_zero,
        zero_mul]) (fun h ↦ absurd (Finset.mem_range.mpr hp.pos) h),
    Finset.sum_eq_single 0 hR (fun h ↦ absurd (Finset.mem_range.mpr hp.pos) h)]
  have h0 : normalizedTrace (K m) Ω (b 0 : Ω) = b 0 :=
    normalizedTrace_algebraMap_apply_eq_self (K m) Ω (b 0)
  simp [h0]

/-- **Tate's estimate at one step.** If a `ℚ_p`-automorphism `τ` of `Ω` fixes `ρ m` but not
`ρ (m + 1)`, then every `x ∈ ℚ_p(ρ (m + 1))` of normalized trace zero to `ℚ_p(ρ m)` satisfies
`‖x‖ ≤ p ‖τ x - x‖`. -/
theorem norm_le_mul_norm_apply_sub_of_mem_succ (m : ℕ) {τ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hfix : τ (compatibleCyclotomicRoot p Ω m) = compatibleCyclotomicRoot p Ω m)
    (hmove : τ (compatibleCyclotomicRoot p Ω (m + 1)) ≠ compatibleCyclotomicRoot p Ω (m + 1))
    {x : Ω} (hx : x ∈ K (m + 1)) (h0 : normalizedTrace (K m) Ω x = 0) :
    ‖x‖ ≤ p * ‖τ x - x‖ := by
  have hsum := sum_pow_apply_eq_mul_normalizedTrace p m hfix hmove hx
  rw [h0, ZeroMemClass.coe_zero, mul_zero] at hsum
  -- `p x = -∑_{i < p} (τ ^ i x - x)`, and each `τ ^ i` moves `x` by at most `‖τ x - x‖`.
  have h : (p : Ω) * x = -∑ i ∈ Finset.range p, ((τ ^ i) x - x) := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hle : ‖(p : Ω) * x‖ ≤ ‖τ x - x‖ := by
    rw [h, norm_neg]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ ↦
      norm_pow_apply_sub_le p τ i x
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  rw [norm_mul, ← map_natCast (algebraMap ℚ_[p] Ω), PadicAlgCl.norm_extends, Padic.norm_p] at hle
  calc ‖x‖ = p * ((p : ℝ)⁻¹ * ‖x‖) := by rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
    _ ≤ p * ‖τ x - x‖ := by gcongr

/-- For `x ∈ ℚ_p(ρ (m + 1))`, `‖x - R_m x‖ ≤ p ^ (1 / p ^ (m + 1)) ‖x‖`, where `R_m` is the
normalized trace to `ℚ_p(ρ m)`. -/
theorem norm_sub_normalizedTrace_le_of_mem_succ (m : ℕ) {x : Ω} (hx : x ∈ K (m + 1)) :
    ‖x - normalizedTrace (K m) Ω x‖ ≤ (p : ℝ) ^ ((p : ℝ) ^ (m + 1))⁻¹ * ‖x‖ :=
  (IsUltrametricDist.norm_sub_le_max _ _).trans (max_le
    (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow
      (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (by positivity)))
    (norm_normalizedTrace_le_of_mem_succ p m hx))

/-- The normalized trace to `ℚ_p(ρ m)` on `ℚ_p(ρ (m + 1))` commutes with every
`ℚ_p`-automorphism `σ` of `Ω` that commutes with a generator `τ` of
`Gal(ℚ_p(ρ (m + 1)) / ℚ_p(ρ m))`. -/
private theorem normalizedTrace_apply_of_commute (m : ℕ) {σ τ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hfix : τ (compatibleCyclotomicRoot p Ω m) = compatibleCyclotomicRoot p Ω m)
    (hmove : τ (compatibleCyclotomicRoot p Ω (m + 1)) ≠ compatibleCyclotomicRoot p Ω (m + 1))
    (hστ : Commute σ τ) {x : Ω} (hx : x ∈ K (m + 1)) :
    (normalizedTrace (K m) Ω (σ x) : Ω) = σ (normalizedTrace (K m) Ω x) := by
  have hp : (p : Ω) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine mul_left_cancel₀ hp ?_
  rw [← sum_pow_apply_eq_mul_normalizedTrace p m hfix hmove (apply_mem p Ω (m + 1) σ hx),
    ← map_natCast σ, ← map_mul, ← sum_pow_apply_eq_mul_normalizedTrace p m hfix hmove hx,
    map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, (hστ.pow_right i).eq]

/-- The inductive step of Tate's estimate: a bound `‖w‖ ≤ c ‖σ w - w‖` on the trace-zero part
of `ℚ_p(ρ m)` propagates, with the extra factor `p ^ (1 / p ^ (m + 1))`, to `ℚ_p(ρ (m + 1))`,
provided some power of `σ` fixes `ρ m` but not `ρ (m + 1)`. -/
private theorem norm_le_of_mem_succ_of_forall_mem {n m : ℕ} (hnm : n ≤ m)
    {σ : Ω ≃ₐ[ℚ_[p]] Ω} (N : ℕ)
    (hfix : (σ ^ N) (compatibleCyclotomicRoot p Ω m) = compatibleCyclotomicRoot p Ω m)
    (hmove : (σ ^ N) (compatibleCyclotomicRoot p Ω (m + 1)) ≠
      compatibleCyclotomicRoot p Ω (m + 1))
    {c : ℝ} (hc : p ≤ c)
    (ih : ∀ w ∈ K m, normalizedTrace (K n) Ω w = 0 → ‖w‖ ≤ c * ‖σ w - w‖)
    {x : Ω} (hx : x ∈ K (m + 1)) (h0 : normalizedTrace (K n) Ω x = 0) :
    ‖x‖ ≤ (p : ℝ) ^ ((p : ℝ) ^ (m + 1))⁻¹ * c * ‖σ x - x‖ := by
  set C : ℝ := (p : ℝ) ^ ((p : ℝ) ^ (m + 1))⁻¹
  -- Split `x = y + w` with `w = R_m x ∈ ℚ_p(ρ m)` and `R_m y = 0`.
  set w : Ω := ((normalizedTrace (K m) Ω x : K m) : Ω)
  set y : Ω := x - w
  set z : Ω := σ x - x with hzdef
  have hz : z ∈ K (m + 1) := sub_mem (apply_mem p Ω (m + 1) σ hx) hx
  have hRw : normalizedTrace (K m) Ω w = normalizedTrace (K m) Ω x :=
    Subtype.ext (Algebra.normalizedTrace_eq_self_of_mem (SetLike.coe_mem _))
  have hy : y ∈ K (m + 1) := sub_mem hx (le_succ p Ω m (SetLike.coe_mem _))
  have hRy : normalizedTrace (K m) Ω y = 0 := by rw [map_sub, hRw, sub_self]
  -- `R_m` commutes with `σ`, so `σ w - w = R_m z` and `σ y - y = z - R_m z`.
  have hσw : σ w - w = normalizedTrace (K m) Ω z := by
    rw [hzdef, map_sub, AddSubgroupClass.coe_sub, normalizedTrace_apply_of_commute p m hfix hmove
      (Commute.self_pow σ N) hx]
  have hσy : σ y - y = z - normalizedTrace (K m) Ω z := by
    rw [← hσw, map_sub]
    ring
  have hy' : ‖y‖ ≤ p * (C * ‖z‖) := by
    have h1 : ‖(σ ^ N) y - y‖ ≤ ‖σ y - y‖ := norm_pow_apply_sub_le p σ N y
    have h2 : ‖σ y - y‖ ≤ C * ‖z‖ := by
      rw [hσy]
      exact norm_sub_normalizedTrace_le_of_mem_succ p m hz
    exact (norm_le_mul_norm_apply_sub_of_mem_succ p m hfix hmove hy hRy).trans
      (mul_le_mul_of_nonneg_left (h1.trans h2) (Nat.cast_nonneg p))
  -- `R_n w = R_n x = 0`, so the bound on `ℚ_p(ρ m)` applies to `w`.
  have hw' : ‖w‖ ≤ c * (C * ‖z‖) := by
    have hRnw : normalizedTrace (K n) Ω w = 0 := by
      rw [Algebra.normalizedTrace_normalizedTrace_of_le (monotone p Ω hnm), h0]
    refine (ih w (SetLike.coe_mem _) hRnw).trans ?_
    rw [hσw]
    exact mul_le_mul_of_nonneg_left (norm_normalizedTrace_le_of_mem_succ p m hz)
      ((Nat.cast_nonneg p).trans hc)
  calc ‖x‖ = ‖y + w‖ := by rw [sub_add_cancel]
    _ ≤ max ‖y‖ ‖w‖ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ c * (C * ‖z‖) := max_le (hy'.trans (by gcongr)) hw'
    _ = C * c * ‖z‖ := by ring

/-- The successive-generator condition: each `p ^ k` power of `σ` fixes the current
level and moves the root of the next level. -/
abbrev IsSuccessiveGenerator (n : ℕ) (σ : Ω ≃ₐ[ℚ_[p]] Ω) : Prop :=
  ∀ k, (σ ^ p ^ k) (compatibleCyclotomicRoot p Ω (n + k)) =
      compatibleCyclotomicRoot p Ω (n + k) ∧
    (σ ^ p ^ k) (compatibleCyclotomicRoot p Ω (n + k + 1)) ≠
      compatibleCyclotomicRoot p Ω (n + k + 1)

/-- A successive generator at level `n` fixes the root of that level. -/
theorem IsSuccessiveGenerator.apply_compatibleCyclotomicRoot_eq_self {n : ℕ} {σ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hσ : IsSuccessiveGenerator p n σ) :
    σ (compatibleCyclotomicRoot p Ω n) = compatibleCyclotomicRoot p Ω n := by
  simpa using (hσ 0).1

/-- **Tate's bounded inverse of `γ - 1` on the trace kernel.** Let `σ` be a `ℚ_p`-automorphism of
`Ω` such that, for every `k`, the power `σ ^ p ^ k` fixes `ρ (n + k)` but not `ρ (n + k + 1)`, so
that it generates `Gal(ℚ_p(ρ (n + k + 1)) / ℚ_p(ρ (n + k)))`. Then every `x ∈ ℚ_p(μ_{p^∞})` with
`R_n x = 0` satisfies `‖x‖ ≤ p ^ (1 + 1 / (p ^ (n + 1) (p - 1))) ‖σ x - x‖`. In particular `σ - 1`
is injective on the kernel of `R_n`, with inverse bounded by `p ^ 2` independently of `n`. (For
`p = 2` and `n = 0` no such `σ` exists: `Gal(ℚ_2(μ_{2^∞}) / ℚ_2)` is not procyclic.) -/
theorem norm_le_mul_norm_apply_sub_of_normalizedTrace_eq_zero (n : ℕ) {σ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hσ : IsSuccessiveGenerator p n σ)
    {x : Ω} (hx : x ∈ cyclotomicTower p ℚ_[p] Ω) (h0 : normalizedTrace (K n) Ω x = 0) :
    ‖x‖ ≤ (p : ℝ) ^ (1 + ((p : ℝ) ^ (n + 1) * ((p : ℝ) - 1))⁻¹) * ‖σ x - x‖ := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℝ, ∀ j, D j = ((p : ℝ) ^ j * ((p : ℝ) - 1))⁻¹ := ⟨_, fun _ ↦ rfl⟩
  have hD0 (j : ℕ) : 0 ≤ D j := by
    rw [hD]
    exact inv_nonneg.mpr (mul_nonneg (by positivity) (by linarith))
  -- On `ℚ_p(ρ (n + 1 + k))` the constant is `p ^ (1 + D (n + 1) - D (n + 1 + k))`.
  have key (k : ℕ) : ∀ y ∈ K (n + 1 + k), normalizedTrace (K n) Ω y = 0 →
      ‖y‖ ≤ (p : ℝ) ^ (1 + D (n + 1) - D (n + 1 + k)) * ‖σ y - y‖ := by
    induction k with
    | zero =>
      intro y hy hy0
      have := norm_le_mul_norm_apply_sub_of_mem_succ p n
        (IsSuccessiveGenerator.apply_compatibleCyclotomicRoot_eq_self p hσ)
        (by simpa using (hσ 0).2) hy hy0
      simpa using this
    | succ k ih =>
      intro y hy hy0
      have hfix := (hσ (k + 1)).1
      have hmove := (hσ (k + 1)).2
      rw [show n + (k + 1) = n + 1 + k by ring] at hfix hmove
      have hc : (p : ℝ) ≤ (p : ℝ) ^ (1 + D (n + 1) - D (n + 1 + k)) := by
        refine le_of_eq_of_le (Real.rpow_one _).symm (Real.rpow_le_rpow_of_exponent_le hp.le ?_)
        have : D (n + 1 + k) ≤ D (n + 1) := by
          rw [hD, hD]
          exact inv_anti₀ (mul_pos (by positivity) (by linarith)) (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ hp.le (by omega)) (by linarith))
        linarith
      refine (norm_le_of_mem_succ_of_forall_mem p (by omega : n ≤ n + 1 + k) (p ^ (k + 1))
        hfix hmove hc ih hy hy0).trans_eq ?_
      rw [← Real.rpow_add (zero_lt_one.trans hp), show n + 1 + (k + 1) = n + 1 + k + 1 by ring,
        hD (n + 1 + k), hD (n + 1 + k + 1), inv_pow_mul_sub_one_eq p (n + 1 + k)]
      congr 2
      ring
  obtain ⟨m, hm⟩ := (mem_cyclotomicTower_iff_exists_mem p Ω).mp hx
  rcases le_or_gt m n with hmn | hmn
  · -- On `ℚ_p(ρ n)` itself `R_n` is the identity, so `x = 0`.
    obtain rfl : x = 0 := by
      rw [← Algebra.normalizedTrace_eq_self_of_mem (monotone p Ω hmn hm), h0,
        ZeroMemClass.coe_zero]
    simp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
    refine (key k x (by rwa [add_right_comm]) h0).trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hp.le ?_) (norm_nonneg _))
    linarith [hD0 (n + 1 + k), hD (n + 1)]

end padicCyclotomicField

end TauCeti
