/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.NormalizedTrace
public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.NumberTheory.Cyclotomic.PadicTower.Basic

import TauCeti.Analysis.Normed.Field.NormalizedTrace.KernelInverse
import TauCeti.Analysis.Normed.Field.Ultra
import TauCeti.FieldTheory.Galois.Trace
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
`‖x‖ ≤ p ‖τ x - x‖` when `R_m x = 0`. The general normalized-trace summable-loss estimate then gives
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

/-- The restriction to `K (m + 1)` of an automorphism that fixes `K m` pointwise. -/
private noncomputable def restrictSucc (m : ℕ) {τ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hfix : τ (compatibleCyclotomicRoot p Ω m) = compatibleCyclotomicRoot p Ω m) :
    K (m + 1) ≃ₐ[K m] K (m + 1) :=
  AlgEquiv.restrictNormalHom (K (m + 1))
    (AlgEquiv.ofCommutes τ.toRingEquiv fun a : K m ↦ apply_eq_self_of_mem p Ω hfix a.property)

/-- The restriction's powers agree with the ambient powers under the field inclusion. -/
private theorem coe_restrictSucc_pow_apply (m : ℕ) {τ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hfix : τ (compatibleCyclotomicRoot p Ω m) = compatibleCyclotomicRoot p Ω m)
    (i : ℕ) (y : K (m + 1)) :
    (((restrictSucc p m hfix) ^ i) y : Ω) = (τ ^ i) (y : Ω) := by
  let τ₀ : Ω ≃ₐ[K m] Ω := AlgEquiv.ofCommutes τ.toRingEquiv fun a : K m ↦
    apply_eq_self_of_mem p Ω hfix a.property
  calc
    (((restrictSucc p m hfix) ^ i) y : Ω) =
        (AlgEquiv.restrictNormalHom (K (m + 1)) (τ₀ ^ i) y : Ω) := by
      rw [restrictSucc, map_pow]
    _ = (τ₀ ^ i) (y : Ω) := AlgEquiv.restrictNormal_commutes _ _ y
    _ = (τ ^ i) (y : Ω) := by
      have hcoe : (τ₀ : Ω → Ω) = (τ : Ω → Ω) := by
        funext z
        simp only [τ₀, AlgEquiv.ofCommutes_apply, AlgEquiv.coe_toRingEquiv]
      simp only [AlgEquiv.coe_pow, hcoe]

/-- The restriction acts on the next cyclotomic level as the ambient automorphism does. -/
private theorem coe_restrictSucc_apply (m : ℕ) {τ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hfix : τ (compatibleCyclotomicRoot p Ω m) = compatibleCyclotomicRoot p Ω m)
    (y : K (m + 1)) : (restrictSucc p m hfix y : Ω) = τ (y : Ω) := by
  simpa only [pow_one] using coe_restrictSucc_pow_apply p m hfix 1 y

/-- A nontrivial restriction to the next cyclotomic level generates its prime-order Galois group. -/
private theorem orderOf_restrictSucc (m : ℕ) {τ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hfix : τ (compatibleCyclotomicRoot p Ω m) = compatibleCyclotomicRoot p Ω m)
    (hmove : τ (compatibleCyclotomicRoot p Ω (m + 1)) ≠ compatibleCyclotomicRoot p Ω (m + 1)) :
    orderOf (restrictSucc p m hfix) = Module.finrank (K m) (K (m + 1)) := by
  rw [finrank_succ]
  apply orderOf_eq_prime
  · have hcard : Nat.card (K (m + 1) ≃ₐ[K m] K (m + 1)) = p := by
      rw [IsGalois.card_aut_eq_finrank, finrank_succ]
    simpa only [hcard] using (pow_card_eq_one' (x := restrictSucc p m hfix))
  · intro h
    apply hmove
    have hh := coe_restrictSucc_apply p m hfix (root p Ω (m + 1))
    simp only [h, AlgEquiv.one_apply, coe_root] at hh
    exact hh.symm

/-- A cyclotomic automorphism fixing the root at level `n` preserves the normalized
trace to that level. -/
theorem normalizedTrace_apply_eq_of_apply_compatibleCyclotomicRoot_eq_self
    (n : ℕ) {σ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hfix : σ (compatibleCyclotomicRoot p Ω n) = compatibleCyclotomicRoot p Ω n) (x : Ω) :
    normalizedTrace (K n) Ω (σ x) = normalizedTrace (K n) Ω x := by
  exact TauCeti.Algebra.normalizedTrace_apply_eq_of_fix_intermediateField (K n) σ
    (fun a ↦ apply_eq_self_of_mem p Ω hfix a.property) x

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
  let y : K (m + 1) := ⟨x, hx⟩
  let ρ := restrictSucc p m hfix
  have hsum := ρ.algebraMap_trace_eq_sum_pow_of_orderOf_eq_finrank
    (orderOf_restrictSucc p m hfix hmove) y
  rw [finrank_succ] at hsum
  have htr : Algebra.trace (K m) (K (m + 1)) y = (p : K m) * normalizedTrace (K m) Ω x := by
    have hR : normalizedTrace (K m) Ω x = normalizedTrace (K m) (K (m + 1)) y := by
      simpa only [IntermediateField.algebraMap_apply, y, Subtype.coe_mk]
        using normalizedTrace_algebraMap_apply (K m) (K (m + 1)) Ω y
    rw [hR, normalizedTrace_eq_of_finiteDimensional_apply, finrank_succ, smul_eq_mul]
    have hpK : (p : K m) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    simp only [y, ← mul_assoc, mul_inv_cancel₀ hpK, one_mul]
  calc
    ∑ i ∈ Finset.range p, (τ ^ i) x =
        algebraMap (K (m + 1)) Ω (∑ i ∈ Finset.range p, (ρ ^ i) y) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (coe_restrictSucc_pow_apply p m hfix i y).symm
    _ = algebraMap (K (m + 1)) Ω (algebraMap (K m) (K (m + 1))
        (Algebra.trace (K m) (K (m + 1)) y)) := congrArg (algebraMap (K (m + 1)) Ω) hsum.symm
    _ = algebraMap (K m) Ω (Algebra.trace (K m) (K (m + 1)) y) := by
      rw [← IsScalarTower.algebraMap_apply]
    _ = p * normalizedTrace (K m) Ω x := by
      rw [htr, map_mul, map_natCast, IntermediateField.algebraMap_apply]

/-- **Tate's estimate at one step.** If a `ℚ_p`-automorphism `τ` of `Ω` fixes `ρ m` but not
`ρ (m + 1)`, then every `x ∈ ℚ_p(ρ (m + 1))` of normalized trace zero to `ℚ_p(ρ m)` satisfies
`‖x‖ ≤ p ‖τ x - x‖`. -/
theorem norm_le_mul_norm_apply_sub_of_mem_succ (m : ℕ) {τ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hfix : τ (compatibleCyclotomicRoot p Ω m) = compatibleCyclotomicRoot p Ω m)
    (hmove : τ (compatibleCyclotomicRoot p Ω (m + 1)) ≠ compatibleCyclotomicRoot p Ω (m + 1))
    {x : Ω} (hx : x ∈ K (m + 1)) (h0 : normalizedTrace (K m) Ω x = 0) :
    ‖x‖ ≤ p * ‖τ x - x‖ := by
  let y : K (m + 1) := ⟨x, hx⟩
  let ρ := restrictSucc p m hfix
  have hnorm (z : K (m + 1)) : ‖ρ z‖ ≤ ‖z‖ := by
    simp only [AddSubgroupClass.coe_norm]
    rw [coe_restrictSucc_apply p m hfix z]
    exact (AlgEquiv.norm_apply τ (z : Ω)).le
  have h0y : normalizedTrace (K m) (K (m + 1)) y = 0 := by
    rw [← normalizedTrace_algebraMap_apply (K m) (K (m + 1)) Ω y,
      IntermediateField.algebraMap_apply]
    simpa only [y, Subtype.coe_mk] using h0
  have h := ρ.norm_le_inv_norm_finrank_mul_norm_apply_sub_of_normalizedTrace_eq_zero (x := y)
    (orderOf_restrictSucc p m hfix hmove) hnorm h0y
  rw [finrank_succ] at h
  have hpnorm : ‖(p : K (m + 1))‖ = (p : ℝ)⁻¹ := by
    rw [AddSubgroupClass.coe_norm, ← IntermediateField.algebraMap_apply (K (m + 1)),
      map_natCast, ← map_natCast (algebraMap ℚ_[p] Ω), PadicAlgCl.norm_extends, Padic.norm_p]
  rw [hpnorm, inv_inv] at h
  simp only [AddSubgroupClass.coe_norm, AddSubgroupClass.coe_sub] at h
  rw [coe_restrictSucc_apply p m hfix y] at h
  simpa only [y, Subtype.coe_mk] using h

/-- For `x ∈ ℚ_p(ρ (m + 1))`, `‖x - R_m x‖ ≤ p ^ (1 / p ^ (m + 1)) ‖x‖`, where `R_m` is the
normalized trace to `ℚ_p(ρ m)`. -/
theorem norm_sub_normalizedTrace_le_of_mem_succ (m : ℕ) {x : Ω} (hx : x ∈ K (m + 1)) :
    ‖x - normalizedTrace (K m) Ω x‖ ≤ (p : ℝ) ^ ((p : ℝ) ^ (m + 1))⁻¹ * ‖x‖ :=
  calc
    ‖x - normalizedTrace (K m) Ω x‖ ≤ max ‖x‖ ‖normalizedTrace (K m) Ω x‖ := by
      simpa only [sub_eq_add_neg, norm_neg, AddSubgroupClass.coe_norm] using
        (IsUltrametricDist.norm_add_le_max x (-normalizedTrace (K m) Ω x))
    _ ≤ (p : ℝ) ^ ((p : ℝ) ^ (m + 1))⁻¹ * ‖x‖ := max_le
      (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow
        (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (by positivity)))
      (norm_normalizedTrace_le_of_mem_succ p m hx)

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
  let E (k : ℕ) := K (n + k)
  let δ (k : ℕ) : ℝ := ((p : ℝ) ^ (n + k + 2))⁻¹
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : 0 < (p : ℝ) := zero_lt_one.trans hp
  have hmono : Monotone E := fun _ _ h ↦ monotone p Ω (Nat.add_le_add_left h n)
  have hE (k : ℕ) : (E k).map σ.toAlgHom ≤ E k := (map_eq p Ω (n + k) σ).le
  have hδ (k : ℕ) : δ k = ((p : ℝ) ^ (n + 2))⁻¹ * ((p : ℝ)⁻¹) ^ k := by
    dsimp [δ]
    rw [Nat.add_right_comm n k 2, pow_add, mul_inv, inv_pow]
  have hsum : Summable δ := by
    refine ((summable_geometric_of_lt_one (inv_nonneg.mpr hp0.le)
      ((inv_lt_one₀ hp0).mpr hp)).mul_left (((p : ℝ) ^ (n + 2))⁻¹)).congr ?_
    intro k
    exact (hδ k).symm
  have htotal : (∑' k, δ k) = ((p : ℝ) ^ (n + 1) * ((p : ℝ) - 1))⁻¹ := by
    simp_rw [hδ, tsum_mul_left, tsum_geometric_of_lt_one (inv_nonneg.mpr hp0.le)
      ((inv_lt_one₀ hp0).mpr hp)]
    field_simp [pow_succ, hp0.ne', sub_ne_zero.mpr hp.ne']
    ring
  have htrace (k : ℕ) (y : Ω) (hy : y ∈ E (k + 2)) :
      ‖normalizedTrace (E (k + 1)) Ω y‖ ≤ (p : ℝ) ^ δ k * ‖y‖ := by
    have hk : n + (k + 1) + 1 = n + k + 2 := by omega
    have hy' : y ∈ K (n + (k + 1) + 1) := by
      simpa only [E, hk, Nat.add_assoc] using hy
    have ht := norm_normalizedTrace_le_of_mem_succ p (n + (k + 1)) hy'
    rw [hk] at ht
    simpa only [E, δ] using ht
  have hinv (k : ℕ) (y : Ω) (hy : y ∈ E (k + 1))
      (hy0 : normalizedTrace (E k) Ω y = 0) : ‖y‖ ≤ (p : ℝ) * ‖σ y - y‖ := by
    have hy' : y ∈ K (n + k + 1) := by simpa only [E, ← Nat.add_assoc] using hy
    have hy0' : normalizedTrace (K (n + k)) Ω y = 0 := by simpa only [E] using hy0
    exact (norm_le_mul_norm_apply_sub_of_mem_succ p (n + k) (hσ k).1 (hσ k).2 hy' hy0').trans
      (mul_le_mul_of_nonneg_left
        (σ.norm_pow_apply_sub_le (fun z ↦ (AlgEquiv.norm_apply σ z).le) (p ^ k) y) hp0.le)
  obtain ⟨m, hm⟩ := (mem_cyclotomicTower_iff_exists_mem p Ω).mp hx
  have hm' : x ∈ E m := monotone p Ω (Nat.le_add_left _ _) hm
  have h := norm_le_mul_rpow_mul_norm_apply_sub_of_normalizedTrace_eq_zero_of_summable
    E hmono σ hE hp.le hp0.le δ hsum htrace hinv ⟨m, hm'⟩ h0
  rw [htotal] at h
  have hr : (p : ℝ) ^ (1 + ((p : ℝ) ^ (n + 1) * ((p : ℝ) - 1))⁻¹) =
      (p : ℝ) * (p : ℝ) ^ ((p : ℝ) ^ (n + 1) * ((p : ℝ) - 1))⁻¹ := by
    rw [Real.rpow_add hp0, Real.rpow_one]
  rwa [hr]

end padicCyclotomicField

end TauCeti
