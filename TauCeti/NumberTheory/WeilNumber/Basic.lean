/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.GroupTheory.Subgroup.Saturated

import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.FieldTheory.AlgebraicClosure
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Weil numbers

Fix a real number `q > 1` and an integer `n`. An element `α` of a field `K` of characteristic zero
is a *Weil `q`-number of weight `n`* (Deligne: *pure of weight `n` relative to `q`*) if `α` is
algebraic over `ℚ` and every complex root of its minimal polynomial over `ℚ` has absolute value
`q ^ (n / 2)`. By Deligne, the eigenvalues of geometric Frobenius on the `ℓ`-adic cohomology
`H^i` of a smooth projective variety over a finite field with `q` elements are Weil `q`-numbers
of weight `i` (and algebraic integers), and the weight of a Frobenius module is read off from
them.

The predicate only depends on the minimal polynomial of `α`, so it is preserved and reflected by
field homomorphisms and does not depend on the ambient field. It is equivalent to the condition
`‖σ α‖ = q ^ (n / 2)` for every field embedding `σ` into `ℂ` of the algebraic closure of `ℚ`
in `K`. Algebraicity is part of the definition: a transcendental element has minimal polynomial
`0`, whose complex root condition would be vacuous. Integrality over `ℤ` is a separate condition:
`q⁻¹` is a Weil `q`-number of weight `-2` for every integer `q ≥ 2`, but not an algebraic integer.

## Main definitions

* `TauCeti.IsWeilNumber q n α`: `α` is a Weil `q`-number of weight `n`.
* `TauCeti.weilWeight q α`: the weight of a Weil `q`-number, `0` on other elements.
* `TauCeti.weilNumberZeroUnits K hq`: the subgroup of `Kˣ` of the Weil `q`-numbers of weight `0`.

## Main results

* `TauCeti.IsWeilNumber.norm_apply_eq`: every field embedding into `ℂ` sends a Weil `q`-number
  of weight `n` to a complex number of absolute value `q ^ (n / 2)`.
* `TauCeti.isWeilNumber_iff_forall_norm_apply_eq`: over a field algebraic over `ℚ`, this
  modulus condition at every complex embedding characterizes Weil numbers.
* `TauCeti.isWeilNumber_map_iff`: field homomorphisms preserve and reflect Weil numbers.
* `TauCeti.IsWeilNumber.of_aeval_minpoly_eq_zero`, `TauCeti.IsWeilNumber.of_irreducible`: Galois
  conjugates of a Weil number, over `ℚ` or over any coefficient field, are Weil numbers of the
  same weight.
* `TauCeti.isWeilNumber_iff_of_irreducible`: a root of an irreducible polynomial is a Weil number
  of weight `n` exactly when all its roots in an algebraically closed field are.
* `TauCeti.IsWeilNumber.of_aeval_eq_zero`: a root of a nonzero rational polynomial all of whose
  complex roots have absolute value `q ^ (n / 2)` is a Weil `q`-number of weight `n`.
* `TauCeti.IsWeilNumber.ne_zero`, `TauCeti.IsWeilNumber.unique`: a Weil number is nonzero and
  its weight is unique.
* `TauCeti.IsWeilNumber.mul`, `TauCeti.IsWeilNumber.inv`, `TauCeti.IsWeilNumber.zpow`,
  `TauCeti.IsWeilNumber.multiset_prod`: weights add under products and are negated by inverses.
* `TauCeti.IsWeilNumber.mul_left_iff`: multiplying by a Weil `q`-number of weight `m` adds `m`
  to the weight, and reflects Weil numbers.
* `TauCeti.IsWeilNumber.abs_coeff_zero_minpoly`: the constant coefficient of the minimal
  polynomial of a Weil `q`-number of weight `n` and degree `d` has absolute value `q ^ (n d / 2)`.
* `TauCeti.isWeilNumber_ratCast_iff`: a rational number `r` is a Weil `q`-number of weight `n`
  exactly when `1 < q` and `|r| = q ^ (n / 2)`.
* `TauCeti.isWeilNumber_inv_iff`: `α⁻¹` is a Weil `q`-number of weight `n` if and only if `α` is
  one of weight `-n`.
* `TauCeti.IsWeilNumber.conj_apply`: the complex conjugate of `σ α` is `q ^ n / σ α`.
* `TauCeti.isWeilNumber_pow_iff`: `α` is a Weil `q`-number of weight `n` if and only if `α ^ r`
  is a Weil `q ^ r`-number of weight `n`, for `r ≠ 0` and `0 ≤ q`.
* `TauCeti.isWeilNumber_zero_pow_iff`: `α` is a Weil `q`-number of weight `0` if and only if
  `α ^ r` is one, for `r ≠ 0`.
* `TauCeti.powSaturated_weilNumberZeroUnits`: the subgroup of the Weil `q`-numbers of weight `0` is
  saturated.
* `TauCeti.isWeilNumber_pow_left_iff`: for the same `r` and `q`, the Weil `q ^ r`-numbers of weight
  `n` are the Weil `q`-numbers of weight `r * n`.
* `TauCeti.exists_isWeilNumber_of_mem_closure`: for `q > 1`, the Weil `q`-numbers of integer weight
  are closed under the group operations.
* `TauCeti.IsWeilNumber.weilWeight_eq`: a Weil number of weight `n` has weight `n`;
  `TauCeti.weilWeight_inv`, `TauCeti.weilWeight_mul`, `TauCeti.weilWeight_pow`: the weight is
  negated by inverses, additive on products of Weil numbers, and unchanged by passing from `α`
  and `q` to `α ^ r` and `q ^ r`.
* `TauCeti.norm_eq_sqrt_of_sq_sub_mul_add_eq_zero`: a complex root of `X² - t X + q` with `t`
  real and `t² ≤ 4 q` has absolute value `√q`.
* `TauCeti.norm_eq_one_or_eq_of_sq_sub_mul_add_eq_zero`: for `0 ≤ q` and `|t| = q + 1`, every
  complex root of `X² - t X + q` has modulus `1` or `q`.
* `TauCeti.exists_sq_sub_mul_add_eq_zero_of_two_mul_sqrt_lt`: for `1 < q` and
  `2 √q < |t| < q + 1`, the same quadratic has a real root `z` with `√q < |z| < q`.
* `TauCeti.norm_eq_sqrt_of_im_add_div_eq_zero`: for `0 ≤ q` and `z ≠ 0`, if `z + q / z` is a real
  number in `[-2 √q, 2 √q]`, then `‖z‖ = √q`.
* `TauCeti.im_eq_zero_and_abs_re_le_of_forall_norm_eq_sqrt`: conversely, if every complex root of
  `X² - u X + q` has absolute value `√q`, then `u` is real in `[-2 √q, 2 √q]`.

The file closes with the basic examples: the roots of `X² - X + 2` are Weil `2`-numbers of
weight `1`, roots of unity have weight `0`, `1 + √2` is a Weil number for no `q` and no weight
although its absolute value at one real embedding is `(1 + √2)²` raised to `1 / 2`, and `q⁻¹`
is a Weil number that is not an algebraic integer.

## References

* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.2, (1.2.1), (1.2.12)
  and (1.2.14).
* P. Deligne, *La conjecture de Weil. I*, Publ. Math. IHÉS 43 (1974), §1, (1.5.1) and (1.7).
-/

public section

open Polynomial

namespace TauCeti

variable {K L : Type*} [Field K] [Algebra ℚ K] [Field L] [Algebra ℚ L]
  {q : ℝ} {n m : ℤ} {α β : K}

/-- An element `α` of a field of characteristic zero is a *Weil `q`-number of weight `n`* if
`1 < q`, `α` is algebraic over `ℚ`, and every complex root of the minimal polynomial of `α`
over `ℚ` has absolute value `q ^ (n / 2)`. -/
structure IsWeilNumber (q : ℝ) (n : ℤ) (α : K) : Prop where
  /-- The base of a Weil number is greater than `1`. -/
  one_lt : 1 < q
  /-- A Weil number is algebraic over `ℚ`. -/
  isIntegral : IsIntegral ℚ α
  /-- Every complex root of the minimal polynomial of `α` over `ℚ` (every Galois conjugate of `α`
  in `ℂ`) has absolute value `q ^ (n / 2)`. -/
  norm_eq_of_mem_aroots ⦃z : ℂ⦄ : z ∈ (minpoly ℚ α).aroots ℂ → ‖z‖ = q ^ ((n : ℝ) / 2)

/-- Unbundled form of the definition of a Weil number. -/
theorem isWeilNumber_iff : IsWeilNumber q n α ↔
    1 < q ∧ IsIntegral ℚ α ∧ ∀ z ∈ (minpoly ℚ α).aroots ℂ, ‖z‖ = q ^ ((n : ℝ) / 2) :=
  ⟨fun h ↦ ⟨h.one_lt, h.isIntegral, h.norm_eq_of_mem_aroots⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

namespace IsWeilNumber

/-- The base of a Weil number is positive. -/
theorem pos (h : IsWeilNumber q n α) : 0 < q :=
  zero_lt_one.trans h.one_lt

/-- Every field embedding into `ℂ` sends a Weil `q`-number of weight `n` to a complex number of
absolute value `q ^ (n / 2)`. -/
theorem norm_apply_eq (h : IsWeilNumber q n α) (σ : K →+* ℂ) :
    ‖σ α‖ = q ^ ((n : ℝ) / 2) := by
  refine h.norm_eq_of_mem_aroots (mem_aroots.mpr ⟨minpoly.ne_zero h.isIntegral, ?_⟩)
  have := aeval_algHom_apply σ.toRatAlgHom α (minpoly ℚ α)
  rwa [minpoly.aeval, map_zero] at this

/-- Every field embedding into `ℝ` sends a Weil `q`-number of weight `n` to a square root of
`q ^ n`. -/
theorem apply_sq_eq (h : IsWeilNumber q n α) (σ : K →+* ℝ) : σ α ^ 2 = q ^ n := by
  have hσ := h.norm_apply_eq (Complex.ofRealHom.comp σ)
  rw [RingHom.comp_apply, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs] at hσ
  rw [← sq_abs, hσ, Real.rpow_div_two_sq h.pos.le, Real.rpow_intCast]

/-- In a field with an embedding into `ℝ`, a Weil `q`-number of weight `n` is a square root of
`q ^ n`, for a rational base `q`. -/
theorem sq_eq_of_ringHom_real {q : ℚ} {n : ℤ} (h : IsWeilNumber (q : ℝ) n α) (σ : K →+* ℝ) :
    α ^ 2 = (q : K) ^ n :=
  σ.injective (by simpa using h.apply_sq_eq σ)

/-- A root of a nonzero rational polynomial all of whose complex roots have absolute value
`q ^ (n / 2)` is a Weil `q`-number of weight `n`. The polynomial need not be irreducible. -/
theorem of_aeval_eq_zero {P : ℚ[X]} (hq : 1 < q) (hP : P ≠ 0) (hα : aeval α P = 0)
    (hroots : ∀ z ∈ P.aroots ℂ, ‖z‖ = q ^ ((n : ℝ) / 2)) : IsWeilNumber q n α := by
  have hle : (minpoly ℚ α).aroots ℂ ≤ P.aroots ℂ :=
    roots.le_of_dvd (Polynomial.map_ne_zero hP) (Polynomial.map_dvd _ (minpoly.dvd ℚ α hα))
  exact ⟨hq, isAlgebraic_iff_isIntegral.mp ⟨P, hP, hα⟩,
    fun z hz ↦ hroots z (Multiset.mem_of_le hle hz)⟩

/-- A Weil number is nonzero. -/
theorem ne_zero (h : IsWeilNumber q n α) : α ≠ 0 := by
  rintro rfl
  have h0 := h.norm_eq_of_mem_aroots (z := 0) (by simp [minpoly.zero])
  rw [norm_zero] at h0
  exact (Real.rpow_pos_of_pos h.pos _).ne' h0.symm

/-- The weight of a Weil `q`-number is unique. -/
theorem unique (h : IsWeilNumber q n α) (h' : IsWeilNumber q m α) : n = m := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ (minpoly ℚ α)
    (minpoly.degree_pos h.isIntegral).ne'
  have hmem : z ∈ (minpoly ℚ α).aroots ℂ := mem_aroots.mpr ⟨minpoly.ne_zero h.isIntegral, hz⟩
  have := (h.norm_eq_of_mem_aroots hmem).symm.trans (h'.norm_eq_of_mem_aroots hmem)
  rw [Real.rpow_right_inj h.pos h.one_lt.ne',
    div_left_inj₀ two_ne_zero] at this
  exact_mod_cast this

end IsWeilNumber

/-- Zero is a Weil number of no weight. -/
@[simp]
theorem not_isWeilNumber_zero : ¬IsWeilNumber q n (0 : K) :=
  fun h ↦ h.ne_zero rfl

/-- Field homomorphisms preserve and reflect Weil numbers. -/
@[simp]
theorem isWeilNumber_map_iff {F : Type*} [FunLike F K L] [RingHomClass F K L] (f : F) :
    IsWeilNumber q n (f α) ↔ IsWeilNumber q n α := by
  have hmin : minpoly ℚ (f α) = minpoly ℚ α :=
    minpoly.algHom_eq (f : K →+* L).toRatAlgHom (f : K →+* L).injective α
  have hint : IsIntegral ℚ (f α) ↔ IsIntegral ℚ α :=
    isIntegral_algHom_iff (f : K →+* L).toRatAlgHom (f : K →+* L).injective
  rw [isWeilNumber_iff, isWeilNumber_iff, hmin, hint]

/-- A root, in any field of characteristic zero, of the minimal polynomial over `ℚ` of a Weil
`q`-number of weight `n` is a Weil `q`-number of weight `n`: Galois conjugates of a Weil number
are Weil numbers of the same weight. -/
theorem IsWeilNumber.of_aeval_minpoly_eq_zero (h : IsWeilNumber q n α) {β : L}
    (hβ : aeval β (minpoly ℚ α) = 0) : IsWeilNumber q n β :=
  of_aeval_eq_zero h.one_lt (minpoly.ne_zero h.isIntegral) hβ h.norm_eq_of_mem_aroots

/-- Let `p` be an irreducible polynomial over a field `E`. If a root of `p` in a field over `E` is
a Weil `q`-number of weight `n`, then so is every root of `p` in every field over `E`: two such
roots are conjugate over `E`, hence over `ℚ`. -/
theorem IsWeilNumber.of_irreducible {E : Type*} [Field E] [Algebra E K] [Algebra E L] {p : E[X]}
    (hp : Irreducible p) (hα : aeval α p = 0) (h : IsWeilNumber q n α) {β : L}
    (hβ : aeval β p = 0) : IsWeilNumber q n β := by
  -- `E` embeds into `K`, so it has characteristic zero and is an algebra over `ℚ`.
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have : CharZero E := RingHom.charZero (algebraMap E K)
  have hQ : aeval α ((minpoly ℚ α).map (algebraMap ℚ E)) = 0 := by
    rw [aeval_map_algebraMap, minpoly.aeval]
  have hdvd : p ∣ (minpoly ℚ α).map (algebraMap ℚ E) :=
    (dvd_mul_right p _).trans ((minpoly.eq_of_irreducible hp hα).symm ▸ minpoly.dvd E α hQ)
  refine h.of_aeval_minpoly_eq_zero ?_
  rw [← aeval_map_algebraMap E]
  exact aeval_eq_zero_of_dvd_aeval_eq_zero hdvd hβ

/-- Let `p` be an irreducible polynomial over a field `E` and `L` an algebraically closed field
over `E`. A root of `p` in a field over `E` is a Weil `q`-number of weight `n` exactly when every
root of `p` in `L` is. -/
theorem isWeilNumber_iff_of_irreducible {E : Type*} [Field E] [Algebra E K] [Algebra E L]
    [IsAlgClosed L] {p : E[X]} (hp : Irreducible p) (hα : α ∈ p.aroots K) :
    IsWeilNumber q n α ↔ ∀ γ ∈ p.aroots L, IsWeilNumber q n γ := by
  have hα' := (mem_aroots.1 hα).2
  refine ⟨fun h γ hγ ↦ h.of_irreducible hp hα' (mem_aroots.1 hγ).2, fun h ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := exists_mem_aroots_of_degree_pos (Ω := L) (degree_pos_of_irreducible hp)
  exact (h γ hγ).of_irreducible hp (mem_aroots.1 hγ).2 hα'

/-- Over a field algebraic over `ℚ`, an element is a Weil `q`-number of weight `n` if and only
if `1 < q` and every field embedding into `ℂ` sends it to a complex number of absolute value
`q ^ (n / 2)`. -/
theorem isWeilNumber_iff_forall_norm_apply_eq [Algebra.IsAlgebraic ℚ K] :
    IsWeilNumber q n α ↔ 1 < q ∧ ∀ σ : K →+* ℂ, ‖σ α‖ = q ^ ((n : ℝ) / 2) := by
  refine ⟨fun h ↦ ⟨h.one_lt, h.norm_apply_eq⟩, fun ⟨hq, h⟩ ↦
    ⟨hq, Algebra.IsIntegral.isIntegral α, fun z hz ↦ ?_⟩⟩
  have hz' : z ∈ (minpoly ℚ α).rootSet ℂ := mem_rootSet.mpr (mem_aroots.mp hz)
  rw [← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly] at hz'
  obtain ⟨ψ, rfl⟩ := hz'
  exact h ψ.toRingHom

/-- An algebraic element of `K` lies in the algebraic closure of `ℚ` in `K`. Weil-number
statements about such elements are transported to that subfield with `isWeilNumber_map_iff`. -/
private theorem exists_algebraicClosure_val_eq (hα : IsIntegral ℚ α) :
    ∃ a : algebraicClosure ℚ K, (algebraicClosure ℚ K).val a = α :=
  ⟨⟨α, mem_algebraicClosure_iff'.mpr hα⟩, IntermediateField.val_mk _ _⟩

/-- An algebraic element `α` is a Weil `q`-number of weight `n` if and only if `1 < q` and every
field embedding into `ℂ` of the algebraic closure of `ℚ` in `K` sends `α` to a complex number of
absolute value `q ^ (n / 2)`. -/
theorem isWeilNumber_iff_forall_algebraicClosure (hα : IsIntegral ℚ α) :
    IsWeilNumber q n α ↔
      1 < q ∧ ∀ σ : algebraicClosure ℚ K →+* ℂ,
        ‖σ ⟨α, mem_algebraicClosure_iff'.mpr hα⟩‖ = q ^ ((n : ℝ) / 2) :=
  (isWeilNumber_map_iff (algebraicClosure ℚ K).val
    (α := ⟨α, mem_algebraicClosure_iff'.mpr hα⟩)).trans
    (isWeilNumber_iff_forall_norm_apply_eq (K := algebraicClosure ℚ K))

/-- A root of unity is a Weil `q`-number of weight `0` for every `q > 1`. -/
theorem isWeilNumber_of_pow_eq_one {k : ℕ} (hq : 1 < q) (hk : k ≠ 0) (hα : α ^ k = 1) :
    IsWeilNumber q 0 α := by
  refine IsWeilNumber.of_aeval_eq_zero (P := X ^ k - 1) hq (X_pow_sub_C_ne_zero
    (Nat.pos_of_ne_zero hk) 1) (by simp [hα]) fun z hz ↦ ?_
  rw [mem_aroots] at hz
  simp only [map_sub, map_pow, aeval_X, map_one, sub_eq_zero] at hz
  simpa using Complex.norm_eq_one_of_pow_eq_one hz.2 hk

/-- The element `1` is a Weil `q`-number of weight `0` for every `q > 1`. -/
theorem isWeilNumber_one (hq : 1 < q) : IsWeilNumber q 0 (1 : K) :=
  isWeilNumber_of_pow_eq_one hq one_ne_zero (one_pow 1)

namespace IsWeilNumber

/-- The product of Weil `q`-numbers of weights `n` and `m` is a Weil `q`-number of weight
`n + m`. -/
theorem mul (hα : IsWeilNumber q n α) (hβ : IsWeilNumber q m β) :
    IsWeilNumber q (n + m) (α * β) := by
  have hq : 0 < q := hα.pos
  obtain ⟨a, rfl⟩ := exists_algebraicClosure_val_eq hα.isIntegral
  obtain ⟨b, rfl⟩ := exists_algebraicClosure_val_eq hβ.isIntegral
  rw [isWeilNumber_map_iff, isWeilNumber_iff_forall_norm_apply_eq] at hα hβ
  rw [← map_mul, isWeilNumber_map_iff, isWeilNumber_iff_forall_norm_apply_eq]
  refine ⟨hα.1, fun σ ↦ ?_⟩
  rw [map_mul, norm_mul, hα.2, hβ.2, ← Real.rpow_add hq]
  congr 1
  push_cast
  ring

/-- The inverse of a Weil `q`-number of weight `n` is a Weil `q`-number of weight `-n`. -/
theorem inv (h : IsWeilNumber q n α) : IsWeilNumber q (-n) α⁻¹ := by
  obtain ⟨a, rfl⟩ := exists_algebraicClosure_val_eq h.isIntegral
  have hq : 0 < q := h.pos
  rw [isWeilNumber_map_iff, isWeilNumber_iff_forall_norm_apply_eq] at h
  rw [← map_inv₀, isWeilNumber_map_iff, isWeilNumber_iff_forall_norm_apply_eq]
  refine ⟨h.1, fun σ ↦ ?_⟩
  rw [map_inv₀, norm_inv, h.2, ← Real.rpow_neg hq.le]
  congr 1
  push_cast
  ring

/-- Multiplying by a Weil `q`-number `β` of weight `m` adds `m` to the weight: `β * α` is a Weil
`q`-number of weight `m + n` exactly when `α` is a Weil `q`-number of weight `n`. -/
theorem mul_left_iff (hβ : IsWeilNumber q m β) :
    IsWeilNumber q (m + n) (β * α) ↔ IsWeilNumber q n α := by
  refine ⟨fun h ↦ ?_, hβ.mul⟩
  simpa [hβ.ne_zero] using hβ.inv.mul h

/-- A natural power `α ^ k` of a Weil `q`-number `α` of weight `n` is a Weil `q`-number of weight
`k * n`. -/
theorem pow (h : IsWeilNumber q n α) (k : ℕ) : IsWeilNumber q (k * n) (α ^ k) := by
  induction k with
  | zero => simpa using isWeilNumber_one h.one_lt
  | succ k ih => simpa [pow_succ, add_mul] using ih.mul h

/-- An integer power `α ^ k` of a Weil `q`-number `α` of weight `n` is a Weil `q`-number of
weight `k * n`. -/
theorem zpow (h : IsWeilNumber q n α) (k : ℤ) : IsWeilNumber q (k * n) (α ^ k) := by
  cases k with
  | ofNat k => simpa using h.pow k
  | negSucc k =>
    rw [zpow_negSucc, show Int.negSucc k * n = -(((k + 1 : ℕ) : ℤ) * n) by
      rw [Int.negSucc_eq]; push_cast; ring]
    exact (h.pow (k + 1)).inv

/-- For `q > 1`, the product of a multiset `s` of Weil `q`-numbers of weight `n` is a Weil
`q`-number of weight `card s * n`. The hypothesis `1 < q` is only needed for the empty product
`1`. -/
theorem multiset_prod {s : Multiset K} (hq : 1 < q) (hs : ∀ α ∈ s, IsWeilNumber q n α) :
    IsWeilNumber q (Multiset.card s * n) s.prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using isWeilNumber_one hq
  | cons a s ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, Nat.cast_succ, add_one_mul, add_comm]
    exact (hs a (Multiset.mem_cons_self a s)).mul
      (ih fun α hα ↦ hs α (Multiset.mem_cons_of_mem hα))

/-- The constant coefficient of the minimal polynomial over `ℚ` of a Weil `q`-number `α` of weight
`n` has absolute value `q ^ (n d / 2)`, where `d` is the degree of `α`. Up to sign this coefficient
is the norm of `α` from `ℚ(α)` to `ℚ`, the product of the complex conjugates of `α`. -/
theorem abs_coeff_zero_minpoly (h : IsWeilNumber q n α) :
    |((minpoly ℚ α).coeff 0 : ℝ)| = q ^ ((n * (minpoly ℚ α).natDegree : ℝ) / 2) := by
  have hm : (minpoly ℚ α).Monic := minpoly.monic h.isIntegral
  have hroots : ((minpoly ℚ α).aroots ℂ).map (‖·‖) =
      Multiset.replicate (minpoly ℚ α).natDegree (q ^ ((n : ℝ) / 2)) := by
    refine Multiset.eq_replicate.mpr ⟨?_, ?_⟩
    · rw [Multiset.card_map, IsAlgClosed.card_aroots_eq_natDegree]
    · simp only [Multiset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact fun z hz ↦ h.norm_eq_of_mem_aroots hz
  -- The constant coefficient, read in `ℂ`.
  have hcoeff : |((minpoly ℚ α).coeff 0 : ℝ)| =
      ‖((minpoly ℚ α).map (algebraMap ℚ ℂ)).coeff 0‖ := by
    simp [coeff_map]
  -- The constant coefficient of a monic split polynomial is, up to sign, the product of its roots.
  have hprod : ‖((minpoly ℚ α).map (algebraMap ℚ ℂ)).coeff 0‖ =
      (((minpoly ℚ α).aroots ℂ).map (‖·‖)).prod := by
    rw [(IsAlgClosed.splits _).coeff_zero_eq_prod_roots_of_monic (hm.map _), norm_mul,
      Multiset.norm_prod, aroots_def]
    simp
  rw [hcoeff, hprod, hroots, Multiset.prod_replicate, ← Real.rpow_mul_natCast h.pos.le]
  congr 1
  ring

/-- The complex conjugate of the image of a Weil `q`-number `α` of weight `n` under a field
embedding `σ` into `ℂ` is `q ^ n / σ α`. -/
theorem conj_apply (h : IsWeilNumber q n α) (σ : K →+* ℂ) :
    starRingEnd ℂ (σ α) = (q : ℂ) ^ n / σ α := by
  have hσ : σ α ≠ 0 := (map_ne_zero σ).mpr h.ne_zero
  have hnorm : (‖σ α‖ : ℂ) ^ 2 = (q : ℂ) ^ n := by
    rw [h.norm_apply_eq, ← Complex.ofReal_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul h.pos.le]
    norm_num [Real.rpow_intCast]
  rw [eq_div_iff hσ, mul_comm, Complex.mul_conj', hnorm]

/-- If `q` is rational and `α` is a Weil `q`-number of weight `n`, then the image of
`α + q ^ n * α⁻¹` under every field embedding of `K` into `ℂ` is fixed by complex
conjugation. -/
theorem conj_apply_add_zpow_mul_inv {q : ℚ} (h : IsWeilNumber (q : ℝ) n α) (σ : K →+* ℂ) :
    starRingEnd ℂ (σ (α + (q : K) ^ n * α⁻¹)) = σ (α + (q : K) ^ n * α⁻¹) := by
  have hσ : σ α ≠ 0 := (map_ne_zero σ).mpr h.ne_zero
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'
  have hc := h.conj_apply σ
  simp only [map_add, map_mul, map_zpow₀, map_ratCast, map_inv₀, Complex.ofReal_ratCast] at hc ⊢
  rw [hc]
  field_simp
  ring

end IsWeilNumber

/-- The inverse `α⁻¹` is a Weil `q`-number of weight `n` if and only if `α` is a Weil `q`-number
of weight `-n`. -/
@[simp]
theorem isWeilNumber_inv_iff : IsWeilNumber q n α⁻¹ ↔ IsWeilNumber q (-n) α :=
  ⟨fun h ↦ by simpa only [inv_inv] using h.inv, fun h ↦ by simpa only [neg_neg] using h.inv⟩

/-- For `q > 1`, the Weil `q`-numbers of integer weight are closed under the group operations: if
every element of a set `S` of units is a Weil `q`-number of some weight, then so is every element of
the group generated by `S`. -/
theorem exists_isWeilNumber_of_mem_closure (hq : 1 < q) {S : Set Kˣ}
    (hS : ∀ u ∈ S, ∃ n : ℤ, IsWeilNumber q n (u : K)) {u : Kˣ} (hu : u ∈ Subgroup.closure S) :
    ∃ n : ℤ, IsWeilNumber q n (u : K) := by
  induction hu using Subgroup.closure_induction with
  | mem u hu => exact hS u hu
  | one => exact ⟨0, by simpa using isWeilNumber_one hq⟩
  | mul u v _ _ hu hv =>
    obtain ⟨m, hm⟩ := hu
    obtain ⟨n, hn⟩ := hv
    exact ⟨m + n, by simpa using hm.mul hn⟩
  | inv u _ hu =>
    obtain ⟨n, hn⟩ := hu
    exact ⟨-n, by simpa using hn.inv⟩

/-- A rational number `r` is a Weil `q`-number of weight `n` exactly when `1 < q` and
`|r| = q ^ (n / 2)`: its only conjugate is `r` itself. -/
theorem isWeilNumber_ratCast_iff {r : ℚ} :
    IsWeilNumber q n (r : K) ↔ 1 < q ∧ |(r : ℝ)| = q ^ ((n : ℝ) / 2) := by
  rw [← map_ratCast (algebraMap ℚ K), isWeilNumber_map_iff, isWeilNumber_iff_forall_norm_apply_eq]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h σ ↦ ?_⟩
  · simpa using h (Rat.castHom ℂ)
  · simpa using h

/-- A rational number `q > 1` is a Weil `q`-number of weight `2`. -/
theorem isWeilNumber_ratCast {q : ℚ} (hq : 1 < q) : IsWeilNumber (q : ℝ) 2 (q : K) :=
  isWeilNumber_ratCast_iff.mpr ⟨by exact_mod_cast hq, by norm_num [(zero_lt_one.trans hq).le]⟩

/-- If `q > 1` is rational, then `q ^ k` is a Weil `q`-number of weight `2 * k` for every integer
`k`. -/
theorem isWeilNumber_ratCast_zpow {q : ℚ} (hq : 1 < q) (k : ℤ) :
    IsWeilNumber (q : ℝ) (2 * k) ((q : K) ^ k) := by
  simpa [mul_comm] using (isWeilNumber_ratCast (K := K) hq).zpow k

/-- For `r ≠ 0` and `q ≥ 0`, an element `α` is a Weil `q`-number of weight `n` if and only if
`α ^ r` is a Weil `q ^ r`-number of weight `n`. This is the effect on weights of replacing a
finite field with `q` elements by its extension of degree `r`. -/
theorem isWeilNumber_pow_iff {r : ℕ} (hr : r ≠ 0) (hq : 0 ≤ q) :
    IsWeilNumber (q ^ r) n (α ^ r) ↔ IsWeilNumber q n α := by
  by_cases hα : IsIntegral ℚ α
  · obtain ⟨a, rfl⟩ := exists_algebraicClosure_val_eq hα
    rw [← map_pow, isWeilNumber_map_iff, isWeilNumber_map_iff,
      isWeilNumber_iff_forall_norm_apply_eq, isWeilNumber_iff_forall_norm_apply_eq,
      one_lt_pow_iff_of_nonneg hq hr]
    refine and_congr_right fun _ ↦ forall_congr' fun σ ↦ ?_
    rw [map_pow, norm_pow, ← Real.rpow_pow_comm hq,
      pow_left_inj₀ (norm_nonneg _) (Real.rpow_nonneg hq _) hr]
  · exact iff_of_false (fun h ↦ hα (IsIntegral.of_pow (Nat.pos_of_ne_zero hr) h.isIntegral))
      fun h ↦ hα h.isIntegral

/-- Weil numbers of weight `0` do not depend on the base: their conjugates have absolute value
`1`. -/
theorem isWeilNumber_zero_iff_of_one_lt {q' : ℝ} (hq : 1 < q) (hq' : 1 < q') :
    IsWeilNumber q 0 α ↔ IsWeilNumber q' 0 α := by
  simp [isWeilNumber_iff, hq, hq']

/-- An element with a power that is a Weil number of weight `0` is itself a Weil number of weight
`0`, relative to the same `q`. For other weights the base changes; see
`TauCeti.isWeilNumber_pow_iff`. -/
@[simp]
theorem isWeilNumber_zero_pow_iff {r : ℕ} (hr : r ≠ 0) :
    IsWeilNumber q 0 (α ^ r) ↔ IsWeilNumber q 0 α := by
  by_cases hq : 1 < q
  · rw [isWeilNumber_zero_iff_of_one_lt hq (one_lt_pow₀ hq hr),
      isWeilNumber_pow_iff hr (zero_le_one.trans hq.le)]
  · exact iff_of_false (fun h ↦ hq h.one_lt) fun h ↦ hq h.one_lt

variable (K) in
/-- For `q > 1`, the subgroup of `Kˣ` of the Weil `q`-numbers of weight `0`. -/
def weilNumberZeroUnits (hq : 1 < q) : Subgroup Kˣ where
  carrier := {z | IsWeilNumber q 0 (z : K)}
  one_mem' := by simpa using isWeilNumber_one hq
  mul_mem' hz hz' := by simpa using hz.mul hz'
  inv_mem' hz := by simpa using hz.inv

@[simp]
theorem mem_weilNumberZeroUnits_iff {hq : 1 < q} {z : Kˣ} :
    z ∈ weilNumberZeroUnits K hq ↔ IsWeilNumber q 0 (z : K) :=
  Iff.rfl

/-- The Weil `q`-numbers of weight `0` form a saturated subgroup of `Kˣ`: a unit with a nonzero
power that is a Weil `q`-number of weight `0` is one itself. -/
theorem powSaturated_weilNumberZeroUnits (hq : 1 < q) :
    (weilNumberZeroUnits K hq).PowSaturated := fun n z hz ↦
  or_iff_not_imp_left.mpr fun hn ↦ by simpa [hn] using hz

/-- For `r ≠ 0` and `q ≥ 0`, an element is a Weil `q ^ r`-number of weight `n` if and only if it is
a Weil `q`-number of weight `r * n`. In particular a Weil `q`-number is a Weil `q ^ r`-number of
some integer weight only if its weight is divisible by `r`. -/
theorem isWeilNumber_pow_left_iff {r : ℕ} (hr : r ≠ 0) (hq : 0 ≤ q) :
    IsWeilNumber (q ^ r) n α ↔ IsWeilNumber q (r * n) α := by
  have h : (q ^ r) ^ ((n : ℝ) / 2) = q ^ (((r * n : ℤ) : ℝ) / 2) := by
    rw [← Real.rpow_natCast_mul hq]
    push_cast
    ring_nf
  rw [isWeilNumber_iff, isWeilNumber_iff, one_lt_pow_iff_of_nonneg hq hr, h]

/-! ### The weight of a Weil number -/

section WeilWeight

open Classical in
/-- The *weight* of a Weil `q`-number `α`: the unique integer `n` such that `α` is a Weil
`q`-number of weight `n` (`TauCeti.IsWeilNumber.unique`). It is `0` when `α` is not a Weil
`q`-number of any weight. -/
noncomputable def weilWeight (q : ℝ) (α : K) : ℤ :=
  if h : ∃ n : ℤ, IsWeilNumber q n α then h.choose else 0

/-- A Weil `q`-number of weight `n` has weight `n`. -/
theorem IsWeilNumber.weilWeight_eq (h : IsWeilNumber q n α) : weilWeight q α = n := by
  have h' : ∃ m : ℤ, IsWeilNumber q m α := ⟨n, h⟩
  rw [weilWeight]
  split_ifs
  exact h'.choose_spec.unique h

/-- An element that is not a Weil `q`-number of any weight has weight `0`. -/
theorem weilWeight_eq_zero_of_not_exists (h : ¬∃ n : ℤ, IsWeilNumber q n α) :
    weilWeight q α = 0 := by
  rw [weilWeight]
  split_ifs
  rfl

/-- An element is a Weil `q`-number of its weight exactly when it is a Weil `q`-number of some
weight. -/
theorem isWeilNumber_weilWeight_iff :
    IsWeilNumber q (weilWeight q α) α ↔ ∃ n : ℤ, IsWeilNumber q n α :=
  ⟨fun h ↦ ⟨_, h⟩, fun ⟨_, h⟩ ↦ h.weilWeight_eq ▸ h⟩

/-- For an element that is a Weil `q`-number of some weight, being a Weil `q`-number of weight
`n` means having weight `n`. -/
theorem isWeilNumber_iff_weilWeight_eq (h : ∃ m : ℤ, IsWeilNumber q m α) :
    IsWeilNumber q n α ↔ weilWeight q α = n :=
  ⟨IsWeilNumber.weilWeight_eq, fun h' ↦ h' ▸ isWeilNumber_weilWeight_iff.mpr h⟩

/-- The weight is invariant under field homomorphisms. -/
@[simp]
theorem weilWeight_map {F : Type*} [FunLike F K L] [RingHomClass F K L] (f : F) :
    weilWeight q (f α) = weilWeight q α := by
  by_cases h : ∃ n : ℤ, IsWeilNumber q n α
  · obtain ⟨n, hn⟩ := h
    rw [hn.weilWeight_eq, ((isWeilNumber_map_iff f).mpr hn).weilWeight_eq]
  · rw [weilWeight_eq_zero_of_not_exists h, weilWeight_eq_zero_of_not_exists]
    simpa only [isWeilNumber_map_iff] using h

/-- Relative to `q ≤ 1` there are no Weil `q`-numbers, so every weight is `0`. -/
theorem weilWeight_of_le_one (hq : q ≤ 1) (α : K) : weilWeight q α = 0 :=
  weilWeight_eq_zero_of_not_exists fun ⟨_, h⟩ ↦ hq.not_gt h.one_lt

/-- The weight of `α⁻¹` is the negative of the weight of `α`. -/
@[simp]
theorem weilWeight_inv (α : K) : weilWeight q α⁻¹ = -weilWeight q α := by
  by_cases h : ∃ n : ℤ, IsWeilNumber q n α
  · obtain ⟨n, hn⟩ := h
    rw [hn.weilWeight_eq, hn.inv.weilWeight_eq]
  · rw [weilWeight_eq_zero_of_not_exists h, weilWeight_eq_zero_of_not_exists, neg_zero]
    rintro ⟨n, hn⟩
    exact h ⟨-n, isWeilNumber_inv_iff.mp hn⟩

/-- The weight of a product of Weil `q`-numbers is the sum of their weights. -/
theorem weilWeight_mul (hα : ∃ n : ℤ, IsWeilNumber q n α) (hβ : ∃ n : ℤ, IsWeilNumber q n β) :
    weilWeight q (α * β) = weilWeight q α + weilWeight q β := by
  obtain ⟨n, hn⟩ := hα
  obtain ⟨m, hm⟩ := hβ
  rw [hn.weilWeight_eq, hm.weilWeight_eq, (hn.mul hm).weilWeight_eq]

/-- The weight of `α ^ r` relative to `q ^ r` is the weight of `α` relative to `q`, for `r ≠ 0`
and `0 ≤ q`. -/
theorem weilWeight_pow {r : ℕ} (hr : r ≠ 0) (hq : 0 ≤ q) (α : K) :
    weilWeight (q ^ r) (α ^ r) = weilWeight q α := by
  by_cases h : ∃ n : ℤ, IsWeilNumber q n α
  · obtain ⟨n, hn⟩ := h
    rw [hn.weilWeight_eq, ((isWeilNumber_pow_iff hr hq).mpr hn).weilWeight_eq]
  · rw [weilWeight_eq_zero_of_not_exists h, weilWeight_eq_zero_of_not_exists]
    simpa only [isWeilNumber_pow_iff hr hq] using h

end WeilWeight

/-- A complex root of `X² - t X + q` with `t` real and `t² ≤ 4 q` has absolute value `√q`. -/
theorem norm_eq_sqrt_of_sq_sub_mul_add_eq_zero {z : ℂ} {t : ℝ} (ht : t ^ 2 ≤ 4 * q)
    (hz : z ^ 2 - t * z + q = 0) : ‖z‖ = √q := by
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp only [sq, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.zero_re,
    Complex.zero_im] at hre him
  have hnorm : Complex.normSq z = q := by
    rw [Complex.normSq_apply]
    rcases eq_or_ne z.im 0 with hy | hy
    · rw [hy] at hre ⊢
      nlinarith [sq_nonneg (2 * z.re - t)]
    · have hx : 2 * z.re = t := by
        apply mul_left_cancel₀ hy
        linarith
      subst hx
      linear_combination -hre
  rw [Complex.norm_def, hnorm]

/-- A complex root of `X² - t X + q` with `0 ≤ q` and `|t| = q + 1` has absolute value `1`
or `q`. -/
theorem norm_eq_one_or_eq_of_sq_sub_mul_add_eq_zero (hq : 0 ≤ q) {z : ℂ} {t : ℝ}
    (ht : |t| = q + 1) (hz : z ^ 2 - t * z + q = 0) : ‖z‖ = 1 ∨ ‖z‖ = q := by
  -- `X² ∓ (q + 1) X + q = (X ∓ 1) (X ∓ q)`
  rcases eq_or_eq_neg_of_abs_eq ht with rfl | rfl
  · have h : (z - 1) * (z - q) = 0 := by push_cast at hz ⊢; linear_combination hz
    rcases mul_eq_zero.1 h with h | h <;> simp [sub_eq_zero.1 h, abs_of_nonneg hq]
  · have h : (z + 1) * (z + q) = 0 := by push_cast at hz ⊢; linear_combination hz
    rcases mul_eq_zero.1 h with h | h <;> simp [eq_neg_of_add_eq_zero_left h, abs_of_nonneg hq]

/-- If `1 < q` and `2 √q < |t| < q + 1`, then `X² - t X + q` has a real root `z` with
`√q < |z| < q`. -/
theorem exists_sq_sub_mul_add_eq_zero_of_two_mul_sqrt_lt (hq : 1 < q) {t : ℝ}
    (hlo : 2 * √q < |t|) (hhi : |t| < q + 1) :
    ∃ z : ℝ, z ^ 2 - t * z + q = 0 ∧ √q < |z| ∧ |z| < q := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  -- the larger root `(|t| + √(t² - 4 q)) / 2` of `X² - |t| X + q` lies in `(√q, q)`
  obtain ⟨z, hz, hlo', hhi'⟩ : ∃ z : ℝ, z ^ 2 - |t| * z + q = 0 ∧ √q < z ∧ z < q := by
    have hd := Real.sq_sqrt (by nlinarith [Real.sq_sqrt hq0.le, Real.sqrt_nonneg q] :
      0 ≤ |t| ^ 2 - 4 * q)
    have hlt : √(|t| ^ 2 - 4 * q) < 2 * q - |t| :=
      (Real.sqrt_lt' (by linarith)).2 (by nlinarith [mul_pos hq0 (sub_pos.2 hhi)])
    exact ⟨(|t| + √(|t| ^ 2 - 4 * q)) / 2, by linear_combination hd / 4,
      by linarith [Real.sqrt_nonneg (|t| ^ 2 - 4 * q)], by linarith⟩
  have hz0 : |z| = z := abs_of_pos ((Real.sqrt_nonneg q).trans_lt hlo')
  rcases abs_choice t with ht | ht
  · refine ⟨z, by rwa [ht] at hz, ?_, ?_⟩ <;> rwa [hz0]
  · refine ⟨-z, by rw [ht] at hz; linear_combination hz, ?_, ?_⟩ <;> rwa [abs_neg, hz0]

/-- A nonzero complex number `z` such that `z + q / z` is a real number in `[-2 √q, 2 √q]` has
absolute value `√q`, for `0 ≤ q`. -/
theorem norm_eq_sqrt_of_im_add_div_eq_zero (hq : 0 ≤ q) {z : ℂ} (hz : z ≠ 0)
    (him : (z + q / z).im = 0) (hre : |(z + q / z).re| ≤ 2 * √q) : ‖z‖ = √q := by
  -- `z` is a root of `X ^ 2 - t X + q` with `t = Re (z + q / z)` and `t ^ 2 ≤ 4 q`
  set t := (z + q / z).re
  have ht : (t : ℂ) = z + q / z := Complex.ext (Complex.ofReal_re _) (by simp [him])
  refine norm_eq_sqrt_of_sq_sub_mul_add_eq_zero ((Real.abs_le_two_mul_sqrt_iff hq).1 hre) ?_
  rw [ht]
  field_simp
  ring

open ComplexConjugate in
/-- If every complex root of `X² - u X + q` has absolute value `√q`, then `u` is a real number
in `[-2 √q, 2 √q]`. This is the converse of `norm_eq_sqrt_of_sq_sub_mul_add_eq_zero`. -/
theorem im_eq_zero_and_abs_re_le_of_forall_norm_eq_sqrt {u : ℂ}
    (h : ∀ z : ℂ, z ^ 2 - u * z + q = 0 → ‖z‖ = √q) : u.im = 0 ∧ |u.re| ≤ 2 * √q := by
  obtain ⟨z, hz⟩ := exists_quadratic_eq_zero (a := (1 : ℂ)) (b := -u) (c := q) one_ne_zero
    (IsAlgClosed.isSquare _)
  replace hz : z ^ 2 - u * z + q = 0 := by linear_combination hz
  rcases eq_or_ne z 0 with rfl | hz0
  · -- then `q = 0`, so `u` itself is a root, of absolute value `√0 = 0`
    have hq : q = 0 := by exact_mod_cast (by simpa using hz : (q : ℂ) = 0)
    have hu : u = 0 := norm_eq_zero.1 <| by
      rw [h u (by rw [hq, Complex.ofReal_zero]; ring), hq, Real.sqrt_zero]
    simp [hu]
  -- otherwise `q > 0`, and `z * conj z = q` with `u * z = z ^ 2 + q` gives `u = z + conj z`
  have hq : 0 ≤ q := by
    by_contra! hq
    exact hz0 (norm_eq_zero.1 (by rw [h z hz, Real.sqrt_eq_zero_of_nonpos hq.le]))
  have hnorm : Complex.normSq z = q := by
    rw [← Complex.sq_norm, h z hz, Real.sq_sqrt hq]
  have hu : u = z + conj z := by
    apply mul_right_cancel₀ hz0
    rw [add_mul, mul_comm (conj z), Complex.mul_conj, hnorm]
    linear_combination -hz
  rw [hu, Complex.add_conj, Complex.ofReal_im, Complex.ofReal_re, abs_mul, abs_two, ← h z hz]
  exact ⟨rfl, mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z) zero_le_two⟩

/-! ### Examples -/

/-- The roots `(1 ± i√7) / 2` of `X² - X + 2` are Weil `2`-numbers of weight `1`. -/
theorem isWeilNumber_of_sq_sub_add_two (hα : α ^ 2 - α + 2 = 0) : IsWeilNumber 2 1 α := by
  have hmonic : (X ^ 2 - X + 2 : ℚ[X]).Monic := by monicity!
  refine IsWeilNumber.of_aeval_eq_zero (P := X ^ 2 - X + 2) one_lt_two hmonic.ne_zero
    (by simpa [map_ofNat] using hα) fun z hz ↦ ?_
  rw [mem_aroots] at hz
  have hz' : z ^ 2 - ((1 : ℝ) : ℂ) * z + ((2 : ℝ) : ℂ) = 0 := by simpa [map_ofNat] using hz.2
  rw [norm_eq_sqrt_of_sq_sub_mul_add_eq_zero (by norm_num) hz', Real.sqrt_eq_rpow]
  norm_num

/-- `1 + √2` is a Weil `q`-number for no `q` and no weight `n`: its conjugate `1 - √2` has a
different absolute value. Its absolute value at the real embedding alone is `q ^ (1 / 2)` for
`q = (1 + √2) ^ 2`, so the condition at a single complex embedding does not suffice. -/
theorem not_isWeilNumber_one_add_sqrt_two : ¬IsWeilNumber q n (1 + √2 : ℝ) := by
  intro h
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hP : (X ^ 2 - 2 * X - 1 : ℚ[X]) = minpoly ℚ (1 + √2 : ℝ) := by
    refine minpoly.eq_of_irreducible_of_monic ?_
      (by simp only [map_sub, map_mul, map_pow, aeval_X, map_ofNat, map_one]
          linear_combination hs) (by monicity!)
    have hdeg : (X ^ 2 - 2 * X - 1 : ℚ[X]).natDegree = 2 := by compute_degree!
    refine irreducible_of_degree_le_three_of_not_isRoot (by simp [hdeg]) fun r hr ↦ ?_
    simp only [IsRoot, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one] at hr
    have hr' : ((r : ℝ) - 1) ^ 2 = 2 := by
      exact_mod_cast (by linear_combination hr : ((r - 1) ^ 2 : ℚ) = 2)
    refine irrational_sqrt_two ⟨|r - 1|, ?_⟩
    push_cast
    rw [← Real.sqrt_sq_eq_abs, hr']
  have hroot (x : ℝ) (hx : x ^ 2 - 2 * x - 1 = 0) : ‖(x : ℂ)‖ = q ^ ((n : ℝ) / 2) := by
    refine h.norm_eq_of_mem_aroots (mem_aroots.mpr ⟨minpoly.ne_zero h.isIntegral, ?_⟩)
    rw [← hP]
    simp only [map_sub, map_mul, map_pow, aeval_X, map_ofNat, map_one]
    exact_mod_cast hx
  have h₁ := hroot (1 + √2) (by linear_combination hs)
  have h₂ := hroot (1 - √2) (by linear_combination hs)
  rw [Complex.norm_real, Real.norm_eq_abs] at h₁ h₂
  have hlt := Real.one_lt_sqrt_two
  rw [abs_of_pos (by linarith), ← h₂, abs_of_neg (by linarith)] at h₁
  linarith

/-- For a natural number `q ≥ 2`, the rational number `q⁻¹` is a Weil `q`-number of weight
`-2`. -/
theorem isWeilNumber_inv_natCast {q : ℕ} (hq : 2 ≤ q) :
    IsWeilNumber (q : ℝ) (-2) ((q : ℚ)⁻¹) := by
  have hq' : (1 : ℚ) < q := by exact_mod_cast hq
  simpa using (isWeilNumber_ratCast (K := ℚ) hq').inv

/- For a natural number `q ≥ 2`, the rational number `q⁻¹` is not an algebraic integer, although
it is a Weil `q`-number (`TauCeti.isWeilNumber_inv_natCast`): being a Weil number does not imply
integrality. -/
example {q : ℕ} (hq : 2 ≤ q) : ¬IsIntegral ℤ ((q : ℚ)⁻¹) := by
  rw [IsIntegrallyClosed.isIntegral_iff]
  rintro ⟨y, hy⟩
  rw [eq_intCast] at hy
  have hq' : (1 : ℚ) < q := by exact_mod_cast hq
  have h0 : (0 : ℚ) < y := hy ▸ by positivity
  have h1 : (y : ℚ) < 1 := hy ▸ inv_lt_one_of_one_lt₀ hq'
  have : (0 : ℤ) < y ∧ y < 1 := ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
  omega

end TauCeti
