/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.ArithmeticForm.Hecke.Operator
import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.ArithmeticForm.DefinedOver

/-!
# Relations between the Hecke operators on arithmetic modular forms

Let `K` be a field of characteristic zero and `N ≥ 1`. The Hecke operators `T_n`
(`TauCeti.arithmeticHecke`) and the diamond operators `⟨d⟩` (`TauCeti.arithmeticDiamond`) on the
arithmetic modular forms of weight `k` on `Γ₁(N)` over `K` satisfy the classical relations: they
commute with each other, and

`T_m T_n = ∑ d ∣ gcd(m,n), d^{k-1} ⟨d⟩ T_{mn/d²}`,

the sum over the `d` prime to `N`. The proofs reduce to `K = ℚ`, then to `K = ℂ`, where the
relations come from the Hecke ring of `Γ₀(N)`.

The operators `T_n` preserve the cusp forms. This file also defines their restrictions
(`TauCeti.arithmeticCuspHecke`), which satisfy the same relations.

## Main definitions

* `TauCeti.arithmeticCuspHecke`: the Hecke operator `T_n` on arithmetic cusp forms over `K`.

## Main results

* `TauCeti.commute_arithmeticHecke_arithmeticDiamond`, `TauCeti.commute_arithmeticHecke`: the Hecke
  operators commute with the diamond operators and with each other.
* `TauCeti.arithmeticHecke_mul_eq_sum_divisors_gcd`, `TauCeti.arithmeticHecke_mul_of_coprime`: the
  product `T_m T_n`.
* `TauCeti.arithmeticHecke_prime_pow_succ_succ`: the recurrence for the `T_{p^r}`.
* `TauCeti.commute_arithmeticCuspHecke_arithmeticCuspDiamond`,
  `TauCeti.commute_arithmeticCuspHecke`, `TauCeti.arithmeticCuspHecke_mul_eq_sum_divisors_gcd`,
  `TauCeti.arithmeticCuspHecke_mul_of_coprime`,
  `TauCeti.arithmeticCuspHecke_prime_pow_succ_succ`: the same relations on cusp forms.
* `TauCeti.arithmeticCuspForms.extendScalars_arithmeticCuspHecke`,
  `TauCeti.arithmeticCuspForms.baseChangeEquiv_arithmeticCuspHecke`,
  `TauCeti.arithmeticCuspFormsEquivCuspForm_arithmeticCuspHecke`: on cusp forms, `T_n` commutes with
  extension of the base field and is the classical operator over `ℂ`.
* `TauCeti.coeff_canonicalTateExpansion_arithmeticCuspHecke`,
  `TauCeti.coeff_canonicalTateExpansion_arithmeticCuspHecke_prime`: the coefficients of the
  canonical Tate expansion of `T_n f` for a cusp form `f`, and the special case of `T_p f`.

## References

* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §1.11.
* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005], §5.3.
-/

public section

open HeckeRing.GL2
open scoped TensorProduct

namespace TauCeti

variable {K : Type} [Field K] [CharZero K] {N : ℕ} [NeZero N] {k : ℤ}

/-! ### Relations on modular forms -/

/-- The junk value `T_0 = 1`. -/
@[simp]
theorem arithmeticHecke_zero : arithmeticHecke K N k 0 = 1 :=
  arithmeticForms.end_eq_of_eq_complex
    (S := fun K _ _ ↦ arithmeticHecke K N k 0) (T := fun _ _ _ ↦ 1)
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
    fun f ↦ by simp

/-- `T_1` is the identity. -/
@[simp]
theorem arithmeticHecke_one : arithmeticHecke K N k 1 = 1 :=
  arithmeticForms.end_eq_of_eq_complex
    (S := fun K _ _ ↦ arithmeticHecke K N k 1) (T := fun _ _ _ ↦ 1)
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
    fun f ↦ by simp

/-- **The Hecke operators commute with the diamond operators.** -/
theorem commute_arithmeticHecke_arithmeticDiamond (n : ℕ) (d : (ZMod N)ˣ) :
    Commute (arithmeticHecke K N k n) (arithmeticDiamond K N k d) :=
  arithmeticForms.end_eq_of_eq_complex
    (S := fun K _ _ ↦ arithmeticHecke K N k n * arithmeticDiamond K N k d)
    (T := fun K _ _ ↦ arithmeticDiamond K N k d * arithmeticHecke K N k n)
    (fun _ _ _ _ ↦ by simp [mul_apply_eq_comp])
    (fun _ _ _ _ ↦ by simp [mul_apply_eq_comp])
    fun f ↦ by
      simpa [mul_apply_eq_comp] using LinearMap.congr_fun
        (commute_heckeRingHomModularForm_diamondOp k (heckeTCompositeGamma0 N n) d).eq
          (arithmeticFormsEquivModularForm N k f)

/-- **The Hecke operators commute with each other.** -/
theorem commute_arithmeticHecke (m n : ℕ) :
    Commute (arithmeticHecke K N k m) (arithmeticHecke K N k n) :=
  arithmeticForms.end_eq_of_eq_complex
    (S := fun K _ _ ↦ arithmeticHecke K N k m * arithmeticHecke K N k n)
    (T := fun K _ _ ↦ arithmeticHecke K N k n * arithmeticHecke K N k m)
    (fun _ _ _ _ ↦ by simp [mul_apply_eq_comp]) (fun _ _ _ _ ↦ by simp [mul_apply_eq_comp])
    fun f ↦ by
      simpa [mul_apply_eq_comp] using LinearMap.congr_fun
        (commute_heckeRingHomModularForm k (heckeTCompositeGamma0 N m)
          (heckeTCompositeGamma0 N n)).eq (arithmeticFormsEquivModularForm N k f)

/-- **The product of `T_m` and `T_n`** for `m, n ≠ 0`:
`T_m T_n = ∑ d ∣ gcd(m,n), d^{k-1} ⟨d⟩ T_{mn/d²}`, the sum over the `d` prime to `N`. -/
theorem arithmeticHecke_mul_eq_sum_divisors_gcd {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    arithmeticHecke K N k m * arithmeticHecke K N k n =
      ∑ d ∈ (m.gcd n).divisors, if h : d.Coprime N then (d : K) ^ (k - 1) •
        (arithmeticDiamond K N k (ZMod.unitOfCoprime d h) *
          arithmeticHecke K N k (m * n / d ^ 2)) else 0 := by
  refine arithmeticForms.end_eq_of_eq_complex
    (S := fun K _ _ ↦ arithmeticHecke K N k m * arithmeticHecke K N k n)
    (T := fun K _ _ ↦ ∑ d ∈ (m.gcd n).divisors, if h : d.Coprime N then (d : K) ^ (k - 1) •
      (arithmeticDiamond K N k (ZMod.unitOfCoprime d h) *
        arithmeticHecke K N k (m * n / d ^ 2)) else 0)
    (fun _ _ _ _ ↦ by simp [mul_apply_eq_comp]) (fun K _ _ f ↦ ?_) fun f ↦ ?_
  · simp only [LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs <;> simp [mul_apply_eq_comp]
  · have h := LinearMap.congr_fun
      (heckeRingHomModularForm_heckeTCompositeGamma0_mul_eq_sum_divisors_gcd k hm hn)
      (arithmeticFormsEquivModularForm N k f)
    rw [mul_apply_eq_comp] at h
    simp only [mul_apply_eq_comp, arithmeticFormsEquivModularForm_arithmeticHecke, h]
    simp only [LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs with hd
    · simp [mul_apply_eq_comp, diamondOpNat_of_coprime k hd]
    · simp [diamondOpNat_of_not_coprime k hd]

/-- `T_{mn} = T_m T_n` if `m` and `n` are coprime. -/
theorem arithmeticHecke_mul_of_coprime {m n : ℕ} (h : m.Coprime n) :
    arithmeticHecke K N k (m * n) = arithmeticHecke K N k m * arithmeticHecke K N k n :=
  arithmeticForms.end_eq_of_eq_complex
    (S := fun K _ _ ↦ arithmeticHecke K N k (m * n))
    (T := fun K _ _ ↦ arithmeticHecke K N k m * arithmeticHecke K N k n)
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp [mul_apply_eq_comp])
    fun f ↦ by simp [mul_apply_eq_comp, heckeTCompositeGamma0_mul_of_coprime N h]

/-- **The recurrence at a prime `p`**: `T_{p^{r+2}} = T_p T_{p^{r+1}} - p^{k-1} ⟨p⟩ T_{p^r}`, where
the last term is absent if `p` divides `N`. -/
theorem arithmeticHecke_prime_pow_succ_succ {p : ℕ} (hp : p.Prime) (r : ℕ) :
    arithmeticHecke K N k (p ^ (r + 2)) =
      arithmeticHecke K N k p * arithmeticHecke K N k (p ^ (r + 1)) -
        if h : p.Coprime N then (p : K) ^ (k - 1) •
          (arithmeticDiamond K N k (ZMod.unitOfCoprime p h) * arithmeticHecke K N k (p ^ r))
        else 0 := by
  have h1 : ZMod.unitOfCoprime 1 (Nat.coprime_one_left N) = 1 := Units.ext (by simp)
  have hmul : p * p ^ (r + 1) = p ^ (r + 2) := (pow_succ' p (r + 1)).symm
  have hdiv : p ^ (r + 2) / p ^ 2 = p ^ r := by
    rw [pow_add, Nat.mul_div_cancel _ (pow_pos hp.pos 2)]
  refine eq_sub_of_add_eq (G := Module.End K (arithmeticForms K N k)) ?_
  rw [arithmeticHecke_mul_eq_sum_divisors_gcd hp.ne_zero (pow_ne_zero _ hp.ne_zero),
    Nat.gcd_eq_left (dvd_pow_self p r.succ_ne_zero), hp.sum_divisors, add_comm]
  simp [h1, hmul, hdiv]

/-! ### The operators on cusp forms -/

variable (K N k) in
/-- **The Hecke operator `T_n` on arithmetic cusp forms over a field `K` of characteristic zero**,
the restriction of `TauCeti.arithmeticHecke K N k n`. For `n = 0` it is the identity, a junk
value. -/
noncomputable def arithmeticCuspHecke (n : ℕ) : Module.End K (arithmeticCuspForms K N k) :=
  ((arithmeticForms K N k).subtype ∘ₗ arithmeticHecke K N k n ∘ₗ
    Submodule.inclusion arithmeticCuspForms_le_arithmeticForms).codRestrict _
      fun f ↦ arithmeticHecke_mem_arithmeticCuspForms n f.property

/-- The inclusion of the cusp forms into the modular forms commutes with the Hecke operators. -/
@[simp]
theorem inclusion_arithmeticCuspHecke (n : ℕ) (f : arithmeticCuspForms K N k) :
    Submodule.inclusion arithmeticCuspForms_le_arithmeticForms (arithmeticCuspHecke K N k n f) =
      arithmeticHecke K N k n (Submodule.inclusion arithmeticCuspForms_le_arithmeticForms f) :=
  Subtype.ext <| (Submodule.coe_inclusion _ _).trans (LinearMap.codRestrict_apply _ _ _)

/-- **The Hecke operators on cusp forms commute with extension of the base field.** -/
@[simp]
theorem arithmeticCuspForms.extendScalars_arithmeticCuspHecke (K' : Type) [Field K'] [CharZero K']
    [Algebra K K'] (n : ℕ) (f : arithmeticCuspForms K N k) :
    extendScalars K' k (arithmeticCuspHecke K N k n f) =
      arithmeticCuspHecke K' N k n (extendScalars K' k f) :=
  Submodule.inclusion_injective arithmeticCuspForms_le_arithmeticForms <| by simp

/-- **The isomorphism `K' ⊗ S(N, K) ≃ S(N, K')` commutes with the Hecke operators.** -/
theorem arithmeticCuspForms.baseChangeEquiv_arithmeticCuspHecke (K' : Type) [Field K'] [CharZero K']
    [Algebra K K'] (n : ℕ) (t : K' ⊗[K] arithmeticCuspForms K N k) :
    baseChangeEquiv K' k ((arithmeticCuspHecke K N k n).baseChange K' t) =
      arithmeticCuspHecke K' N k n (baseChangeEquiv K' k t) := by
  induction t with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a f => simp

/-- **Over `ℂ` the operators on cusp forms are the classical ones.** -/
@[simp]
theorem arithmeticCuspFormsEquivCuspForm_arithmeticCuspHecke (n : ℕ)
    (f : arithmeticCuspForms ℂ N k) :
    arithmeticCuspFormsEquivCuspForm N k (arithmeticCuspHecke ℂ N k n f) =
      heckeRingHomCuspForm k (heckeTCompositeGamma0 N n) (arithmeticCuspFormsEquivCuspForm N k f) :=
  DFunLike.coe_injective <| by
    rw [coe_arithmeticCuspFormsEquivCuspForm_apply, ← analyticAvatar_arithmeticHecke_cuspForm n
      (Submodule.inclusion arithmeticCuspForms_le_arithmeticForms f)
      (coe_arithmeticCuspFormsEquivCuspForm_apply f).symm, ← inclusion_arithmeticCuspHecke,
      Submodule.coe_inclusion]

/-- Over `ℂ`, at a prime `p`, the operator `T_p` on cusp forms is the one of the double coset of
`diag(1, p)`. -/
theorem arithmeticCuspFormsEquivCuspForm_arithmeticCuspHecke_prime {p : ℕ} (hp : p.Prime)
    (f : arithmeticCuspForms ℂ N k) :
    arithmeticCuspFormsEquivCuspForm N k (arithmeticCuspHecke ℂ N k p f) =
      heckeTCuspNat k p (_hn := ⟨hp.ne_zero⟩) (arithmeticCuspFormsEquivCuspForm N k f) := by
  rw [arithmeticCuspFormsEquivCuspForm_arithmeticCuspHecke,
    heckeRingHomCuspForm_heckeTCompositeGamma0_prime k hp]

/-- **The canonical Tate expansion of `T_n f`** for a cusp form `f` and `n ≠ 0`:
`a_m(T_n f) = ∑ d ∣ gcd(m,n), d^{k-1} a_{mn/d²}(⟨d⟩ f)`, the sum over the `d` prime to `N`. -/
theorem coeff_canonicalTateExpansion_arithmeticCuspHecke {n : ℕ} (hn : n ≠ 0)
    (f : arithmeticCuspForms K N k) (m : ℤ) :
    (canonicalTateExpansion K N k (Submodule.inclusion arithmeticCuspForms_le_weakArithmeticForms
      (arithmeticCuspHecke K N k n f))).coeff m =
      ∑ d ∈ (m.gcd n).divisors, if h : d.Coprime N then (d : K) ^ (k - 1) *
        (canonicalTateExpansion K N k
          (Submodule.inclusion arithmeticCuspForms_le_weakArithmeticForms
            (arithmeticCuspDiamond K N k (ZMod.unitOfCoprime d h) f))).coeff (m * n / d ^ 2)
        else 0 := by
  have h := coeff_canonicalTateExpansion_arithmeticHecke hn
    (Submodule.inclusion arithmeticCuspForms_le_arithmeticForms f) m
  simp only [← inclusion_arithmeticCuspHecke, ← inclusion_arithmeticCuspDiamond] at h
  simpa only [Submodule.inclusion_apply] using h

/-- **The canonical Tate expansion of `T_p f`** for a cusp form `f` and a prime `p`:
`a_m(T_p f) = a_{mp}(f) + p^{k-1} a_{m/p}(⟨p⟩ f)`. The second term is present only if `p` divides
`m` and does not divide `N`. -/
theorem coeff_canonicalTateExpansion_arithmeticCuspHecke_prime {p : ℕ} (hp : p.Prime)
    (f : arithmeticCuspForms K N k) (m : ℤ) :
    (canonicalTateExpansion K N k (Submodule.inclusion arithmeticCuspForms_le_weakArithmeticForms
      (arithmeticCuspHecke K N k p f))).coeff m =
      (canonicalTateExpansion K N k
        (Submodule.inclusion arithmeticCuspForms_le_weakArithmeticForms f)).coeff (m * p) +
      if h : p.Coprime N ∧ (p : ℤ) ∣ m then (p : K) ^ (k - 1) *
        (canonicalTateExpansion K N k
          (Submodule.inclusion arithmeticCuspForms_le_weakArithmeticForms
            (arithmeticCuspDiamond K N k (ZMod.unitOfCoprime p h.1) f))).coeff (m / p)
      else 0 := by
  have h := coeff_canonicalTateExpansion_arithmeticHecke_prime hp
    (Submodule.inclusion arithmeticCuspForms_le_arithmeticForms f) m
  simp only [← inclusion_arithmeticCuspHecke, ← inclusion_arithmeticCuspDiamond] at h
  simpa only [Submodule.inclusion_apply] using h

/-- The junk value `T_0 = 1` on cusp forms. -/
@[simp]
theorem arithmeticCuspHecke_zero : arithmeticCuspHecke K N k 0 = 1 :=
  LinearMap.ext fun _ ↦ Submodule.inclusion_injective arithmeticCuspForms_le_arithmeticForms <| by
    simp

/-- `T_1` is the identity on cusp forms. -/
@[simp]
theorem arithmeticCuspHecke_one : arithmeticCuspHecke K N k 1 = 1 :=
  LinearMap.ext fun _ ↦ Submodule.inclusion_injective arithmeticCuspForms_le_arithmeticForms <| by
    simp

/-- **The Hecke operators on cusp forms commute with the diamond operators.** -/
theorem commute_arithmeticCuspHecke_arithmeticCuspDiamond (n : ℕ) (d : (ZMod N)ˣ) :
    Commute (arithmeticCuspHecke K N k n) (arithmeticCuspDiamond K N k d) :=
  LinearMap.ext fun f ↦ Submodule.inclusion_injective arithmeticCuspForms_le_arithmeticForms <| by
    simpa [mul_apply_eq_comp, inclusion_arithmeticCuspDiamond] using LinearMap.congr_fun
      (commute_arithmeticHecke_arithmeticDiamond (k := k) n d).eq (Submodule.inclusion _ f)

/-- **The Hecke operators on cusp forms commute with each other.** -/
theorem commute_arithmeticCuspHecke (m n : ℕ) :
    Commute (arithmeticCuspHecke K N k m) (arithmeticCuspHecke K N k n) :=
  LinearMap.ext fun f ↦ Submodule.inclusion_injective arithmeticCuspForms_le_arithmeticForms <| by
    simpa [mul_apply_eq_comp] using LinearMap.congr_fun
      (commute_arithmeticHecke m n).eq (Submodule.inclusion _ f)

/-- **The product of `T_m` and `T_n` on cusp forms** for `m, n ≠ 0`:
`T_m T_n = ∑ d ∣ gcd(m,n), d^{k-1} ⟨d⟩ T_{mn/d²}`, the sum over the `d` prime to `N`. -/
theorem arithmeticCuspHecke_mul_eq_sum_divisors_gcd {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    arithmeticCuspHecke K N k m * arithmeticCuspHecke K N k n =
      ∑ d ∈ (m.gcd n).divisors, if h : d.Coprime N then (d : K) ^ (k - 1) •
        (arithmeticCuspDiamond K N k (ZMod.unitOfCoprime d h) *
          arithmeticCuspHecke K N k (m * n / d ^ 2)) else 0 := by
  refine LinearMap.ext fun f ↦
    Submodule.inclusion_injective arithmeticCuspForms_le_arithmeticForms ?_
  have h := LinearMap.congr_fun
    (arithmeticHecke_mul_eq_sum_divisors_gcd (K := K) (N := N) (k := k) hm hn)
    (Submodule.inclusion arithmeticCuspForms_le_arithmeticForms f)
  simp only [mul_apply_eq_comp, inclusion_arithmeticCuspHecke, LinearMap.sum_apply, map_sum] at h ⊢
  refine h.trans (Finset.sum_congr rfl fun d _ ↦ ?_)
  split_ifs <;> simp [mul_apply_eq_comp, inclusion_arithmeticCuspDiamond]

/-- `T_{mn} = T_m T_n` on cusp forms if `m` and `n` are coprime. -/
theorem arithmeticCuspHecke_mul_of_coprime {m n : ℕ} (h : m.Coprime n) :
    arithmeticCuspHecke K N k (m * n) = arithmeticCuspHecke K N k m * arithmeticCuspHecke K N k n :=
  LinearMap.ext fun _ ↦ Submodule.inclusion_injective arithmeticCuspForms_le_arithmeticForms <| by
    simp [mul_apply_eq_comp, arithmeticHecke_mul_of_coprime h]

/-- **The recurrence at a prime `p` on cusp forms**:
`T_{p^{r+2}} = T_p T_{p^{r+1}} - p^{k-1} ⟨p⟩ T_{p^r}`, where the last term is absent if `p` divides
`N`. -/
theorem arithmeticCuspHecke_prime_pow_succ_succ {p : ℕ} (hp : p.Prime) (r : ℕ) :
    arithmeticCuspHecke K N k (p ^ (r + 2)) =
      arithmeticCuspHecke K N k p * arithmeticCuspHecke K N k (p ^ (r + 1)) -
        if h : p.Coprime N then (p : K) ^ (k - 1) •
          (arithmeticCuspDiamond K N k (ZMod.unitOfCoprime p h) * arithmeticCuspHecke K N k (p ^ r))
        else 0 :=
  LinearMap.ext fun _ ↦ Submodule.inclusion_injective arithmeticCuspForms_le_arithmeticForms <| by
    rw [inclusion_arithmeticCuspHecke, arithmeticHecke_prime_pow_succ_succ hp]
    split_ifs <;> simp [mul_apply_eq_comp, inclusion_arithmeticCuspDiamond]

end TauCeti

end
