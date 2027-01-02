/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.PowerResidueSymbol.Basic
import Mathlib.RingTheory.DedekindDomain.Factorization
import TauCeti.NumberTheory.MulChar.Basic
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import TauCeti.RingTheory.DedekindDomain.Ideal.RootsOfUnity
import TauCeti.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.RingTheory.Ideal.Quotient.Coprime

/-!
# The `n`-th power residue symbol at an ideal of a number field

Let `K` be a number field whose ring of integers contains a primitive `n`-th root of unity. For an
ideal `𝔞 = P₁ ⋯ Pᵣ` of `𝓞 K`, factored into maximal ideals with repetition, the `n`-th power
residue symbol at `𝔞` is the product of the symbols at the prime factors,
`(α / 𝔞)_n = ∏ᵢ (α / Pᵢ)_n`. It is the analogue for `𝓞 K` of the Jacobi symbol, and is the form
of the symbol in which the general power reciprocity laws relate `(α / β)_n` and `(β / α)_n`
for elements `α, β`, read at the principal ideals they generate.

We define it as a multiplicative character `Ideal.powerResidueSymbolIdeal 𝔞 n` of `𝓞 K ⧸ 𝔞` with
values in `𝓞 K`. On a unit `α mod 𝔞` it is the product above, and it vanishes on nonunits. Since
it is a function of the residue class, `(α / 𝔞)_n` depends only on `α` modulo `𝔞`, and
multiplicativity `(α β / 𝔞)_n = (α / 𝔞)_n (β / 𝔞)_n` is `map_mul`. The prime factors whose norm is
not prime to `n` contribute the trivial character, following the convention of
`Ideal.powerResidueSymbol`; when `N 𝔞` is prime to `n` there are no such factors. The value at the
zero ideal, which has no prime factors, is the trivial character.

## Main definitions and results

* `Ideal.powerResidueSymbolIdeal 𝔞 n`: the `n`-th power residue symbol at the ideal `𝔞`.
* `Ideal.powerResidueSymbolIdeal_of_isMaximal`: at a maximal ideal it is the prime symbol
  `Ideal.powerResidueSymbol`.
* `Ideal.powerResidueSymbolIdeal_mul_right`: `(α / 𝔞 𝔟)_n = (α / 𝔞)_n (α / 𝔟)_n` for nonzero
  `𝔞` and `𝔟`.
* `Ideal.powerResidueSymbolIdeal_mul_right_intCast`: the same for a rational integer `m`, read in
  each quotient.
* `Ideal.powerResidueSymbolIdeal_prod_right`: multiplicativity in a finite product of nonzero
  ideals.
* `Ideal.powerResidueSymbolIdeal_pow_right`: `(α / 𝔞 ^ k)_n = ((α / 𝔞)_n) ^ k`.
* `Ideal.powerResidueSymbolIdeal_prod_right`: `(α / ∏ᵢ 𝔞ᵢ)_n = ∏ᵢ (α / 𝔞ᵢ)_n` for nonzero ideals
  `𝔞ᵢ`.
* `Ideal.powerResidueSymbolIdeal_mk_eq_finprod`: `(α / 𝔞)_n = ∏ᶠ 𝔭, (α / 𝔭)_n ^ v_𝔭(𝔞)` for
  nonzero `𝔞`, the product running over all maximal ideals.
* `Ideal.powerResidueSymbolIdeal_top`: `(α / 𝓞 K)_n = 1`.
* `Ideal.powerResidueSymbolIdeal_bot`: the symbol at the zero ideal is the trivial character.
* `Ideal.powerResidueSymbolIdeal_mk_eq_zero_iff`: `(α / 𝔞)_n = 0` exactly when `α` and `𝔞` are
  not coprime.
* `Ideal.powerResidueSymbolIdeal_pow_eq_one`: on units the symbol is an `n`-th root of unity.
* `Ideal.powerResidueSymbolIdeal_eq_zero_or_pow_eq_one`: every value of the symbol is either `0` or
  an `n`-th root of unity.
* `Ideal.powerResidueSymbolIdeal_pow_div`: when `d ∣ n` and `N 𝔞` is prime to `n / d`, raising the
  character to `n / d` gives the `d`-th power residue character.
* `Ideal.powerResidueSymbolIdeal_neg`: `(-x / 𝔞)_n = (x / 𝔞)_n` for odd `n`.
* `Ideal.powerResidueSymbolIdeal_span_singleton_neg`: `(b / -a)_n = (b / a)_n` at principal
  ideals.
* `Ideal.powerResidueSymbolIdeal_mk_of_pow_eq_one`: `(ζ / 𝔞)_n = ζ ^ ((N 𝔞 - 1) / n)` for an
  `n`-th root of unity `ζ` of `𝓞 K`, when `N 𝔞` is prime to `n`.
* `Ideal.map_powerResidueSymbolIdeal`: Galois equivariance, `σ ((α / 𝔞)_n) = (σ α / σ 𝔞)_n` for a
  ring isomorphism `σ : 𝓞 K ≃+* 𝓞 L`.

## References

* S. D. Adhikari, *The early reciprocity laws: from Gauss to Eisenstein*, §4, Proposition 4.1.
* P. Shastri, *Reciprocity laws: Artin–Hilbert*, §9.
-/

public section

open NumberField UniqueFactorizationMonoid

namespace Ideal

variable {K : Type*} [Field K] [NumberField K] {𝔞 𝔟 : Ideal (𝓞 K)} {n : ℕ}
  [HasEnoughRootsOfUnity (𝓞 K) n]

open scoped Classical in
variable (𝔞 n) in
/-- The `n`-th power residue symbol at `P`, read on the units of `𝓞 K ⧸ 𝔞` through the reduction
`𝓞 K ⧸ 𝔞 → 𝓞 K ⧸ P`, when `P` is a maximal ideal containing `𝔞`; the trivial homomorphism
otherwise. -/
private noncomputable def unitsSymbolAt (P : Ideal (𝓞 K)) : (𝓞 K ⧸ 𝔞)ˣ →* (𝓞 K)ˣ :=
  if h : P.IsMaximal ∧ 𝔞 ≤ P then
    letI := h.1
    (powerResidueSymbol P n).toUnitHom.comp
      (Units.map (Quotient.factor h.2 : 𝓞 K ⧸ 𝔞 →* 𝓞 K ⧸ P))
  else 1

open scoped Classical in
variable (n) in
/-- The `n`-th power residue symbol at `P` of an element of `𝓞 K`, when `P` is maximal; `1`
otherwise. -/
private noncomputable def symbolAt (P : Ideal (𝓞 K)) (α : 𝓞 K) : 𝓞 K :=
  if h : P.IsMaximal then
    letI := h
    powerResidueSymbol P n (Quotient.mk P α)
  else 1

variable (𝔞 n) in
/-- **The `n`-th power residue symbol at an ideal** `𝔞` of `𝓞 K`, as a multiplicative character of
`𝓞 K ⧸ 𝔞` with values in `𝓞 K`. If `𝔞 = P₁ ⋯ Pᵣ` is the factorisation of `𝔞` into maximal
ideals, it sends the class of `α` coprime to `𝔞` to `∏ᵢ (α / Pᵢ)_n`, and it vanishes on the
classes not coprime to `𝔞`. -/
noncomputable def powerResidueSymbolIdeal : MulChar (𝓞 K ⧸ 𝔞) (𝓞 K) :=
  MulChar.ofUnitHom ((normalizedFactors 𝔞).map (unitsSymbolAt 𝔞 n)).prod

/-- **The product formula.** On the class of `α` coprime to `𝔞`, the symbol at `𝔞` is the product
of the symbols at the prime factors of `𝔞`. -/
private theorem powerResidueSymbolIdeal_mk_eq_prod {α : 𝓞 K} (hα : IsUnit (Quotient.mk 𝔞 α)) :
    powerResidueSymbolIdeal 𝔞 n (Quotient.mk 𝔞 α) =
      ((normalizedFactors 𝔞).map (symbolAt n · α)).prod := by
  -- A product of homomorphisms is evaluated factorwise.
  have hprod (m : Multiset ((𝓞 K ⧸ 𝔞)ˣ →* (𝓞 K)ˣ)) (u : (𝓞 K ⧸ 𝔞)ˣ) :
      ((m.prod u : (𝓞 K)ˣ) : 𝓞 K) = (m.map fun f ↦ (f u : 𝓞 K)).prod := by
    induction m using Multiset.induction_on <;> simp [*]
  rw [← hα.unit_spec, powerResidueSymbolIdeal, MulChar.ofUnitHom_coe, hprod, Multiset.map_map]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun P hP ↦ ?_)
  have hPm := isMaximal_of_mem_normalizedFactors hP
  have hle := le_of_dvd (dvd_of_mem_normalizedFactors hP)
  simp [unitsSymbolAt, symbolAt, hPm, hle, Quotient.factor_mk]

/-- At a maximal ideal `P`, the symbol at the ideal `P` is the prime symbol at `P`. -/
@[simp]
theorem powerResidueSymbolIdeal_of_isMaximal (P : Ideal (𝓞 K)) [P.IsMaximal] :
    powerResidueSymbolIdeal P n = powerResidueSymbol P n := by
  have hP : P ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField ‹_› (RingOfIntegers.not_isField K)
  refine MulChar.ext fun u ↦ ?_
  obtain ⟨α, hα⟩ := Quotient.mk_surjective (u : 𝓞 K ⧸ P)
  rw [← hα, powerResidueSymbolIdeal_mk_eq_prod (hα ▸ u.isUnit),
    normalizedFactors_irreducible (prime_of_isPrime hP inferInstance).irreducible, normalize_eq,
    Multiset.map_singleton, Multiset.prod_singleton, symbolAt, dite_eq_left ‹_›]

/-- The symbol at the unit ideal is identically `1`. -/
@[simp]
theorem powerResidueSymbolIdeal_top (x : 𝓞 K ⧸ (⊤ : Ideal (𝓞 K))) :
    powerResidueSymbolIdeal ⊤ n x = 1 := by
  have : Subsingleton (𝓞 K ⧸ (⊤ : Ideal (𝓞 K))) := Quotient.subsingleton_iff.mpr rfl
  rw [Subsingleton.elim x 1, MulChar.map_one]

/-- The zero ideal has no prime factors, so the symbol at it is the trivial character. -/
@[simp]
theorem powerResidueSymbolIdeal_bot : powerResidueSymbolIdeal (⊥ : Ideal (𝓞 K)) n = 1 := by
  have h : normalizedFactors (⊥ : Ideal (𝓞 K)) = 0 := by
    rw [← zero_eq_bot, normalizedFactors_zero]
  refine MulChar.ext fun u ↦ ?_
  simp [powerResidueSymbolIdeal, h]

/-- The symbol at `𝔞` vanishes exactly at the classes of the elements not coprime to `𝔞`. -/
theorem powerResidueSymbolIdeal_mk_eq_zero_iff {α : 𝓞 K} :
    powerResidueSymbolIdeal 𝔞 n (Quotient.mk 𝔞 α) = 0 ↔ ¬IsCoprime (span {α}) 𝔞 := by
  rw [MulChar.apply_eq_zero_iff, Quotient.isUnit_mk_iff, isCoprime_iff_sup_eq]

/-- **Multiplicativity in the ideal.** `(α / 𝔞 𝔟)_n = (α / 𝔞)_n (α / 𝔟)_n` for nonzero ideals
`𝔞` and `𝔟`. -/
theorem powerResidueSymbolIdeal_mul_right (h𝔞 : 𝔞 ≠ ⊥) (h𝔟 : 𝔟 ≠ ⊥) (α : 𝓞 K) :
    powerResidueSymbolIdeal (𝔞 * 𝔟) n (Quotient.mk (𝔞 * 𝔟) α) =
      powerResidueSymbolIdeal 𝔞 n (Quotient.mk 𝔞 α) *
        powerResidueSymbolIdeal 𝔟 n (Quotient.mk 𝔟 α) := by
  by_cases hα : IsCoprime (span {α}) (𝔞 * 𝔟)
  · have hu : ∀ {𝔠 : Ideal (𝓞 K)}, IsCoprime (span {α}) 𝔠 → IsUnit (Quotient.mk 𝔠 α) :=
      fun h ↦ Quotient.isUnit_mk_iff.mpr (isCoprime_iff_sup_eq.mp h)
    obtain ⟨h𝔞α, h𝔟α⟩ := IsCoprime.mul_right_iff.mp hα
    rw [powerResidueSymbolIdeal_mk_eq_prod (hu hα), powerResidueSymbolIdeal_mk_eq_prod (hu h𝔞α),
      powerResidueSymbolIdeal_mk_eq_prod (hu h𝔟α), normalizedFactors_mul h𝔞 h𝔟, Multiset.map_add,
      Multiset.prod_add]
  · rw [powerResidueSymbolIdeal_mk_eq_zero_iff.mpr hα]
    rcases not_and_or.mp (IsCoprime.mul_right_iff.not.mp hα) with h | h
    · rw [powerResidueSymbolIdeal_mk_eq_zero_iff.mpr h, zero_mul]
    · rw [powerResidueSymbolIdeal_mk_eq_zero_iff.mpr h, mul_zero]

/-- **Multiplicativity in the ideal for a rational integer.** `(m / 𝔞 𝔟)_n = (m / 𝔞)_n (m / 𝔟)_n`
for nonzero ideals `𝔞` and `𝔟`, with `m` cast directly into each quotient. -/
theorem powerResidueSymbolIdeal_mul_right_intCast (h𝔞 : 𝔞 ≠ ⊥) (h𝔟 : 𝔟 ≠ ⊥) (m : ℤ) :
    powerResidueSymbolIdeal (𝔞 * 𝔟) n (m : 𝓞 K ⧸ 𝔞 * 𝔟) =
      powerResidueSymbolIdeal 𝔞 n (m : 𝓞 K ⧸ 𝔞) * powerResidueSymbolIdeal 𝔟 n (m : 𝓞 K ⧸ 𝔟) := by
  simpa using powerResidueSymbolIdeal_mul_right (n := n) h𝔞 h𝔟 (m : 𝓞 K)

/-- **Multiplicativity in a finite product of ideals.**
`(α / ∏ i ∈ s, f i)_n = ∏ i ∈ s, (α / f i)_n` when none of the ideals `f i` (`i ∈ s`) is zero. -/
theorem powerResidueSymbolIdeal_prod_right {ι : Type*} (s : Finset ι) (f : ι → Ideal (𝓞 K))
    (hf : ∀ i ∈ s, f i ≠ ⊥) (α : 𝓞 K) :
    powerResidueSymbolIdeal (∏ i ∈ s, f i) n (Quotient.mk (∏ i ∈ s, f i) α) =
      ∏ i ∈ s, powerResidueSymbolIdeal (f i) n (Quotient.mk (f i) α) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, one_eq_top, powerResidueSymbolIdeal_top]
  | insert i s hi ih =>
    have hfi : f i ≠ ⊥ := hf i (Finset.mem_insert_self i s)
    have hfs : ∏ j ∈ s, f j ≠ ⊥ := by
      rw [← zero_eq_bot]
      exact Finset.prod_ne_zero_iff.mpr fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, powerResidueSymbolIdeal_mul_right hfi hfs,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- `(α / 𝔞 ^ k)_n = ((α / 𝔞)_n) ^ k`. -/
theorem powerResidueSymbolIdeal_pow_right (𝔞 : Ideal (𝓞 K)) (α : 𝓞 K) (k : ℕ) :
    powerResidueSymbolIdeal (𝔞 ^ k) n (Quotient.mk (𝔞 ^ k) α) =
      powerResidueSymbolIdeal 𝔞 n (Quotient.mk 𝔞 α) ^ k := by
  induction k with
  | zero => rw [pow_zero, one_eq_top, powerResidueSymbolIdeal_top, pow_zero]
  | succ k ih =>
    obtain rfl | h𝔞 := eq_or_ne 𝔞 ⊥
    · -- At the zero ideal the trivial character takes only the values `0` and `1`.
      rw [show (⊥ : Ideal (𝓞 K)) ^ (k + 1) = ⊥ by rw [← zero_eq_bot, zero_pow k.succ_ne_zero],
        powerResidueSymbolIdeal_bot]
      by_cases hα : IsUnit (Quotient.mk (⊥ : Ideal (𝓞 K)) α)
      · rw [MulChar.one_apply hα, one_pow]
      · rw [MulChar.map_nonunit _ hα, zero_pow k.succ_ne_zero]
    rw [pow_succ, powerResidueSymbolIdeal_mul_right (pow_ne_zero k h𝔞) h𝔞, ih, pow_succ]

open _root_.IsDedekindDomain in
/-- **The symbol at an ideal as a product over all primes.** For a nonzero ideal `𝔞`,
`(α / 𝔞)_n = ∏ᶠ 𝔭, (α / 𝔭)_n ^ v_𝔭(𝔞)`, where `v_𝔭(𝔞)` is the multiplicity of `𝔭` in `𝔞`. -/
theorem powerResidueSymbolIdeal_mk_eq_finprod (h𝔞 : 𝔞 ≠ ⊥) (α : 𝓞 K) :
    powerResidueSymbolIdeal 𝔞 n (Quotient.mk 𝔞 α) =
      ∏ᶠ v : HeightOneSpectrum (𝓞 K),
        powerResidueSymbol v.asIdeal n (Quotient.mk v.asIdeal α) ^ multiplicity v.asIdeal 𝔞 := by
  have key (s : Finset (HeightOneSpectrum (𝓞 K))) (m : HeightOneSpectrum (𝓞 K) → ℕ)
      (h : ∏ v ∈ s, v.asIdeal ^ m v = 𝔞) :
      powerResidueSymbolIdeal 𝔞 n (Quotient.mk 𝔞 α) =
        ∏ v ∈ s, powerResidueSymbol v.asIdeal n (Quotient.mk v.asIdeal α) ^ m v := by
    subst h
    rw [powerResidueSymbolIdeal_prod_right s _ fun v _ ↦ pow_ne_zero _ v.ne_bot]
    exact Finset.prod_congr rfl fun v _ ↦ by
      rw [powerResidueSymbolIdeal_pow_right, powerResidueSymbolIdeal_of_isMaximal]
  -- Both products are supported on the finitely many primes of nonzero multiplicity.
  have hfin := hasFiniteSupport_multiplicity 𝔞
  have hsub {M : Type _} [Monoid M] (f : HeightOneSpectrum (𝓞 K) → M) :
      Function.mulSupport (fun v ↦ f v ^ multiplicity v.asIdeal 𝔞) ⊆ hfin.toFinset :=
    fun v hv ↦ hfin.mem_toFinset.mpr fun h ↦ hv (by simp only [h, pow_zero])
  have hprod := finprod_heightOneSpectrum_pow_multiplicity h𝔞
  rw [finprod_eq_prod_of_mulSupport_subset _ (hsub _)] at hprod
  rw [finprod_eq_prod_of_mulSupport_subset _ (hsub _)]
  exact key _ _ hprod

/-- On the units of `𝓞 K ⧸ 𝔞`, the symbol at `𝔞` is an `n`-th root of unity. -/
theorem powerResidueSymbolIdeal_pow_eq_one {x : 𝓞 K ⧸ 𝔞} (hx : IsUnit x) :
    powerResidueSymbolIdeal 𝔞 n x ^ n = 1 := by
  obtain ⟨α, rfl⟩ := Quotient.mk_surjective x
  rw [powerResidueSymbolIdeal_mk_eq_prod hx, ← Multiset.prod_map_pow]
  refine Multiset.prod_eq_one fun ξ hξ ↦ ?_
  obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp hξ
  have hPm := isMaximal_of_mem_normalizedFactors hP
  have hαP : IsUnit (Quotient.mk P α) := by
    simpa [Quotient.factor_mk] using
      hx.map (Quotient.factor (le_of_dvd (dvd_of_mem_normalizedFactors hP)))
  rw [symbolAt, dite_eq_left hPm]
  exact powerResidueSymbol_pow_eq_one hαP.ne_zero

/-- Every value of the `n`-th power residue symbol at an ideal is either `0` or an `n`-th root of
unity. -/
theorem powerResidueSymbolIdeal_eq_zero_or_pow_eq_one (𝔞 : Ideal (𝓞 K)) (x : 𝓞 K ⧸ 𝔞) :
    powerResidueSymbolIdeal 𝔞 n x = 0 ∨ powerResidueSymbolIdeal 𝔞 n x ^ n = 1 := by
  by_cases hx : IsUnit x
  · exact Or.inr (powerResidueSymbolIdeal_pow_eq_one hx)
  · exact Or.inl (MulChar.map_nonunit _ hx)

/-- The `n`-th power of the residue character is the trivial character, which still vanishes on
nonunits. -/
@[simp]
theorem powerResidueSymbolIdeal_pow_self : powerResidueSymbolIdeal 𝔞 n ^ n = 1 := by
  refine MulChar.ext fun u ↦ ?_
  rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, powerResidueSymbolIdeal_pow_eq_one u.isUnit]

/-- At the modulus `𝔞 ^ k`, the `m`-th power of the `n`-th power residue character is trivial
whenever `n ∣ k * m`. -/
theorem powerResidueSymbolIdeal_pow_right_pow_eq_one {k m : ℕ} (h : n ∣ k * m) :
    powerResidueSymbolIdeal (𝔞 ^ k) n ^ m = 1 := by
  refine MulChar.ext fun u ↦ ?_
  obtain ⟨a, ha⟩ := Quotient.mk_surjective (u : 𝓞 K ⧸ 𝔞 ^ k)
  rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, ← ha, powerResidueSymbolIdeal_pow_right,
    ← pow_mul]
  obtain rfl | hk := eq_or_ne k 0
  · rw [zero_mul, pow_zero]
  have hu : IsUnit (Quotient.mk (𝔞 ^ k) a) := ha ▸ u.isUnit
  have hu' : IsUnit (Quotient.mk 𝔞 a) := by
    rw [← Quotient.factor_mk (Ideal.pow_le_self hk)]
    exact hu.map _
  obtain ⟨l, hl⟩ := h
  rw [hl, pow_mul, powerResidueSymbolIdeal_pow_eq_one hu', one_pow]

/-- **Compatibility with divisors of `n` at composite moduli.** For norm prime to `n / d`,
the `n / d`-th power of the `n`-th power residue character is the `d`-th power residue character.
No squarefreeness is required. -/
theorem powerResidueSymbolIdeal_pow_div {d : ℕ} (h𝔞 : (absNorm 𝔞).Coprime (n / d))
    [HasEnoughRootsOfUnity (𝓞 K) d] (hd : d ∣ n) :
    powerResidueSymbolIdeal 𝔞 n ^ (n / d) = powerResidueSymbolIdeal 𝔞 d := by
  refine MulChar.ext fun u ↦ ?_
  obtain ⟨α, hα⟩ := Quotient.mk_surjective (u : 𝓞 K ⧸ 𝔞)
  have hu : IsUnit (Quotient.mk 𝔞 α) := hα ▸ u.isUnit
  rw [MulChar.pow_apply_coe, ← hα, powerResidueSymbolIdeal_mk_eq_prod hu,
    powerResidueSymbolIdeal_mk_eq_prod hu, ← Multiset.prod_map_pow]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun P hP ↦ ?_)
  have hPm := isMaximal_of_mem_normalizedFactors hP
  have hPn := h𝔞.coprime_dvd_left (map_dvd absNorm (dvd_of_mem_normalizedFactors hP))
  simp only [symbolAt, dite_eq_left hPm, powerResidueSymbol_pow_div hPn hd]

/-- For odd `n`, `(-x / 𝔞)_n = (x / 𝔞)_n` at every ideal `𝔞`: the symbol is a character of odd
order dividing `n`, so its value at `-1` is `1`. -/
@[simp]
theorem powerResidueSymbolIdeal_neg (hn : Odd n) (x : 𝓞 K ⧸ 𝔞) :
    powerResidueSymbolIdeal 𝔞 n (-x) = powerResidueSymbolIdeal 𝔞 n x := by
  rw [neg_eq_neg_one_mul, map_mul,
    MulChar.val_neg_one_eq_one_of_odd_order hn powerResidueSymbolIdeal_pow_self, one_mul]

/-- The symbol at the principal ideal `a 𝓞 K` is unchanged when `a` changes sign:
`(b / -a)_n = (b / a)_n`. It is stated for the whole application so that `simp` can strip the
sign; `simp` cannot rewrite with `Ideal.span_singleton_neg` alone, since the quotient type
depends on the ideal. -/
@[simp]
theorem powerResidueSymbolIdeal_span_singleton_neg (a b : 𝓞 K) :
    powerResidueSymbolIdeal (span {-a}) n (Quotient.mk _ b) =
      powerResidueSymbolIdeal (span {a}) n (Quotient.mk _ b) := by
  rw [span_singleton_neg]

/-- **The power residue symbol of a root of unity at an ideal.** If `N 𝔞` is prime to `n` and `ζ`
is an `n`-th root of unity of `𝓞 K`, then `(ζ / 𝔞)_n = ζ ^ ((N 𝔞 - 1) / n)`. At a prime this is
`Ideal.powerResidueSymbol_mk_of_pow_eq_one`. -/
theorem powerResidueSymbolIdeal_mk_of_pow_eq_one (h𝔞 : (absNorm 𝔞).Coprime n) {ζ : 𝓞 K}
    (hζ : ζ ^ n = 1) :
    powerResidueSymbolIdeal 𝔞 n (Quotient.mk 𝔞 ζ) = ζ ^ ((absNorm 𝔞 - 1) / n) := by
  induction 𝔞 using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ =>
    rw [zero_eq_bot, absNorm_bot, Nat.coprime_zero_left] at h𝔞
    subst h𝔞
    rw [pow_one] at hζ
    simp [hζ]
  | h₂ 𝔞 h =>
    obtain rfl := isUnit_iff.mp h
    rw [powerResidueSymbolIdeal_top, absNorm_top, Nat.sub_self, Nat.zero_div, pow_zero]
  | h₃ 𝔞 P h𝔞₀ hP ih =>
    have : P.IsMaximal := (isPrime_of_prime hP).isMaximal hP.ne_zero
    rw [map_mul, Nat.coprime_mul_iff_left] at h𝔞
    have hn : 0 < n := Nat.pos_of_ne_zero (ne_zero_of_coprime_absNorm IsPrime.ne_top' h𝔞.1)
    rw [powerResidueSymbolIdeal_mul_right hP.ne_zero h𝔞₀, ih h𝔞.2,
      powerResidueSymbolIdeal_of_isMaximal, powerResidueSymbol_mk_of_pow_eq_one h𝔞.1 hζ, map_mul]
    -- With `N P = 1 + n u` and `N 𝔞 = 1 + n v`, the exponent at `P 𝔞` is `u + v + n u v`.
    obtain ⟨u, hu⟩ := dvd_absNorm_sub_one h𝔞.1
    have h𝔞₁ : 1 ≤ absNorm 𝔞 := Nat.one_le_iff_ne_zero.mpr (absNorm_eq_zero_iff.not.mpr h𝔞₀)
    obtain ⟨v, hv⟩ := dvd_absNorm_sub_one h𝔞.2
    have hP₁ : 1 ≤ absNorm P := Nat.one_le_iff_ne_zero.mpr (absNorm_eq_zero_iff.not.mpr hP.ne_zero)
    have hPu : absNorm P = n * u + 1 := by omega
    have h𝔞v : absNorm 𝔞 = n * v + 1 := by omega
    have hmul : absNorm P * absNorm 𝔞 - 1 = n * (u + v + n * (u * v)) := by
      rw [hPu, h𝔞v]
      exact Nat.sub_eq_of_eq_add (by ring)
    rw [hu, hv, hmul]
    simp [hn, pow_add, pow_mul, hζ]

/-- **Galois equivariance of the power residue symbol at an ideal.** A ring isomorphism
`σ : 𝓞 K ≃+* 𝓞 L` carries the symbol at `𝔞` to the symbol at `σ 𝔞`:
`σ ((α / 𝔞)_n) = (σ α / σ 𝔞)_n`. Taking `L = K`, this applies to every ring automorphism of
`𝓞 K`. No hypothesis on `𝔞` is needed; in particular `𝔞` may be zero or not prime to `n`. -/
theorem map_powerResidueSymbolIdeal {L : Type*} [Field L] [NumberField L]
    [HasEnoughRootsOfUnity (𝓞 L) n] (𝔞 : Ideal (𝓞 K)) (σ : 𝓞 K ≃+* 𝓞 L) (α : 𝓞 K) :
    σ (powerResidueSymbolIdeal 𝔞 n (Quotient.mk 𝔞 α)) =
      powerResidueSymbolIdeal (𝔞.map (σ : 𝓞 K →+* 𝓞 L)) n
        (Quotient.mk (𝔞.map (σ : 𝓞 K →+* 𝓞 L)) (σ α)) := by
  induction 𝔞 using UniqueFactorizationMonoid.induction_on_prime generalizing α with
  | h₁ =>
    -- At the zero ideal both symbols are the trivial character.
    let τ := quotientEquiv (⊥ : Ideal (𝓞 K)) ⊥ σ map_bot.symm
    rw [zero_eq_bot, map_bot, powerResidueSymbolIdeal_bot, powerResidueSymbolIdeal_bot,
      ← quotientEquiv_mk (⊥ : Ideal (𝓞 K)) ⊥ σ map_bot.symm, MulChar.map_one_apply σ τ]
  | h₂ 𝔞 h𝔞 =>
    rw [isUnit_iff.mp h𝔞, map_top, powerResidueSymbolIdeal_top, powerResidueSymbolIdeal_top,
      map_one]
  | h₃ 𝔞 P h𝔞 hP ih =>
    have hP₀ : P ≠ ⊥ := hP.ne_zero
    have : P.IsMaximal := (isPrime_of_prime hP).isMaximal hP₀
    have hσ {𝔟 : Ideal (𝓞 K)} (h𝔟 : 𝔟 ≠ ⊥) : 𝔟.map (σ : 𝓞 K →+* 𝓞 L) ≠ ⊥ :=
      (map_eq_bot_iff_of_injective (f := (σ : 𝓞 K →+* 𝓞 L)) σ.injective).not.mpr h𝔟
    rw [Ideal.map_mul, powerResidueSymbolIdeal_mul_right hP₀ h𝔞,
      powerResidueSymbolIdeal_mul_right (hσ hP₀) (hσ h𝔞), map_mul, ih,
      powerResidueSymbolIdeal_of_isMaximal P,
      powerResidueSymbolIdeal_of_isMaximal (P.map (σ : 𝓞 K →+* 𝓞 L)),
      map_powerResidueSymbol P σ]

/-- For `n = 2`, a quadratic nonresidue modulo `P` has symbol `1` at `P ^ 2`, although it is not
a square modulo `P ^ 2`: the value `1` does not detect residues at composite ideals. -/
example (P : Ideal (𝓞 K)) [P.IsMaximal] [HasEnoughRootsOfUnity (𝓞 K) 2] {α : 𝓞 K}
    (hα : powerResidueSymbol P 2 (Quotient.mk P α) = -1) :
    powerResidueSymbolIdeal (P ^ 2) 2 (Quotient.mk (P ^ 2) α) = 1 := by
  rw [powerResidueSymbolIdeal_pow_right, powerResidueSymbolIdeal_of_isMaximal, hα, neg_one_sq]

end Ideal
