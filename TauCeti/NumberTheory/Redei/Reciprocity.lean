/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Redei.MinimalRamification
public import TauCeti.NumberTheory.Redei.Symbol
import TauCeti.Data.ZMod.IntUnitsPower
import TauCeti.FieldTheory.IntermediateField.Quadratic
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.PrimesDividing
import TauCeti.NumberTheory.QuadraticForm.Global.ProductFormula
import TauCeti.NumberTheory.Redei.Existence
import TauCeti.NumberTheory.Redei.LocalComparison.Real
import TauCeti.NumberTheory.Redei.LocalComparison.Two

/-!
# Rédei reciprocity

Let `(a, b, c)` be a Rédei admissible triple (`TauCeti.IsRedeiAdmissible`). Its Rédei symbol
`[a, b, c]` is the Rédei value `TauCeti.redeiValue F c` of a field `F` that is minimally ramified
for `(a, b)` (`TauCeti.IsMinRamified`). This file proves that the symbol is well defined, symmetric
in its three arguments, and additive in the middle one.

The main step is *Rédei reciprocity* `[a, b, c] = [a, c, b]`. Let `F` and `F'` be minimally ramified
conic fields of `(a, b)` and `(a, c)` at points `(x, y, z)` and `(x', y', z')`, and put
`β = x + y √a` and `γ = x' + y' √a` in `L = ℚ(√a)`. For each prime `p`, the product of the Hilbert
symbols `(β, γ)_v` over the places `v ∣ p` of `L` is the sign of the contribution of `p` to
`redeiValue F c + redeiValue F' b`, and the product over the real places is the sign of the
archimedean contribution. By Hilbert's product formula all these signs multiply to `1`.

Since the right-hand side of the reciprocity law does not involve `F`, the value `redeiValue F c`
depends only on `(a, b, c)`. The symbol is additive in `c` by definition
(`TauCeti.redeiValue_squarefreePart_mul`), so by reciprocity it is additive in `b`.

## Main results

* `TauCeti.IsRedeiAdmissible.redeiValue_eq_swap_right`: Rédei reciprocity,
  `[a, b, c] = [a, c, b]`.
* `TauCeti.IsRedeiAdmissible.redeiValue_eq_rotate`: `[a, b, c] = [b, c, a]`. With reciprocity and
  the symmetry `TauCeti.isMinRamified_comm` of minimal ramification in `a` and `b`, this shows that
  the symbol is invariant under all permutations of `(a, b, c)`.
* `TauCeti.IsRedeiAdmissible.redeiValue_eq_of_isMinRamified`: the symbol does not depend on the
  minimally ramified field.
* `TauCeti.IsRedeiAdmissible.squarefreePart_mul`: if `(a, b, c)` and `(a, b', c)` are admissible, so
  is `(a, b'', c)`, for the squarefree part `b'' ≠ 1` of `b b'`.
* `TauCeti.IsRedeiAdmissible.redeiValue_eq_add`: linearity in the middle
  argument, `[a, b'', c] = [a, b, c] + [a, b', c]`.

## References

* P. Stevenhagen, *Rédei reciprocity, governing fields, and negative Pell*, Math. Proc.
  Cambridge Philos. Soc. 172 (2022), Theorem 1.1, Theorem 7.9 and Corollary 8.2;
  [arXiv:1806.06250](https://arxiv.org/abs/1806.06250).
-/

public section

open IntermediateField IsDedekindDomain NumberField

namespace TauCeti

/-! ### Collecting the contributions of the primes -/

/-- The contribution of the prime `p` to the sum of the Rédei values of `F` at `c` and of `F'` at
`b`. -/
private noncomputable def localDefect (F F' : Type*) [Field F] [Field F'] (b c : ℤ) (p : ℕ) :
    ZMod 2 :=
  (if (p : ℤ) ∣ c then splitDefect F p else 0) + (if (p : ℤ) ∣ b then splitDefect F' p else 0)

/-- For nonzero `b` and `c`, the signs of the contributions of the primes, together with that of the
archimedean contribution, multiply to the sign of `redeiValue F c + redeiValue F' b`. -/
private theorem finprod_neg_one_uzpow_localDefect (F F' : Type*) [Field F] [Field F'] {b c : ℤ}
    (hb : b ≠ 0) (hc : c ≠ 0) :
    (∏ᶠ p : Nat.Primes, (-1 : ℤˣ) ^ localDefect F F' b c p) *
        (-1 : ℤˣ) ^ (archDefect F c + archDefect F' b) =
      (-1 : ℤˣ) ^ (redeiValue F c + redeiValue F' b) := by
  classical
  -- Only the primes dividing `b c` contribute.
  let s := (b * c).natAbs.primeFactors
  have hs : ∏ᶠ p : Nat.Primes, (-1 : ℤˣ) ^ localDefect F F' b c p =
      ∏ p ∈ s, (-1 : ℤˣ) ^ localDefect F F' b c p := by
    refine (finprod_subtype_eq_finprod_cond
      (f := fun p ↦ (-1 : ℤˣ) ^ localDefect F F' b c p) Nat.Prime).trans ?_
    refine finprod_cond_eq_prod_of_cond_iff _ fun {p} hp ↦
      ⟨fun hpp ↦ Nat.mem_primeFactors.mpr ⟨hpp, ?_, by simp [hb, hc]⟩,
        Nat.prime_of_mem_primeFactors⟩
    by_contra hdvd
    rw [← Int.natCast_dvd] at hdvd
    have hpb : ¬(p : ℤ) ∣ b := fun h ↦ hdvd (h.mul_right c)
    have hpc : ¬(p : ℤ) ∣ c := fun h ↦ hdvd (h.mul_left b)
    exact hp (by simp [localDefect, hpb, hpc])
  have hsum {d : ℤ} (hd : d ≠ 0) (hds : d ∣ b * c) (g : ℕ → ZMod 2) :
      ∑ p ∈ s, (if (p : ℤ) ∣ d then g p else 0) = ∑ p ∈ d.natAbs.primeFactors, g p := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (Finset.ext fun p ↦ ?_) fun _ _ ↦ rfl
    have h := Int.natAbs_dvd_natAbs.mpr hds
    simp only [s, Finset.mem_filter, Nat.mem_primeFactors, Int.natCast_dvd]
    exact ⟨fun h ↦ ⟨h.1.1, h.2, by simpa⟩,
      fun h' ↦ ⟨⟨h'.1, h'.2.1.trans h, by simp [hb, hc]⟩, h'.2.1⟩⟩
  rw [hs, Finset.prod_uzpow_eq_uzpow_sum, ← uzpow_add]
  simp only [localDefect, Finset.sum_add_distrib, hsum hc (dvd_mul_left c b),
    hsum hb (dvd_mul_right b c), redeiValue_def]
  congr 1
  ring

namespace IsRedeiAdmissible

variable {a b c : ℤ} {F F' : Type*} [Field F] [Algebra ℚ F] [Field F'] [Algebra ℚ F']

/-! ### Reciprocity -/

/-- **Rédei reciprocity.** Let `(a, b, c)` be an admissible triple, `F` minimally ramified for
`(a, b)` and `F'` minimally ramified for `(a, c)`. Then the Rédei value of `F` at `c` is the Rédei
value of `F'` at `b`, that is, `[a, b, c] = [a, c, b]`. -/
theorem redeiValue_eq_swap_right (h : IsRedeiAdmissible a b c) (hF : IsMinRamified a b F)
    (hF' : IsMinRamified a c F') : redeiValue F c = redeiValue F' b := by
  classical
  obtain ⟨x, y, z, hF⟩ := isMinRamified_iff.mp hF
  obtain ⟨x', y', z', hF'⟩ := isMinRamified_iff.mp hF'
  have ha := h.not_isSquare_left
  have := hF.isConicFieldOf.numberField
  obtain rfl : ‹Algebra ℚ F› = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  -- The quadratic field `L = ℚ(√a)`, with its elements `β = x + y √a` and `γ = x' + y' √a`.
  obtain ⟨-, hpt, sa, -, -, hsa, -⟩ := isConicFieldOf_iff.mp hF.isConicFieldOf
  have hpt' := (isConicFieldOf_iff.mp hF'.isConicFieldOf).2.1
  have hL : Module.finrank ℚ ℚ⟮sa⟯ = 2 :=
    TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hsa ha
  let α : ℚ⟮sa⟯ := AdjoinSimple.gen ℚ sa
  have hα : α ^ 2 = algebraMap ℚ ℚ⟮sa⟯ a := Subtype.ext hsa
  let β : ℚ⟮sa⟯ˣ := Units.mk0 _ (algebraMap_add_algebraMap_mul_ne_zero_of_sq_eq hα ha
    (Int.cast_ne_zero.mpr h.squarefree₂.ne_zero) (hF.isConicFieldOf.z_ne_zero ha) hpt)
  let γ : ℚ⟮sa⟯ˣ := Units.mk0 _ (algebraMap_add_algebraMap_mul_ne_zero_of_sq_eq hα ha
    (Int.cast_ne_zero.mpr h.squarefree₃.ne_zero) (hF'.isConicFieldOf.z_ne_zero ha) hpt')
  have hα' : α ^ 2 = a := by simpa using hα
  have hβ : (β : ℚ⟮sa⟯) = x + y * α := by simp [β]
  have hγ : (γ : ℚ⟮sa⟯) = x' + y' * α := by simp [γ]
  -- The comparison at the prime `p`.
  have hlocal (p : Nat.Primes) :
      ∏ᶠ (v : HeightOneSpectrum (𝓞 ℚ⟮sa⟯)) (_ : ((p : ℕ) : 𝓞 ℚ⟮sa⟯) ∈ v.asIdeal),
        hilbertSymbol (v.unitAtFinitePlace β) (v.unitAtFinitePlace γ) =
          (-1 : ℤˣ) ^ localDefect F F' b c p := by
    have : Fact (p : ℕ).Prime := ⟨p.property⟩
    exact (eq_neg_one_uzpow_iff _ _).mpr
      (h.finprod_hilbertSymbol_eq_one_iff p hL hα' hβ hγ hF hF')
  -- Multiply over all primes and the real places, and apply the product formula.
  have hprod := hilbertSymbol_productFormula β γ
  rw [← finprod_primes_finprod_natCast_mem_asIdeal _
      (hasFiniteMulSupport_hilbertSymbol_unitAtFinitePlace β γ), finprod_congr hlocal,
    (eq_neg_one_uzpow_iff _ _).mpr (h.prod_hilbertSymbol_unitAtRealPlace_eq_one_iff hL hα' hβ hγ
      hF.isConicFieldOf hF'.isConicFieldOf),
    finprod_neg_one_uzpow_localDefect F F' h.squarefree₂.ne_zero h.squarefree₃.ne_zero,
    neg_one_uzpow_eq_one_iff] at hprod
  exact CharTwo.add_eq_zero.mp hprod

/-- **Rédei reciprocity, cyclic form.** Let `(a, b, c)` be an admissible triple, `F` minimally
ramified for `(a, b)` and `F'` minimally ramified for `(b, c)`. Then the Rédei value of `F` at `c`
is the Rédei value of `F'` at `a`, that is, `[a, b, c] = [b, c, a]`. -/
theorem redeiValue_eq_rotate (h : IsRedeiAdmissible a b c) (hF : IsMinRamified a b F)
    (hF' : IsMinRamified b c F') : redeiValue F c = redeiValue F' a :=
  h.swap_left.redeiValue_eq_swap_right ((isMinRamified_comm
    (h.squarefree₁.isSquare_int_iff_eq_one.not.mpr h.ne_one₁)
    (h.squarefree₂.isSquare_int_iff_eq_one.not.mpr h.ne_one₂)).mp hF) hF'

/-! ### Independence of the field -/

/-- **The Rédei symbol does not depend on the field.** For an admissible triple `(a, b, c)`, any two
fields minimally ramified for `(a, b)` have the same Rédei value at `c`. -/
theorem redeiValue_eq_of_isMinRamified (h : IsRedeiAdmissible a b c) (hF : IsMinRamified a b F)
    (hF' : IsMinRamified a b F') : redeiValue F c = redeiValue F' c := by
  -- Both values are the Rédei value at `b` of a field minimally ramified for `(a, c)`.
  obtain ⟨M, _, _, hM⟩ := (h.squarefree₁.exists_isMinRamified_iff h.squarefree₃ h.ne_one₁
    h.ne_one₃).mpr h.conicSymbol_eq_one₁₃
  rw [h.redeiValue_eq_swap_right hF hM, h.redeiValue_eq_swap_right hF' hM]

/-! ### Linearity -/

/-- **Admissibility is multiplicative in the middle argument.** If `(a, b, c)` and `(a, b', c)` are
admissible and the squarefree part `b''` of `b b'` is not `1`, then `(a, b'', c)` is admissible. -/
theorem squarefreePart_mul {b' : ℤ} (h : IsRedeiAdmissible a b c) (h' : IsRedeiAdmissible a b' c)
    (hbb' : ((b : ℚ) * b').squarefreePart ≠ 1) :
    IsRedeiAdmissible a ((b : ℚ) * b').squarefreePart c := by
  have h0 : (b : ℚ) * b' ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr h.squarefree₂.ne_zero)
      (Int.cast_ne_zero.mpr h'.squarefree₂.ne_zero)
  have hsymbol {r : ℚ} (hb : conicSymbol ℚ r b = 1) (hb' : conicSymbol ℚ r b' = 1) :
      conicSymbol ℚ r ((b : ℚ) * b').squarefreePart = 1 := by
    obtain ⟨t, ht, hbt⟩ := Rat.exists_eq_squarefreePart_mul_sq h0
    have hsq : conicSymbol ℚ r (t⁻¹ ^ 2) = 1 :=
      conicSymbol_eq_one_of_isSquare_right r (pow_ne_zero 2 (inv_ne_zero ht)) (.sq t⁻¹)
    have := conicSymbol_mul_right_eq_one two_ne_zero
      (conicSymbol_mul_right_eq_one two_ne_zero hb hb') hsq
    rwa [hbt, mul_assoc, ← mul_pow, mul_inv_cancel₀ ht, one_pow, mul_one] at this
  refine ⟨h.squarefree₁, Rat.squarefree_squarefreePart h0, h.squarefree₃, h.ne_one₁, hbb',
    h.ne_one₃, hsymbol h.conicSymbol_eq_one₁₂ h'.conicSymbol_eq_one₁₂, h.conicSymbol_eq_one₁₃,
    ?_, ?_⟩
  · rw [conicSymbol_comm]
    exact hsymbol (by rw [conicSymbol_comm, h.conicSymbol_eq_one₂₃])
      (by rw [conicSymbol_comm, h'.conicSymbol_eq_one₂₃])
  · -- A common prime factor of the discriminants would be one for `(a, b, c)` or `(a, b', c)`.
    by_contra hgcd
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hgcd
    obtain ⟨hpab, hpc⟩ := Int.dvd_coe_gcd_iff.mp (Int.natCast_dvd_natCast.mpr hpdvd)
    obtain ⟨hpa, hpb⟩ := Int.dvd_coe_gcd_iff.mp hpab
    have key {d : ℤ} (hd : IsRedeiAdmissible a d c)
        (hpd : (p : ℤ) ∣ Multiquadratic.fundamentalDiscriminant d) : False := by
      have := Int.dvd_coe_gcd (Int.dvd_coe_gcd hpa hpd) hpc
      rw [hd.gcd_fundamentalDiscriminant_eq_one] at this
      exact hp.one_lt.ne' (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp this))
    exact (Multiquadratic.dvd_fundamentalDiscriminant_or_of_dvd_squarefreePart_mul
      (Nat.prime_iff_prime_int.mp hp) hpb).elim (key h) (key h')

/-- **Linearity of the Rédei symbol in the middle argument.** Let `(a, b, c)` and `(a, b', c)` be
admissible, let the squarefree part `b''` of `b b'` be different from `1`, and let `F₁`, `F₂`, `F₃`
be minimally ramified for `(a, b)`, `(a, b')`, `(a, b'')`. Then the Rédei value of `F₃` at `c` is
the sum of those of `F₁` and `F₂`, that is, `[a, b'', c] = [a, b, c] + [a, b', c]`. -/
theorem redeiValue_eq_add {b' : ℤ} (h : IsRedeiAdmissible a b c)
    (h' : IsRedeiAdmissible a b' c) (hbb' : ((b : ℚ) * b').squarefreePart ≠ 1)
    {F₁ F₂ F₃ : Type*} [Field F₁] [Algebra ℚ F₁] [Field F₂] [Algebra ℚ F₂] [Field F₃]
    [Algebra ℚ F₃] (h₁ : IsMinRamified a b F₁) (h₂ : IsMinRamified a b' F₂)
    (h₃ : IsMinRamified a ((b : ℚ) * b').squarefreePart F₃) :
    redeiValue F₃ c = redeiValue F₁ c + redeiValue F₂ c := by
  obtain ⟨M, _, _, hM⟩ := (h.squarefree₁.exists_isMinRamified_iff h.squarefree₃ h.ne_one₁
    h.ne_one₃).mpr h.conicSymbol_eq_one₁₃
  rw [(h.squarefreePart_mul h' hbb').redeiValue_eq_swap_right h₃ hM,
    h.redeiValue_eq_swap_right h₁ hM, h'.redeiValue_eq_swap_right h₂ hM,
    redeiValue_squarefreePart_mul h.squarefree₂ h'.squarefree₂]

/-! ### Examples -/

/-- For an admissible triple `(a, b, -1)`, such as `(41, 5, -1)`, whether a field minimally ramified
for `(a, b)` is totally real can be read off from the splitting of the primes dividing `b` in a
field minimally ramified for `(a, -1)`. -/
example (h : IsRedeiAdmissible a b (-1)) (hF : IsMinRamified a b F)
    (hF' : IsMinRamified a (-1) F') : IsTotallyReal F ↔ redeiValue F' b = 0 := by
  rw [← h.redeiValue_eq_swap_right hF hF', redeiValue_neg_one_eq_zero_iff]

end IsRedeiAdmissible

end TauCeti
