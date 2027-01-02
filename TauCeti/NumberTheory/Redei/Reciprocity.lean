/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Redei.MinimalRamification
public import TauCeti.NumberTheory.Redei.Symbol
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Algebra.CharP.Quotient
import TauCeti.Data.ZMod.IntUnitsPower
import TauCeti.FieldTheory.IntermediateField.Quadratic
import TauCeti.NumberTheory.QuadraticForm.Global.HilbertSymbol
import TauCeti.NumberTheory.QuadraticForm.Global.ProductFormula
import TauCeti.NumberTheory.Redei.Existence
import TauCeti.NumberTheory.Redei.LocalComparison.Real
import TauCeti.NumberTheory.Redei.LocalComparison.Two

/-!
# Rédei reciprocity

Let `(a, b, c)` be a Rédei admissible triple (`TauCeti.IsRedeiAdmissible`), and let `F` and `F'`
be minimally ramified conic fields for `(a, b)` and `(a, c)` (`TauCeti.IsMinRamified`). *Rédei
reciprocity* says that the Rédei value of `F` at `c` equals the Rédei value of `F'` at `b`, that is,
`[a, b, c] = [a, c, b]`. A field minimally ramified for `(a, b)` is also minimally ramified for
`(b, a)` (`TauCeti.isMinRamified_comm`), so `[a, b, c] = [b, a, c]` holds by definition, and the
Rédei symbol is invariant under all permutations of its arguments. Reciprocity also shows that the
Rédei value does not depend on the choice of the minimally ramified field, so that the Rédei symbol
`[a, b, c]` is well defined.

Write `L = ℚ(√a)`, `F = ℚ(√a, √b, √β)` and `F' = ℚ(√a, √c, √γ)` with `β, γ ∈ L`. For every prime
`p`, the product of the Hilbert symbols `(β, γ)_v` over the places `v ∣ p` of `L` is `1` exactly
when the contribution of `p` to `TauCeti.redeiValue F c + TauCeti.redeiValue F' b` vanishes
(`TauCeti.IsRedeiAdmissible.finprod_hilbertSymbol_eq_one_iff`), and likewise for the real places
(`TauCeti.IsRedeiAdmissible.prod_hilbertSymbol_unitAtRealPlace_eq_one_iff`). Grouping the finite
places of `L` by their residue characteristic, Hilbert's product formula
(`TauCeti.hilbertSymbol_productFormula`) shows that the sum of all contributions vanishes.

## Main results

* `TauCeti.IsRedeiAdmissible.redeiValue_eq_redeiValue`: **Rédei reciprocity**
  `[a, b, c] = [a, c, b]`.
* `TauCeti.IsRedeiAdmissible.redeiValue_eq_redeiValue_rotate`: the rotated form
  `[a, b, c] = [b, c, a]`.
* `TauCeti.IsRedeiAdmissible.redeiValue_eq_of_isMinRamified`: the Rédei value at `c` is the same
  for all fields minimally ramified for `(a, b)`.

## References

* P. Stevenhagen, *Rédei reciprocity, governing fields, and negative Pell*, Math. Proc.
  Cambridge Philos. Soc. 172 (2022), Theorem 1.1 (= Theorem 7.9) and Corollary 8.2;
  [arXiv:1806.06250](https://arxiv.org/abs/1806.06250).
-/

public section

open IntermediateField IsDedekindDomain NumberField

namespace TauCeti

namespace IsRedeiAdmissible

variable {a b c : ℤ} {F F' : Type*} [Field F] [Algebra ℚ F] [Field F'] [Algebra ℚ F']

/-- The contributions of the primes dividing `b c` to `f` at the primes dividing `c` and to `g` at
the primes dividing `b` add up to the sums of `f` over the primes dividing `c` and of `g` over the
primes dividing `b`. -/
private theorem sum_primeFactors_mul_ite {M : Type*} [AddCommMonoid M] {b c : ℤ} (hb : b ≠ 0)
    (hc : c ≠ 0) (f g : ℕ → M) :
    ∑ p ∈ (b * c).natAbs.primeFactors,
        ((if (p : ℤ) ∣ c then f p else 0) + if (p : ℤ) ∣ b then g p else 0) =
      (∑ p ∈ c.natAbs.primeFactors, f p) + ∑ p ∈ b.natAbs.primeFactors, g p := by
  classical
  have hmem {p : ℕ} (hp : p.Prime) {n : ℤ} (hn : n ≠ 0) :
      (p : ℤ) ∣ n ↔ p ∈ n.natAbs.primeFactors := by
    simp [Nat.mem_primeFactors, hp, Int.natCast_dvd, hn]
  have hfilter {n : ℤ} (hn : n ≠ 0) (hnS : n ∣ b * c) :
      {p ∈ (b * c).natAbs.primeFactors | ((p : ℕ) : ℤ) ∣ n} = n.natAbs.primeFactors := by
    ext p
    rw [Finset.mem_filter]
    refine ⟨fun ⟨hpS, hpn⟩ ↦ (hmem (Nat.prime_of_mem_primeFactors hpS) hn).mp hpn, fun hp ↦
      ⟨Nat.primeFactors_mono (Int.natAbs_dvd_natAbs.mpr hnS) (by simp [hb, hc]) hp,
        (hmem (Nat.prime_of_mem_primeFactors hp) hn).mpr hp⟩⟩
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    hfilter hc (dvd_mul_left c b), hfilter hb (dvd_mul_right b c)]

/-- **The product of the finite Hilbert symbols.** For `β = x + y √a` and `γ = x' + y' √a` in
`L = ℚ(√a)`, where `F` and `F'` are minimally ramified for `(a, b)` and `(a, c)` at `(x, y, z)` and
`(x', y', z')`, the product of the Hilbert symbols `(β, γ)_v` over all finite places `v` of `L` is
`-1` raised to the finite parts of `[a, b, c] + [a, c, b]`. -/
private theorem finprod_hilbertSymbol_eq (h : IsRedeiAdmissible a b c) {L : Type*} [Field L]
    [NumberField L] (hL : Module.finrank ℚ L = 2) {α : L} (hα : α ^ 2 = a) {x y z x' y' z' : ℚ}
    {β γ : Lˣ} (hβ : (β : L) = x + y * α) (hγ : (γ : L) = x' + y' * α)
    (hF : IsMinRamifiedOf a b x y z F) (hF' : IsMinRamifiedOf a c x' y' z' F') :
    (∏ᶠ v : HeightOneSpectrum (𝓞 L),
        hilbertSymbol (v.unitAtFinitePlace β) (v.unitAtFinitePlace γ)) =
      (-1 : ℤˣ) ^ ((∑ p ∈ c.natAbs.primeFactors, splitDefect F p) +
        ∑ p ∈ b.natAbs.primeFactors, splitDefect F' p) := by
  classical
  have hb0 := h.squarefree₂.ne_zero
  have hc0 := h.squarefree₃.ne_zero
  set s : HeightOneSpectrum (𝓞 L) → ℤˣ := fun v ↦
    hilbertSymbol (v.unitAtFinitePlace β) (v.unitAtFinitePlace γ)
  -- The contribution of a prime `p` to `[a, b, c] + [a, c, b]`.
  set d : ℕ → ZMod 2 := fun p ↦ (if (p : ℤ) ∣ c then splitDefect F p else 0) +
    if (p : ℤ) ∣ b then splitDefect F' p else 0
  -- Group the finite places by their residue characteristic. The product over the places above a
  -- prime `p` is `(-1) ^ d p`, by the local comparison.
  have hprime (p : ℕ) (hp : p.Prime) :
      (∏ᶠ v : {v : HeightOneSpectrum (𝓞 L) // ringChar (𝓞 L ⧸ v.asIdeal) = p}, s v) =
        (-1 : ℤˣ) ^ d p := by
    have : Fact p.Prime := ⟨hp⟩
    rw [finprod_subtype_eq_finprod_cond, eq_neg_one_uzpow_iff]
    simp_rw [Ideal.ringChar_quotient_eq_iff (HeightOneSpectrum.isPrime _).ne_top hp]
    exact h.finprod_hilbertSymbol_eq_one_iff p hL hα hβ hγ hF hF'
  -- Only the primes dividing `b c` contribute; residue characteristics are prime.
  have hsupp : (Function.mulSupport fun p : ℕ ↦
      ∏ᶠ v : {v : HeightOneSpectrum (𝓞 L) // ringChar (𝓞 L ⧸ v.asIdeal) = p}, s v) ⊆
        (b * c).natAbs.primeFactors := by
    intro p hp
    by_contra hpS
    apply hp
    by_cases hpp : p.Prime
    · have hbc : ¬p ∣ (b * c).natAbs := fun hdvd ↦ hpS <| by simp [hpp, hdvd, hb0, hc0]
      have hpb : ¬(p : ℤ) ∣ b := fun hpb ↦ hbc <| Int.natCast_dvd.mp (dvd_mul_of_dvd_left hpb c)
      have hpc : ¬(p : ℤ) ∣ c := fun hpc ↦ hbc <| Int.natCast_dvd.mp (dvd_mul_of_dvd_right hpc b)
      simp [hprime p hpp, d, hpb, hpc]
    · have : IsEmpty {v : HeightOneSpectrum (𝓞 L) // ringChar (𝓞 L ⧸ v.asIdeal) = p} := by
        refine ⟨fun ⟨v, hv⟩ ↦ hpp ?_⟩
        have : Finite (𝓞 L ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
        have : v.asIdeal.IsPrime := v.isPrime
        exact hv ▸ CharP.prime_ringChar _
      exact finprod_of_isEmpty _
  rw [← finprod_fiberwise (fun v ↦ ringChar (𝓞 L ⧸ v.asIdeal)) s
      (hasFiniteMulSupport_hilbertSymbol_unitAtFinitePlace β γ),
    finprod_eq_prod_of_mulSupport_subset _ hsupp,
    Finset.prod_congr rfl fun p hp ↦ hprime p (Nat.prime_of_mem_primeFactors hp),
    Finset.prod_uzpow_eq_uzpow_sum, sum_primeFactors_mul_ite hb0 hc0]

/-- **Rédei reciprocity at given points**, with the quadratic field `L = ℚ(√a)` given. -/
private theorem redeiValue_eq_redeiValue_of_isMinRamifiedOf (h : IsRedeiAdmissible a b c)
    {L : Type*} [Field L] [NumberField L] (hL : Module.finrank ℚ L = 2) {α : L} (hα : α ^ 2 = a)
    {x y z x' y' z' : ℚ} (hF : IsMinRamifiedOf a b x y z F)
    (hF' : IsMinRamifiedOf a c x' y' z' F') :
    redeiValue F c = redeiValue F' b := by
  have ha := h.not_isSquare_left
  have hα' : α ^ 2 = algebraMap ℚ L a := by simpa using hα
  have hβ0 : (x : L) + y * α ≠ 0 := by
    simpa using algebraMap_add_algebraMap_mul_ne_zero_of_sq_eq hα' ha
      (Int.cast_ne_zero.mpr h.squarefree₂.ne_zero) (hF.isConicFieldOf.z_ne_zero ha)
      (isConicFieldOf_iff.mp hF.isConicFieldOf).2.1
  have hγ0 : (x' : L) + y' * α ≠ 0 := by
    simpa using algebraMap_add_algebraMap_mul_ne_zero_of_sq_eq hα' ha
      (Int.cast_ne_zero.mpr h.squarefree₃.ne_zero) (hF'.isConicFieldOf.z_ne_zero ha)
      (isConicFieldOf_iff.mp hF'.isConicFieldOf).2.1
  have key := hilbertSymbol_productFormula (Units.mk0 _ hβ0) (Units.mk0 _ hγ0)
  rw [finprod_hilbertSymbol_eq h hL hα rfl rfl hF hF',
    (eq_neg_one_uzpow_iff _ (archDefect F c + archDefect F' b)).mpr
      (h.prod_hilbertSymbol_unitAtRealPlace_eq_one_iff hL hα rfl rfl hF.isConicFieldOf
        hF'.isConicFieldOf), ← uzpow_add, neg_one_uzpow_eq_one_iff] at key
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [redeiValue_def, redeiValue_def]
  linear_combination key - (∑ p ∈ b.natAbs.primeFactors, splitDefect F' p + archDefect F' b) * h2

/-- **Rédei reciprocity.** Let `(a, b, c)` be an admissible triple, and let `F` and `F'` be
minimally ramified for `(a, b)` and `(a, c)`. Then the Rédei value of `F` at `c` equals the Rédei
value of `F'` at `b`: `[a, b, c] = [a, c, b]`. -/
theorem redeiValue_eq_redeiValue (h : IsRedeiAdmissible a b c) (hF : IsMinRamified a b F)
    (hF' : IsMinRamified a c F') : redeiValue F c = redeiValue F' b := by
  obtain ⟨x, y, z, hF⟩ := isMinRamified_iff.mp hF
  obtain ⟨x', y', z', hF'⟩ := isMinRamified_iff.mp hF'
  obtain ⟨-, -, sa, -, -, hsa, -⟩ := isConicFieldOf_iff.mp hF.isConicFieldOf
  have : NumberField F := hF.isConicFieldOf.numberField
  have hL := IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hsa h.not_isSquare_left
  -- `hL` is stated for the module structure of the intermediate field `ℚ⟮sa⟯`, while the number
  -- field `ℚ⟮sa⟯` carries the module structure of its `ℚ`-algebra; `ℚ`-module structures are
  -- unique.
  exact h.redeiValue_eq_redeiValue_of_isMinRamifiedOf (L := ℚ⟮sa⟯)
    (by convert hL; exact Subsingleton.elim _ _) (α := AdjoinSimple.gen ℚ sa)
    (Subtype.ext (by simpa using hsa)) hF hF'

/-- **Rédei reciprocity, rotated.** Let `(a, b, c)` be an admissible triple, and let `F` and `F'` be
minimally ramified for `(a, b)` and `(b, c)`. Then the Rédei value of `F` at `c` equals the Rédei
value of `F'` at `a`: `[a, b, c] = [b, c, a]`. -/
theorem redeiValue_eq_redeiValue_rotate (h : IsRedeiAdmissible a b c) (hF : IsMinRamified a b F)
    (hF' : IsMinRamified b c F') : redeiValue F c = redeiValue F' a :=
  h.swap_left.redeiValue_eq_redeiValue
    ((isMinRamified_comm (Rat.isSquare_intCast_iff.not.mp h.not_isSquare_left)
      (Rat.isSquare_intCast_iff.not.mp h.swap_left.not_isSquare_left)).mp hF) hF'

/-- **The Rédei value does not depend on the minimally ramified field.** Let `(a, b, c)` be an
admissible triple, and let `F` and `F''` both be minimally ramified for `(a, b)`. Then the Rédei
values of `F` and `F''` at `c` agree. -/
theorem redeiValue_eq_of_isMinRamified {F'' : Type*} [Field F''] [Algebra ℚ F'']
    (h : IsRedeiAdmissible a b c) (hF : IsMinRamified a b F) (hF'' : IsMinRamified a b F'') :
    redeiValue F c = redeiValue F'' c := by
  obtain ⟨F', _, _, hF'⟩ := (h.squarefree₁.exists_isMinRamified_iff h.squarefree₃ h.ne_one₁
    h.ne_one₃).mpr h.conicSymbol_eq_one₁₃
  exact (h.redeiValue_eq_redeiValue hF hF').trans (h.redeiValue_eq_redeiValue hF'' hF').symm

end IsRedeiAdmissible

end TauCeti
