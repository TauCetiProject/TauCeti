/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import TauCeti.NumberTheory.IntegralLattice.Dyadic.Symbol.Oddity
public import TauCeti.NumberTheory.IntegralLattice.Dyadic.Symbol.WellFormed
public import TauCeti.NumberTheory.IntegralLattice.Symbol.Determinant
import TauCeti.NumberTheory.IntegralLattice.Dyadic.Oddity
import TauCeti.NumberTheory.IntegralLattice.Symbol.OddityFormula
import TauCeti.NumberTheory.Padics.PadicVal.Int

/-!
# Genus symbols and their well-formedness

A **genus symbol** (Conway–Sloane, SPLAG Chapter 15, §7) records the signature `(n₊, n₋)` of a
nondegenerate lattice, a `2`-adic symbol, and a `p`-adic symbol at each odd prime `p` of a finite
set: `TauCeti.GenusSymbol`. It determines the rank `n₊ + n₋` and the determinant
`(-1) ^ n₋ · 2 ^ v₂ · ∏ p ^ v_p`, where `v_p = ∑ i, i · nᵢ` is read off the ranks `nᵢ` of the
constituents of scale `p ^ i` (`TauCeti.GenusSymbol.determinant`).

The symbol of a lattice satisfies the following conditions, which make up
`TauCeti.GenusSymbol.IsWellFormed`:

* the odd primes of the symbol are primes dividing the determinant, each with a constituent of
  positive scale;
* the ranks of the constituents at each prime add up to the rank;
* the `2`-adic symbol is well formed (`TauCeti.TwoAdicSymbol.IsWellFormed`);
* the **sign products**: with `d'` the unit part of the determinant at `p`, the signs of the
  `p`-adic symbol multiply up to the Jacobi symbol `(d' | p)` at an odd prime and to `χ₈(d')` at
  `2`;
* the **oddity formula**: `n₊ - n₋ + ∑_{p odd} e_p ≡ t (mod 8)`, where `e_p` is the `p`-excess and
  `t` the total oddity of the `2`-adic symbol.

These conditions quantify over the finitely many primes and constituents of the symbol
(`TauCeti.GenusSymbol.isWellFormed_iff`), and `DecidablePred TauCeti.GenusSymbol.IsWellFormed` is
an instance. The instance is noncomputable, since the determinant goes through `Finsupp.weight`;
concrete symbols are checked by rewriting with `TauCeti.GenusSymbol.isWellFormed_iff` first.

For an integral lattice `L` and a Jordan splitting `N` of its dyadic localization, the genus symbol
`TauCeti.IntegralLattice.genusSymbol L hN` has the signature of `L`, the `2`-adic symbol of `N`, and
the `p`-adic symbols of `L` at the odd primes dividing its determinant. Its determinant is that of
`L` (`TauCeti.IntegralLattice.determinant_genusSymbol`), it is well formed
(`TauCeti.IntegralLattice.isWellFormed_genusSymbol`), and it determines the genus: two lattices lie
in one genus exactly when their genus symbols have the same signature and odd-prime symbols and
`2`-adic symbols related by oddity fusion and sign walking
(`TauCeti.IntegralLattice.sameGenus_iff_genusSymbol_oddPadic_eq_and_eqvGen_move`).

The lattice `⟨3⟩` has the genus symbol `1_3^{-1} 3^{+1}` of signature `(1, 0)`. The symbol
`1_5^{-1} 3^{+1}` has the same determinant and the signs it forces, but violates the oddity
formula, `1 + 2 ≢ 5`; the symbol `1_7^{+1} 3^{-1}` satisfies the oddity formula, `1 + 6 ≡ 7`, but
has the opposite signs at both primes. Neither is the symbol of a lattice.

## Main definitions

* `TauCeti.GenusSymbol`: a genus symbol.
* `TauCeti.GenusSymbol.determinant`: its determinant.
* `TauCeti.GenusSymbol.IsWellFormed`: its well-formedness conditions.
* `TauCeti.IntegralLattice.genusSymbol`: the genus symbol of a lattice.

## Main results

* `TauCeti.IntegralLattice.isWellFormed_genusSymbol`: the genus symbol of a lattice is well
  formed.
* `TauCeti.IntegralLattice.sameGenus_iff_genusSymbol_oddPadic_eq_and_eqvGen_move`: the genus
  symbol determines the genus.

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 15, §7.
-/

public section

open Module ZMod

namespace TauCeti

/-- **A Conway–Sloane genus symbol**: the signature `(n₊, n₋)`, a `2`-adic symbol, and finitely
many `p`-adic symbols, indexed by the odd primes `p` dividing the determinant. The data are
arbitrary; the symbol of every lattice satisfies `TauCeti.GenusSymbol.IsWellFormed`
(`TauCeti.IntegralLattice.isWellFormed_genusSymbol`). -/
@[ext]
structure GenusSymbol where
  /-- The positive index of inertia `n₊`. -/
  sigPos : ℕ
  /-- The negative index of inertia `n₋`. -/
  sigNeg : ℕ
  /-- The `2`-adic symbol. -/
  twoAdic : TwoAdicSymbol
  /-- The `p`-adic symbols at the odd primes `p` dividing the determinant. -/
  oddPadic : ℕ →₀ OddPadicSymbol

namespace GenusSymbol

/-- The rank `n₊ + n₋` of a genus symbol. -/
def rank (S : GenusSymbol) : ℕ :=
  S.sigPos + S.sigNeg

/-- Unfolding the rank of a genus symbol. -/
theorem rank_def (S : GenusSymbol) : S.rank = S.sigPos + S.sigNeg :=
  (rfl)

/-- The determinant of a genus symbol, `(-1) ^ n₋ · 2 ^ v₂ · ∏ p ^ v_p`, where the exponent
`v_p = ∑ i, i · nᵢ` at a prime `p` is the weight of the ranks `nᵢ` of the `p`-adic symbol. -/
noncomputable def determinant (S : GenusSymbol) : ℤ :=
  (-1) ^ S.sigNeg * 2 ^ S.twoAdic.ranks.weight id *
    ∏ p ∈ S.oddPadic.support, (p : ℤ) ^ (S.oddPadic p).ranks.weight id

/-- Unfolding the determinant of a genus symbol. -/
theorem determinant_def (S : GenusSymbol) :
    S.determinant = (-1) ^ S.sigNeg * 2 ^ S.twoAdic.ranks.weight id *
      ∏ p ∈ S.oddPadic.support, (p : ℤ) ^ (S.oddPadic p).ranks.weight id :=
  (rfl)

/-- **Well-formed genus symbol.** The compatibilities of a genus symbol `S` of Conway–Sloane:
its odd primes are odd primes dividing the determinant; the ranks at every prime add up to the
rank; the `2`-adic symbol is well formed; the signs at each prime multiply up to the sign forced
by the unit part of the determinant; and the oddity formula holds. The genus symbol of a lattice
is well formed (`TauCeti.IntegralLattice.isWellFormed_genusSymbol`). -/
structure IsWellFormed (S : GenusSymbol) : Prop where
  /-- The odd primes of the symbol are prime. -/
  prime : ∀ p ∈ S.oddPadic.support, p.Prime
  /-- The odd primes of the symbol are odd. -/
  ne_two : ∀ p ∈ S.oddPadic.support, p ≠ 2
  /-- Each odd prime of the symbol divides the determinant. -/
  weight_ne_zero : ∀ p ∈ S.oddPadic.support, (S.oddPadic p).ranks.weight id ≠ 0
  /-- The ranks of the `2`-adic symbol add up to the rank. -/
  degree_twoAdic_ranks : S.twoAdic.ranks.degree = S.rank
  /-- The ranks of each `p`-adic symbol add up to the rank. -/
  degree_oddPadic_ranks : ∀ p ∈ S.oddPadic.support, (S.oddPadic p).ranks.degree = S.rank
  /-- The `2`-adic symbol is well formed. -/
  isWellFormed_twoAdic : S.twoAdic.IsWellFormed
  /-- The signs of the `2`-adic symbol multiply up to `χ₈` of the unit part of the
  determinant. -/
  χ₈_eq_prod_sign : χ₈ ((S.determinant / 2 ^ S.twoAdic.ranks.weight id : ℤ) : ZMod 8) =
    ∏ i ∈ S.twoAdic.ranks.support, if S.twoAdic.sign i then -1 else 1
  /-- The signs of each `p`-adic symbol multiply up to the Legendre symbol of the unit part of
  the determinant at `p`. -/
  jacobiSym_eq_prod_sign : ∀ p ∈ S.oddPadic.support,
    jacobiSym (S.determinant / (p : ℤ) ^ (S.oddPadic p).ranks.weight id) p =
      ∏ i ∈ (S.oddPadic p).ranks.support, if (S.oddPadic p).sign i then -1 else 1
  /-- **The oddity formula.** -/
  totalOddity_eq : S.twoAdic.totalOddity =
    (S.sigPos : ZMod 8) - S.sigNeg + ∑ p ∈ S.oddPadic.support, (S.oddPadic p).excess p

/-- Well-formedness as a conjunction of finitely many checks. -/
theorem isWellFormed_iff (S : GenusSymbol) :
    S.IsWellFormed ↔
      (∀ p ∈ S.oddPadic.support, p.Prime) ∧ (∀ p ∈ S.oddPadic.support, p ≠ 2) ∧
      (∀ p ∈ S.oddPadic.support, (S.oddPadic p).ranks.weight id ≠ 0) ∧
      S.twoAdic.ranks.degree = S.rank ∧
      (∀ p ∈ S.oddPadic.support, (S.oddPadic p).ranks.degree = S.rank) ∧
      S.twoAdic.IsWellFormed ∧
      χ₈ ((S.determinant / 2 ^ S.twoAdic.ranks.weight id : ℤ) : ZMod 8) =
        ∏ i ∈ S.twoAdic.ranks.support, (if S.twoAdic.sign i then -1 else 1) ∧
      (∀ p ∈ S.oddPadic.support,
        jacobiSym (S.determinant / (p : ℤ) ^ (S.oddPadic p).ranks.weight id) p =
          ∏ i ∈ (S.oddPadic p).ranks.support, if (S.oddPadic p).sign i then -1 else 1) ∧
      S.twoAdic.totalOddity =
        (S.sigPos : ZMod 8) - S.sigNeg + ∑ p ∈ S.oddPadic.support, (S.oddPadic p).excess p :=
  ⟨fun h ↦ ⟨h.prime, h.ne_two, h.weight_ne_zero, h.degree_twoAdic_ranks, h.degree_oddPadic_ranks,
      h.isWellFormed_twoAdic, h.χ₈_eq_prod_sign, h.jacobiSym_eq_prod_sign, h.totalOddity_eq⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩⟩

/-- Well-formedness of a genus symbol is decidable: it is the finite list of checks of
`TauCeti.GenusSymbol.isWellFormed_iff`. The instance is noncomputable, since the determinant goes
through `Finsupp.weight`; concrete symbols are checked by rewriting with
`TauCeti.GenusSymbol.isWellFormed_iff` first. -/
noncomputable instance : DecidablePred IsWellFormed :=
  fun S ↦ decidable_of_iff _ (isWellFormed_iff S).symm

end GenusSymbol

namespace IntegralLattice

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- **The genus symbol of a lattice**, with respect to a Jordan splitting `N` of its dyadic
localization: the signature of `L`, the `2`-adic symbol of `N`, and the `p`-adic symbols of `L` at
the odd primes `p` dividing its determinant. The `2`-adic symbol depends on `N`, but only up to
oddity fusion and sign walking (`LinearMap.BilinForm.IsJordanSplitting.equivalent_iff_eqvGen_move`).
-/
noncomputable def genusSymbol (L : IntegralLattice V) {N : ℕ → Submodule ℤ_[2] (L.LocalCarrier 2)}
    (hN : (L.localIntegralForm 2).IsJordanSplitting 2 N) : GenusSymbol where
  sigPos := L.sigPos
  sigNeg := L.sigNeg
  twoAdic := hN.twoAdicSymbol (L.isSymm_localIntegralForm 2)
  oddPadic := Finsupp.indicator (L.determinant.natAbs.primeFactors.erase 2) fun p hp ↦
    haveI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)⟩
    L.oddPadicSymbol p

variable {L : IntegralLattice V} {N : ℕ → Submodule ℤ_[2] (L.LocalCarrier 2)}
  (hN : (L.localIntegralForm 2).IsJordanSplitting 2 N)

/-- The genus symbol of a lattice has its positive index of inertia. -/
@[simp]
theorem genusSymbol_sigPos : (L.genusSymbol hN).sigPos = L.sigPos :=
  (rfl)

/-- The genus symbol of a lattice has its negative index of inertia. -/
@[simp]
theorem genusSymbol_sigNeg : (L.genusSymbol hN).sigNeg = L.sigNeg :=
  (rfl)

/-- The `2`-adic part of the genus symbol is the symbol of the Jordan splitting. -/
@[simp]
theorem genusSymbol_twoAdic :
    (L.genusSymbol hN).twoAdic = hN.twoAdicSymbol (L.isSymm_localIntegralForm 2) :=
  (rfl)

/-- At an odd prime dividing the determinant, the genus symbol has the `p`-adic symbol of the
lattice. -/
theorem genusSymbol_oddPadic_of_mem {p : ℕ} [Fact p.Prime]
    (hp : p ∈ L.determinant.natAbs.primeFactors.erase 2) :
    (L.genusSymbol hN).oddPadic p = L.oddPadicSymbol p :=
  Finsupp.indicator_of_mem hp _

/-- At `2`, and at a prime not dividing the determinant, the odd part of the genus symbol is
empty. -/
theorem genusSymbol_oddPadic_of_notMem {p : ℕ}
    (hp : p ∉ L.determinant.natAbs.primeFactors.erase 2) :
    (L.genusSymbol hN).oddPadic p = 0 :=
  Finsupp.indicator_of_notMem hp _

/-- The odd primes of the genus symbol of a lattice are the odd primes dividing its
determinant. -/
@[simp]
theorem support_genusSymbol_oddPadic :
    (L.genusSymbol hN).oddPadic.support = L.determinant.natAbs.primeFactors.erase 2 := by
  ext p
  rw [Finsupp.mem_support_iff]
  refine ⟨fun h ↦ by_contra fun hp ↦ h (genusSymbol_oddPadic_of_notMem hN hp), fun hp h0 ↦ ?_⟩
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)⟩
  rw [genusSymbol_oddPadic_of_mem hN hp] at h0
  -- The `p`-adic symbol has weight `v_p(det L) > 0`, so it is not the empty symbol.
  have hv := L.padicValInt_determinant_eq_weight_oddPadicSymbol_ranks (p := p)
  rw [h0, OddPadicSymbol.ranks_zero, map_zero] at hv
  exact padicValInt_ne_zero_of_mem_primeFactors (Finset.mem_of_mem_erase hp) hv

/-- **The determinant of the genus symbol is the determinant of the lattice.** -/
@[simp]
theorem determinant_genusSymbol : (L.genusSymbol hN).determinant = L.determinant := by
  have hdet := determinant_ne_zero_of_isJordanSplitting hN two_ne_zero
  have hodd : ∀ p ∈ L.determinant.natAbs.primeFactors.erase 2,
      ((p : ℤ) ^ ((L.genusSymbol hN).oddPadic p).ranks.weight id) =
        (p : ℤ) ^ padicValInt p L.determinant := fun p hp ↦ by
    have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)⟩
    rw [genusSymbol_oddPadic_of_mem hN hp, padicValInt_determinant_eq_weight_oddPadicSymbol_ranks]
  rw [GenusSymbol.determinant_def, support_genusSymbol_oddPadic, Finset.prod_congr rfl hodd,
    genusSymbol_sigNeg, genusSymbol_twoAdic,
    ← padicValInt_two_determinant_eq_weight_twoAdicSymbol_ranks hN, mul_assoc]
  -- Split `|det L| = 2 ^ v₂ · ∏_{p odd} p ^ v_p` off `det L = (-1) ^ n₋ · |det L|`.
  have h := congrArg (Nat.cast : ℕ → ℤ) (pow_padicValInt_mul_prod_primeFactors_erase
    Nat.prime_two hdet)
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod, Nat.cast_ofNat] at h
  rw [h]
  conv_rhs => rw [L.determinant_eq_neg_one_pow_sigNeg_mul_discriminant, discriminant_def]

/-- The rank of the genus symbol of a lattice is the rank of the lattice. -/
@[simp]
theorem rank_genusSymbol : (L.genusSymbol hN).rank = finrank ℤ L := by
  rw [GenusSymbol.rank_def, genusSymbol_sigPos, genusSymbol_sigNeg, L.finrank_carrier,
    ← L.signature_sum_eq_finrank, L.sigNull_eq_zero_iff_determinant_ne_zero.mpr
      (determinant_ne_zero_of_isJordanSplitting hN two_ne_zero), add_zero]

/-- **The oddity formula for the genus symbol of a lattice**, summed over the odd primes dividing
the determinant. -/
private theorem totalOddity_genusSymbol :
    (L.genusSymbol hN).twoAdic.totalOddity = (L.sigPos : ZMod 8) - L.sigNeg +
      ∑ p ∈ L.determinant.natAbs.primeFactors.erase 2,
        ((L.genusSymbol hN).oddPadic p).excess p := by
  have hdet := determinant_ne_zero_of_isJordanSplitting hN two_ne_zero
  have hinj : Set.InjOn ((↑) : Nat.Primes → ℕ)
      (((↑) : Nat.Primes → ℕ) ⁻¹' (L.determinant.natAbs.primeFactors.erase 2 : Set ℕ)) :=
    Nat.Primes.coe_nat_injective.injOn
  rw [genusSymbol_twoAdic, ← twoAdicOddity_eq hN,
    twoAdicOddity_eq_sigPos_sub_sigNeg_add_sum_oddPadicExcess hdet (S := Finset.preimage _ (↑) hinj)
      (fun p hp ↦ Finset.ne_of_mem_erase (Finset.mem_preimage.mp hp)) fun p hp2 hpd ↦
        Finset.mem_preimage.mpr (Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr
          ⟨p.property, Int.natCast_dvd.mp hpd, Int.natAbs_ne_zero.mpr hdet⟩⟩)]
  congr 1
  rw [← Finset.sum_preimage _ _ hinj _ fun p hp hrange ↦ (hrange
    ⟨⟨p, Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)⟩, rfl⟩).elim]
  exact Finset.sum_congr rfl fun p hp ↦ by
    rw [oddPadicExcess_def, genusSymbol_oddPadic_of_mem hN (Finset.mem_preimage.mp hp)]

/-- **The genus symbol of a lattice is well formed**: it satisfies the rank and determinant
compatibilities, the local conditions at `2`, the sign product conditions at every prime and the
oddity formula. -/
theorem isWellFormed_genusSymbol : (L.genusSymbol hN).IsWellFormed := by
  have hdet := determinant_ne_zero_of_isJordanSplitting hN two_ne_zero
  have hfact {p : ℕ} (hp : p ∈ L.determinant.natAbs.primeFactors.erase 2) : Fact p.Prime :=
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)⟩
  rw [GenusSymbol.isWellFormed_iff, support_genusSymbol_oddPadic]
  refine ⟨fun p hp ↦ (hfact hp).out, fun p hp ↦ Finset.ne_of_mem_erase hp, fun p hp ↦ ?_, ?_,
    fun p hp ↦ ?_, hN.isWellFormed_twoAdicSymbol _, ?_, fun p hp ↦ ?_, ?_⟩
  · have := hfact hp
    rw [genusSymbol_oddPadic_of_mem hN hp,
      ← padicValInt_determinant_eq_weight_oddPadicSymbol_ranks]
    exact padicValInt_ne_zero_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
  · rw [rank_genusSymbol, genusSymbol_twoAdic, degree_twoAdicSymbol_ranks_eq_finrank]
  · have := hfact hp
    rw [rank_genusSymbol, genusSymbol_oddPadic_of_mem hN hp,
      degree_oddPadicSymbol_ranks_eq_finrank hdet]
  · rw [determinant_genusSymbol, genusSymbol_twoAdic,
      ← padicValInt_two_determinant_eq_weight_twoAdicSymbol_ranks hN]
    exact χ₈_determinant_div_eq_prod_twoAdicSymbol_sign hN
  · have := hfact hp
    rw [determinant_genusSymbol, genusSymbol_oddPadic_of_mem hN hp,
      ← padicValInt_determinant_eq_weight_oddPadicSymbol_ranks,
      ← jacobiSym.legendreSym.to_jacobiSym]
    exact legendreSym_determinant_div_eq_prod_oddPadicSymbol_sign (Finset.ne_of_mem_erase hp)
      hdet
  · exact totalOddity_genusSymbol hN

/-- **The genus symbol determines the genus.** Two integral lattices, with Jordan splittings `N`
and `N'` of their dyadic localizations, lie in one genus exactly when their genus symbols have the
same signature and the same `p`-adic symbols at the odd primes, and their `2`-adic symbols are
related by oddity fusion and sign walking. -/
theorem sameGenus_iff_genusSymbol_oddPadic_eq_and_eqvGen_move {M : IntegralLattice W}
    {N' : ℕ → Submodule ℤ_[2] (M.LocalCarrier 2)}
    (hN' : (M.localIntegralForm 2).IsJordanSplitting 2 N') :
    L.SameGenus M ↔ (L.genusSymbol hN).sigPos = (M.genusSymbol hN').sigPos ∧
      (L.genusSymbol hN).sigNeg = (M.genusSymbol hN').sigNeg ∧
      (L.genusSymbol hN).oddPadic = (M.genusSymbol hN').oddPadic ∧
      Relation.EqvGen TwoAdicSymbol.Move (L.genusSymbol hN).twoAdic
        (M.genusSymbol hN').twoAdic := by
  have hL := determinant_ne_zero_of_isJordanSplitting hN two_ne_zero
  have hM := determinant_ne_zero_of_isJordanSplitting hN' two_ne_zero
  -- Equal determinants make both odd parts live on the same primes.
  have hodd (hdet : L.determinant = M.determinant) :
      (L.genusSymbol hN).oddPadic = (M.genusSymbol hN').oddPadic ↔
        ∀ (p : ℕ) [Fact p.Prime], p ∈ L.determinant.natAbs.primeFactors → p ≠ 2 →
          L.oddPadicSymbol p = M.oddPadicSymbol p := by
    refine ⟨fun h p _ hp hp2 ↦ ?_, fun h ↦ Finsupp.ext fun p ↦ ?_⟩
    · have hpe : p ∈ L.determinant.natAbs.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨hp2, hp⟩
      rw [← genusSymbol_oddPadic_of_mem hN hpe, h,
        genusSymbol_oddPadic_of_mem hN' (hdet ▸ hpe)]
    · by_cases hpe : p ∈ L.determinant.natAbs.primeFactors.erase 2
      · have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hpe)⟩
        rw [genusSymbol_oddPadic_of_mem hN hpe, genusSymbol_oddPadic_of_mem hN' (hdet ▸ hpe)]
        exact h p (Finset.mem_of_mem_erase hpe) (Finset.ne_of_mem_erase hpe)
      · rw [genusSymbol_oddPadic_of_notMem hN hpe,
          genusSymbol_oddPadic_of_notMem hN' (hdet ▸ hpe)]
  constructor
  · intro h
    have hdet := h.determinant_eq
    obtain ⟨-, hp, h2⟩ :=
      (sameGenus_iff_oddPadicSymbol_eq_and_eqvGen_move hdet hL hN hN').mp h
    exact ⟨h.sigPos_eq, h.sigNeg_eq, (hodd hdet).mpr hp, h2⟩
  · rintro ⟨hpos, hneg, hp, h2⟩
    -- The genus symbols have the same determinant, since moves preserve the ranks.
    have hdet : L.determinant = M.determinant := by
      rw [← determinant_genusSymbol hN, ← determinant_genusSymbol hN', GenusSymbol.determinant_def,
        GenusSymbol.determinant_def, hneg, hp,
        congrArg DyadicJordanProfile.ranks (TwoAdicSymbol.eqvGen_move_iff.mp h2).1]
    refine (sameGenus_iff_oddPadicSymbol_eq_and_eqvGen_move hdet hL hN hN').mpr
      ⟨?_, (hodd hdet).mp hp, h2⟩
    simp only [genusSymbol_sigPos, genusSymbol_sigNeg] at hpos hneg
    exact Prod.ext hpos (Prod.ext ((L.sigNull_eq_zero_iff_determinant_ne_zero.mpr hL).trans
      (M.sigNull_eq_zero_iff_determinant_ne_zero.mpr hM).symm) hneg)

end IntegralLattice

end TauCeti
