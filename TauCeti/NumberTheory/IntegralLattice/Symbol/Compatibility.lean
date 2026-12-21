/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import TauCeti.NumberTheory.IntegralLattice.Symbol.Genus
import TauCeti.LinearAlgebra.BilinearForm.JordanSplitting.Determinant
import TauCeti.LinearAlgebra.PerfectPairing.Basis
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.NumberTheory.Padics.Squares

/-!
# Rank and determinant compatibility of genus symbols

The `p`-adic symbols of an integral lattice `L` of rank `n` and determinant `d ≠ 0` are not
arbitrary: they satisfy the compatibilities of rank and determinant of Conway and Sloane. Write
`nᵢ` for the rank of the constituent of scale `p ^ i` and `εᵢ = ±1` for its sign. Then at every
prime `p`

* the ranks add up to the rank, `∑ nᵢ = n`;
* the scales multiply to the `p`-part of the determinant, `∑ i * nᵢ = v_p(d)`;
* the signs multiply to the sign of the part `d' = d / p ^ v_p(d)` of the determinant prime to `p`:
  `∏ εᵢ = (d' | p)` (the Legendre symbol) for odd `p`, and `∏ εᵢ = χ₈(d')` (the Jacobi symbol
  `(2 | d')`) for `p = 2`.

These conditions are recorded as the decidable predicates `TauCeti.OddPadicSymbol.IsCompatible`
and `TauCeti.TwoAdicSymbol.IsCompatible` on finite symbols, and
`TauCeti.IntegralLattice.oddPadicSymbol_isCompatible` and
`TauCeti.IntegralLattice.twoAdicSymbol_isCompatible` prove that the symbols of every lattice
satisfy them. They tie the local symbols to the global determinant, so that, for example, no
lattice of rank one and determinant `3` has the `3`-adic symbol `3^{-1}`
(`TauCeti.OddPadicSymbol.not_isCompatible_three_one_three`) or a `2`-adic symbol of sign `+`
(`TauCeti.TwoAdicSymbol.not_isCompatible_one_three`). Together with the oddity formula they are
the conditions for a family of local symbols to be the genus symbol of a lattice.

The proof reads the determinant off a Jordan splitting of the localization `L_p`
(`LinearMap.BilinForm.IsJordanSplitting.exists_det_toMatrix_eq`): it is `p ^ (∑ i * nᵢ)` times the
product of the unit determinants of the constituents, up to the square of a unit, and the sign of
each constituent is the value of the Legendre character, respectively of `χ₈`, at its unit
determinant.

## Main definitions

* `TauCeti.OddPadicSymbol.IsCompatible`: an odd-prime symbol is compatible with a rank and a
  determinant.
* `TauCeti.TwoAdicSymbol.IsCompatible`: a `2`-adic symbol is compatible with a rank and a
  determinant.

## Main results

* `TauCeti.IntegralLattice.oddPadicSymbol_isCompatible`: the `p`-adic symbol of a lattice of
  nonzero determinant at an odd prime is compatible with its rank and determinant.
* `TauCeti.IntegralLattice.twoAdicSymbol_isCompatible`: the `2`-adic symbol of any Jordan
  splitting of the dyadic localization of a lattice is compatible with its rank and determinant.

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 15, §7.
-/

public section

open Module

namespace TauCeti

namespace OddPadicSymbol

variable {S : OddPadicSymbol} {p : ℕ} [Fact p.Prime] {n : ℕ} {d : ℤ}

/-- **Compatibility of an odd-prime symbol with a rank and a determinant.** The symbol `S` at the
prime `p` is compatible with the rank `n` and the determinant `d` when its ranks `nᵢ` add up to
`n`, `p ^ e` divides `d` for `e = ∑ i * nᵢ`, and the product of its signs is the Legendre symbol
of `d / p ^ e`. As that product is `±1`, the quotient is then prime to `p`, so that `e` is the
`p`-adic valuation of `d` (`TauCeti.OddPadicSymbol.IsCompatible.padicValInt_eq`) and `d / p ^ e`
is the part of `d` prime to `p`. No symbol is compatible with the determinant `0`. -/
structure IsCompatible (S : OddPadicSymbol) (p : ℕ) [Fact p.Prime] (n : ℕ) (d : ℤ) : Prop where
  /-- The ranks of the constituents add up to the rank. -/
  degree_ranks : S.ranks.degree = n
  /-- The scales of the constituents divide the determinant. -/
  pow_dvd : (p : ℤ) ^ (∑ i ∈ S.ranks.support, i * S.ranks i) ∣ d
  /-- The product of the signs is the Legendre symbol of the rest of the determinant. -/
  prod_sign : ∏ i ∈ S.ranks.support, (if S.sign i then -1 else 1 : ℤ) =
    legendreSym p (d / (p : ℤ) ^ (∑ i ∈ S.ranks.support, i * S.ranks i))

/-- Compatibility as a conjunction of its three conditions. -/
theorem isCompatible_iff : S.IsCompatible p n d ↔
    S.ranks.degree = n ∧
      (p : ℤ) ^ (∑ i ∈ S.ranks.support, i * S.ranks i) ∣ d ∧
      ∏ i ∈ S.ranks.support, (if S.sign i then -1 else 1 : ℤ) =
        legendreSym p (d / (p : ℤ) ^ (∑ i ∈ S.ranks.support, i * S.ranks i)) :=
  ⟨fun h ↦ ⟨h.degree_ranks, h.pow_dvd, h.prod_sign⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Compatibility of a symbol with a rank and a determinant is decidable. -/
instance : Decidable (S.IsCompatible p n d) :=
  decidable_of_iff _ isCompatible_iff.symm

/-- For a compatible symbol, the constituents of scale `p ^ i` and rank `nᵢ` account for the
`p`-adic valuation of the determinant: `v_p(d) = ∑ i * nᵢ`. -/
theorem IsCompatible.padicValInt_eq (h : S.IsCompatible p n d) :
    padicValInt p d = ∑ i ∈ S.ranks.support, i * S.ranks i := by
  set e := ∑ i ∈ S.ranks.support, i * S.ranks i
  set m := d / (p : ℤ) ^ e
  -- The Legendre symbol of `m` is a product of signs, so it is nonzero and `p ∤ m`.
  have hm : ¬(p : ℤ) ∣ m := fun hdvd ↦ by
    have h0 : legendreSym p m = 0 :=
      (legendreSym.eq_zero_iff p m).mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd m p).mpr hdvd)
    exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦ by split_ifs <;> norm_num) (h.prod_sign.trans h0)
  have hd : d = (p : ℤ) ^ e * m := (Int.mul_ediv_cancel' h.pow_dvd).symm
  rw [← Nat.cast_inj (R := ℤ), ← Padic.valuation_intCast (p := p), hd, Int.cast_mul,
    Int.cast_pow, Int.cast_natCast, Padic.valuation_p_pow_mul_intCast e hm]

/-- **A sign forced by the determinant.** No symbol at `3` whose constituent of scale `3` has
sign `-1`, such as `3^{-1}`, is compatible with rank one and determinant `3`: the determinant
forces the symbol `3^{+1}`, of sign `(1 | 3) = +1`. -/
theorem not_isCompatible_three_one_three (hs : S.sign 1 = true) : ¬S.IsCompatible 3 1 3 := by
  intro h
  -- A symbol of rank one has a single constituent, which is the one of scale `3`.
  have hr : S.ranks ∈ Set.range fun a ↦ Finsupp.single a 1 := by
    rw [Finsupp.range_single_one]
    exact h.degree_ranks
  obtain ⟨a, ha⟩ := hr
  have h1 : S.ranks 1 ≠ 0 := fun h0 ↦ by simp [S.sign_eq_false_of_ranks_eq_zero 1 h0] at hs
  obtain rfl : a = 1 := by
    by_contra hne
    exact h1 (by rw [← ha, Finsupp.single_eq_of_ne' hne])
  have := h.prod_sign
  rw [← ha, Finsupp.support_single _ one_ne_zero, Finset.sum_singleton, Finset.prod_singleton, hs,
    Finsupp.single_eq_same] at this
  norm_num [legendreSym.at_one] at this

end OddPadicSymbol

namespace TwoAdicSymbol

variable {S : TwoAdicSymbol} {n : ℕ} {d : ℤ}

/-- **Compatibility of a `2`-adic symbol with a rank and a determinant.** The symbol `S` is
compatible with the rank `n` and the determinant `d` when its ranks `nᵢ` add up to `n`, `2 ^ e`
divides `d` for `e = ∑ i * nᵢ`, and the product of its signs is `χ₈` of `d / 2 ^ e`, that is the
Jacobi symbol `(2 | d / 2 ^ e)`. As that product is `±1`, the quotient is then odd, so that `e` is
the `2`-adic valuation of `d` (`TauCeti.TwoAdicSymbol.IsCompatible.padicValInt_eq`) and
`d / 2 ^ e` is the odd part of `d`. No symbol is compatible with the determinant `0`. -/
structure IsCompatible (S : TwoAdicSymbol) (n : ℕ) (d : ℤ) : Prop where
  /-- The ranks of the constituents add up to the rank. -/
  degree_ranks : S.ranks.degree = n
  /-- The scales of the constituents divide the determinant. -/
  pow_dvd : 2 ^ (∑ i ∈ S.ranks.support, i * S.ranks i) ∣ d
  /-- The product of the signs is `χ₈` of the rest of the determinant. -/
  prod_sign : ∏ i ∈ S.ranks.support, (if S.sign i then -1 else 1 : ℤ) =
    ZMod.χ₈ (d / 2 ^ (∑ i ∈ S.ranks.support, i * S.ranks i) : ℤ)

/-- Compatibility as a conjunction of its three conditions. -/
theorem isCompatible_iff : S.IsCompatible n d ↔
    S.ranks.degree = n ∧
      2 ^ (∑ i ∈ S.ranks.support, i * S.ranks i) ∣ d ∧
      ∏ i ∈ S.ranks.support, (if S.sign i then -1 else 1 : ℤ) =
        ZMod.χ₈ (d / 2 ^ (∑ i ∈ S.ranks.support, i * S.ranks i) : ℤ) :=
  ⟨fun h ↦ ⟨h.degree_ranks, h.pow_dvd, h.prod_sign⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Compatibility of a symbol with a rank and a determinant is decidable. -/
instance : Decidable (S.IsCompatible n d) :=
  decidable_of_iff _ isCompatible_iff.symm

/-- For a compatible symbol, the constituents of scale `2 ^ i` and rank `nᵢ` account for the
`2`-adic valuation of the determinant: `v₂(d) = ∑ i * nᵢ`. -/
theorem IsCompatible.padicValInt_eq (h : S.IsCompatible n d) :
    padicValInt 2 d = ∑ i ∈ S.ranks.support, i * S.ranks i := by
  set e := ∑ i ∈ S.ranks.support, i * S.ranks i
  set m := d / 2 ^ e
  -- `χ₈ m` is a product of signs, so it is nonzero and `m` is odd.
  have hm : ¬((2 : ℕ) : ℤ) ∣ m := fun ⟨k, hk⟩ ↦ by
    have h0 : ZMod.χ₈ (m : ZMod 8) = 0 := by
      rw [hk]
      push_cast
      generalize (k : ZMod 8) = x
      revert x
      decide
    exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦ by split_ifs <;> norm_num) (h.prod_sign.trans h0)
  have hd : d = ((2 : ℕ) : ℤ) ^ e * m := (Int.mul_ediv_cancel' h.pow_dvd).symm
  rw [← Nat.cast_inj (R := ℤ), ← Padic.valuation_intCast (p := 2), hd, Int.cast_mul,
    Int.cast_pow, Int.cast_natCast, Padic.valuation_p_pow_mul_intCast e hm]

/-- **A sign forced by the determinant.** No `2`-adic symbol whose unimodular constituent has
sign `+1` is compatible with rank one and determinant `3`: the determinant forces the single
unimodular constituent of rank one and sign `χ₈(3) = -1`. -/
theorem not_isCompatible_one_three (hs : S.sign 0 = false) : ¬S.IsCompatible 1 3 := by
  intro h
  -- A symbol of rank one has a single constituent, which is unimodular as `2 ∤ 3`.
  have hr : S.ranks ∈ Set.range fun a ↦ Finsupp.single a 1 := by
    rw [Finsupp.range_single_one]
    exact h.degree_ranks
  obtain ⟨a, ha⟩ := hr
  obtain rfl : a = 0 := by
    by_contra hne
    have h2 := h.pow_dvd
    rw [← ha, Finsupp.support_single _ one_ne_zero, Finset.sum_singleton,
      Finsupp.single_eq_same, mul_one] at h2
    exact absurd ((dvd_pow_self (2 : ℤ) hne).trans h2) (by decide)
  have := h.prod_sign
  rw [← ha, Finsupp.support_single _ one_ne_zero, Finset.sum_singleton, Finset.prod_singleton, hs,
    zero_mul, pow_zero, Int.ediv_one] at this
  revert this
  decide

end TwoAdicSymbol

namespace IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {p : ℕ} [Fact p.Prime]

/-- The determinant of a lattice read off a Jordan splitting of its localization at `p`: its
`p`-adic valuation is `∑ i * nᵢ`, and its part prime to `p` is, up to the square of a unit, the
product of the Gram determinants of the unimodular rescalings of the constituents. The uniformizer
`π` is any element equal to `p`, so that the dyadic splittings with respect to `2` are covered. -/
private theorem padicValInt_determinant_eq_and_exists {L : IntegralLattice V} {π : ℤ_[p]}
    (hπ : π = p) {N : ℕ → Submodule ℤ_[p] (L.LocalCarrier p)}
    (hN : (L.localIntegralForm p).IsJordanSplitting π N) {κ : ℕ → Type*}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (d : ∀ i, Basis (κ i) ℤ_[p] (N i)) :
    padicValInt p L.determinant = ∑ i ∈ hN.ranks.support, i * hN.ranks i ∧
      ∃ u : ℤ_[p]ˣ, ((L.determinant / (p : ℤ) ^ padicValInt p L.determinant : ℤ) : ℤ_[p]) =
        (u : ℤ_[p]) ^ 2 * ∏ i ∈ hN.ranks.support, ((hN.constituentForm i).toMatrix (d i)).det := by
  subst hπ
  obtain ⟨u, hu⟩ := hN.exists_det_toMatrix_eq d ((Module.finBasis ℤ L).baseChange ℤ_[p])
  rw [det_toMatrix_localIntegralForm, mul_assoc] at hu
  set v := ∑ i ∈ hN.ranks.support, i * hN.ranks i
  set w := ∏ i ∈ hN.ranks.support, ((hN.constituentForm i).toMatrix (d i)).det
  have hw : IsUnit w := IsUnit.prod_iff.mpr fun i _ ↦
    (d i).isUnit_det_of_isPerfPair (d i) _ (hN.isPerfPair_constituentForm i)
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  -- The valuation: `det L = p ^ v` times a unit of `ℤ_[p]`.
  have hval : padicValInt p L.determinant = v := by
    have hq : ((L.determinant : ℤ) : ℚ_[p]) =
        (p : ℚ_[p]) ^ (v : ℤ) * (((u ^ 2 * hw.unit : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) := by
      have h := congrArg ((↑) : ℤ_[p] → ℚ_[p]) hu
      rw [zpow_natCast, Units.val_mul, IsUnit.unit_spec, Units.val_pow_eq_pow_val]
      push_cast at h ⊢
      rw [h]
      ring
    have := Padic.valuation_eq_of_eq_zpow_mul hq
    rwa [Padic.valuation_intCast, Nat.cast_inj] at this
  refine ⟨hval, u, mul_left_cancel₀ (pow_ne_zero v hp0) ?_⟩
  -- The part prime to `p`: cancel `p ^ v` from `det L = p ^ v * (det L / p ^ v)`.
  have hdiv := congrArg (Int.cast : ℤ → ℤ_[p])
    (Int.mul_ediv_cancel' (padicValInt_dvd (p := p) L.determinant))
  rw [hval] at hdiv
  push_cast at hdiv
  rw [hval, hdiv, hu]
  ring

/-- **Rank and determinant compatibility at an odd prime.** At an odd prime `p`, the `p`-adic
symbol of an integral lattice of nonzero determinant is compatible with its rank and determinant:
its ranks add up to the rank, `∑ i * nᵢ = v_p(det L)`, and the product of its signs is the
Legendre symbol of the part of `det L` prime to `p`. -/
theorem oddPadicSymbol_isCompatible (L : IntegralLattice V) (hp : p ≠ 2)
    (hdet : L.determinant ≠ 0) :
    (L.oddPadicSymbol p).IsCompatible p (finrank ℤ L) L.determinant := by
  classical
  obtain ⟨N, hN⟩ :=
    L.exists_isJordanSplitting_localIntegralForm p (L.determinant_ne_zero_iff.mp hdet)
  have := hN.free
  have := hN.finite
  let d (i : ℕ) := Module.finBasis ℤ_[p] (N i)
  obtain ⟨hval, u, hu⟩ := padicValInt_determinant_eq_and_exists rfl hN d
  rw [oddPadicSymbol_eq hp hN]
  refine ⟨?_, ?_, ?_⟩
  · rw [LinearMap.BilinForm.IsJordanSplitting.oddPadicSymbol_ranks, hN.degree_ranks,
      Module.finrank_baseChange]
  · rw [LinearMap.BilinForm.IsJordanSplitting.oddPadicSymbol_ranks, ← hval]
    exact padicValInt_dvd _
  -- Evaluate the Legendre character of the residue field on both sides.
  rw [LinearMap.BilinForm.IsJordanSplitting.oddPadicSymbol_ranks, ← hval, legendreSym,
    ← map_intCast (PadicInt.toZMod (p := p)), hu]
  simp only [map_mul, map_pow, map_prod]
  rw [quadraticChar_sq_one ((u.isUnit.map PadicInt.toZMod).ne_zero), one_mul]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hδ : IsUnit ((hN.constituentForm i).toMatrix (d i)).det :=
    (d i).isUnit_det_of_isPerfPair (d i) _ (hN.isPerfPair_constituentForm i)
  -- The sign is `-1` exactly when the unit determinant is not a square modulo `p`.
  have hsq : hN.IsSquareUnitDet i ↔
      IsSquare (PadicInt.toZMod ((hN.constituentForm i).toMatrix (d i)).det) :=
    (hN.isSquareUnitDet_iff (mem_nonZeroDivisors_of_ne_zero PadicInt.irreducible_p.ne_zero)
      (hN.pow_smul_constituentForm i) (d i)).trans (PadicInt.isSquare_iff_isSquare_toZMod hp hδ)
  by_cases hi : hN.IsSquareUnitDet i
  · rw [(quadraticChar_one_iff_isSquare (hδ.map PadicInt.toZMod).ne_zero).mpr (hsq.mp hi)]
    simp [hi]
  · rw [quadraticChar_neg_one_iff_not_isSquare.mpr (hsq.not.mp hi)]
    simp [hi]

/-- **Rank and determinant compatibility at `2`.** For any Jordan splitting of the dyadic
localization of an integral lattice, the `2`-adic symbol of the splitting is compatible with the
rank and determinant of the lattice: its ranks add up to the rank, `∑ i * nᵢ = v₂(det L)`, and
the product of its signs is `χ₈` of the odd part of `det L`. -/
theorem twoAdicSymbol_isCompatible {L : IntegralLattice V}
    {N : ℕ → Submodule ℤ_[2] (L.LocalCarrier 2)}
    (hN : (L.localIntegralForm 2).IsJordanSplitting 2 N) :
    (hN.twoAdicSymbol (L.isSymm_localIntegralForm 2)).IsCompatible (finrank ℤ L)
      L.determinant := by
  classical
  have := hN.free
  have := hN.finite
  let d (i : ℕ) := Module.finBasis ℤ_[2] (N i)
  obtain ⟨hval, u, hu⟩ := padicValInt_determinant_eq_and_exists Nat.cast_ofNat.symm hN d
  have hranks : (hN.twoAdicSymbol (L.isSymm_localIntegralForm 2)).ranks = hN.ranks := by
    rw [LinearMap.BilinForm.IsJordanSplitting.twoAdicSymbol_toDyadicJordanProfile,
      LinearMap.BilinForm.IsJordanSplitting.dyadicJordanProfile_ranks]
  refine ⟨?_, ?_, ?_⟩
  · rw [hranks, hN.degree_ranks, Module.finrank_baseChange]
  · rw [hranks, ← hval]
    exact padicValInt_dvd (p := 2) _
  -- Evaluate `χ₈` of the residue modulo `8` on both sides; `ZMod (2 ^ 3)` is `ZMod 8`, the
  -- codomain of `PadicInt.toZModPow 3`.
  push_cast at hu
  have h8 : ((L.determinant / 2 ^ padicValInt 2 L.determinant : ℤ) : ZMod 8) =
      PadicInt.toZModPow 3 ((L.determinant / 2 ^ padicValInt 2 L.determinant : ℤ) : ℤ_[2]) :=
    (map_intCast _ _).symm
  rw [hranks, ← hval, h8, hu]
  simp only [map_mul, map_pow, map_prod]
  have hu8 := PadicInt.isUnit_iff_toZModPow_three_mul_self.mp u.isUnit
  rw [(by decide : ∀ x : ZMod (2 ^ 3), x * x = 1 → ZMod.χ₈ x ^ 2 = 1) _ hu8, one_mul]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  -- The sign of a constituent is `χ₈` of its unit determinant.
  rw [← hN.constituentSign_eq (hN.pow_smul_constituentForm i) (d i)]
  rcases hN.constituentSign_eq_one_or_neg_one i with h1 | h1 <;> simp [h1]

end IntegralLattice

end TauCeti
