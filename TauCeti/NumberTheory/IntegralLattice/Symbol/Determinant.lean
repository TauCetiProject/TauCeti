/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.IntegralLattice.Symbol.Genus
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.LinearAlgebra.BilinearForm.JordanSplitting.UnitDet
import TauCeti.NumberTheory.Padics.PadicInt.Multiplicity
import TauCeti.NumberTheory.Padics.Squares

/-!
# The determinant and rank compatibilities of the genus symbol

Let `L` be an integral lattice of rank `n` with determinant `d ≠ 0`, and let `p` be a prime. A
Jordan splitting `L_p = ⊕ᵢ Lᵢ` of the localization of `L` at `p`, with `Lᵢ = p ^ i • Cᵢ` of rank
`nᵢ` and `Cᵢ` unimodular, has Gram determinant `d = u² · p ^ (∑ i, i nᵢ) · ∏ᵢ det Cᵢ` for a
`p`-adic unit `u` (`LinearMap.BilinForm.IsJordanSplitting.exists_det_toMatrix_eq_unit_sq_mul`).
Read on the Conway–Sloane `p`-adic symbol of `L`, this gives the conditions that tie each
`p`-adic symbol to the rank and the determinant of `L` (Conway–Sloane, SPLAG Chapter 15, §7):

* the ranks of the constituents add up to `n`;
* the constituents of scale `q = p ^ i` and rank `nᵢ` multiply up to the `p`-part of `d`:
  `∑ i, i nᵢ = v_p(d)`;
* the signs multiply up to the sign forced by the unit part `d' = d / p ^ v_p(d)`: at an odd
  prime the sign of `Lᵢ` is the Legendre symbol of `det Cᵢ`, and the product of the signs is the
  Legendre symbol `(d' | p)`; at `p = 2` the sign of `Lᵢ` is `χ₈(det Cᵢ)`, and the product of the
  signs is `χ₈(d')`, for every Jordan splitting, although the `2`-adic symbol depends on the
  splitting.

So the determinant fixes the product of the signs at every prime. For example the lattice `⟨3⟩` has
`d' = 1` at `3` and `d' = 3` at `2`, so its `3`-adic sign is `+` and its `2`-adic sign is
`χ₈(3) = −`: its symbols are `3^{+1}` and `1_3^{−1}`, and a symbol `1_7^{+1} 3^{−1}`, with both
signs reversed, belongs to no lattice of determinant `3`.

## Main results

* `TauCeti.IntegralLattice.sum_oddPadicSymbol_ranks_eq_finrank`,
  `TauCeti.IntegralLattice.sum_twoAdicSymbol_ranks_eq_finrank`: the ranks of a `p`-adic symbol add
  up to the rank of the lattice.
* `TauCeti.IntegralLattice.padicValInt_determinant_eq_sum_oddPadicSymbol_ranks`,
  `TauCeti.IntegralLattice.padicValInt_two_determinant_eq_sum_twoAdicSymbol_ranks`: the
  valuation of the determinant is `∑ i, i nᵢ`.
* `TauCeti.IntegralLattice.legendreSym_determinant_div_eq_prod_oddPadicSymbol_sign`: at an odd
  prime, the product of the signs is the Legendre symbol of the unit part of the determinant.
* `TauCeti.IntegralLattice.χ₈_determinant_div_eq_prod_twoAdicSymbol_sign`: at `2`, the product of
  the signs of the symbol of any Jordan splitting is `χ₈` of the unit part of the determinant.

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 15, §7.
* O. T. O'Meara, *Introduction to Quadratic Forms*, 92:1 and §93.
-/

public section

open Module ZMod

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V}

section Prime

variable {p : ℕ} [Fact p.Prime]

/-- The determinant of a lattice, read off a Jordan splitting of its localization at `p` with
respect to `π = p`: its `p`-adic valuation is `∑ i, i nᵢ`, and its unit part is the product of
the Gram determinants of the unimodular rescalings of the constituents, in any bases, up to the
square of a unit. The determinant is nonzero, since it is such a product. -/
private theorem padicValInt_determinant_eq_and_exists {π : ℤ_[p]}
    {N : ℕ → Submodule ℤ_[p] (L.LocalCarrier p)}
    (hN : (L.localIntegralForm p).IsJordanSplitting π N) (hπ : π = p)
    {κ : ℕ → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (d : ∀ i, Basis (κ i) ℤ_[p] (N i)) :
    padicValInt p L.determinant = (hN.ranks.sum fun i n ↦ i * n) ∧
      ∃ u : ℤ_[p]ˣ, ((L.determinant / (p : ℤ) ^ padicValInt p L.determinant : ℤ) : ℤ_[p]) =
        u ^ 2 * ∏ i ∈ hN.ranks.support, ((hN.constituentForm i).toMatrix (d i)).det := by
  classical
  subst hπ
  have hp0 : (p : ℤ_[p]) ≠ 0 := PadicInt.irreducible_p.ne_zero
  obtain ⟨u, hu⟩ := hN.exists_det_toMatrix_eq_unit_sq_mul
    ((Module.finBasis ℤ L).baseChange ℤ_[p]) d
  rw [det_toMatrix_localIntegralForm] at hu
  set e := hN.ranks.sum fun i n ↦ i * n
  set D := ∏ i ∈ hN.ranks.support, ((hN.constituentForm i).toMatrix (d i)).det
  -- The Gram determinants of the unimodular rescalings are units.
  have hD : IsUnit D := Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one
    fun i _ ↦ (hN.isModular i).isUnit_det_of_smul_eq
      (pow_mem (mem_nonZeroDivisors_of_ne_zero hp0) i) (hN.pow_smul_constituentForm i) (d i)
  have hdet : L.determinant ≠ 0 := fun h0 ↦ by
    rw [h0, Int.cast_zero] at hu
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 u.ne_zero) (pow_ne_zero e hp0)) hD.ne_zero hu.symm
  have hassoc : Associated ((p : ℤ_[p]) ^ e) (L.determinant : ℤ_[p]) :=
    ⟨(u ^ 2 * hD.unit), by rw [hu, Units.val_mul, Units.val_pow_eq_pow_val, IsUnit.unit_spec]; ring⟩
  have hv : padicValInt p L.determinant = e := by
    have h := (PadicInt.associated_intCast_pow_padicValInt (p := p) hdet).symm.trans hassoc.symm
    exact le_antisymm ((pow_dvd_pow_iff hp0 PadicInt.irreducible_p.not_isUnit).mp h.dvd)
      ((pow_dvd_pow_iff hp0 PadicInt.irreducible_p.not_isUnit).mp h.symm.dvd)
  refine ⟨hv, u, mul_left_cancel₀ (pow_ne_zero e hp0) ?_⟩
  -- Cancel `p ^ e` from `d = p ^ e * (d / p ^ e)`.
  have hdiv := Int.mul_ediv_cancel' (padicValInt_dvd (p := p) L.determinant)
  rw [hv] at hdiv
  rw [hv, ← Int.cast_natCast, ← Int.cast_pow, ← Int.cast_mul, hdiv, hu]
  push_cast
  ring

/-- **The ranks of the `p`-adic symbol add up to the rank of the lattice.** This holds at every
prime, including `2`, where the ranks are those of any Jordan splitting. -/
theorem sum_oddPadicSymbol_ranks_eq_finrank (hdet : L.determinant ≠ 0) :
    ((L.oddPadicSymbol p).ranks.sum fun _ n ↦ n) = finrank ℤ L := by
  obtain ⟨N, hN⟩ := L.exists_isJordanSplitting_localIntegralForm p
    (L.determinant_ne_zero_iff.mp hdet)
  rw [L.oddPadicSymbol_ranks_eq hN, hN.sum_ranks_eq_finrank, finrank_baseChange]

/-- **The `p`-part of the determinant.** The constituents of the `p`-adic symbol, of scales
`p ^ i` and ranks `nᵢ`, multiply up to the `p`-part of the determinant: `v_p(det L) = ∑ i, i nᵢ`.
This holds at every prime, including `2`, where the ranks are those of any Jordan splitting. -/
theorem padicValInt_determinant_eq_sum_oddPadicSymbol_ranks (hdet : L.determinant ≠ 0) :
    padicValInt p L.determinant = (L.oddPadicSymbol p).ranks.sum fun i n ↦ i * n := by
  classical
  obtain ⟨N, hN⟩ := L.exists_isJordanSplitting_localIntegralForm p
    (L.determinant_ne_zero_iff.mp hdet)
  have := hN.free; have := hN.finite
  rw [L.oddPadicSymbol_ranks_eq hN]
  exact (padicValInt_determinant_eq_and_exists hN rfl fun i ↦ Module.finBasis ℤ_[p] (N i)).1

/-- **The sign product at an odd prime.** The signs of the `p`-adic symbol of a nondegenerate
lattice multiply up to the Legendre symbol `(d' | p)` of the unit part `d' = d / p ^ v_p(d)` of
its determinant `d`. -/
theorem legendreSym_determinant_div_eq_prod_oddPadicSymbol_sign (hp : p ≠ 2)
    (hdet : L.determinant ≠ 0) :
    legendreSym p (L.determinant / (p : ℤ) ^ padicValInt p L.determinant) =
      ∏ i ∈ (L.oddPadicSymbol p).ranks.support,
        if (L.oddPadicSymbol p).sign i then -1 else 1 := by
  classical
  obtain ⟨N, hN⟩ := L.exists_isJordanSplitting_localIntegralForm p
    (L.determinant_ne_zero_iff.mp hdet)
  have := hN.free; have := hN.finite
  have hπ : (p : ℤ_[p]) ∈ nonZeroDivisors ℤ_[p] :=
    mem_nonZeroDivisors_of_ne_zero PadicInt.irreducible_p.ne_zero
  let d (i : ℕ) := Module.finBasis ℤ_[p] (N i)
  obtain ⟨-, u, hu⟩ := padicValInt_determinant_eq_and_exists hN rfl d
  rw [oddPadicSymbol_eq hp hN, LinearMap.BilinForm.IsJordanSplitting.oddPadicSymbol_ranks,
    legendreSym, ← map_intCast PadicInt.toZMod, hu, map_mul, map_mul, map_pow, map_pow,
    quadraticChar_sq_one ((u.isUnit.map PadicInt.toZMod).ne_zero), one_mul, map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  -- The sign of a constituent is the Legendre symbol of its unit determinant.
  have hunit : IsUnit ((hN.constituentForm i).toMatrix (d i)).det :=
    (hN.isModular i).isUnit_det_of_smul_eq (pow_mem hπ i) (hN.pow_smul_constituentForm i) (d i)
  have hsq := (hN.isSquareUnitDet_iff hπ (hN.pow_smul_constituentForm i) (d i)).trans
    (PadicInt.isSquare_iff_isSquare_toZMod hp hunit)
  cases hs : hN.oddPadicSymbol.sign i
  · rw [LinearMap.BilinForm.IsJordanSplitting.oddPadicSymbol_sign_eq_false_iff, hsq] at hs
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [quadraticChar_one_iff_isSquare (hunit.map PadicInt.toZMod).ne_zero]
    exact hs
  · rw [LinearMap.BilinForm.IsJordanSplitting.oddPadicSymbol_sign_eq_true_iff, hsq] at hs
    simp only [↓reduceIte]
    rw [quadraticChar_neg_one_iff_not_isSquare]
    exact hs

end Prime

section Two

variable {N : ℕ → Submodule ℤ_[2] (L.LocalCarrier 2)}

/-- **The ranks of the `2`-adic symbol add up to the rank of the lattice**, for every Jordan
splitting of the dyadic localization. -/
theorem sum_twoAdicSymbol_ranks_eq_finrank (hN : (L.localIntegralForm 2).IsJordanSplitting 2 N) :
    ((hN.twoAdicSymbol (L.isSymm_localIntegralForm 2)).ranks.sum fun _ n ↦ n) = finrank ℤ L := by
  rw [LinearMap.BilinForm.IsJordanSplitting.twoAdicSymbol_toDyadicJordanProfile,
    LinearMap.BilinForm.IsJordanSplitting.dyadicJordanProfile_ranks, hN.sum_ranks_eq_finrank,
    finrank_baseChange]

/-- **The `2`-part of the determinant.** The constituents of the `2`-adic symbol of any Jordan
splitting of the dyadic localization, of scales `2 ^ i` and ranks `nᵢ`, multiply up to the
`2`-part of the determinant: `v_2(det L) = ∑ i, i nᵢ`. -/
theorem padicValInt_two_determinant_eq_sum_twoAdicSymbol_ranks
    (hN : (L.localIntegralForm 2).IsJordanSplitting 2 N) :
    padicValInt 2 L.determinant =
      (hN.twoAdicSymbol (L.isSymm_localIntegralForm 2)).ranks.sum fun i n ↦ i * n := by
  classical
  have := hN.free; have := hN.finite
  rw [LinearMap.BilinForm.IsJordanSplitting.twoAdicSymbol_toDyadicJordanProfile,
    LinearMap.BilinForm.IsJordanSplitting.dyadicJordanProfile_ranks]
  exact (padicValInt_determinant_eq_and_exists hN Nat.cast_ofNat.symm
    fun i ↦ Module.finBasis ℤ_[2] (N i)).1

/-- **The sign product at `2`.** For every Jordan splitting of the dyadic localization of a
nondegenerate lattice, the signs of its `2`-adic symbol multiply up to `χ₈(d')`, where
`d' = d / 2 ^ v_2(d)` is the unit part of the determinant `d`. The symbol depends on the
splitting, but sign walking changes two signs at a time, and the product does not. -/
theorem χ₈_determinant_div_eq_prod_twoAdicSymbol_sign
    (hN : (L.localIntegralForm 2).IsJordanSplitting 2 N) :
    χ₈ ((L.determinant / 2 ^ padicValInt 2 L.determinant : ℤ) : ZMod 8) =
      ∏ i ∈ (hN.twoAdicSymbol (L.isSymm_localIntegralForm 2)).ranks.support,
        if (hN.twoAdicSymbol (L.isSymm_localIntegralForm 2)).sign i then -1 else 1 := by
  classical
  have := hN.free; have := hN.finite
  let d (i : ℕ) := Module.finBasis ℤ_[2] (N i)
  obtain ⟨-, u, hu⟩ := padicValInt_determinant_eq_and_exists hN Nat.cast_ofNat.symm d
  rw [Nat.cast_ofNat] at hu
  have hsq : χ₈ (PadicInt.toZModPow 3 (u : ℤ_[2])) ^ 2 = 1 := by
    rw [← MulChar.pow_apply' _ two_ne_zero, isQuadratic_χ₈.sq_eq_one,
      MulChar.one_apply (u.isUnit.map _)]
  rw [LinearMap.BilinForm.IsJordanSplitting.twoAdicSymbol_toDyadicJordanProfile,
    LinearMap.BilinForm.IsJordanSplitting.dyadicJordanProfile_ranks,
    LinearMap.BilinForm.IsJordanSplitting.twoAdicSymbol_sign,
    ← map_intCast (PadicInt.toZModPow (p := 2) 3), hu, map_mul, map_mul, map_pow, map_pow, hsq,
    one_mul, map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  -- The sign of a constituent is `χ₈` of its unit determinant.
  rw [← hN.constituentSign_eq (hN.pow_smul_constituentForm i) (d i)]
  cases hb : hN.constituentSignBool i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine (hN.constituentSign_eq_one_or_neg_one i).resolve_right fun h ↦ ?_
    rw [← hN.constituentSignBool_eq_true_iff i, hb] at h
    exact Bool.false_ne_true h
  · simp only [↓reduceIte]
    rw [← (hN.constituentSignBool_eq_true_iff i).mp hb]

end Two

end TauCeti.IntegralLattice
