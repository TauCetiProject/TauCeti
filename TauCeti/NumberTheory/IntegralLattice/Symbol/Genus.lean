/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.RankOne.Basic
public import TauCeti.NumberTheory.IntegralLattice.Dyadic.Symbol.JordanSplitting
public import TauCeti.NumberTheory.IntegralLattice.JordanSplitting
public import TauCeti.NumberTheory.IntegralLattice.Symbol.OddPrime
import TauCeti.LinearAlgebra.PerfectPairing.Basis
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.NumberTheory.Padics.Squares
import TauCeti.RingTheory.Henselian.Basic

/-!
# The genus symbol determines the genus

The genus symbol of a nondegenerate integral lattice `L` (Conway–Sloane) is the family of its
`p`-adic symbols at the primes `p ∣ 2 · det L`. At an odd prime `p` this is the symbol
`TauCeti.IntegralLattice.oddPAdicSymbol L p` of any Jordan splitting of the localization
`L_p = ℤ_p ⊗[ℤ] L`, the ranks and Legendre signs of its constituents; it does not depend on the
splitting (`TauCeti.IntegralLattice.oddPAdicSymbol_eq`) and classifies `L_p` up to isometry
(`TauCeti.IntegralLattice.localIntegralForm_equivalent_iff_oddPAdicSymbol_eq`). At `p = 2` it is the
`2`-adic symbol of a Jordan splitting of `L_2` (`TauCeti.TwoAdicSymbol`), which depends on the
splitting, but only up to sign walking and oddity fusion.

The main theorem, `TauCeti.IntegralLattice.sameGenus_iff_oddPAdicSymbol_eq_and_eqvGen_move`, says
that two lattices of the same nonzero determinant lie in one genus exactly when they have the same
signature, the same `p`-adic symbol at every odd prime `p ∣ det L`, and `2`-adic symbols related by
sign walking and oddity fusion. It combines the reduction of the genus to the primes dividing
`2 · det L` (`TauCeti.IntegralLattice.sameGenus_iff_localIntegralForm_equivalent_primeFactors`) with
the local classifications by symbols, at odd primes
(`LinearMap.BilinForm.IsJordanSplitting.equivalent_iff_oddPAdicSymbol_eq`) and at `2`
(`LinearMap.BilinForm.IsJordanSplitting.equivalent_iff_eqvGen_move`).

For example, at an odd prime `p` the rank-one lattice `⟨p ^ i * u⟩` with `p ∤ u` has one
constituent, of rank one and scale `p ^ i`, whose sign is the Legendre symbol `(u | p)`
(`TauCeti.IntegralLattice.oddPAdicSymbol_rankOne_pow_mul_ranks`,
`TauCeti.IntegralLattice.oddPAdicSymbol_rankOne_pow_mul_sign_eq_true_iff`). So `⟨1⟩` and `⟨2⟩` have
different `3`-adic symbols, and `⟨1⟩` and `⟨4⟩` the same one.

## Main definitions

* `TauCeti.IntegralLattice.oddPAdicSymbol`: the `p`-adic symbol of an integral lattice at an odd
  prime `p`.

## Main results

* `TauCeti.IntegralLattice.oddPAdicSymbol_eq`: the symbol of a lattice is that of any Jordan
  splitting of its localization.
* `TauCeti.IntegralLattice.localIntegralForm_equivalent_iff_oddPAdicSymbol_eq`: at an odd prime,
  the localizations of two nondegenerate lattices are isometric exactly when their symbols agree.
* `TauCeti.IntegralLattice.SameGenus.oddPAdicSymbol_eq`: the symbols are genus invariants.
* `TauCeti.IntegralLattice.oddPAdicSymbol_rankOne_pow_mul_ranks`,
  `TauCeti.IntegralLattice.oddPAdicSymbol_rankOne_pow_mul_sign_eq_true_iff`: the symbol of a
  rank-one lattice.
* `TauCeti.IntegralLattice.sameGenus_iff_oddPAdicSymbol_eq_and_eqvGen_move`: the genus symbol
  determines the genus.

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 15, §7.
* O. T. O'Meara, *Introduction to Quadratic Forms*, 92:2 and §102A.
-/

public section

namespace TauCeti.IntegralLattice

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

open Classical in
/-- **The `p`-adic symbol of an integral lattice at an odd prime `p`.** This is the symbol of any
Jordan splitting of the localization `ℤ_p ⊗[ℤ] L` (`TauCeti.IntegralLattice.oddPAdicSymbol_eq`);
such a splitting exists whenever `L` is nondegenerate
(`TauCeti.IntegralLattice.exists_isJordanSplitting_localIntegralForm`). If there is none, the symbol
is the empty symbol. At `p = 2` the value is not an invariant of `L`; the `2`-adic symbol
`TauCeti.TwoAdicSymbol` replaces it. -/
noncomputable def oddPAdicSymbol (L : IntegralLattice V) (p : ℕ) [Fact p.Prime] :
    OddPAdicSymbol :=
  if h : ∃ N, (L.localIntegralForm p).IsJordanSplitting (p : ℤ_[p]) N then
    h.choose_spec.oddPAdicSymbol
  else 0

variable {p : ℕ} [Fact p.Prime]

/-- At an odd prime, the `p`-adic symbol of a lattice is the symbol of any Jordan splitting of its
localization. -/
theorem oddPAdicSymbol_eq {L : IntegralLattice V} (hp : p ≠ 2)
    {N : ℕ → Submodule ℤ_[p] (L.LocalCarrier p)}
    (hN : (L.localIntegralForm p).IsJordanSplitting (p : ℤ_[p]) N) :
    L.oddPAdicSymbol p = hN.oddPAdicSymbol := by
  have h : ∃ N, (L.localIntegralForm p).IsJordanSplitting (p : ℤ_[p]) N := ⟨N, hN⟩
  rw [oddPAdicSymbol, dite_eq_left h]
  exact h.choose_spec.oddPAdicSymbol_eq_of_equivalent hN (L.isSymm_localIntegralForm p)
    (L.isSymm_localIntegralForm p) (PadicInt.isUnit_two hp) PadicInt.irreducible_p.ne_zero
    PadicInt.irreducible_p.not_isUnit (.refl _)

/-- **The `p`-adic symbol is a local invariant.** At an odd prime, lattices with isometric
localizations have the same `p`-adic symbol. -/
theorem oddPAdicSymbol_eq_of_equivalent {L : IntegralLattice V} {M : IntegralLattice W}
    (hp : p ≠ 2) (h : (L.localIntegralForm p).Equivalent (M.localIntegralForm p)) :
    L.oddPAdicSymbol p = M.oddPAdicSymbol p := by
  obtain ⟨e⟩ := id h
  by_cases hL : ∃ N, (L.localIntegralForm p).IsJordanSplitting (p : ℤ_[p]) N
  · obtain ⟨N, hN⟩ := hL
    rw [oddPAdicSymbol_eq hp hN, oddPAdicSymbol_eq hp (hN.map_isometryEquiv e)]
    exact hN.oddPAdicSymbol_eq_of_equivalent _ (L.isSymm_localIntegralForm p)
      (M.isSymm_localIntegralForm p) (PadicInt.isUnit_two hp) PadicInt.irreducible_p.ne_zero
      PadicInt.irreducible_p.not_isUnit h
  · have hM : ¬∃ N, (M.localIntegralForm p).IsJordanSplitting (p : ℤ_[p]) N := fun ⟨N, hN⟩ ↦
      hL ⟨_, hN.map_isometryEquiv e.symm⟩
    rw [oddPAdicSymbol, oddPAdicSymbol, dite_eq_right hL, dite_eq_right hM]

/-- **Classification of localizations by `p`-adic symbols.** At an odd prime `p`, the localizations
of two nondegenerate integral lattices are isometric exactly when the lattices have the same
`p`-adic symbol. -/
theorem localIntegralForm_equivalent_iff_oddPAdicSymbol_eq {L : IntegralLattice V}
    {M : IntegralLattice W} (hp : p ≠ 2) (hL : L.form.Nondegenerate) (hM : M.form.Nondegenerate) :
    (L.localIntegralForm p).Equivalent (M.localIntegralForm p) ↔
      L.oddPAdicSymbol p = M.oddPAdicSymbol p := by
  obtain ⟨N, hN⟩ := L.exists_isJordanSplitting_localIntegralForm p hL
  obtain ⟨N', hN'⟩ := M.exists_isJordanSplitting_localIntegralForm p hM
  rw [oddPAdicSymbol_eq hp hN, oddPAdicSymbol_eq hp hN']
  exact hN.equivalent_iff_oddPAdicSymbol_eq hN' (L.isSymm_localIntegralForm p)
    (M.isSymm_localIntegralForm p) (PadicInt.isUnit_two hp) PadicInt.irreducible_p.ne_zero
    PadicInt.irreducible_p.not_isUnit

/-- **The `p`-adic symbols are genus invariants.** Lattices in one genus have the same `p`-adic
symbol at every odd prime `p`. -/
theorem SameGenus.oddPAdicSymbol_eq {L : IntegralLattice V} {M : IntegralLattice W}
    (hp : p ≠ 2) (h : L.SameGenus M) : L.oddPAdicSymbol p = M.oddPAdicSymbol p :=
  oddPAdicSymbol_eq_of_equivalent hp (h.localIntegralForm_equivalent p)

/-- The localized form of the rank-one lattice `⟨p ^ i * u⟩`, with `p ∤ u`, is `p ^ i` times the
unimodular form with Gram matrix `(u)` in the base change of a basis, so it is `p ^ i`-modular. -/
private theorem rankOne_pow_mul_aux (i : ℕ) {u : ℤ} (hu : ¬(p : ℤ) ∣ u) :
    ∃ (b : Module.Basis (Fin 1) ℤ_[p] ((rankOne ((p : ℤ) ^ i * u)).LocalCarrier p))
      (C : LinearMap.BilinForm ℤ_[p] ((rankOne ((p : ℤ) ^ i * u)).LocalCarrier p)),
      (p : ℤ_[p]) ^ i • C = (rankOne ((p : ℤ) ^ i * u)).localIntegralForm p ∧
        (C.toMatrix b).det = u ∧ IsUnit (u : ℤ_[p]) ∧
        ((rankOne ((p : ℤ) ^ i * u)).localIntegralForm p).IsModular ((p : ℤ_[p]) ^ i) := by
  let L := rankOne ((p : ℤ) ^ i * u)
  let b := (Module.finBasisOfFinrankEq ℤ L (finrank_rankOne _)).baseChange ℤ_[p]
  have hdet : ((L.localIntegralForm p).toMatrix b).det = (p : ℤ_[p]) ^ i * u := by
    rw [L.det_toMatrix_localIntegralForm, rankOne_determinant, Int.cast_mul, Int.cast_pow,
      Int.cast_natCast]
  have hb : L.localIntegralForm p (b 0) (b 0) = (p : ℤ_[p]) ^ i * u := by
    rwa [Matrix.det_unique, LinearMap.BilinForm.toMatrix_apply] at hdet
  set C := Matrix.toBilin b (Matrix.of fun _ _ ↦ (u : ℤ_[p]))
  have hC : (p : ℤ_[p]) ^ i • C = L.localIntegralForm p := by
    refine LinearMap.BilinForm.ext_basis b fun j k ↦ ?_
    rw [Subsingleton.elim j 0, Subsingleton.elim k 0, hb, LinearMap.smul_apply,
      LinearMap.smul_apply, Matrix.toBilin_apply]
    simp
  have hdetC : (C.toMatrix b).det = u := by simp [C, Matrix.det_unique]
  have hu' : IsUnit (u : ℤ_[p]) := PadicInt.isUnit_intCast_iff.mpr hu
  exact ⟨b, C, hC, hdetC, hu', LinearMap.BilinForm.isModular_def.mpr
    ⟨C, hC, b.isPerfPair_of_isUnit_det b C (hdetC ▸ hu')⟩⟩

/-- **The `p`-adic symbol of `⟨p ^ i * u⟩`.** At an odd prime `p`, the rank-one lattice
`⟨p ^ i * u⟩` with `p ∤ u` has a single constituent, of rank one and scale `p ^ i`. -/
theorem oddPAdicSymbol_rankOne_pow_mul_ranks (hp : p ≠ 2) (i : ℕ) {u : ℤ}
    (hu : ¬(p : ℤ) ∣ u) :
    ((rankOne ((p : ℤ) ^ i * u)).oddPAdicSymbol p).ranks = Finsupp.single i 1 := by
  obtain ⟨-, -, -, -, -, hmod⟩ := rankOne_pow_mul_aux i hu
  rw [oddPAdicSymbol_eq hp hmod.isJordanSplitting, hmod.oddPAdicSymbol_ranks,
    Module.finrank_baseChange, finrank_rankOne]

/-- **The sign of `⟨p ^ i * u⟩`.** At an odd prime `p`, the constituent of the rank-one lattice
`⟨p ^ i * u⟩` with `p ∤ u` has the Legendre symbol `(u | p)` as its sign. -/
theorem oddPAdicSymbol_rankOne_pow_mul_sign_eq_true_iff (hp : p ≠ 2) (i : ℕ) {u : ℤ}
    (hu : ¬(p : ℤ) ∣ u) {j : ℕ} :
    ((rankOne ((p : ℤ) ^ i * u)).oddPAdicSymbol p).sign j = true ↔
      j = i ∧ legendreSym p u = -1 := by
  obtain ⟨b, C, hC, hdet, hu', hmod⟩ := rankOne_pow_mul_aux i hu
  rw [oddPAdicSymbol_eq hp hmod.isJordanSplitting,
    hmod.oddPAdicSymbol_sign_eq_true_iff (mem_nonZeroDivisors_of_ne_zero
      PadicInt.irreducible_p.ne_zero) hC b, hdet, PadicInt.isSquare_iff_isSquare_toZMod hp hu',
    legendreSym.eq_neg_one_iff, map_intCast]

/-- **The genus symbol determines the genus.** Let `L` and `M` be integral lattices of the same
nonzero determinant, and let `N` and `N'` be Jordan splittings of their dyadic localizations. Then
`L` and `M` lie in one genus if and only if they have the same signature, the same `p`-adic symbol
at every odd prime `p` dividing the determinant, and `2`-adic symbols related by sign walking and
oddity fusion. -/
theorem sameGenus_iff_oddPAdicSymbol_eq_and_eqvGen_move {L : IntegralLattice V}
    {M : IntegralLattice W} (hdet : L.determinant = M.determinant) (hdet0 : L.determinant ≠ 0)
    {N : ℕ → Submodule ℤ_[2] (L.LocalCarrier 2)} {N' : ℕ → Submodule ℤ_[2] (M.LocalCarrier 2)}
    (hN : (L.localIntegralForm 2).IsJordanSplitting 2 N)
    (hN' : (M.localIntegralForm 2).IsJordanSplitting 2 N') :
    L.SameGenus M ↔ L.signature = M.signature ∧
      (∀ (p : ℕ) [Fact p.Prime], p ∈ L.determinant.natAbs.primeFactors → p ≠ 2 →
        L.oddPAdicSymbol p = M.oddPAdicSymbol p) ∧
      Relation.EqvGen TwoAdicSymbol.Move (hN.twoAdicSymbol (L.isSymm_localIntegralForm 2))
        (hN'.twoAdicSymbol (M.isSymm_localIntegralForm 2)) := by
  have hL : L.form.Nondegenerate := L.determinant_ne_zero_iff.mp hdet0
  have hM : M.form.Nondegenerate := M.determinant_ne_zero_iff.mp (hdet ▸ hdet0)
  have hn : L.determinant.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hdet0
  -- The primes dividing `2 · |det L|` are `2` and the primes dividing `det L`.
  have hprimes : (2 * L.determinant.natAbs).primeFactors =
      insert 2 L.determinant.natAbs.primeFactors := by
    rw [Nat.primeFactors_mul two_ne_zero hn, Nat.prime_two.primeFactors, Finset.insert_eq]
  rw [sameGenus_iff_localIntegralForm_equivalent_primeFactors L M hdet hdet0, hprimes,
    ← hN.equivalent_iff_eqvGen_move _ hN' _]
  refine and_congr_right' ⟨fun h ↦ ⟨fun p _ hp hp2 ↦
    (localIntegralForm_equivalent_iff_oddPAdicSymbol_eq hp2 hL hM).mp
      (h p (Finset.mem_insert_of_mem hp)), h 2 (Finset.mem_insert_self _ _)⟩,
    fun ⟨hodd, h2⟩ p _ hp ↦ ?_⟩
  rcases Finset.mem_insert.mp hp with rfl | hp
  · exact h2
  · by_cases hp2 : p = 2
    · subst hp2
      exact h2
    · exact (localIntegralForm_equivalent_iff_oddPAdicSymbol_eq hp2 hL hM).mpr (hodd p hp hp2)

end TauCeti.IntegralLattice
