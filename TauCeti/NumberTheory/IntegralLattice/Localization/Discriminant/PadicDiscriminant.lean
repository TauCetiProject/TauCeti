/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.SquareClassGroup.Basic
public import TauCeti.LinearAlgebra.FiniteBilinearModule.NikulinDecomposition
public import TauCeti.NumberTheory.IntegralLattice.Localization.Discriminant.Form
import TauCeti.LinearAlgebra.FiniteBilinearModule.OddCyclic.Bilinear
import TauCeti.NumberTheory.IntegralLattice.Diagonalization
import TauCeti.NumberTheory.IntegralLattice.Localization.Discriminant.Diagonal
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.NumberTheory.Padics.Squares

/-!
# Nikulin's determinant class `discr K(q_p)`

Let `q` be a nondegenerate finite quadratic module and `p` a prime. Each of Nikulin's generators
has a standard minimal `p`-adic realization: the lattice `⟨θ pᵏ⟩` for `q_θ^{(p)}(pᵏ)` and
`q_θ^{(2)}(2ᵏ)`, the scaled hyperbolic plane `2ᵏ U` for `u^{(2)}(2ᵏ)` and `2ᵏ !![2,1;1,2]` for
`v^{(2)}(2ᵏ)`, with Gram determinant `NikulinGenerator.realizationDet`. The orthogonal sum of the
realizations of the `p`-primary generators of a decomposition `D` of `q` is a `p`-adic lattice
`K(q_p)` of rank `l(q_p)` whose discriminant form is the `p`-primary component `q_p`, and Nikulin's
`discr K(q_p)` is the square class of its determinant in `ℚ_pˣ / (ℚ_pˣ)²`
(`TauCeti.FiniteQuadraticModule.NikulinDecomposition.padicDiscriminant`). This class enters the
boundary conditions of Nikulin's existence theorem for even lattices with prescribed signature and
discriminant form (Theorem 1.10.1), at the primes where the rank equals `l(q_p)`.

A generator list is not an invariant of `q`, so the class is a priori attached to `D`. At an odd
prime it is not: a nondegenerate integral lattice `L` of rank `l(q_p)` whose discriminant bilinear
form has `p`-primary component isometric to that of `q` has determinant in the class
`discr K(q_p)`, whatever the decomposition `D` (Nikulin, Theorem 1.9.1 at odd `p`). Parity plays
no role at an odd prime, so `L` need not be even. So two decompositions of `q` give the same class
at an odd prime `p` whenever some such lattice `L` exists. At `p = 2` the class can depend on `D`
when `q₂` has a summand `q_θ^{(2)}(2)`: the lattices `⟨2⟩` and `⟨10⟩` realize
`q_1^{(2)}(2) ≅ q_5^{(2)}(2)` with determinants differing by the nonsquare `5`.

The proof diagonalizes `L_p` with self-pairings `uᵢ pᵏⁱ`. Its `p`-primary discriminant form is
then the orthogonal sum of the odd cyclic pairings `b_{θᵢ}^{(p)}(pᵏⁱ)` with `θᵢ ≡ uᵢ`, and that of
`q` is the orthogonal sum of the generators of `D` at `p`. The rank hypothesis forces every `kᵢ`
to be positive, and the classification of orthogonal sums of odd cyclic pairings matches the
exponents and the products of the Legendre symbols of the coefficients, so that `∏ uᵢ pᵏⁱ` and
the product of the realization determinants differ by a square.

## Main declarations

* `TauCeti.FiniteQuadraticModule.NikulinDecomposition.padicDiscriminant`: Nikulin's
  `discr K(q_p)`, read off a generator decomposition.
* `TauCeti.FiniteQuadraticModule.NikulinDecomposition.squareClass_eq_padicDiscriminant_iff`: a
  unit lies in the class `discr K(q_p)` exactly when its product with the realization determinant
  of the `p`-primary generators is a square.
* `TauCeti.IntegralLattice.squareClass_determinant_eq_padicDiscriminant`: at an odd prime, a
  minimal realization of `q_p` has determinant class `discr K(q_p)`.

## References

* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*, §1.9 and
  Theorem 1.10.1.
* J. W. S. Cassels, *Rational Quadratic Forms*, Chapter 8.
-/

public section

open Finset Module

namespace TauCeti

universe u

namespace FiniteQuadraticModule.NikulinDecomposition

variable {A : FiniteQuadraticModule.{u}} (D : NikulinDecomposition A) (p : ℕ) [Fact p.Prime]

/-- **Nikulin's `discr K(q_p)`, read off a generator decomposition.** The orthogonal sum of the
minimal `p`-adic realizations of the generators of `D` at the prime `p` is a lattice `K(q_p)` of
rank `l(A_p)` with discriminant form the `p`-primary component of `A`; this is the square class in
`ℚ_pˣ / (ℚ_pˣ)²` of its determinant, the product of the `realizationDet` of those generators. At an
odd prime it is the determinant class of every integral lattice of rank `l(A_p)` whose discriminant
bilinear form has `p`-primary component isometric to that of `A`, whatever `D`
(`TauCeti.IntegralLattice.squareClass_determinant_eq_padicDiscriminant`). At `p = 2` it can depend
on `D`: the two decompositions `q_1^{(2)}(2)` and `q_5^{(2)}(2)` of one module give the classes of
`2` and `10`. -/
noncomputable def padicDiscriminant : SquareClassGroup ℚ_[p] :=
  squareClass (Units.mk0
    ((((D.generators.filter fun g ↦ g.prime = p).map NikulinGenerator.realizationDet).prod : ℤ) :
      ℚ_[p]) (Int.cast_ne_zero.mpr (D.prod_realizationDet_filter_ne_zero p)))

/-- A unit of `ℚ_p` lies in the class `discr K(q_p)` exactly when its product with the realization
determinant of the generators of `D` at `p` is a square. -/
theorem squareClass_eq_padicDiscriminant_iff (u : ℚ_[p]ˣ) :
    squareClass u = D.padicDiscriminant p ↔
      IsSquare ((u : ℚ_[p]) *
        (((D.generators.filter fun g ↦ g.prime = p).map NikulinGenerator.realizationDet).prod :
          ℚ_[p])) := by
  rw [padicDiscriminant, squareClass_eq_iff_isSquare_mul, ← Units.isSquare_coe_iff, Units.val_mul,
    Units.val_mk0]

end FiniteQuadraticModule.NikulinDecomposition

namespace IntegralLattice

open FiniteQuadraticModule (oddCyclic pi NikulinDecomposition)

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {p : ℕ} [Fact p.Prime]

/-- **Nikulin's Theorem 1.9.1 at an odd prime: the determinant class of a minimal realization.**
Let `p` be an odd prime, `A` a finite quadratic module with a generator decomposition `D`, and `L`
a nondegenerate integral lattice of rank `l(A_p)` whose discriminant bilinear form has `p`-primary
component isometric to that of `A`. Then the determinant of `L` lies in the class
`discr K(A_p)` computed from `D`, whichever decomposition `D` is chosen. -/
theorem squareClass_determinant_eq_padicDiscriminant {A : FiniteQuadraticModule.{u}}
    (D : NikulinDecomposition A) (hp : p ≠ 2) (L : IntegralLattice V) [L.IsNondegenerate]
    (hrank : finrank ℤ L = AddGroup.rank (A.primaryComponent p))
    (hA : Nonempty (FiniteBilinearModule.Isometry (L.discriminantBilinearModule.primaryComponent p)
      (A.primaryComponent p).toFiniteBilinearModule))
    {u : ℚ_[p]ˣ} (hu : (u : ℚ_[p]) = L.determinant) :
    squareClass u = D.padicDiscriminant p := by
  have hpp : p.Prime := Fact.out
  have hodd : Odd p := hpp.odd_of_ne_two hp
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
  obtain ⟨f⟩ := hA
  -- Diagonalize `L_p` and read off its `p`-primary discriminant form.
  obtain ⟨b, v, k, hb, hbv⟩ :=
    L.exists_basis_iIsOrtho_localIntegralForm_eq_unit_mul_pow hp L.form_nondegenerate
  choose θ hθ hθz using fun i ↦ PadicInt.exists_intCast_dvd_sub_and_toZMod_eq (v i).val (k i)
  have hθcop i : IsCoprime (p : ℤ) (θ i) := (Prime.coprime_iff_not_dvd hpZ).mpr fun h ↦
    hθz i ▸ ((v i).isUnit.map PadicInt.toZMod).ne_zero <|
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
  obtain ⟨g⟩ := nonempty_isometry_pi_oddCyclic_primaryComponent hodd hb hbv hθ
  -- Compare with the generators of `D` with prime `p`.
  obtain ⟨n, l, η, hlη, hrankA, hprod, ⟨e⟩⟩ :=
    D.exists_isometry_pi_oddCyclic_primaryComponent hpp hodd
  have hη0 j : (η j : ZMod p) ≠ 0 := fun h ↦ hpZ.not_isUnit
    ((hlη j).2.isUnit_of_dvd' dvd_rfl ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h))
  have φ := g.trans (f.trans e.toFiniteBilinearModule)
  -- The rank hypothesis makes every `kᵢ` positive, as every `lⱼ` is.
  have hl : ({j | l j ≠ 0} : Finset (Fin n)) = univ := filter_true_of_mem fun j _ ↦ (hlη j).1.ne'
  have hk : ({i | k i ≠ 0} : Finset (Fin (finrank ℤ_[p] (L.LocalCarrier p)))) = univ := by
    have h := FiniteBilinearModule.card_filter_ne_zero_eq_of_isometry_pi_oddCyclic hodd hθcop
      (fun j ↦ (hlη j).2) φ
    rw [hl, card_univ, Fintype.card_fin, ← hrankA, ← hrank] at h
    refine filter_true_of_mem (card_filter_eq_iff.mp ?_)
    rw [h, card_univ, Fintype.card_fin, finrank_baseChange]
  have hsum := FiniteBilinearModule.sum_eq_of_isometry_pi_oddCyclic hodd hpp.one_lt φ
  have hleg := FiniteBilinearModule.prod_legendreSym_eq_of_isometry_pi_oddCyclic hodd hθcop
    (fun j ↦ (hlη j).2) φ
  rw [hk, hl] at hleg
  -- Hence the product of the units `uᵢ` and the coefficients `ηⱼ` is a square in `ℤ_p`.
  obtain ⟨s, hs⟩ : IsSquare (((∏ i, v i : ℤ_[p]ˣ) : ℤ_[p]) * ∏ j, (η j : ℤ_[p])) := by
    rw [Units.coe_prod]
    exact PadicInt.isSquare_prod_mul_prod_of_prod_legendreSym_eq hp (fun i _ ↦ hθz i)
      (fun j _ ↦ by simp) (fun j _ ↦ hη0 j) hleg
  -- Compare the determinant with the product of the realization determinants.
  obtain ⟨w, hw⟩ := exists_prod_mul_pow_eq_unit_sq_mul_determinant L hb hbv
  have hZ : (w : ℤ_[p]) ^ 2 * ((L.determinant : ℤ_[p]) *
      ((∏ j, η j * (p : ℤ) ^ l j : ℤ) : ℤ_[p])) = (s * (p : ℤ_[p]) ^ ∑ i, k i) ^ 2 := by
    simp only [Int.cast_prod, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    rw [prod_mul_distrib, prod_pow_eq_pow_sum, ← hsum]
    linear_combination ((∏ j, (η j : ℤ_[p])) * (p : ℤ_[p]) ^ ∑ i, k i) * hw.symm +
      ((p : ℤ_[p]) ^ ∑ i, k i) ^ 2 * hs
  have hQ := congrArg ((↑) : ℤ_[p] → ℚ_[p]) hZ
  simp only [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_intCast, PadicInt.coe_natCast]
    at hQ
  have hw0 : ((w : ℤ_[p]) : ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.mpr w.ne_zero
  rw [D.squareClass_eq_padicDiscriminant_iff, hprod, hu]
  refine ⟨(s : ℚ_[p]) * (p : ℚ_[p]) ^ (∑ i, k i) / (w : ℚ_[p]), ?_⟩
  field_simp
  linear_combination hQ

end IntegralLattice

end TauCeti
