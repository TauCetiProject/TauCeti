/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Quadratic
public import TauCeti.NumberTheory.IntegralLattice.Localization.Basic
import TauCeti.Algebra.Group.Even
import TauCeti.Data.Fintype.Fiber
import TauCeti.LinearAlgebra.BilinearForm.Henselian
import TauCeti.LinearAlgebra.FiniteBilinearModule.Primary.Component
import TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Refinement
import TauCeti.NumberTheory.IntegralLattice.Diagonalization
import TauCeti.NumberTheory.IntegralLattice.Localization.Discriminant.Diagonal
import TauCeti.NumberTheory.IntegralLattice.Localization.Discriminant.Form
import TauCeti.NumberTheory.IntegralLattice.Localization.Unimodular
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.NumberTheory.Padics.Squares
import TauCeti.RingTheory.Henselian.Basic

/-!
# Classification of odd-prime localizations by discriminant forms

For nondegenerate integral lattices `L, M` and an odd prime `p`, `L_p ≃ M_p` is classified by equal
rank, equal `p`-adic determinant square class, and isometric `p`-primary discriminant bilinear
(`TauCeti.IntegralLattice.localIntegralForm_equivalent_iff_nonempty_isometry_primaryComponent`) or,
for even lattices, quadratic
(`TauCeti.IntegralLattice.localIntegralForm_equivalent_iff_primaryDiscriminantQuadratic`) modules.

Necessity is the invariance of the rank, of the determinant square class, and of the discriminant
form under local isometry. For sufficiency, diagonalize: `L_p` has an orthogonal basis with
self-pairings `uᵢ pᵏⁱ`, `uᵢ` a unit, and the `p`-primary component of `b_L` is the orthogonal sum
of the odd cyclic pairings `b_{θᵢ}^{(p)}(pᵏⁱ)` for integers `θᵢ ≡ uᵢ (mod pᵏⁱ)` with the same
reduction modulo `p` as `uᵢ` (`PadicInt.exists_intCast_dvd_sub_and_toZMod_eq`). The
classification of such sums gives, for every `m ≥ 1`, equally many basis vectors of `L_p` and of
`M_p` with exponent `m`, and equal products of the Legendre symbols of their coefficients, so that
the products of the corresponding units of `L_p` and `M_p` lie in one square class. The rank then
fixes the number of unimodular basis vectors, and the determinant fixes the square class of the
product of their units. An orthogonal basis with these data determines the form up to isometry
(`LinearMap.BilinForm.iIsOrtho.equivalent_of_card_eq_of_isSquare_prod_mul_prod`).

## Main results

* `TauCeti.IntegralLattice.localIntegralForm_equivalent_iff_nonempty_isometry_primaryComponent`:
  at an odd prime, the localization of a nondegenerate lattice is determined up to isometry by
  the rank, the determinant square class, and the `p`-primary discriminant bilinear form.
* `TauCeti.IntegralLattice.localIntegralForm_equivalent_iff_primaryDiscriminantQuadratic`:
  the corresponding classification for even lattices by the `p`-primary discriminant quadratic form.

## References

* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*, §1.9, §1.16.
* O. T. O'Meara, *Introduction to Quadratic Forms*, 92:2.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 15, §7.
-/

public section

open AddCommGroup Finset Function Module

namespace TauCeti.IntegralLattice

/-! ### Local isometry from rank, determinant, and `p`-primary discriminant form -/

/-- **Sufficiency.** At an odd prime, lattices of equal rank, with determinants in one square class
of `ℤ_p` and isometric `p`-primary discriminant bilinear forms, have isometric localizations. -/
private theorem localIntegralForm_equivalent_of_isometry
    {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {L : IntegralLattice V} {M : IntegralLattice W} [L.IsNondegenerate] [M.IsNondegenerate]
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hrank : finrank ℤ L = finrank ℤ M)
    (hdet : IsSquare ((L.determinant : ℤ_[p]) * (M.determinant : ℤ_[p])))
    (f : FiniteBilinearModule.Isometry
      (L.discriminantBilinearModule.restrict (primaryComponent L.discriminantBilinearModule p))
      (M.discriminantBilinearModule.restrict (primaryComponent M.discriminantBilinearModule p))) :
    (L.localIntegralForm p).Equivalent (M.localIntegralForm p) := by
  obtain ⟨b, u, k, hb, hbu⟩ :=
    L.exists_basis_iIsOrtho_localIntegralForm_eq_unit_mul_pow hp L.form_nondegenerate
  obtain ⟨c, v, l, hc, hcv⟩ :=
    M.exists_basis_iIsOrtho_localIntegralForm_eq_unit_mul_pow hp M.form_nondegenerate
  obtain ⟨_, hpos⟩ :=
    sum_eq_and_forall_pos_occCount_eq_and_isSquare_of_primaryDiscriminantBilinear
      hp hb hbu hc hcv ⟨f⟩
  have hcard_idx : Nat.card (Fin (finrank ℤ_[p] (L.LocalCarrier p))) =
      Nat.card (Fin (finrank ℤ_[p] (M.LocalCarrier p))) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin,
      finrank_baseChange, finrank_baseChange, hrank]
  have hcard m : #{i | k i = m} = #{j | l j = m} := by
    rw [← Function.occCount_eq_card_filter, ← Function.occCount_eq_card_filter]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact Function.occCount_eq_of_forall_ne hcard_idx
        fun a ha ↦ (hpos a (Nat.pos_of_ne_zero ha)).1
    · exact (hpos m hm).1
  -- The product of all the units is a square, by comparison with the determinants.
  obtain ⟨d, hd⟩ := L.exists_unit_determinant_eq_sq_mul_prod hb hbu
  obtain ⟨d', hd'⟩ := M.exists_unit_determinant_eq_sq_mul_prod hc hcv
  obtain ⟨r, hr⟩ := hdet
  have htot : IsSquare ((∏ i, u i) * ∏ j, v j) := by
    have hmul : ((d : ℤ_[p]) * (d' : ℤ_[p])) ^ 2 *
        (((∏ i, (u i : ℤ_[p])) * ∏ j, (v j : ℤ_[p])) * (p : ℤ_[p]) ^ (∑ i, k i + ∑ j, l j)) =
        r ^ 2 := by
      rw [pow_add, mul_pow]
      calc ((d : ℤ_[p]) ^ 2 * (d' : ℤ_[p]) ^ 2) *
            (((∏ i, (u i : ℤ_[p])) * ∏ j, (v j : ℤ_[p])) *
              ((p : ℤ_[p]) ^ (∑ i, k i) * (p : ℤ_[p]) ^ (∑ j, l j)))
          = ((d : ℤ_[p]) ^ 2 * ((∏ i, (u i : ℤ_[p])) * (p : ℤ_[p]) ^ ∑ i, k i)) *
            ((d' : ℤ_[p]) ^ 2 * ((∏ j, (v j : ℤ_[p])) * (p : ℤ_[p]) ^ ∑ j, l j)) := by ring
        _ = (L.determinant : ℤ_[p]) * (M.determinant : ℤ_[p]) := by rw [← hd, ← hd']
        _ = r ^ 2 := by rw [hr, sq]
    have hsq_all : IsSquare (((d : ℤ_[p]) * (d' : ℤ_[p])) ^ 2 *
        (((∏ i, (u i : ℤ_[p])) * ∏ j, (v j : ℤ_[p])) * (p : ℤ_[p]) ^ (∑ i, k i + ∑ j, l j))) :=
      ⟨r, by rw [hmul, sq]⟩
    obtain ⟨s, hs⟩ := ((d.isUnit).mul d'.isUnit).isSquare_sq_mul_iff.mp hsq_all
    refine Units.isSquare_coe_iff.mp (PadicInt.isSquare_of_isUnit_of_mul_pow_eq_sq (Units.isUnit _)
      (n := ∑ i, k i + ∑ j, l j) (s := s) ?_)
    simpa only [Units.val_mul, Units.coe_prod, sq] using hs
  have hsq m : IsSquare ((∏ i with k i = m, u i) * ∏ j with l j = m, v j) := by
    rw [prod_subtype (univ.filter (k · = m)) (fun _ ↦ mem_filter_univ _) u,
      prod_subtype (univ.filter (l · = m)) (fun _ ↦ mem_filter_univ _) v]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact Function.isSquare_prod_fiber_subtype_mul_of_forall_ne htot
        fun a ha ↦ (hpos a (Nat.pos_of_ne_zero ha)).2
    · exact (hpos m hm).2
  exact LinearMap.BilinForm.iIsOrtho.equivalent_of_card_eq_of_isSquare_prod_mul_prod
    (PadicInt.isUnit_two hp) hb hc hbu hcv hcard hsq

/-- **Localizations at odd primes from the discriminant bilinear form.** At an odd prime `p`, the
localizations of two nondegenerate lattices are integrally isometric exactly when the lattices
have the same rank, their determinants lie in one square class of `ℤ_p`, and the `p`-primary
components of their discriminant bilinear modules are isometric. When the determinants are units
at `p` the last condition is empty, and this is the unimodular classification
`TauCeti.IntegralLattice.localIntegralForm_equivalent_iff`. -/
theorem localIntegralForm_equivalent_iff_nonempty_isometry_primaryComponent
    {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {L : IntegralLattice V} {M : IntegralLattice W} [L.IsNondegenerate] [M.IsNondegenerate]
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    (L.localIntegralForm p).Equivalent (M.localIntegralForm p) ↔
      finrank ℤ L = finrank ℤ M ∧
        IsSquare ((L.determinant : ℤ_[p]) * (M.determinant : ℤ_[p])) ∧
          Nonempty (FiniteBilinearModule.Isometry
            (L.discriminantBilinearModule.restrict
              (primaryComponent L.discriminantBilinearModule p))
            (M.discriminantBilinearModule.restrict
              (primaryComponent M.discriminantBilinearModule p))) := by
  refine ⟨fun h ↦ ⟨(L.localIntegralForm_equivalent_imp M p h).1,
    (L.localIntegralForm_equivalent_imp M p h).2, h.map primaryDiscriminantBilinearIsometry⟩,
    fun ⟨hrank, hdet, ⟨f⟩⟩ ↦ localIntegralForm_equivalent_of_isometry hp hrank hdet f⟩

/-- **Odd-prime local classification for even lattices by the discriminant quadratic form.** At an
odd prime `p`, the integral localizations `L_p` and `M_p` of two even nondegenerate integral
lattices are isometric if and only if `L` and `M` have the same rank, their signed determinants
agree modulo squares in `ℤ_p`, and the `p`-primary components of their discriminant quadratic
modules are isometric. -/
theorem localIntegralForm_equivalent_iff_primaryDiscriminantQuadratic
    {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (L : IntegralLattice V) (M : IntegralLattice W) [L.IsNondegenerate] [M.IsNondegenerate]
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hL : L.IsEven) (hM : M.IsEven) :
    (L.localIntegralForm p).Equivalent (M.localIntegralForm p) ↔
      finrank ℤ L = finrank ℤ M ∧ IsSquare ((L.determinant : ℤ_[p]) * (M.determinant : ℤ_[p])) ∧
        Nonempty (FiniteQuadraticModule.Isometry
          ((L.discriminantQuadraticModule hL).restrict
            (primaryComponent (L.discriminantQuadraticModule hL) p))
          ((M.discriminantQuadraticModule hM).restrict
            (primaryComponent (M.discriminantQuadraticModule hM) p))) := by
  rw [localIntegralForm_equivalent_iff_nonempty_isometry_primaryComponent hp,
    ← L.discriminantQuadraticModule_toFiniteBilinearModule hL,
    ← M.discriminantQuadraticModule_toFiniteBilinearModule hM,
    ← FiniteQuadraticModule.restrict_toFiniteBilinearModule,
    ← FiniteQuadraticModule.restrict_toFiniteBilinearModule,
    FiniteQuadraticModule.nonempty_isometry_iff_bilinear_isometry_of_odd
      ((L.discriminantQuadraticModule hL).odd_natCard_restrict_primaryComponent Fact.out hp)]

end TauCeti.IntegralLattice
