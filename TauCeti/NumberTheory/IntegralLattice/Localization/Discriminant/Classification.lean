/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.IntegralLattice.Genus.Discriminant.Basic
public import TauCeti.NumberTheory.IntegralLattice.Localization.Discriminant.Form
public import TauCeti.NumberTheory.IntegralLattice.Localization.Unimodular
import TauCeti.Data.Fintype.Fiber
import TauCeti.LinearAlgebra.FiniteBilinearModule.Primary.Component
import TauCeti.NumberTheory.IntegralLattice.Diagonalization
import TauCeti.NumberTheory.IntegralLattice.Localization.Discriminant.Diagonal
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.NumberTheory.Padics.Squares
import TauCeti.RingTheory.Henselian.Basic

/-!
# Localizations at odd primes from the discriminant bilinear form

Let `L` and `M` be nondegenerate integral lattices and `p` an odd prime. The localizations
`L_p = ℤ_p ⊗[ℤ] L` and `M_p` are integrally isometric exactly when `L` and `M` have the same rank,
their determinants lie in one square class of `ℤ_p`, and the `p`-primary components of their
discriminant bilinear modules are isometric
(`TauCeti.IntegralLattice.localIntegralForm_equivalent_iff_nonempty_isometry_primaryComponent`).

Necessity is the invariance of the rank, of the determinant square class and of the discriminant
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

So, away from `2`, the genus of a nondegenerate lattice is determined by its signature and its
discriminant bilinear form: two nondegenerate lattices lie in one genus exactly when their
signatures agree, their discriminant bilinear modules are isometric, and their localizations at
`2` are isometric
(`TauCeti.IntegralLattice.sameGenus_iff_nonempty_isometry_and_localIntegralForm_two_equivalent`).

## Main results

* `TauCeti.IntegralLattice.localIntegralForm_equivalent_iff_nonempty_isometry_primaryComponent`:
  at an odd prime, the localization of a nondegenerate lattice is determined up to isometry by
  the rank, the determinant square class and the `p`-primary discriminant bilinear form.
* `TauCeti.IntegralLattice.sameGenus_iff_nonempty_isometry_and_localIntegralForm_two_equivalent`:
  the genus of a nondegenerate lattice is determined by its signature, its discriminant bilinear
  form and its localization at `2`.

## References

* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*, §1.9 and
  Corollary 1.16.3.
* O. T. O'Meara, *Introduction to Quadratic Forms*, 92:2.
* J. W. S. Cassels, *Rational Quadratic Forms*, Chapter 8.
-/

public section

open AddCommGroup Finset Module

namespace TauCeti.IntegralLattice

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {p : ℕ} [Fact p.Prime]

/-! ### The classification -/

variable {L : IntegralLattice V} {M : IntegralLattice W} [L.IsNondegenerate] [M.IsNondegenerate]

/-- **Sufficiency.** At an odd prime, lattices of equal rank, with determinants in one square class
of `ℤ_p` and isometric `p`-primary discriminant bilinear forms, have isometric localizations. -/
private theorem localIntegralForm_equivalent_of_isometry (hp : p ≠ 2)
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
    refine Units.isSquare_coe_iff.mp (PadicInt.isSquare_of_isUnit_of_mul_pow_eq_sq (Units.isUnit _)
      (n := ∑ i, k i + ∑ j, l j) (s := ((d⁻¹ * d'⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * r) ?_)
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
    have hinv : ((d⁻¹ * d'⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * ((d : ℤ_[p]) * d') = 1 := by
      rw [← Units.val_mul]
      simp [mul_assoc, mul_left_comm]
    calc (((∏ i, u i) * ∏ j, v j : ℤ_[p]ˣ) : ℤ_[p]) * (p : ℤ_[p]) ^ (∑ i, k i + ∑ j, l j)
        = ((((d⁻¹ * d'⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * ((d : ℤ_[p]) * d')) ^ 2) *
            (((∏ i, (u i : ℤ_[p])) * ∏ j, (v j : ℤ_[p])) *
              (p : ℤ_[p]) ^ (∑ i, k i + ∑ j, l j)) := by
          rw [hinv, one_pow, one_mul, Units.val_mul, Units.coe_prod, Units.coe_prod]
      _ = (((d⁻¹ * d'⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ 2) *
            (((d : ℤ_[p]) * d') ^ 2 *
              (((∏ i, (u i : ℤ_[p])) * ∏ j, (v j : ℤ_[p])) *
                (p : ℤ_[p]) ^ (∑ i, k i + ∑ j, l j))) := by
          rw [mul_pow, mul_assoc]
      _ = (((d⁻¹ * d'⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * r) ^ 2 := by
          rw [hmul]; ring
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
theorem localIntegralForm_equivalent_iff_nonempty_isometry_primaryComponent (hp : p ≠ 2) :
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

/-- **The genus away from `2`.** Two nondegenerate lattices lie in one genus exactly when their
signatures agree, their discriminant bilinear modules are isometric, and their localizations at
`2` are isometric. So away from `2` the genus is determined by the signature and the discriminant
bilinear form. -/
theorem sameGenus_iff_nonempty_isometry_and_localIntegralForm_two_equivalent :
    L.SameGenus M ↔ L.signature = M.signature ∧
      Nonempty (FiniteBilinearModule.Isometry L.discriminantBilinearModule
        M.discriminantBilinearModule) ∧
      (L.localIntegralForm 2).Equivalent (M.localIntegralForm 2) := by
  refine ⟨fun h ↦ ⟨h.signature_eq, h.nonempty_isometry_discriminantBilinearModule,
    h.localIntegralForm_equivalent 2⟩, fun ⟨hsig, ⟨f⟩, h2⟩ ↦ (sameGenus_iff L M).mpr
    ⟨hsig, fun p _ ↦ ?_⟩⟩
  obtain rfl | hp := eq_or_ne p 2
  · exact h2
  -- At an odd prime the signature supplies the rank, the signature together with the order of the
  -- discriminant group supplies the determinant, and `f` supplies the `p`-primary component.
  have hdet : L.determinant = M.determinant := by
    have hcard : L.discriminant = M.discriminant := by
      rw [← natCard_discriminantGroup, ← natCard_discriminantGroup]
      exact Nat.card_congr f.toAddEquiv.toEquiv
    rw [L.determinant_eq_neg_one_pow_sigNeg_mul_discriminant,
      M.determinant_eq_neg_one_pow_sigNeg_mul_discriminant, hcard, sigNeg_eq_of_signature_eq hsig]
  exact (localIntegralForm_equivalent_iff_nonempty_isometry_primaryComponent hp).mpr
    ⟨L.finrank_eq_of_signature_eq hsig, ⟨L.determinant, by rw [hdet]⟩,
      ⟨f.restrictPrimaryComponent p⟩⟩

end TauCeti.IntegralLattice
