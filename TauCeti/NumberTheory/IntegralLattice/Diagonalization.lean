/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.ValuationRing
public import TauCeti.NumberTheory.IntegralLattice.Localization.Basic
import TauCeti.LinearAlgebra.BilinearForm.Diagonalization
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.NumberTheory.Padics.PadicInt.Basic

/-!
# Diagonalizing an integral lattice at an odd prime

Let `L` be an integral lattice and `p` an odd prime. Since `ℤ_p` is a valuation ring in which `2`
is a unit, the localized integral form on `L_p = ℤ_p ⊗[ℤ] L` has an orthogonal basis
(`TauCeti.IntegralLattice.exists_basis_iIsOrtho_localIntegralForm`). When `L` is nondegenerate
every diagonal entry is nonzero, hence of the form `u · p^k` with `u` a unit of `ℤ_p`
(`TauCeti.IntegralLattice.exists_basis_iIsOrtho_localIntegralForm_eq_unit_mul_pow`). These are the
Jordan data at an odd prime in diagonal form: the basis vectors with exponent `k` span a
`p^k`-modular orthogonal summand, so grouping them by `k` gives the Jordan splitting, and the rank
and the unit determinant of each constituent are read off the diagonal. The product of the diagonal
entries is the determinant of `L` up to the square of a unit of `ℤ_p`
(`TauCeti.IntegralLattice.exists_prod_mul_pow_eq_unit_sq_mul_determinant`), so the power of `p`
whose exponent is the sum of the valuations of the diagonal entries divides the determinant.

## Main results

* `TauCeti.IntegralLattice.exists_basis_iIsOrtho_localIntegralForm`: at an odd prime the
  localized integral form of a lattice has an orthogonal basis.
* `TauCeti.IntegralLattice.exists_basis_iIsOrtho_localIntegralForm_eq_unit_mul_pow`: for a
  nondegenerate lattice the diagonal entries are units times powers of `p`.
* `TauCeti.IntegralLattice.exists_prod_mul_pow_eq_unit_sq_mul_determinant`: the product of the
  diagonal entries is the determinant of `L` up to a unit square.
* `TauCeti.IntegralLattice.exists_basis_pow_sum_valuation_dvd_determinant`:
  the power of `p` given by the sum of the valuations of the diagonal entries divides the
  determinant.

## References

* O. T. O'Meara, *Introduction to Quadratic Forms*, §91C and 92:1.
* J. W. S. Cassels, *Rational Quadratic Forms*, Chapter 8.
-/

public section

open Finset Module

namespace TauCeti

universe u

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

namespace IntegralLattice

variable (L : IntegralLattice V) {p : ℕ} [Fact p.Prime]

/-- **Diagonalization at an odd prime.** For an odd prime `p` the localized integral form of an
integral lattice has an orthogonal basis over `ℤ_p`. -/
theorem exists_basis_iIsOrtho_localIntegralForm (hp : p ≠ 2) :
    ∃ b : Basis (Fin (finrank ℤ_[p] (L.LocalCarrier p))) ℤ_[p] (L.LocalCarrier p),
      (L.localIntegralForm p).iIsOrtho b :=
  (L.isSymm_localIntegralForm p).exists_orthogonal_basis_of_isUnit_two (PadicInt.isUnit_two hp)

/-- **Diagonal Jordan form at an odd prime.** For an odd prime `p` and a nondegenerate integral
lattice, the localized integral form has an orthogonal basis whose diagonal entries are units of
`ℤ_p` times powers of `p`. -/
theorem exists_basis_iIsOrtho_localIntegralForm_eq_unit_mul_pow (hp : p ≠ 2)
    (hL : L.form.Nondegenerate) :
    ∃ (b : Basis (Fin (finrank ℤ_[p] (L.LocalCarrier p))) ℤ_[p] (L.LocalCarrier p))
      (u : Fin (finrank ℤ_[p] (L.LocalCarrier p)) → ℤ_[p]ˣ)
      (k : Fin (finrank ℤ_[p] (L.LocalCarrier p)) → ℕ),
      (L.localIntegralForm p).iIsOrtho b ∧
        ∀ i, L.localIntegralForm p (b i) (b i) = u i * (p : ℤ_[p]) ^ k i := by
  obtain ⟨b, hb⟩ := L.exists_basis_iIsOrtho_localIntegralForm hp
  have hne i : L.localIntegralForm p (b i) (b i) ≠ 0 :=
    hb.not_isOrtho_basis_self_of_nondegenerate ((L.nondegenerate_localIntegralForm_iff p).mpr hL) i
  exact ⟨b, fun i ↦ _root_.PadicInt.unitCoeff (hne i),
    fun i ↦ (L.localIntegralForm p (b i) (b i)).valuation, hb,
    fun i ↦ _root_.PadicInt.unitCoeff_spec (hne i)⟩

/-- In an orthogonal basis of `L_p` with self-pairings `uᵢ pᵏⁱ`, the Gram determinant
`(∏ uᵢ) p^{∑ kᵢ}` is the determinant of `L` up to the square of a unit. -/
theorem exists_prod_mul_pow_eq_unit_sq_mul_determinant {ι : Type*} [Fintype ι]
    {b : Basis ι ℤ_[p] (L.LocalCarrier p)}
    {u : ι → ℤ_[p]ˣ} {k : ι → ℕ} (hb : (L.localIntegralForm p).iIsOrtho b)
    (hbu : ∀ i, L.localIntegralForm p (b i) (b i) = u i * (p : ℤ_[p]) ^ k i) :
    ∃ w : ℤ_[p]ˣ, ((∏ i, u i : ℤ_[p]ˣ) : ℤ_[p]) * (p : ℤ_[p]) ^ (∑ i, k i) =
      (w : ℤ_[p]) ^ 2 * (L.determinant : ℤ_[p]) := by
  classical
  obtain ⟨w, hw⟩ := LinearMap.BilinForm.Equivalent.exists_det_eq_unit_sq_mul_det
    ⟨LinearMap.BilinForm.IsometryEquiv.refl (L.localIntegralForm p)⟩ b
    ((Module.finBasis ℤ L).baseChange ℤ_[p])
  refine ⟨w, ?_⟩
  rw [← L.det_toMatrix_localIntegralForm p (Module.finBasis ℤ L), ← hw, hb.toMatrix_eq_diagonal,
    Matrix.det_diagonal]
  simp [hbu, prod_mul_distrib, prod_pow_eq_pow_sum]

/-- At an odd prime the localization `L_p` of a nondegenerate lattice has an orthogonal basis,
indexed by the rank of `L`, with nonzero diagonal entries, and the power of `p` whose exponent is
the sum of their valuations divides the determinant of `L`. -/
theorem exists_basis_pow_sum_valuation_dvd_determinant (hp : p ≠ 2)
    (hL : L.form.Nondegenerate) :
    ∃ c : Basis (Fin (finrank ℤ L)) ℤ_[p] (L.LocalCarrier p), (L.localIntegralForm p).iIsOrtho c ∧
      (∀ i, L.localIntegralForm p (c i) (c i) ≠ 0) ∧
      (p : ℤ) ^ (∑ i, (L.localIntegralForm p (c i) (c i)).valuation) ∣ L.determinant := by
  obtain ⟨c, u, k, hc, hck⟩ := L.exists_basis_iIsOrtho_localIntegralForm_eq_unit_mul_pow hp hL
  have hp0 : (p : ℤ_[p]) ≠ 0 := PadicInt.prime_p.ne_zero
  have hval i : (L.localIntegralForm p (c i) (c i)).valuation = k i := by
    rw [hck, PadicInt.valuation_mul (u i).ne_zero (pow_ne_zero _ hp0), PadicInt.valuation_pow,
      PadicInt.valuation_p, PadicInt.valuation_eq_zero_of_isUnit (u i).isUnit, zero_add, mul_one]
  let e : Fin (finrank ℤ_[p] (L.LocalCarrier p)) ≃ Fin (finrank ℤ L) :=
    finCongr Module.finrank_baseChange
  refine ⟨c.reindex e, fun i j hij ↦ ?_, fun i ↦ ?_, ?_⟩
  · simpa only [Function.onFun, Basis.reindex_apply] using hc (e.symm.injective.ne hij)
  · rw [Basis.reindex_apply, hck]
    exact mul_ne_zero (u _).ne_zero (pow_ne_zero _ hp0)
  · obtain ⟨w, hw⟩ := L.exists_prod_mul_pow_eq_unit_sq_mul_determinant hc hck
    simp only [Basis.reindex_apply, hval, Equiv.sum_comp e.symm k]
    exact (PadicInt.pow_p_dvd_int_iff _ _).mp
      (((w.isUnit.pow 2).dvd_mul_left).mp (hw ▸ dvd_mul_left _ _))

end IntegralLattice

end TauCeti
