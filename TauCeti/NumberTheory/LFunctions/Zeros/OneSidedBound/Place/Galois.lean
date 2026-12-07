/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Rename
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.OfInt

import TauCeti.Algebra.GroupWithZero.Basic

/-!
# Galois actions on cyclotomic places and frame forms

A complex automorphism fixing the imaginary quadratic base permutes the cyclotomic place labels
by multiplication by its cyclotomic character. Applying it to the power-series coefficients of a
cyclotomic frame form therefore conjugates the scalar and renames the place index by the inverse
permutation. This separates the change of variables in theta jets from the conjugation of the
one-variable Taylor series being substituted.

The automorphism at an invertible integer place label raises roots of unity to the original
signed integer power. Nonunit labels give the identity action.

The formulas correspond to `New.Parameters.placePerm`, `New.Parameters.apply_Phi_eq_Phi_placePerm`
and `New.Parameters.map_zetaLinearSeries` in `New/Derivatives/Field/PrimeDecomposition.lean` and
`New/Derivatives/Vacuum/IntegralVacuum.lean` of [lsernau/grh-lean](https://github.com/lsernau/grh-lean)
at `72fead1`. The integer-label formula is `New.Parameters.galOfPlace_placeOfInt_zeta`
in `grh/src/New/Reduction/Data/FieldsAndPlaces.lean` at the same revision.
-/

public noncomputable section

open IsCyclotomicExtension MvPowerSeries
open scoped ComplexConjugate

namespace TauCeti.OneSidedBound.Parameters

variable (P : Parameters) (s : ℕ)

/-- The action of complex automorphisms over the quadratic base on the cyclotomic place labels. -/
def hostPlaceLabelPerm : (ℂ ≃ₐ[P.baseField] ℂ) →* Equiv.Perm (ZMod (P.q₁ s))ˣ :=
  (MulAction.toPermHom (ZMod (P.q₁ s))ˣ (ZMod (P.q₁ s))ˣ).comp
    ((autEquivPow (P.hostField s) (P.irreducible_cyclotomic_baseField s)).toMonoidHom.comp
      (AlgEquiv.restrictNormalHom (P.hostField s)))

/-- An automorphism acts on labels by left multiplication by its action on the reference label,
namely the cyclotomic character of its restriction to the host. -/
theorem hostPlaceLabelPerm_apply (σ : ℂ ≃ₐ[P.baseField] ℂ) (u : (ZMod (P.q₁ s))ˣ) :
    P.hostPlaceLabelPerm s σ u =
      autEquivPow (P.hostField s) (P.irreducible_cyclotomic_baseField s)
        (σ.restrictNormal (P.hostField s)) * u := (rfl)

/-- The representative of the permuted place is obtained by postcomposing the original embedding
with the complex automorphism. -/
@[simp] theorem hostEmbedding_hostPlaceLabelPerm (σ : ℂ ≃ₐ[P.baseField] ℂ)
    (u : (ZMod (P.q₁ s))ˣ) (x : P.hostField s) :
    P.hostEmbedding s (P.hostPlaceLabelPerm s σ u) x = σ (P.hostEmbedding s u x) := by
  let e := autEquivPow (P.hostField s) (P.irreducible_cyclotomic_baseField s)
  have h := P.isPrimitiveRoot_hostRoot s
  have hpow (f : P.hostField s ≃ₐ[P.baseField] P.hostField s) :
      f (P.hostRoot s) = P.hostRoot s ^ (e f : ZMod (P.q₁ s)).val :=
    autEquivPow_apply_of_pow_eq_one _ _ f h.pow_eq_one
  have hemb : P.hostEmbedding s (P.hostPlaceLabelPerm s σ u) =
      σ.toAlgHom.comp (P.hostEmbedding s u) := by
    apply (h.powerBasis P.baseField).algHom_ext
    rw [IsPrimitiveRoot.powerBasis_gen, AlgHom.comp_apply, hostEmbedding_hostRoot,
      hostEmbedding_hostRoot, hostPlaceLabelPerm_apply, ← e.apply_symm_apply u, ← e.map_mul]
    simp only [← IntermediateField.coe_pow, ← hpow, AlgEquiv.mul_apply]
    exact AlgEquiv.restrictNormal_apply _ _ _
  exact DFunLike.congr_fun hemb x

/-- The linear series associated to the frame vector `ζ ^ k` in coordinate `i`, using the
conjugate of each chosen embedding and a common scale `a`. -/
def zetaLinearSeries {ι : Type*} (a : ℂ) (k : ℕ) (i : ι) :
    MvPowerSeries ((ZMod (P.q₁ s))ˣ × ι) ℂ :=
  ∑ u : (ZMod (P.q₁ s))ˣ, C (a * conj (P.hostEmbedding s u (P.hostRoot s ^ k))) * X (u, i)

/-- Expand the cyclotomic frame form as a linear combination of the place variables. -/
theorem zetaLinearSeries_def {ι : Type*} (a : ℂ) (k : ℕ) (i : ι) :
    P.zetaLinearSeries s a k i =
      ∑ u : (ZMod (P.q₁ s))ˣ, C (a * conj (P.hostEmbedding s u (P.hostRoot s ^ k))) * X (u, i) :=
  (rfl)

/-- Cyclotomic frame forms have zero constant term, so they admit formal substitution. -/
@[simp] theorem constantCoeff_zetaLinearSeries {ι : Type*} (a : ℂ) (k : ℕ) (i : ι) :
    constantCoeff (P.zetaLinearSeries s a k i) = 0 := by
  simp [zetaLinearSeries_def]

/-- The cyclotomic frame form in coordinate `i`, with scale `a` and frame vector `ζ ^ k`,
transforms by conjugating `a` and renaming only the place variables. The renaming is by the
inverse permutation because the coefficient at label `u` moves to the value at label `σu`. -/
theorem map_zetaLinearSeries {ι : Type*} (σ : ℂ ≃ₐ[P.baseField] ℂ) (a : ℂ) (k : ℕ) (i : ι) :
    map σ.toRingHom (P.zetaLinearSeries s a k i) =
      rename ((P.hostPlaceLabelPerm s σ).symm.prodCongr (Equiv.refl ι))
        (P.zetaLinearSeries s (σ a) k i) := by
  classical
  have hpow (u : (ZMod (P.q₁ s))ˣ) :
      (P.hostEmbedding s u (P.hostRoot s ^ k)) ^ P.q₁ s = 1 := by
    rw [map_pow, pow_right_comm, ← map_pow, (P.isPrimitiveRoot_hostRoot s).pow_eq_one,
      map_one, one_pow]
  have hconj (u : (ZMod (P.q₁ s))ˣ) :
      conj (P.hostEmbedding s u (P.hostRoot s ^ k)) =
        (P.hostEmbedding s u (P.hostRoot s ^ k))⁻¹ :=
    (Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one (hpow u) (NeZero.ne _))).symm
  -- On roots of unity conjugation is inversion; no continuity of `σ` is needed.
  have hσ (u : (ZMod (P.q₁ s))ˣ) :
      σ (conj (P.hostEmbedding s u (P.hostRoot s ^ k))) =
        conj (P.hostEmbedding s (P.hostPlaceLabelPerm s σ u) (P.hostRoot s ^ k)) := by
    rw [hconj u, hconj (P.hostPlaceLabelPerm s σ u), map_inv₀, hostEmbedding_hostPlaceLabelPerm]
  simp only [zetaLinearSeries_def, map_sum, map_mul, map_C, map_X, rename_C, rename_X]
  refine Fintype.sum_equiv (P.hostPlaceLabelPerm s σ) _ _ fun u ↦ ?_
  simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.symm_apply_apply, Equiv.refl_apply,
    RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, AlgEquiv.coe_toRingEquiv, hσ]

/-- The automorphism at an integer label acts on all roots of unity of the tower order.
For a unit residue the exponent is the original signed integer; for a nonunit the
place label is the identity. -/
theorem autEquivPow_symm_placeOfInt_apply (P : Parameters) (s : ℕ)
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsCyclotomicExtension {P.q₁ s} K L]
    (hirr : Irreducible (Polynomial.cyclotomic (P.q₁ s) K)) {a : ℤ} {x : L}
    (hx : x ^ P.q₁ s = 1) :
    (autEquivPow L hirr).symm (P.placeOfInt s a) x =
      if IsUnit (a : ZMod P.q₀) then x ^ a else x := by
  classical
  by_cases ha : IsUnit (a : ZMod P.q₀)
  · simp only [ite_eq_left ha, autEquivPow_apply_of_pow_eq_one L hirr _ hx,
      MulEquiv.apply_symm_apply]
    rw [← zpow_natCast]
    apply zpow_eq_zpow_of_modEq hx
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, P.val_placeOfInt_of_isUnit s ha]
  · simp [ha]

end TauCeti.OneSidedBound.Parameters
