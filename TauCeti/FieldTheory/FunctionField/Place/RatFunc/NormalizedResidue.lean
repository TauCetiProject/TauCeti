/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.Basic
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.ChangeOfUniformizer
import TauCeti.FieldTheory.RatFunc.Specialization

/-!
# Normalized and differential residues of rational functions

Let `K` be a field and `u ∈ K` nonzero. Schiffmann's residue calculus for counting bundles on
curves uses two residues of a rational function `f(z) ∈ K(z)` at `z = u`:

* the *normalized residue* `rRes_{z=u} f`, the coefficient of `h⁻¹` in the Laurent expansion of
  `f` in the local coordinate `h = 1 - z/u`, equivalently the coefficient of `(1 - z/u)⁻¹`;
* the *differential residue* `dRes_{z=u}(f(z) dz/z)`, the ordinary residue at `z = u` of the
  differential `f(z) dz/z`, that is the coefficient of `(z - u)⁻¹` in the expansion of `f(z)/z`.

Both are residues `TauCeti.Place.residue` at the rational place `P_u` of `K(z)` where `z - u`
vanishes, the first with respect to the uniformizer `1 - z/u` and the second, applied to
`f(z)/z`, with respect to `z - u`. Both are `K`-linear in `f` and vanish when `f` is regular
at `u`. Since `h = -(z - u)/u`, the normalized residue is `-u⁻¹` times the residue in `z - u`.

Substituting `z = u (1 - h)` gives `dz/z = -dh/(1 - h)` and `u/z = 1/(1 - h)`, so that
`dRes_{z=u}(f dz/z) = -rRes_{z=u}(u f / z)`. When `f` has at most a simple pole at `u` the
factor `u/z`, which is `1` at `u`, does not change the residue, and
`dRes_{z=u}(f dz/z) = -rRes_{z=u} f`. At higher poles the two differ: for `f = (1 - z/u)⁻²`,
`rRes f = 0` while `dRes(f dz/z) = -1`. These fix the residue signs in the residue formulas for
the counts of absolutely indecomposable bundles.

## Main definitions

* `TauCeti.normalizedResidue`: the normalized residue `rRes_{z=u}`.
* `TauCeti.differentialResidue`: the differential residue `f ↦ dRes_{z=u}(f(z) dz/z)`.

## Main results

* `TauCeti.normalizedResidue_eq_neg_inv_mul_residue`: `rRes_{z=u} f = -u⁻¹ res_{z-u} f`.
* `TauCeti.normalizedResidue_inv_one_sub_X_div_C_mul`: if `g` is regular at `u`, then
  `rRes_{z=u}(g / (1 - z/u)) = g(u)`.
* `TauCeti.differentialResidue_eq_neg_normalizedResidue_mul`: the substitution formula
  `dRes_{z=u}(f dz/z) = -rRes_{z=u}(u f / z)`.
* `TauCeti.differentialResidue_eq_neg_normalizedResidue`: at a pole of order at most one,
  `dRes_{z=u}(f dz/z) = -rRes_{z=u} f`.
* `TauCeti.normalizedResidue_one_sub_X_div_C_zpow` and
  `TauCeti.differentialResidue_one_sub_X_div_C_zpow_neg_two`: at the double pole of
  `(1 - z/u)⁻²` the two residues are `0` and `-1`.

## References

* O. Schiffmann, *Indecomposable vector bundles and stable Higgs bundles over smooth projective
  curves*, Ann. of Math. **183** (2016), 297–362, §1.4 and Theorem 1.6.
-/

public section

open Polynomial

namespace TauCeti

open Place RationalSpecialization

variable {K : Type*} [Field K]

/-! ### The normalized residue -/

/-- The *normalized residue* `rRes_{z=u} f` of a rational function at a nonzero point `u`: the
coefficient of `h⁻¹` in the Laurent expansion of `f` in `h = 1 - z/u`, that is the residue of
`f` at the place `z = u` with respect to the uniformizer `1 - z/u`. -/
noncomputable def normalizedResidue (u : Kˣ) : RatFunc K →ₗ[K] K :=
  (adicOfIrreducible (irreducible_X_sub_C (u : K))).residue
    (degree_adicOfIrreducible_X_sub_C _) (ord_adicOfIrreducible_one_sub_X_div_C u)

/-- The normalized residue is the residue in the uniformizer `1 - z/u`. -/
theorem normalizedResidue_apply (u : Kˣ) (f : RatFunc K) :
    normalizedResidue u f =
      (adicOfIrreducible (irreducible_X_sub_C (u : K))).residue
        (degree_adicOfIrreducible_X_sub_C _) (ord_adicOfIrreducible_one_sub_X_div_C u) f :=
  (rfl)

/-- A rational function regular at `u` has normalized residue zero there. -/
theorem normalizedResidue_eq_zero_of_mem_integers (u : Kˣ) {f : RatFunc K}
    (hf : f ∈ (adicOfIrreducible (irreducible_X_sub_C (u : K))).integers) :
    normalizedResidue u f = 0 :=
  residue_eq_zero_of_mem_integers _ _ _ hf

/-- The normalized residue of a power of `1 - z/u` is `1` on the inverse and `0` otherwise. -/
@[simp]
theorem normalizedResidue_one_sub_X_div_C_zpow (u : Kˣ) (n : ℤ) :
    normalizedResidue u ((1 - RatFunc.X / RatFunc.C (u : K)) ^ n) = if n = -1 then 1 else 0 :=
  residue_zpow_uniformizer _ _ _ n

/-- The normalized residue of `(1 - z/u)⁻¹` is one. -/
@[simp]
theorem normalizedResidue_inv_one_sub_X_div_C (u : Kˣ) :
    normalizedResidue u (1 - RatFunc.X / RatFunc.C (u : K))⁻¹ = 1 :=
  residue_inv_uniformizer _ _ _

/-- **The normalized residue in terms of the residue in `z - u`**: since `1 - z/u` is
`-u⁻¹ (z - u)`, `rRes_{z=u} f = -u⁻¹ res_{z-u} f`. -/
theorem normalizedResidue_eq_neg_inv_mul_residue (u : Kˣ) (f : RatFunc K) :
    normalizedResidue u f =
      -(u : K)⁻¹ * (adicOfIrreducible (irreducible_X_sub_C (u : K))).residue
        (degree_adicOfIrreducible_X_sub_C _) (ord_adicOfIrreducible_X_sub_C_self _) f := by
  set P := adicOfIrreducible (irreducible_X_sub_C (u : K))
  -- `1 - z/u = -u⁻¹ (z - u)`, so the derivative of its expansion in `z - u` is the constant `-u⁻¹`
  -- and the change-of-uniformizer formula `Place.residue_eq_residue_mul` applies.
  have hs : 1 - RatFunc.X / RatFunc.C (u : K) =
      algebraMap K _ (-(u : K)⁻¹) * (RatFunc.X - RatFunc.C (u : K)) := by
    rw [RatFunc.X_sub_C_eq_C_neg_mul_one_sub_X_div_C, RatFunc.algebraMap_eq_C, ← mul_assoc,
      ← map_mul]
    simp
  have hw : P.laurentSeriesExpansion (degree_adicOfIrreducible_X_sub_C _)
      (ord_adicOfIrreducible_X_sub_C_self _) (algebraMap K _ (-(u : K)⁻¹)) =
      LaurentSeries.derivative K (P.laurentSeriesExpansion (degree_adicOfIrreducible_X_sub_C _)
        (ord_adicOfIrreducible_X_sub_C_self _) (1 - RatFunc.X / RatFunc.C (u : K))) := by
    rw [hs, map_mul, AlgHom.commutes, laurentSeriesExpansion_uniformizer]
    ext n
    simp [LaurentSeries.derivative_apply, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq,
      HahnSeries.coeff_single]
  rw [normalizedResidue_apply, P.residue_eq_residue_mul _ _ _ hw, mul_comm, ← Algebra.smul_def,
    LinearMap.map_smul, smul_eq_mul]

/-- **The normalized residue at a simple pole is a value**: if `g` is regular at `u`, then
`rRes_{z=u}(g / (1 - z/u))` is the value `g(u)`. -/
theorem normalizedResidue_inv_one_sub_X_div_C_mul (u : Kˣ) {g : RatFunc K}
    (hg : g.denom.eval (u : K) ≠ 0) :
    normalizedResidue u ((1 - RatFunc.X / RatFunc.C (u : K))⁻¹ * g) =
      RatFunc.eval (RingHom.id K) (u : K) g := by
  set P := adicOfIrreducible (irreducible_X_sub_C (u : K))
  set c := RatFunc.eval (RingHom.id K) (u : K) g
  -- `g - g(u)` vanishes at `u`, so dividing it by `1 - z/u` leaves a function regular at `u`.
  have hsub : g - RatFunc.C c ∈ P.filtration 1 := by
    simpa only [regularEval_apply] using
      sub_C_regularEval_mem_filtration_one (u : K) ⟨g, mem_regularSubring_iff.mpr hg⟩
  have hinv : (1 - RatFunc.X / RatFunc.C (u : K))⁻¹ ∈ P.filtration (-1) := by
    simpa only [zpow_neg_one] using one_sub_X_div_C_zpow_mem_filtration_adicOfIrreducible u (-1)
  have hint : (1 - RatFunc.X / RatFunc.C (u : K))⁻¹ * g -
      (1 - RatFunc.X / RatFunc.C (u : K))⁻¹ * RatFunc.C c ∈ P.integers := by
    rw [← mul_sub, ← mem_filtration_zero_iff]
    simpa using P.mul_mem_filtration hinv hsub
  have hval := normalizedResidue_eq_zero_of_mem_integers u hint
  rwa [map_sub, mul_comm _ (RatFunc.C c), ← RatFunc.smul_eq_C_mul, map_smul,
    normalizedResidue_inv_one_sub_X_div_C, smul_eq_mul, mul_one, sub_eq_zero] at hval

/-! ### The differential residue -/

/-- The *differential residue* `dRes_{z=u}(f(z) dz/z)`: the ordinary residue at `z = u` of the
differential `f(z) dz/z`, that is the coefficient of `(z - u)⁻¹` in the Laurent expansion of
`f(z)/z` at `u`. -/
noncomputable def differentialResidue (u : K) : RatFunc K →ₗ[K] K :=
  (adicOfIrreducible (irreducible_X_sub_C u)).residue (degree_adicOfIrreducible_X_sub_C u)
    (ord_adicOfIrreducible_X_sub_C_self u) ∘ₗ LinearMap.mulLeft K RatFunc.X⁻¹

/-- The differential residue of `f(z) dz/z` is the residue of `f(z)/z` in `z - u`. -/
theorem differentialResidue_apply (u : K) (f : RatFunc K) :
    differentialResidue u f =
      (adicOfIrreducible (irreducible_X_sub_C u)).residue (degree_adicOfIrreducible_X_sub_C u)
        (ord_adicOfIrreducible_X_sub_C_self u) (RatFunc.X⁻¹ * f) :=
  (rfl)

/-- **Substitution `z = u (1 - h)`**: since `dz/z = -dh/(1 - h)` and `u/z = 1/(1 - h)`, the
differential residue is `dRes_{z=u}(f dz/z) = -rRes_{z=u}(u f / z)`. -/
theorem differentialResidue_eq_neg_normalizedResidue_mul (u : Kˣ) (f : RatFunc K) :
    differentialResidue (u : K) f =
      -normalizedResidue u (RatFunc.C (u : K) * RatFunc.X⁻¹ * f) := by
  rw [normalizedResidue_eq_neg_inv_mul_residue, differentialResidue_apply, mul_assoc,
    ← RatFunc.smul_eq_C_mul, map_smul, smul_eq_mul]
  field_simp

/-- A rational function regular at a nonzero point `u` has differential residue zero there. -/
theorem differentialResidue_eq_zero_of_mem_integers {u : K} (hu : u ≠ 0) {f : RatFunc K}
    (hf : f ∈ (adicOfIrreducible (irreducible_X_sub_C u)).integers) :
    differentialResidue u f = 0 :=
  residue_eq_zero_of_mem_integers _ _ _
    (ValuationSubring.mul_mem _ _ _ (inv_X_mem_integers_adicOfIrreducible_X_sub_C hu) hf)

/-- **At a simple pole the two residues differ by a sign**: if `f` has a pole of order at most
one at a nonzero point `u`, then `dRes_{z=u}(f dz/z) = -rRes_{z=u} f`. -/
theorem differentialResidue_eq_neg_normalizedResidue (u : Kˣ) {f : RatFunc K}
    (hf : f ∈ (adicOfIrreducible (irreducible_X_sub_C (u : K))).filtration (-1)) :
    differentialResidue (u : K) f = -normalizedResidue u f := by
  set P := adicOfIrreducible (irreducible_X_sub_C (u : K))
  rw [differentialResidue_eq_neg_normalizedResidue_mul, neg_inj, ← sub_eq_zero, ← map_sub]
  refine normalizedResidue_eq_zero_of_mem_integers u ?_
  -- `u/z - 1 = -(z - u)/z` vanishes at `u`, which cancels the simple pole of `f`.
  have heq : RatFunc.C (u : K) * RatFunc.X⁻¹ * f - f =
      -(RatFunc.X⁻¹ * ((RatFunc.X - RatFunc.C (u : K)) * f)) := by
    have hX0 : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
    field_simp
    ring
  rw [heq, neg_mem_iff]
  refine P.integers.mul_mem _ _ (inv_X_mem_integers_adicOfIrreducible_X_sub_C u.ne_zero) ?_
  rw [← mem_filtration_zero_iff]
  simpa using P.mul_mem_filtration (X_sub_C_mem_filtration_one_adicOfIrreducible _) hf

/-- The differential residue of `(1 - z/u)⁻¹ dz/z` is `-1`. -/
@[simp]
theorem differentialResidue_inv_one_sub_X_div_C (u : Kˣ) :
    differentialResidue (u : K) (1 - RatFunc.X / RatFunc.C (u : K))⁻¹ = -1 := by
  rw [differentialResidue_eq_neg_normalizedResidue, normalizedResidue_inv_one_sub_X_div_C]
  simpa using one_sub_X_div_C_zpow_mem_filtration_adicOfIrreducible u (-1)

/-- **At a double pole the two residues are not related by a sign**: the differential residue of
`(1 - z/u)⁻² dz/z` is `-1`, while the normalized residue of `(1 - z/u)⁻²` is `0`
(`TauCeti.normalizedResidue_one_sub_X_div_C_zpow`). -/
theorem differentialResidue_one_sub_X_div_C_zpow_neg_two (u : Kˣ) :
    differentialResidue (u : K) ((1 - RatFunc.X / RatFunc.C (u : K)) ^ (-2 : ℤ)) = -1 := by
  set P := adicOfIrreducible (irreducible_X_sub_C (u : K))
  set h : RatFunc K := 1 - RatFunc.X / RatFunc.C (u : K)
  have hX0 : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hu0 : RatFunc.C (u : K) ≠ 0 := by simp
  have hh0 : h ≠ 0 := RatFunc.one_sub_X_div_C_ne_zero _
  -- `(u/z) h⁻² = h⁻² + h⁻¹ + u/z`, since `u/z = 1/(1 - h)`; and `u/z` is regular at `u`.
  have heq : RatFunc.C (u : K) * RatFunc.X⁻¹ * h ^ (-2 : ℤ) - (h ^ (-2 : ℤ) + h ^ (-1 : ℤ)) =
      RatFunc.C (u : K) * RatFunc.X⁻¹ := by
    have hX : RatFunc.X = RatFunc.C (u : K) * (1 - h) := by
      simp only [h]
      field_simp
      ring
    have h1 : (1 - h) ≠ 0 := fun h' ↦ hX0 (by rw [hX, h', mul_zero])
    rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_one, hX]
    field_simp
    ring
  have hint : RatFunc.C (u : K) * RatFunc.X⁻¹ ∈ P.integers := by
    rw [← RatFunc.algebraMap_eq_C]
    exact P.integers.mul_mem _ _ (algebraMap_mem_integers _ _)
      (inv_X_mem_integers_adicOfIrreducible_X_sub_C u.ne_zero)
  have hres := normalizedResidue_eq_zero_of_mem_integers u (heq ▸ hint)
  rw [map_sub, sub_eq_zero, map_add, normalizedResidue_one_sub_X_div_C_zpow,
    normalizedResidue_one_sub_X_div_C_zpow] at hres
  rw [differentialResidue_eq_neg_normalizedResidue_mul, hres]
  norm_num

end TauCeti
