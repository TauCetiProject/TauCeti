/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import TauCeti.NumberTheory.NumberField.Global.Places.Basic
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
import TauCeti.NumberTheory.NumberField.Global.Adeles.FiniteNorm
import TauCeti.NumberTheory.NumberField.Global.Adeles.GeneralizedIndex

/-!
# Small scalars in a number field

Let `K` be a number field with `r₂` complex places and discriminant `d_K`. Prescribe a radius at
every place of `K`: at a finite place `v` a value `R v` of the norm of the completion `K_v`, equal
to `1` at all but finitely many `v`, and at an infinite place `w` a radius `R' w ≥ 0` for the
absolute value `w`. If

`(2 / π) ^ r₂ · √|d_K| ≤ ∏_v R v · ∏_w (R' w) ^ (mult w)`,

then some nonzero `a ∈ K` has `‖a‖_v ≤ R v` at every finite place and `w a ≤ R' w` at every infinite
place (`TauCeti.GlobalNumberFields.exists_ne_zero_forall_norm_le`). This is the adelic Minkowski
lemma for the closed box, with Minkowski's constant for the ideal lattice.

In the degree normalisation `|x|_v = normAbs v x` and with radii `2 ^ β v` at every place, the
hypothesis reads `log₂ ((2 / π) ^ r₂ · √|d_K|) / [K : ℚ] ≤ Σ_v β v`
(`TauCeti.GlobalNumberFields.exists_ne_zero_forall_normAbs_le`). If `2 ^ ρ_v` bounds instead the
absolute value of `K_v` extending that of `ℚ_p` or `ℝ`, which is `normAbs v` raised to the power
`1 / n_v` with `n_v = [K_v : ℚ_p] / [K : ℚ]`, then `β v = n_v ρ_v`. The radii at the finite places
must be values of the absolute value: over `ℚ`, the radii `2 ^ (-5/2)` at `2` and `2 ^ (5/2)` at
infinity satisfy the inequality, but no nonzero integer divisible by `8` has absolute value at most
`2 ^ (5/2)`.

## Proof

A finite idele `t` with `‖t_v‖ = R v` at every finite place
(`NumberField.FiniteAdeleRing.exists_units_forall_norm_apply_eq`) has as fractional ideal `𝔞` the
set of the elements of `K` satisfying the finite conditions
(`NumberField.FiniteAdeleRing.mem_toFractionalIdeal_iff_forall_norm_le`), and the absolute norm of
`𝔞` is `(∏_v R v)⁻¹`
(`NumberField.FiniteAdeleRing.absNorm_toFractionalIdeal_eq_inv_finprod_norm`). The hypothesis is
then the criterion `NumberField.mixedEmbedding.minkowskiBound_le_volume_setOf_forall_normAtPlace_le`
for the closed box of radii `R' w` and the ideal `𝔞`, and Minkowski's theorem for a fractional ideal
and a closed box (`NumberField.mixedEmbedding.exists_ne_zero_mem_ideal_le`) produces `a`. Because
the box is compact, Minkowski's theorem holds with equality of the volumes, so the bounds are
closed.

## Main results

* `TauCeti.GlobalNumberFields.exists_ne_zero_forall_norm_le`: small scalars, with the radii at the
  finite places read in the norms of the completions.
* `TauCeti.GlobalNumberFields.exists_ne_zero_forall_normAbs_le`: small scalars in the degree
  normalisation `normAbs`.

## References

* J. W. S. Cassels, *Global fields*, in *Algebraic Number Theory* (Cassels–Fröhlich eds.),
  Academic Press (1967), §§13–15.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding NumberField.FiniteAdeleRing
open scoped NumberField.AdeleRing nonZeroDivisors

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-- **Small scalars.** Let `R v` be a value of the norm of the completion of `K` at every finite
place `v`, equal to `1` at all but finitely many `v`, and let `R' w ≥ 0` at every infinite place
`w`. If `(2 / π) ^ r₂ · √|d_K| ≤ ∏_v R v · ∏_w (R' w) ^ (mult w)`, with `r₂` the number of complex
places and `d_K` the discriminant of `K`, then some nonzero `a ∈ K` has `‖a‖_v ≤ R v` at every
finite place and `w a ≤ R' w` at every infinite place. -/
theorem exists_ne_zero_forall_norm_le (R : HeightOneSpectrum (𝓞 K) → ℝ)
    (R' : InfinitePlace K → ℝ) (hR : ∀ v, ∃ y : v.adicCompletion K, y ≠ 0 ∧ ‖y‖ = R v)
    (hcof : ∀ᶠ v in Filter.cofinite, R v = 1) (hR' : ∀ w, 0 ≤ R' w)
    (h : (2 / Real.pi) ^ nrComplexPlaces K * √|(discr K : ℝ)| ≤
      (∏ᶠ v, R v) * ∏ w, R' w ^ w.mult) :
    ∃ a : K, a ≠ 0 ∧ (∀ v, ‖(a : v.adicCompletion K)‖ ≤ R v) ∧ ∀ w, w a ≤ R' w := by
  obtain ⟨t, ht⟩ := exists_units_forall_norm_apply_eq hR hcof
  -- The fractional ideal of `t` has absolute norm `(∏_v R v)⁻¹`.
  have hN : (FractionalIdeal.absNorm (toFractionalIdeal t : FractionalIdeal (𝓞 K)⁰ K) : ℝ) =
      (∏ᶠ v, R v)⁻¹ := by
    rw [absNorm_toFractionalIdeal_eq_inv_finprod_norm, finprod_congr ht]
  have hpos : 0 < ∏ᶠ v, R v := finprod_congr ht ▸ finprod_norm_units_pos t
  have hle := minkowskiBound_le_volume_setOf_forall_normAtPlace_le (toFractionalIdeal t) hR' <| by
    rw [hN, inv_mul_le_iff₀ hpos]
    exact h
  obtain ⟨a, ha, ha0, haw⟩ := exists_ne_zero_mem_ideal_le (toFractionalIdeal t) hle
  refine ⟨a, ha0, fun v ↦ ?_, haw⟩
  rw [← ht v]
  exact (mem_toFractionalIdeal_iff_forall_norm_le t).1 ha v

omit [NumberField K] in
/-- At an infinite place `w`, the radius `2 ^ (x / mult w)` for `w` is the radius `2 ^ x` for the
normalized absolute value `w ^ mult w`. -/
private theorem two_rpow_div_mult_pow (x : ℝ) (w : InfinitePlace K) :
    ((2 : ℝ) ^ (x / w.mult)) ^ w.mult = 2 ^ x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.2 w.mult_ne_zero)]

/-- For a finitely supported `β`, the radii `2 ^ (r β v)` at the finite places and
`2 ^ (r β w / mult w)` at the infinite places have `∏_v R v · ∏_w (R' w) ^ (mult w)` equal to
`2 ^ (r Σ_v β v)`. -/
private theorem finprod_two_rpow_mul_prod_eq (β : Place K → ℝ) (hβ : (Function.support β).Finite)
    (r : ℝ) : (∏ᶠ v, (2 : ℝ) ^ (r * β (.inl v))) *
      ∏ w : InfinitePlace K, ((2 : ℝ) ^ (r * β (.inr w) / w.mult)) ^ w.mult =
      2 ^ (r * ∑ᶠ v, β v) := by
  have hsupp : Function.mulSupport (fun v : Place K ↦ (2 : ℝ) ^ (r * β v)) ⊆ hβ.toFinset :=
    fun v hv ↦ hβ.mem_toFinset.2 fun h0 ↦ hv (by simp [show β v = 0 from h0])
  have hfin : (Function.mulSupport fun v : Place K ↦ (2 : ℝ) ^ (r * β v)).Finite :=
    hβ.toFinset.finite_toSet.subset hsupp
  simp_rw [two_rpow_div_mult_pow]
  rw [← finprod_eq_prod_of_fintype, ← finprod_sum_type (fun v ↦ (2 : ℝ) ^ (r * β v))
    (hfin.preimage Sum.inl_injective.injOn) (hfin.preimage Sum.inr_injective.injOn),
    finsum_eq_sum_of_support_subset β (s := hβ.toFinset) (by simp), Finset.mul_sum,
    Real.rpow_sum_of_pos two_pos, finprod_eq_prod_of_mulSupport_subset _ hsupp]

/-- **Small scalars in the degree normalisation.** Let `β` be a finitely supported real function on
the places of `K` such that `2 ^ β v` is a value of `normAbs v` on `K` at every finite place `v`. If
`log₂ ((2 / π) ^ r₂ · √|d_K|) / [K : ℚ] ≤ Σ_v β v`, with `r₂` the number of complex places and
`d_K` the discriminant of `K`, then some nonzero `a ∈ K` has `normAbs v a ≤ 2 ^ β v` at every
place `v`. -/
theorem exists_ne_zero_forall_normAbs_le (β : Place K → ℝ) (hβ : (Function.support β).Finite)
    (hval : ∀ v : HeightOneSpectrum (𝓞 K), ∃ y : K, y ≠ 0 ∧ normAbs (.inl v) y = 2 ^ β (.inl v))
    (h : Real.logb 2 ((2 / Real.pi) ^ nrComplexPlaces K * √|(discr K : ℝ)|) /
      Module.finrank ℚ K ≤ ∑ᶠ v, β v) :
    ∃ a : K, a ≠ 0 ∧ ∀ v, normAbs v a ≤ 2 ^ β v := by
  set r : ℕ := Module.finrank ℚ K with hr
  have hr0 : 0 < r := Module.finrank_pos
  -- With `normalizedAbsValue v = normAbs v ^ r`, the radius `2 ^ β v` becomes `2 ^ (r β v)`.
  have hrpow (x : ℝ) : (2 : ℝ) ^ (r * x) = ((2 : ℝ) ^ x) ^ r := by
    rw [mul_comm, Real.rpow_mul zero_le_two, Real.rpow_natCast]
  have key (v : Place K) (a : K) :
      normAbs v a ≤ 2 ^ β v ↔ normalizedAbsValue v a ≤ 2 ^ (r * β v) := by
    rw [← normAbs_pow_finrank, ← hr, hrpow,
      pow_le_pow_iff_left₀ (normAbs_nonneg v a) (by positivity) hr0.ne']
  have hR (v : HeightOneSpectrum (𝓞 K)) : ∃ y : v.adicCompletion K, y ≠ 0 ∧
      ‖y‖ = (2 : ℝ) ^ (r * β (.inl v)) := by
    obtain ⟨y, -, hy⟩ := hval v
    have hnorm : ‖(y : v.adicCompletion K)‖ = (2 : ℝ) ^ (r * β (.inl v)) := by
      rw [← normalizedAbsValue_inl_eq_norm_coe, ← normAbs_pow_finrank, hy, ← hr, hrpow]
    exact ⟨y, norm_ne_zero_iff.1 (hnorm ▸ (by positivity)), hnorm⟩
  have hcof : ∀ᶠ v in Filter.cofinite, (2 : ℝ) ^ (r * β (.inl v)) = 1 := by
    refine Filter.eventually_cofinite.2 ((hβ.preimage Sum.inl_injective.injOn).subset ?_)
    intro v hv h0
    exact hv (by simp [show β (.inl v) = 0 from h0])
  have hC : (2 / Real.pi) ^ nrComplexPlaces K * √|(discr K : ℝ)| ≤
      (∏ᶠ v, (2 : ℝ) ^ ((r : ℝ) * β (.inl v))) *
        ∏ w : InfinitePlace K, ((2 : ℝ) ^ ((r : ℝ) * β (.inr w) / w.mult)) ^ w.mult := by
    have hd : 0 < √|(discr K : ℝ)| :=
      Real.sqrt_pos.2 (abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero K)))
    rw [finprod_two_rpow_mul_prod_eq β hβ, ← Real.logb_le_iff_le_rpow one_lt_two (by positivity),
      ← div_le_iff₀' (by positivity)]
    exact h
  obtain ⟨a, ha0, hfin, hinf⟩ := exists_ne_zero_forall_norm_le _ _ hR hcof
    (fun w ↦ by positivity) hC
  refine ⟨a, ha0, fun v ↦ ?_⟩
  rw [key]
  cases v with
  | inl v => rw [normalizedAbsValue_inl_eq_norm_coe]; exact hfin v
  | inr w =>
    rw [normalizedAbsValue_inr, ← two_rpow_div_mult_pow _ w]
    exact pow_le_pow_left₀ (apply_nonneg w a) (hinf w) _

end TauCeti.GlobalNumberFields
