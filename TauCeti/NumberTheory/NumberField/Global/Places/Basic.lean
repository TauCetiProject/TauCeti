/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.ProductFormula
public import TauCeti.Algebra.BigOperators.Finprod

import Mathlib.NumberTheory.NumberField.Units.Basic
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# Places of a number field and their normalized absolute values

Mathlib indexes the two kinds of place of a number field `K` by two unrelated types: the finite
places by `IsDedekindDomain.HeightOneSpectrum (𝓞 K)` and the infinite places by
`NumberField.InfinitePlace K`.  Both carry an absolute value, but with different normalizations,
and the product formula `NumberField.prod_abs_eq_one` is stated as a product over the finite
places times a product over the infinite places.

This file introduces the single indexing type `TauCeti.GlobalNumberFields.Place K` for all places
of `K`, together with the normalized absolute value `‖·‖_v` attached to a place `v`, and states
the product formula as one `finprod` over that type.

The normalization is the one that makes the product formula hold with all exponents equal to one:

* at a finite place `v`, `‖x‖_v` is the `v`-adic absolute value `NumberField.HeightOneSpectrum.
  adicAbv`, that is `(N v) ^ (-v x)`;
* at a real place `w`, `‖x‖_w = |x|` computed through the real embedding;
* at a complex place `w`, `‖x‖_w = |x| ^ 2` computed through either complex embedding.

Because of the square at the complex places, `‖·‖_v` is not an `AbsoluteValue` — it does not
satisfy the triangle inequality there — so it is bundled as a `MonoidWithZeroHom`.  This is the
standard normalization: `‖·‖_v` is the module of the local field at `v`, which is what the idele
norm and the product formula require.

Heights in Diophantine approximation instead use the degree-normalized absolute value
`TauCeti.GlobalNumberFields.normAbs`, written `|·|_v`, the `[K : ℚ]`-th root of `‖·‖_v`, whose
products over the places give absolute heights.

## Main definitions

* `TauCeti.GlobalNumberFields.Place`: the places of `K`, finite and infinite together.
* `TauCeti.GlobalNumberFields.normalizedAbsValue`: the normalized absolute value at a place.
* `TauCeti.GlobalNumberFields.normAbs`: its `[K : ℚ]`-th root, the degree-normalized absolute value.

## Main results

* `TauCeti.GlobalNumberFields.forall_normalizedAbsValue_inl_le_one_iff`: an element of `K` is an
  algebraic integer exactly when its normalized absolute value is at most `1` at every finite
  place.
* `TauCeti.GlobalNumberFields.hasFiniteMulSupport_normalizedAbsValue`: a nonzero element of `K`
  has normalized absolute value `1` at all but finitely many places.
* `TauCeti.GlobalNumberFields.finprod_normalizedAbsValue_eq_one`: the product formula, as a single
  product over all places of `K`; `TauCeti.GlobalNumberFields.finprod_normAbs_eq_one` is its
  degree-normalized form, and `TauCeti.GlobalNumberFields.prod_rpow_mul_finprod_rpow_eq_one`
  splits it into the infinite places and the finite places, with norms in the completions.
* `TauCeti.GlobalNumberFields.one_le_prod_mul_finprod_of_norm_le`: replacing the finite absolute
  values by upper bounds, the product in the product formula is at least `1`.
* `TauCeti.GlobalNumberFields.inv_abs_norm_le_prod_normalizedAbsValue_inl`: for an algebraic
  integer `x` and a finite set `S` of finite places, `|N_{K/ℚ}(x)|⁻¹ ≤ ∏_{v ∈ S} ‖x‖_v`.
* `NumberField.prod_inv_finitePlace_le_prod_infinitePlace`: the product formula bounds the
  inverse product over a finite set of finite places when the element is integral elsewhere.
* `TauCeti.GlobalNumberFields.finprod_eq_prod_sum_infinitePlace`: a product over the places
  that is supported on a finite set `S` of finite places and the infinite places is a finite
  product indexed by `S ⊕ InfinitePlace K`.
* `TauCeti.GlobalNumberFields.hasFiniteMulSupport_iSup_normalizedAbsValue`: a nonzero tuple has
  largest normalized absolute value `1` at all but finitely many places.
* `TauCeti.GlobalNumberFields.one_lt_prod_infinitePlace_pow_mult`: a nonzero algebraic integer
  that is not a unit has `∏ u, u π ^ mult u > 1` over the infinite places `u`.

## References

* J. W. S. Cassels and A. Fröhlich, eds., *Algebraic Number Theory*, Chapter II.
* J. Neukirch, *Algebraic Number Theory*, Chapter III.
* J.-H. Evertse and R. G. Ferretti, *A further improvement of the quantitative Subspace
  Theorem*, Ann. of Math. 177 (2013), §1.1 (for `normAbs`).
-/

public section

open Function IsDedekindDomain NumberField
open scoped NNReal NumberField

namespace TauCeti.GlobalNumberFields

variable (K : Type*) [Field K] [NumberField K]

/-- A place of a number field `K`: either a finite place, indexed by a height one prime of `𝓞 K`,
or an infinite place.  This is an abbreviation for the disjoint union of Mathlib's two indexing
types; it is the uniform vocabulary in which statements ranging over *all* places of `K` (the
product formula, the restricted product defining the adeles, the idele norm) are phrased. -/
abbrev Place : Type _ := HeightOneSpectrum (𝓞 K) ⊕ InfinitePlace K

variable {K}

/-- The normalized absolute value at a place of a number field: the `v`-adic absolute value at a
finite place `v`, and `w x ^ w.mult` at an infinite place `w`, so that a real place contributes
`|x|` and a complex place contributes `|x| ^ 2`.

At a complex place this is not subadditive, so it is bundled as a `MonoidWithZeroHom` rather than
as an `AbsoluteValue`. -/
noncomputable def normalizedAbsValue : Place K → K →*₀ ℝ
  | .inl v => (NumberField.HeightOneSpectrum.adicAbv K v).toMonoidWithZeroHom
  | .inr w =>
    { toFun x := w x ^ w.mult
      map_zero' := by simp [zero_pow InfinitePlace.mult_ne_zero]
      map_one' := by simp
      map_mul' x y := by simp [mul_pow] }

@[simp]
theorem normalizedAbsValue_inl (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    normalizedAbsValue (Sum.inl v) x = NumberField.HeightOneSpectrum.adicAbv K v x := (rfl)

@[simp]
theorem normalizedAbsValue_inr (w : InfinitePlace K) (x : K) :
    normalizedAbsValue (Sum.inr w) x = w x ^ w.mult := (rfl)

/-- At a real place the normalized absolute value is the absolute value itself. -/
theorem normalizedAbsValue_inr_of_isReal {w : InfinitePlace K} (hw : w.IsReal) (x : K) :
    normalizedAbsValue (Sum.inr w) x = w x := by
  simp [hw.mult_eq_one]

/-- At a complex place the normalized absolute value is the *square* of the absolute value. -/
theorem normalizedAbsValue_inr_of_isComplex {w : InfinitePlace K} (hw : w.IsComplex) (x : K) :
    normalizedAbsValue (Sum.inr w) x = w x ^ 2 := by
  simp [hw.mult_eq_two]

/-- The normalized absolute value at an infinite place, computed through a complex embedding
defining the place. -/
theorem normalizedAbsValue_inr_eq_norm_embedding (w : InfinitePlace K) (x : K) :
    normalizedAbsValue (Sum.inr w) x = ‖w.embedding x‖ ^ w.mult := by
  rw [normalizedAbsValue_inr, InfinitePlace.norm_embedding_eq]

/-- The normalized absolute value at a finite place `v` is the norm in the `v`-adic completion. -/
theorem normalizedAbsValue_inl_eq_norm_coe (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    normalizedAbsValue (Sum.inl v) x = ‖(x : v.adicCompletion K)‖ := by
  rw [normalizedAbsValue_inl, ← FinitePlace.norm_embedding, FinitePlace.embedding_apply]

theorem normalizedAbsValue_nonneg (v : Place K) (x : K) : 0 ≤ normalizedAbsValue v x := by
  cases v with
  | inl v => exact (NumberField.HeightOneSpectrum.adicAbv K v).nonneg x
  | inr w => exact pow_nonneg (apply_nonneg w x) _

theorem normalizedAbsValue_eq_zero (v : Place K) {x : K} :
    normalizedAbsValue v x = 0 ↔ x = 0 :=
  map_eq_zero _

theorem normalizedAbsValue_pos (v : Place K) {x : K} (hx : x ≠ 0) :
    0 < normalizedAbsValue v x :=
  (normalizedAbsValue_nonneg v x).lt_of_ne fun h ↦ hx ((normalizedAbsValue_eq_zero v).mp h.symm)

section Integers

variable (v : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K)

/-- An algebraic integer has normalized absolute value at most `1` at every finite place. -/
theorem normalizedAbsValue_inl_algebraMap_le_one :
    normalizedAbsValue (Sum.inl v) (algebraMap (𝓞 K) K x) ≤ 1 := by
  rw [normalizedAbsValue_inl, ← FinitePlace.norm_embedding]
  exact FinitePlace.norm_le_one K v x

/-- An algebraic integer has normalized absolute value exactly `1` at a finite place precisely
when it avoids the corresponding prime. -/
theorem normalizedAbsValue_inl_algebraMap_eq_one_iff :
    normalizedAbsValue (Sum.inl v) (algebraMap (𝓞 K) K x) = 1 ↔ x ∉ v.asIdeal := by
  rw [normalizedAbsValue_inl, ← FinitePlace.norm_embedding]
  exact FinitePlace.norm_eq_one_iff_notMem K v x

/-- At a finite place, having normalized absolute value at most `1` is having `v`-adic valuation
at most `1`. -/
theorem normalizedAbsValue_inl_le_one_iff (y : K) :
    normalizedAbsValue (Sum.inl v) y ≤ 1 ↔ v.valuation K y ≤ 1 := by
  simpa only [normalizedAbsValue_inl, FinitePlace.mk_apply, FinitePlace.norm_embedding]
    using FinitePlace.mk_apply_le_one_iff v y

/-- An element of a number field is an algebraic integer exactly when its normalized absolute
value is at most `1` at every finite place. -/
theorem forall_normalizedAbsValue_inl_le_one_iff (y : K) :
    (∀ v : HeightOneSpectrum (𝓞 K), normalizedAbsValue (Sum.inl v) y ≤ 1) ↔
      y ∈ (algebraMap (𝓞 K) K).range := by
  refine ⟨fun h ↦ IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K y
    fun v ↦ (normalizedAbsValue_inl_le_one_iff v y).mp (h v), ?_⟩
  rintro ⟨z, rfl⟩ v
  exact normalizedAbsValue_inl_algebraMap_le_one v z

open Ideal in
/-- The normalized absolute value of a nonzero algebraic integer at a finite place, explicitly:
the ideal norm of the prime, raised to minus the multiplicity of that prime in the principal ideal
generated by the integer. -/
theorem normalizedAbsValue_inl_algebraMap_eq_absNorm_zpow (hx : x ≠ 0) :
    normalizedAbsValue (Sum.inl v) (algebraMap (𝓞 K) K x) =
      (absNorm v.asIdeal : ℝ) ^ (-(multiplicity v.asIdeal (span {x}) : ℤ)) := by
  have h := FinitePlace.apply_mul_absNorm_pow_eq_one (FinitePlace.mk v) hx
  rw [FinitePlace.maximalIdeal_mk, FinitePlace.mk_apply, FinitePlace.norm_embedding] at h
  rw [normalizedAbsValue_inl, zpow_neg, zpow_natCast]
  exact eq_inv_of_mul_eq_one_left h

end Integers

variable {x : K}

/-- A nonzero element of a number field lies outside all but finitely many height one primes,
so its `v`-adic absolute values are almost all `1`. -/
theorem hasFiniteMulSupport_adicAbv (hx : x ≠ 0) :
    HasFiniteMulSupport fun v : HeightOneSpectrum (𝓞 K) ↦
      NumberField.HeightOneSpectrum.adicAbv K v x := by
  refine Set.Finite.subset
    (Set.Finite.image FinitePlace.maximalIdeal (FinitePlace.hasFiniteMulSupport hx)) ?_
  intro v hv
  refine ⟨FinitePlace.mk v, ?_, FinitePlace.maximalIdeal_mk v⟩
  simpa [FinitePlace.mk_apply, FinitePlace.norm_embedding] using hv

/-- A nonzero element of a number field has normalized absolute value `1` at all but finitely
many places. -/
theorem hasFiniteMulSupport_normalizedAbsValue (hx : x ≠ 0) :
    HasFiniteMulSupport fun v : Place K ↦ normalizedAbsValue v x :=
  hasFiniteMulSupport_sum_type (hasFiniteMulSupport_adicAbv hx) (Set.toFinite _)

/-- The finite part of the product formula, indexed by the height one primes of `𝓞 K`. -/
theorem finprod_normalizedAbsValue_inl (hx : x ≠ 0) :
    ∏ᶠ v : HeightOneSpectrum (𝓞 K), normalizedAbsValue (Sum.inl v) x =
      |(Algebra.norm ℚ) x|⁻¹ := by
  have h (v : HeightOneSpectrum (𝓞 K)) : normalizedAbsValue (Sum.inl v) x =
      (FinitePlace.equivHeightOneSpectrum.symm v) x := by
    rw [normalizedAbsValue_inl, FinitePlace.equivHeightOneSpectrum_symm_apply,
      FinitePlace.norm_embedding]
  rw [finprod_congr h,
    finprod_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := K)).symm
      (f := fun w : FinitePlace K ↦ w x),
    FinitePlace.prod_eq_inv_abs_norm hx]

/-- The infinite part of the product formula: the normalized absolute values of `x` at the
infinite places multiply to `|N_{K/ℚ}(x)|`. -/
theorem prod_normalizedAbsValue_inr (x : K) :
    ∏ w : InfinitePlace K, normalizedAbsValue (Sum.inr w) x = |(Algebra.norm ℚ) x| := by
  simp only [normalizedAbsValue_inr]
  rw [InfinitePlace.prod_eq_abs_norm, Rat.cast_abs]

/-- For an algebraic integer `x` and a finite set `S` of finite places of `K`, the product of the
normalized absolute values `‖x‖_v` over `S` is at least `|N_{K/ℚ}(x)|⁻¹`, which for `x ≠ 0` is the
product over all finite places: the factors outside `S` are at most `1`. For `x = 0` the left
side is `0⁻¹ = 0`. -/
theorem inv_abs_norm_le_prod_normalizedAbsValue_inl (x : 𝓞 K)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ((|Algebra.norm ℚ (algebraMap (𝓞 K) K x)|⁻¹ : ℚ) : ℝ) ≤
      ∏ v ∈ S, normalizedAbsValue (.inl v) (algebraMap (𝓞 K) K x) := by
  rcases eq_or_ne (algebraMap (𝓞 K) K x) 0 with hx' | hx'
  · simp [hx']
  rw [← finprod_normalizedAbsValue_inl hx']
  exact Finset.finprod_le_prod_of_le_one₀ S
    (by simpa only [normalizedAbsValue_inl] using hasFiniteMulSupport_adicAbv hx')
    (fun v ↦ normalizedAbsValue_nonneg _ _) fun v _ ↦ normalizedAbsValue_inl_algebraMap_le_one v x

/-- **The product formula** for a number field, as a single product over all of its places, finite
and infinite, of the normalized absolute values. -/
theorem finprod_normalizedAbsValue_eq_one (hx : x ≠ 0) :
    ∏ᶠ v : Place K, normalizedAbsValue v x = 1 := by
  rw [finprod_sum_type _ (hasFiniteMulSupport_adicAbv hx) (Set.toFinite _),
    finprod_normalizedAbsValue_inl hx, finprod_eq_prod_of_fintype, prod_normalizedAbsValue_inr]
  have h0 : |(Algebra.norm ℚ) x| ≠ 0 := by simpa [Algebra.norm_eq_zero_iff] using hx
  rw [← Rat.cast_mul, inv_mul_cancel₀ h0, Rat.cast_one]

/-- A tuple of elements of a number field which is not identically zero has, at all but finitely
many places, largest normalized absolute value `1`. -/
theorem hasFiniteMulSupport_iSup_normalizedAbsValue {ι : Type*} [Finite ι] {y : ι → K}
    (hy : y ≠ 0) : HasFiniteMulSupport fun v : Place K ↦ ⨆ i, normalizedAbsValue v (y i) := by
  refine hasFiniteMulSupport_sum_type ?_ (Set.toFinite _)
  convert (FinitePlace.hasFiniteMulSupport_iSup hy).comp_of_injective
    FinitePlace.equivHeightOneSpectrum.symm.injective
  ext v
  simp [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding]

/-! ### The degree-normalized absolute value -/

/-- The degree-normalized absolute value `|x|_v = normalizedAbsValue v x ^ (1 / [K : ℚ])` at a
place `v` of a number field `K`. At an infinite place `w` it is `w x ^ (mult w / [K : ℚ])`
(`normAbs_inr`), and at a finite place it is the `[K : ℚ]`-th root of the `v`-adic absolute value
(`normAbs_inl`).

This is the normalization of Evertse–Ferretti, in which the product of the local factors of a
height is the absolute height: it does not change when `K` is replaced by a finite extension. -/
noncomputable def normAbs (v : Place K) : K →*₀ ℝ where
  toFun x := normalizedAbsValue v x ^ ((1 : ℝ) / Module.finrank ℚ K)
  map_zero' := by
    rw [map_zero, Real.zero_rpow]
    exact one_div_ne_zero (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')
  map_one' := by simp
  map_mul' x y := by
    rw [map_mul, Real.mul_rpow (normalizedAbsValue_nonneg v x) (normalizedAbsValue_nonneg v y)]

theorem normAbs_apply (v : Place K) (x : K) :
    normAbs v x = normalizedAbsValue v x ^ ((1 : ℝ) / Module.finrank ℚ K) := (rfl)

/-- At a finite place `v`, the degree-normalized absolute value is the `[K : ℚ]`-th root of the
`v`-adic absolute value. -/
@[simp]
theorem normAbs_inl (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    normAbs (Sum.inl v) x =
      NumberField.HeightOneSpectrum.adicAbv K v x ^ ((1 : ℝ) / Module.finrank ℚ K) := (rfl)

/-- At an infinite place `w`, the degree-normalized absolute value is `w x ^ (mult w / [K : ℚ])`.
-/
@[simp]
theorem normAbs_inr (w : InfinitePlace K) (x : K) :
    normAbs (Sum.inr w) x = w x ^ ((w.mult : ℝ) / Module.finrank ℚ K) := by
  rw [normAbs_apply, normalizedAbsValue_inr, ← Real.rpow_natCast,
    ← Real.rpow_mul (apply_nonneg w x), mul_one_div]

/-- Negation does not change a degree-normalized absolute value. -/
@[simp]
theorem normAbs_neg (v : Place K) (x : K) : normAbs v (-x) = normAbs v x := by
  cases v with
  | inl v => simp
  | inr w => simp [← InfinitePlace.norm_embedding_eq]

theorem normAbs_nonneg (v : Place K) (x : K) : 0 ≤ normAbs v x :=
  Real.rpow_nonneg (normalizedAbsValue_nonneg v x) _

theorem normAbs_pos (v : Place K) {x : K} (hx : x ≠ 0) : 0 < normAbs v x :=
  Real.rpow_pos_of_pos (normalizedAbsValue_pos v hx) _

/-- The logarithm of the degree-normalized absolute value `|x|_v` is the logarithm of the
normalized absolute value `‖x‖_v` divided by `[K : ℚ]`. -/
theorem log_normAbs (v : Place K) (x : K) :
    Real.log (normAbs v x) = Real.log (normalizedAbsValue v x) / Module.finrank ℚ K := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [normAbs_apply, Real.log_rpow (normalizedAbsValue_pos v hx), one_div_mul_eq_div]

/-- At an infinite place `w`, the logarithm of the degree-normalized absolute value is the
logarithm of `w x` with the weight `mult w / [K : ℚ]`. -/
theorem log_normAbs_inr (w : InfinitePlace K) (x : K) :
    Real.log (normAbs (.inr w) x) = w.mult / Module.finrank ℚ K * Real.log (w x) := by
  rw [log_normAbs, normalizedAbsValue_inr, Real.log_pow, mul_div_right_comm]

/-- An algebraic integer has degree-normalized absolute value at most `1` at every finite place. -/
theorem normAbs_inl_le_one_of_isIntegral (v : HeightOneSpectrum (𝓞 K)) {x : K}
    (hx : IsIntegral ℤ x) : normAbs (Sum.inl v) x ≤ 1 := by
  obtain ⟨y, rfl⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 K)).mp hx
  rw [normAbs_apply]
  exact Real.rpow_le_one (normalizedAbsValue_nonneg _ _)
    (normalizedAbsValue_inl_algebraMap_le_one v y) (by positivity)

/-- The `[K : ℚ]`-th power of the degree-normalized absolute value is the normalized absolute
value. -/
theorem normAbs_pow_finrank (v : Place K) (x : K) :
    normAbs v x ^ Module.finrank ℚ K = normalizedAbsValue v x := by
  rw [normAbs_apply, one_div,
    Real.rpow_inv_natCast_pow (normalizedAbsValue_nonneg v x) Module.finrank_pos.ne']

/-- At a finite place `v`, a bound `|x|_v ≤ t` on the degree-normalized absolute value is the bound
`t ^ [K : ℚ]` on the `v`-adic absolute value. -/
theorem normAbs_inl_le_iff (v : HeightOneSpectrum (𝓞 K)) {x : K} {t : ℝ} (ht : 0 ≤ t) :
    normAbs (.inl v) x ≤ t ↔
      NumberField.HeightOneSpectrum.adicAbv K v x ≤ t ^ Module.finrank ℚ K := by
  rw [← normalizedAbsValue_inl, ← normAbs_pow_finrank,
    pow_le_pow_iff_left₀ (normAbs_nonneg _ _) ht Module.finrank_pos.ne']

/-- The `[K : ℚ]`-th power of the largest degree-normalized absolute value of a tuple is
its largest normalized absolute value. -/
theorem iSup_normAbs_pow_finrank {ι : Type*} (v : Place K) (y : ι → K) :
    (⨆ i, normAbs v (y i)) ^ Module.finrank ℚ K = ⨆ i, normalizedAbsValue v (y i) := by
  rw [Real.iSup_pow_of_ne_zero (fun i ↦ normAbs_nonneg v (y i)) Module.finrank_pos.ne']
  simp_rw [normAbs_pow_finrank]

/-- A tuple of elements of a number field which is not identically zero has, at all but finitely
many places, largest degree-normalized absolute value `1`. -/
theorem hasFiniteMulSupport_iSup_normAbs {ι : Type*} [Finite ι] {y : ι → K} (hy : y ≠ 0) :
    HasFiniteMulSupport fun v : Place K ↦ ⨆ i, normAbs v (y i) := by
  refine (hasFiniteMulSupport_iSup_normalizedAbsValue hy).of_eq_one_iff fun v ↦ ?_
  rw [← iSup_normAbs_pow_finrank, pow_eq_one_iff_of_nonneg
    (Real.iSup_nonneg fun i ↦ normAbs_nonneg v (y i)) Module.finrank_pos.ne']

/-- A nonzero element of a number field has degree-normalized absolute value `1` at all but
finitely many places. -/
theorem hasFiniteMulSupport_normAbs (hx : x ≠ 0) :
    HasFiniteMulSupport fun v : Place K ↦ normAbs v x :=
  (hasFiniteMulSupport_normalizedAbsValue hx).subset fun v hv h ↦
    hv (by beta_reduce at h ⊢; rw [normAbs_apply, h, Real.one_rpow])

/-- **The product formula** for the degree-normalized absolute values of a number field. -/
theorem finprod_normAbs_eq_one (hx : x ≠ 0) : ∏ᶠ v : Place K, normAbs v x = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (finprod_nonneg fun v ↦ normAbs_nonneg v x)
    (Module.finrank_pos (R := ℚ) (M := K)).ne', finprod_pow (hasFiniteMulSupport_normAbs hx)]
  simp_rw [normAbs_pow_finrank]
  exact finprod_normalizedAbsValue_eq_one hx

/-- **The product formula** for the degree-normalized absolute values, split into a finite product
over the infinite places and a product over the finite places, with the finite factors written as
norms in the completions `v.adicCompletion K`. -/
theorem prod_rpow_mul_finprod_rpow_eq_one (hx : x ≠ 0) :
    (∏ w : InfinitePlace K, w x ^ ((w.mult : ℝ) / Module.finrank ℚ K)) *
      ∏ᶠ v : HeightOneSpectrum (𝓞 K),
        ‖algebraMap K (v.adicCompletion K) x‖ ^ ((1 : ℝ) / Module.finrank ℚ K) = 1 := by
  have h := finprod_normAbs_eq_one hx
  rw [finprod_sum_type _ ((hasFiniteMulSupport_normAbs hx).comp_of_injective
    Sum.inl_injective) (Set.toFinite _),
    finprod_eq_prod_of_fintype (fun w : InfinitePlace K ↦ normAbs (.inr w) x)] at h
  simp only [normAbs_inl, normAbs_inr] at h
  rw [mul_comm]
  refine Eq.trans ?_ h
  congr 1
  refine finprod_congr fun v ↦ ?_
  rw [FinitePlace.norm_algebraMap_adicCompletion_eq_adicAbv]

/-- If `b v` bounds the `v`-adic absolute value of `x ≠ 0` at every finite place `v`, then the
product of the normalized absolute values of `x` at the infinite places and of the `b v` is at
least `1`, by the product formula. -/
theorem one_le_prod_mul_finprod_of_norm_le (hx : x ≠ 0) {b : HeightOneSpectrum (𝓞 K) → ℝ}
    (hb : HasFiniteMulSupport b) (h : ∀ v, ‖algebraMap K (v.adicCompletion K) x‖ ≤ b v) :
    1 ≤ (∏ w : InfinitePlace K, w x ^ w.mult) * ∏ᶠ v, b v := by
  rw [← finprod_normalizedAbsValue_eq_one hx,
    finprod_sum_type _ (hasFiniteMulSupport_adicAbv hx) (Set.toFinite _),
    finprod_eq_prod_of_fintype (fun w : InfinitePlace K ↦ normalizedAbsValue (.inr w) x), mul_comm]
  simp only [normalizedAbsValue_inr]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun w _ ↦ by positivity)
  refine finprod_le_finprod₀ (hasFiniteMulSupport_adicAbv hx)
    (fun v ↦ normalizedAbsValue_nonneg _ x) hb fun v ↦ ?_
  rw [normalizedAbsValue_inl, ← FinitePlace.norm_algebraMap_adicCompletion_eq_adicAbv]
  exact h v

/-- A function on the places which is `1` at every finite place outside a finite set `S` has
product over all places equal to its product over the places of `S` and the infinite places. -/
theorem finprod_eq_prod_sum_infinitePlace {M : Type*} [CommMonoid M]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (f : Place K → M)
    (hf : ∀ v ∉ S, f (Sum.inl v) = 1) :
    ∏ᶠ v, f v = ∏ v : S ⊕ InfinitePlace K, f (v.map Subtype.val id) := by
  classical
  rw [finprod_eq_prod_of_mulSupport_subset f (s := S.disjSum Finset.univ) ?_,
    Finset.prod_disjSum, Fintype.prod_sum_type, ← S.prod_coe_sort]
  · simp
  · rintro (v | v) hv
    · exact Finset.inl_mem_disjSum.mpr (by_contra fun h ↦ hv (hf v h))
    · simp

/-- A nonzero algebraic integer `π` that is not a unit has `∏ u, u π ^ mult u > 1` over the
infinite places `u`: the product is the absolute value of the norm of `π`, a nonzero integer
other than `±1`. -/
theorem one_lt_prod_infinitePlace_pow_mult {π : 𝓞 K} (hπ0 : π ≠ 0) (hπ : ¬IsUnit π) :
    1 < ∏ u : InfinitePlace K, u (π : K) ^ u.mult := by
  rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
  have h0 : Algebra.norm ℤ π ≠ 0 := Algebra.norm_ne_zero_iff.2 hπ0
  have h1 : |Algebra.norm ℤ π| ≠ 1 := fun h ↦ hπ <| NumberField.isUnit_iff_norm.2 <| by
    rw [NumberField.RingOfIntegers.coe_norm, ← Algebra.coe_norm_int]
    exact_mod_cast h
  exact_mod_cast (Int.one_le_abs h0).lt_of_ne h1.symm

end TauCeti.GlobalNumberFields

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- For an element integral outside `T`, the inverse product of its finite absolute values
at `T` is bounded by the archimedean product, with the complex places counted twice. -/
theorem prod_inv_finitePlace_le_prod_infinitePlace {T : Finset (FinitePlace K)} {y : K}
    (hy : y ≠ 0) (hT : ∀ v ∉ T, v y ≤ 1) :
    ∏ v ∈ T, (v y)⁻¹ ≤ ∏ v : InfinitePlace K, v y ^ v.mult := by
  rw [← inv_eq_of_mul_eq_one_left (prod_abs_eq_one hy), ← finprod_inv_distrib]
  exact T.prod_le_finprod_of_one_le₀ ((FinitePlace.hasFiniteMulSupport hy).fun_comp inv_one)
    (fun v _ ↦ inv_nonneg.mpr (apply_nonneg v y))
    (fun v hv ↦ (one_le_inv₀ (map_pos_of_ne_zero v hy)).mpr (hT v hv))

end NumberField
