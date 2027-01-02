/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.NumberTheory.NumberField.AddChar.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Extension
public import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisAction
public import TauCeti.NumberTheory.NumberField.Global.Adeles.InfinitePlace
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.AddChar
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.FractionalIdeal

import TauCeti.Algebra.Group.AddChar.Prod
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
import TauCeti.NumberTheory.NumberField.InfinitePlace.Trace

/-!
# The standard additive character of the adeles of a number field

Let `K` be a number field, with adele ring `𝔸 = K∞ × 𝔸ᶠ`, integral finite adeles `Ô`, and let
`e(t) = exp (2πi t)`. This file constructs the standard additive character `ψ` of `𝔸`, trivial on
the diagonal copy of `K`, as the product of a finite and an infinite part.

* The finite part `ψ_f = finiteAdeleAddChar K` is the character of `𝔸ᶠ` that is trivial on `Ô` and
  equals `e(Tr_{K/ℚ} a)` at `a ∈ K`. It exists and is unique because `𝔸ᶠ = K + Ô` and
  `K ∩ Ô = 𝓞 K`, while `Tr_{K/ℚ}` takes integer values on `𝓞 K`; it is the extension
  `IsDedekindDomain.FiniteAdeleRing.extendAddChar` of the trace character
  `TauCeti.numberFieldTraceChar K`. It is locally constant, and the `z ∈ 𝔸ᶠ` with `ψ_f (z u) = 1`
  for every `u ∈ Ô` form the inverse different times `Ô`.
* The infinite part `ψ_∞ = infiniteAdeleAddChar K` is `x ↦ e(-∑_w Tr_{K_w/ℝ} x_w)`, where the
  local trace `Tr_{K_w/ℝ}` is the identity at a real place and `z ↦ z + conj z = 2 Re z` at a
  complex place, read in `ℂ` through the embedding of the completion `K_w`.
* The standard character is `ψ (x) = ψ_∞ (x_∞) · ψ_f (x_f)` (`adeleAddChar K`). At `a ∈ K` the two
  parts are `e(-Tr_{K/ℚ} a)` and `e(Tr_{K/ℚ} a)`, because `Tr_{K/ℚ} a = ∑_w Tr_{K_w/ℝ} a`
  (`TauCeti.NumberField.InfinitePlace.sum_mult_mul_re_embedding_eq_trace`); so `ψ` is trivial
  on `K`.

When `K` is totally complex, `ψ (x) = e(-∑_w 2 Re x_w) · ψ_f (x_f)`
(`adeleAddChar_apply_of_isTotallyComplex`). The real part does not depend on which of the two
complex embeddings above `w` identifies `K_w` with `ℂ`.

## Main definitions

* `TauCeti.GlobalNumberFields.finiteAdeleAddChar`: the standard character `ψ_f` of the finite
  adeles.
* `TauCeti.GlobalNumberFields.infiniteAdeleTrace`: the trace `∑_w Tr_{K_w/ℝ}` of the infinite
  adeles.
* `TauCeti.GlobalNumberFields.infiniteAdeleAddChar`: the character `e(-∑_w Tr_{K_w/ℝ} x_w)` of the
  infinite adeles.
* `TauCeti.GlobalNumberFields.adeleAddChar`: the standard character `ψ` of the adeles.

## Main results

* `TauCeti.GlobalNumberFields.finiteAdeleAddChar_algebraMap`,
  `TauCeti.GlobalNumberFields.finiteAdeleAddChar_apply_of_mem_integralAdeles`: `ψ_f` is
  `e(Tr_{K/ℚ} ·)` on `K` and trivial on `Ô`.
* `TauCeti.GlobalNumberFields.eq_finiteAdeleAddChar_iff`: these two properties characterize `ψ_f`.
* `TauCeti.GlobalNumberFields.exists_finiteAdeleAddChar_eq_fourierChar`: the values of `ψ_f` are
  `exp (2πi q)` with `q ∈ ℚ`.
* `TauCeti.GlobalNumberFields.finiteAdeleAddChar_finiteAdeleEquiv`: `ψ_f` is invariant under
  transport along isomorphisms of number fields.
* `TauCeti.GlobalNumberFields.continuous_finiteAdeleAddChar`: `ψ_f` is continuous, and so is the
  pairing `(x, y) ↦ ψ_f (x y)` (`TauCeti.GlobalNumberFields.continuous_finiteAdeleAddChar_mul`).
* `TauCeti.GlobalNumberFields.forall_finiteAdeleAddChar_mul_eq_one_iff`: the annihilator of `Ô`
  under `(z, u) ↦ ψ_f (z u)` is the finite adelic ideal of the inverse different.
* `TauCeti.GlobalNumberFields.forall_finiteAdeleAddChar_neg_mul_inv_eq_one_iff`: `Ô` is self-dual
  for the character `x ↦ ψ_f (-x / ϖ)`, where `ϖ` generates the different.
* `TauCeti.GlobalNumberFields.algebraMap_mul_mem_integralAdeles_of_mem_differentIdeal`:
  the elements of the different multiply that annihilator into `Ô`.
* `TauCeti.GlobalNumberFields.finiteAdeleAddChar_finiteAdeleExtension_mul_eq_one`,
  `TauCeti.GlobalNumberFields.finiteAdeleAddChar_zhatUnitsMap_mul_eq_one_iff`: the kernel of `ψ_f`
  is stable under multiplication by the integral finite adeles `Ô_ℚ` of `ℚ`, and units of `Ô_ℚ`
  do not change it.
* `TauCeti.GlobalNumberFields.infiniteAdeleTrace_algebraMap`: on `K` the trace of the infinite
  adeles is `Tr_{K/ℚ}`.
* `TauCeti.GlobalNumberFields.adeleAddChar_algebraMap_mul`: on `ξ y` with `ξ ∈ K`, `ψ` is
  `ψ_∞ (ξ y_∞) · ψ_f (ξ y_f)`.
* `TauCeti.GlobalNumberFields.adeleAddChar_algebraMap`: `ψ` is trivial on `K`.
* `TauCeti.GlobalNumberFields.continuous_adeleAddChar`: `ψ` is continuous.
* `TauCeti.GlobalNumberFields.isIntegral_mul_of_forall_adeleAddChar_mulShift_eq_one`,
  `TauCeti.GlobalNumberFields.exists_adeleAddChar_mulShift_eq_neg_one`: for `c ∈ K`, the values of
  `ψ (a ·)`, `a ∈ K`, on `c` times small finite adeles bound the denominator of `c`, and its values
  on `c` times small infinite adeles detect the archimedean absolute values of `c`.
* `TauCeti.GlobalNumberFields.adeleAddChar_apply_of_isTotallyComplex`: the formula for `ψ` over a
  totally complex field.
* `TauCeti.GlobalNumberFields.infiniteAdeleAddChar_half_mul`: over a totally complex field,
  `ψ_∞(½ x) = 𝐞(-∑_v Re x_v)`, with the case `x = r c` for real components `r` and `c ∈ K`
  (`TauCeti.GlobalNumberFields.infiniteAdeleAddChar_half_infiniteAdeleOfReals_mul_algebraMap`).

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in
  J. W. S. Cassels and A. Fröhlich, eds., *Algebraic Number Theory* (1967).
* grh-lean (https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic PBC), file
  `grh/src/Lib/Adelic/Adeles/StrongApproximation.lean`:
  `exists_finiteAdeleAddChar_eq_fourierChar` is adapted from `New.exists_ψf_eq_fourierChar`, and
  `adeleAddChar_algebraMap_mul` plays the role of `New.stdAddChar_eq_mul_ψf` there, for the
  standard character of a totally complex field; file
  `grh/src/Lib/Shimura/ThetaModuli/PELThetaTori.lean`:
  `finiteAdeleAddChar_zhatUnitsMap_mul_eq_one_iff` follows `New.Variety.ψf_unit_mul_eq_one_iff`
  and its density argument; file `grh/src/Lib/Shimura/IntegralModel/PELDataExistence.lean`:
  `algebraMap_mul_mem_integralAdeles_of_mem_differentIdeal` is the direction of
  `New.forall_ψf_mul_eq_one_iff` used there in `New.Variety.map_dualOfIntegral_le_torsionBySet`.

## Attribution

`TauCeti.GlobalNumberFields.infiniteAdeleAddChar_half_mul` and
`TauCeti.GlobalNumberFields.infiniteAdeleAddChar_half_infiniteAdeleOfReals_mul_algebraMap` are
steps of `integral_gaussian_fourierCoeff_eq_mul_normDensity` in
`src/Lib/SiegelWeil/OneVector/SiegelClassSum.lean` of
https://github.com/leanprover-community/riemann-hypothesis
at commit `bc0e48a9c6` (Apache 2.0), which descends from grh-lean.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.InfinitePlace
open scoped NumberField.AdeleRing nonZeroDivisors

namespace TauCeti.GlobalNumberFields

variable (K : Type*) [Field K] [NumberField K]

/-! ### The finite part -/

/-- **The standard additive character `ψ_f` of the finite adeles** of a number field `K`: the
character of `𝔸ᶠ[K]` that is trivial on the integral finite adeles and equals
`exp (2πi Tr_{K/ℚ} a)` at `a ∈ K` (`eq_finiteAdeleAddChar_iff`). Its value at `a` is
`exp (2πi Tr_{K/ℚ} x)` for any `x ∈ K` such that `a - x` is integral at every finite place. -/
def finiteAdeleAddChar : AddChar (FiniteAdeleRing (𝓞 K) K) Circle :=
  extendAddChar (numberFieldTraceChar K) (numberFieldTraceChar_algebraMap K)

variable {K}

/-- The value of `ψ_f` at a finite adele `a` is `exp (2πi Tr_{K/ℚ} x)` for every `x ∈ K` such that
`a - x` is an integral finite adele. -/
theorem finiteAdeleAddChar_apply_of_sub_mem {a : FiniteAdeleRing (𝓞 K) K} {x : K}
    (hx : a - algebraMap K (FiniteAdeleRing (𝓞 K) K) x ∈ integralAdeles (𝓞 K) K) :
    finiteAdeleAddChar K a = numberFieldTraceChar K x :=
  extendAddChar_apply_of_sub_mem _ _ hx

/-- **The values of `ψ_f` are rational phases**: `ψ_f (a) = exp (2πi q)` with `q ∈ ℚ`, namely
`q = Tr_{K/ℚ} x` for any `x ∈ K` with `a - x` integral. -/
theorem exists_finiteAdeleAddChar_eq_fourierChar (a : FiniteAdeleRing (𝓞 K) K) :
    ∃ q : ℚ, finiteAdeleAddChar K a = Real.fourierChar q := by
  obtain ⟨x, -, hx⟩ := exists_algebraMap_mem_and_sub_mem_integralAdeles a Filter.univ_mem
  exact ⟨Algebra.trace ℚ K x, by
    rw [finiteAdeleAddChar_apply_of_sub_mem (sub_mem_comm_iff.mp hx), numberFieldTraceChar_apply]⟩

/-- On the diagonal copy of `K`, `ψ_f` is `x ↦ exp (2πi Tr_{K/ℚ} x)`. -/
@[simp]
theorem finiteAdeleAddChar_algebraMap (x : K) :
    finiteAdeleAddChar K (algebraMap K (FiniteAdeleRing (𝓞 K) K) x) = numberFieldTraceChar K x :=
  extendAddChar_algebraMap _ _ x

/-- `ψ_f` is trivial on the integral finite adeles. -/
@[simp]
theorem finiteAdeleAddChar_apply_of_mem_integralAdeles {a : FiniteAdeleRing (𝓞 K) K}
    (ha : a ∈ integralAdeles (𝓞 K) K) : finiteAdeleAddChar K a = 1 :=
  extendAddChar_apply_of_mem_integralAdeles _ _ ha

/-- `ψ_f` is invariant under translation by an integral finite adele. -/
theorem finiteAdeleAddChar_add_of_mem_integralAdeles {a o : FiniteAdeleRing (𝓞 K) K}
    (ho : o ∈ integralAdeles (𝓞 K) K) : finiteAdeleAddChar K (a + o) = finiteAdeleAddChar K a :=
  extendAddChar_add_of_mem_integralAdeles _ _ ho

/-- `ψ_f` is invariant under transport of finite adeles along an isomorphism `e : K ≃ L` of number
fields: `ψ_L (e a) = ψ_K a`. -/
theorem finiteAdeleAddChar_finiteAdeleEquiv {L : Type*} [Field L] [NumberField L] (e : K ≃+* L)
    (a : FiniteAdeleRing (𝓞 K) K) :
    finiteAdeleAddChar L (finiteAdeleEquiv K L e a) = finiteAdeleAddChar K a := by
  obtain ⟨x, -, hx⟩ := exists_algebraMap_mem_and_sub_mem_integralAdeles a Filter.univ_mem
  have hx' : a - algebraMap K _ x ∈ integralAdeles (𝓞 K) K := by
    rw [← neg_sub]
    exact neg_mem hx
  have hex : finiteAdeleEquiv K L e a - algebraMap L _ (e x) ∈ integralAdeles (𝓞 L) L := by
    rw [← finiteAdeleEquiv_algebraMap, ← map_sub]
    exact finiteAdeleEquiv_mem_integralAdeles e hx'
  rw [finiteAdeleAddChar_apply_of_sub_mem hex, finiteAdeleAddChar_apply_of_sub_mem hx',
    numberFieldTraceChar_apply, numberFieldTraceChar_apply]
  exact congrArg (fun t : ℚ ↦ Real.fourierChar (t : ℝ))
    (Algebra.trace_eq_of_algEquiv e.toRatAlgEquiv x)

/-- **Characterization of `ψ_f`**: it is the unique additive character of the finite adeles that
is trivial on the integral finite adeles and equals `exp (2πi Tr_{K/ℚ} x)` at every `x ∈ K`. -/
theorem eq_finiteAdeleAddChar_iff {ψ : AddChar (FiniteAdeleRing (𝓞 K) K) Circle} :
    ψ = finiteAdeleAddChar K ↔ (∀ a ∈ integralAdeles (𝓞 K) K, ψ a = 1) ∧
      ∀ x : K, ψ (algebraMap K (FiniteAdeleRing (𝓞 K) K) x) = numberFieldTraceChar K x :=
  eq_extendAddChar_iff _ _

/-- `ψ_f` is locally constant: it is constant on the cosets of the open subgroup of integral finite
adeles. -/
theorem isLocallyConstant_finiteAdeleAddChar : IsLocallyConstant (finiteAdeleAddChar K) :=
  isLocallyConstant_extendAddChar _ _

/-- `ψ_f` is continuous. -/
@[continuity, fun_prop]
theorem continuous_finiteAdeleAddChar : Continuous (finiteAdeleAddChar K) :=
  isLocallyConstant_finiteAdeleAddChar.continuous

/-- The pairing `(x, y) ↦ ψ_f (x y)` is continuous. -/
theorem continuous_finiteAdeleAddChar_mul :
    Continuous fun p : FiniteAdeleRing (𝓞 K) K × FiniteAdeleRing (𝓞 K) K ↦
      finiteAdeleAddChar K (LinearMap.mul (FiniteAdeleRing (𝓞 K) K) (FiniteAdeleRing (𝓞 K) K)
        p.1 p.2) :=
  continuous_finiteAdeleAddChar.comp continuous_mul

/-- **The annihilator of the integral finite adeles under `ψ_f`.** A finite adele `z` satisfies
`ψ_f (z u) = 1` for every integral finite adele `u` exactly when `z` lies in the finite adelic
ideal `𝔇⁻¹ Ô` of the inverse different `𝔇⁻¹ = FractionalIdeal.dual ℤ ℚ 1`. -/
theorem forall_finiteAdeleAddChar_mul_eq_one_iff (z : FiniteAdeleRing (𝓞 K) K) :
    (∀ u ∈ integralAdeles (𝓞 K) K, finiteAdeleAddChar K (z * u) = 1) ↔
      z ∈ finiteAdelicIdeal (Units.mk0 (FractionalIdeal.dual ℤ ℚ 1)
        (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)) := by
  set D := Units.mk0 (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K))
    (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)
  -- the condition on the rational part of `z` says that it lies in the inverse different
  have hdual (x : K) : (∀ r : 𝓞 K, numberFieldTraceChar K (x * algebraMap (𝓞 K) K r) = 1) ↔
      x ∈ (D : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [Units.val_mk0, FractionalIdeal.mem_dual_iff_forall_numberFieldTraceChar_eq_one _
      one_ne_zero]
    simp only [FractionalIdeal.mem_one_iff, forall_exists_index, forall_apply_eq_imp_iff]
  rw [finiteAdeleAddChar, forall_extendAddChar_mul_eq_one_iff]
  simp only [hdual]
  constructor
  · -- `z = x + (z - x)` with `x ∈ 𝔇⁻¹` and `z - x ∈ Ô = Ô · 1 ⊆ 𝔇⁻¹ Ô`
    rintro ⟨x, hx, hzx⟩
    have hone : algebraMap K (FiniteAdeleRing (𝓞 K) K) 1 ∈ finiteAdelicIdeal D :=
      (algebraMap_mem_finiteAdelicIdeal_iff D 1).mpr
        (FractionalIdeal.one_le_dual_one ℤ ℚ (FractionalIdeal.one_mem_one _))
    have hint := mul_mem_finiteAdelicIdeal (mem_finiteAdelicIdeal_one.mpr hzx) hone
    rw [one_mul, map_one, mul_one] at hint
    simpa using add_mem hint ((algebraMap_mem_finiteAdelicIdeal_iff D x).mpr hx)
  · -- `𝔇⁻¹ Ô` is the closure of `𝔇⁻¹`, and `z + Ô` is an open neighbourhood of `z`
    intro hz
    have hcl : z ∈ closure (algebraMap K (FiniteAdeleRing (𝓞 K) K) ''
        (D : FractionalIdeal (𝓞 K)⁰ K)) := by
      rwa [closure_image_algebraMap_fractionalIdeal]
    have hU : IsOpen {y : FiniteAdeleRing (𝓞 K) K | z - y ∈ integralAdeles (𝓞 K) K} :=
      (isOpen_integralAdeles (𝓞 K) K).preimage (by fun_prop)
    obtain ⟨_, hy, x, hx, rfl⟩ := mem_closure_iff.mp hcl _ hU (by simp)
    exact ⟨x, hx, hy⟩

/-- **`Ô` is self-dual for the character `x ↦ ψ_f (-x / ϖ)`**, where `ϖ` generates the different of
`K`: a finite adele `z` is integral exactly when `ψ_f (-(z u) / ϖ) = 1` for every integral finite
adele `u`. Dividing by `ϖ` turns the annihilator `𝔇⁻¹ Ô` of `Ô` under `ψ_f` into `Ô`. -/
theorem forall_finiteAdeleAddChar_neg_mul_inv_eq_one_iff {ϖ : 𝓞 K}
    (hϖ : differentIdeal ℤ (𝓞 K) = Ideal.span {ϖ}) (z : FiniteAdeleRing (𝓞 K) K) :
    (∀ u ∈ integralAdeles (𝓞 K) K,
      finiteAdeleAddChar K (-(z * u) * algebraMap K _ (ϖ : K)⁻¹) = 1) ↔
      z ∈ integralAdeles (𝓞 K) K := by
  have h_diff := coeIdeal_differentIdeal ℤ ℚ K (𝓞 K)
  rw [hϖ, FractionalIdeal.coeIdeal_span_singleton] at h_diff
  have h₀ : algebraMap (𝓞 K) K ϖ ≠ 0 := fun h ↦
    inv_ne_zero (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)
      (h_diff.symm.trans (by rw [h, map_zero]))
  -- the principal idele `t` of `ϖ⁻¹` generates the inverse different
  let t := unitEmbedding (𝓞 K) K (Units.mk0 _ h₀)⁻¹
  have ht : toFractionalIdeal t = Units.mk0 (FractionalIdeal.dual ℤ ℚ 1)
      (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero) := Units.ext <| by
    rw [toFractionalIdeal_unitEmbedding, coe_toPrincipalIdeal, Units.val_inv_eq_inv_val,
      Units.val_mk0, Units.val_mk0, ← FractionalIdeal.spanSingleton_inv, h_diff, inv_inv]
  have ht' : (t : FiniteAdeleRing (𝓞 K) K) = algebraMap K _ (ϖ : K)⁻¹ := by
    rw [unitEmbedding_apply, Units.val_inv_eq_inv_val, Units.val_mk0]
  have h_comm (u : FiniteAdeleRing (𝓞 K) K) :
      -(z * u) * algebraMap K _ (ϖ : K)⁻¹ = -(t * z) * u := by rw [ht']; ring
  simp_rw [h_comm]
  rw [forall_finiteAdeleAddChar_mul_eq_one_iff, neg_mem_iff, mem_finiteAdelicIdeal_iff t ht,
    Units.inv_mul_cancel_left]

/-- **The different times the annihilator of `Ô` is integral.** If `ψ_f (z u) = 1` for every
integral finite adele `u`, then `m z` is an integral finite adele for every `m` in the different
`𝔇` of `K`: `z` lies in `𝔇⁻¹ Ô` (`forall_finiteAdeleAddChar_mul_eq_one_iff`) and `𝔇 𝔇⁻¹ = 1`. -/
theorem algebraMap_mul_mem_integralAdeles_of_mem_differentIdeal {z : FiniteAdeleRing (𝓞 K) K}
    (hz : ∀ u ∈ integralAdeles (𝓞 K) K, finiteAdeleAddChar K (z * u) = 1) {m : 𝓞 K}
    (hm : m ∈ differentIdeal ℤ (𝓞 K)) :
    algebraMap (𝓞 K) (FiniteAdeleRing (𝓞 K) K) m * z ∈ integralAdeles (𝓞 K) K := by
  set D := Units.mk0 (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K))
    (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)
  have hm' : algebraMap K (FiniteAdeleRing (𝓞 K) K) (algebraMap (𝓞 K) K m) ∈
      finiteAdelicIdeal D⁻¹ := by
    rw [algebraMap_mem_finiteAdelicIdeal_iff, Units.val_inv_eq_inv_val, Units.val_mk0,
      ← coeIdeal_differentIdeal ℤ ℚ]
    exact FractionalIdeal.mem_coeIdeal_of_mem _ hm
  have h := mul_mem_finiteAdelicIdeal hm' ((forall_finiteAdeleAddChar_mul_eq_one_iff z).mp hz)
  rwa [inv_mul_cancel, mem_finiteAdelicIdeal_one, ← IsScalarTower.algebraMap_apply] at h

/-- `ψ_f` is trivial at every multiple `c b` of a finite adele `b` at which it is trivial by an
integral finite adele `c ∈ Ô_ℚ` of `ℚ`, read in `𝔸ᶠ[K]` along `ℚ ⊆ K`: this holds for integers
`c`, as `ψ_f (c b) = ψ_f (b) ^ c`, and the integers are dense in `Ô_ℚ`. -/
theorem finiteAdeleAddChar_finiteAdeleExtension_mul_eq_one {b : FiniteAdeleRing (𝓞 K) K}
    (hb : finiteAdeleAddChar K b = 1) (c : integralAdeles ℤ ℚ) :
    finiteAdeleAddChar K (finiteAdeleExtension ℤ ℚ (𝓞 K) K c * b) = 1 := by
  refine (denseRange_algebraMap_integralAdeles ℤ ℚ).induction_on c
    (isClosed_eq (by fun_prop) continuous_const) fun m ↦ ?_
  rw [Subalgebra.coe_algebraMap, eq_intCast, map_intCast, ← zsmul_eq_mul,
    AddChar.map_zsmul_eq_zpow, hb, one_zpow]

/-- **Units of `Ô_ℚ` do not change the kernel of `ψ_f`**: for a unit `ε` of the integral finite
adeles of `ℚ`, read in `𝔸ᶠ[K]` (`NumberField.zhatUnitsMap`), `ψ_f (ε b) = 1` exactly when
`ψ_f (b) = 1`. -/
theorem finiteAdeleAddChar_zhatUnitsMap_mul_eq_one_iff (ε : (integralAdeles ℤ ℚ)ˣ)
    (b : FiniteAdeleRing (𝓞 K) K) :
    finiteAdeleAddChar K (zhatUnitsMap K ε * b) = 1 ↔ finiteAdeleAddChar K b = 1 := by
  constructor
  · intro h
    have hb : (zhatUnitsMap K ε⁻¹ : FiniteAdeleRing (𝓞 K) K) * (zhatUnitsMap K ε * b) = b := by
      rw [← mul_assoc, ← Units.val_mul, ← map_mul]
      simp
    rw [← hb, coe_zhatUnitsMap]
    exact finiteAdeleAddChar_finiteAdeleExtension_mul_eq_one h _
  · intro h
    rw [coe_zhatUnitsMap]
    exact finiteAdeleAddChar_finiteAdeleExtension_mul_eq_one h _

/-! ### The infinite part -/

variable (K)

/-- **The trace of the infinite adeles**, `x ↦ ∑_w Tr_{K_w/ℝ} x_w`: the local trace is the
identity at a real place and `z ↦ z + conj z = 2 Re z` at a complex place, read in `ℂ` through the
embedding of the completion `K_w`. On `K` it is the trace `Tr_{K/ℚ}`
(`infiniteAdeleTrace_algebraMap`). -/
def infiniteAdeleTrace : InfiniteAdeleRing K →+ ℝ where
  toFun x := ∑ w, (w.mult : ℝ) * (Completion.extensionEmbedding w (x w)).re
  map_zero' := by simp
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]

variable {K}

/-- The trace of an infinite adele is `∑_w mult w * Re x_w`, with `x_w` read in `ℂ` through the
embedding of the completion. -/
theorem infiniteAdeleTrace_apply (x : InfiniteAdeleRing K) :
    infiniteAdeleTrace K x = ∑ w, (w.mult : ℝ) * (Completion.extensionEmbedding w (x w)).re :=
  (rfl)

/-- On the diagonal copy of `K`, the trace of the infinite adeles is the trace `Tr_{K/ℚ}`. -/
@[simp]
theorem infiniteAdeleTrace_algebraMap (x : K) :
    infiniteAdeleTrace K (algebraMap K (InfiniteAdeleRing K) x) = Algebra.trace ℚ K x := by
  rw [infiniteAdeleTrace_apply, ← NumberField.InfinitePlace.sum_mult_mul_re_embedding_eq_trace]
  simp

/-- The trace of the infinite adeles is continuous. -/
@[continuity, fun_prop]
theorem continuous_infiniteAdeleTrace : Continuous (infiniteAdeleTrace K) :=
  (continuous_finsetSum _ fun w _ ↦ continuous_const.mul <| Complex.continuous_re.comp <|
    (Completion.isometry_extensionEmbedding w).continuous.comp (continuous_apply w)).congr
    fun x ↦ (infiniteAdeleTrace_apply x).symm

variable (K)

/-- **The standard additive character of the infinite adeles**, `x ↦ exp (-2πi ∑_w Tr_{K_w/ℝ} x_w)`,
where `Tr_{K_w/ℝ}` is the identity at a real place and `2 Re` at a complex place. On `K` it is
`x ↦ exp (-2πi Tr_{K/ℚ} x)` (`infiniteAdeleAddChar_algebraMap`). -/
def infiniteAdeleAddChar : AddChar (InfiniteAdeleRing K) Circle :=
  Real.fourierChar.compAddMonoidHom (-infiniteAdeleTrace K)

variable {K}

/-- The standard character of the infinite adeles is `exp (-2πi ·)` of their trace. -/
theorem infiniteAdeleAddChar_apply (x : InfiniteAdeleRing K) :
    infiniteAdeleAddChar K x = Real.fourierChar (-infiniteAdeleTrace K x) :=
  (rfl)

/-- On the diagonal copy of `K`, the standard character of the infinite adeles is
`x ↦ exp (-2πi Tr_{K/ℚ} x)`, the inverse of the trace character. -/
@[simp]
theorem infiniteAdeleAddChar_algebraMap (x : K) :
    infiniteAdeleAddChar K (algebraMap K (InfiniteAdeleRing K) x) =
      (numberFieldTraceChar K x)⁻¹ := by
  rw [infiniteAdeleAddChar_apply, infiniteAdeleTrace_algebraMap, numberFieldTraceChar_apply,
    AddChar.map_neg_eq_inv]

/-- The standard character of the infinite adeles is continuous. -/
@[continuity, fun_prop]
theorem continuous_infiniteAdeleAddChar : Continuous (infiniteAdeleAddChar K) :=
  Real.continuous_fourierChar.comp continuous_infiniteAdeleTrace.neg

/-- For a totally complex field, `ψ_∞(½ x) = 𝐞(-∑_v Re x_v)`: the trace of `K_v = ℂ` over `ℝ` is
twice the real part. -/
theorem infiniteAdeleAddChar_half_mul [IsTotallyComplex K] (x : InfiniteAdeleRing K) :
    infiniteAdeleAddChar K (⅟2 * x) =
      Real.fourierChar (-∑ v, (infiniteAdeleToComplex K v x).re) := by
  rw [infiniteAdeleAddChar_apply, infiniteAdeleTrace_apply]
  congr 2
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [IsTotallyComplex.mult_eq, ← infiniteAdeleToComplex_apply, map_mul,
    infiniteAdeleToComplex_invOf_two, ← Complex.ofReal_ofNat, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul, Nat.cast_ofNat, mul_inv_cancel_left₀ two_ne_zero]

/-- For a totally complex field, `ψ_∞(½ r c) = 𝐞(-∑_v r_v Re v(c))` for real components `r` and
`c ∈ K`. -/
theorem infiniteAdeleAddChar_half_infiniteAdeleOfReals_mul_algebraMap [IsTotallyComplex K]
    (r : InfinitePlace K → ℝ) (c : K) :
    infiniteAdeleAddChar K
        (⅟2 * (infiniteAdeleOfReals K r * algebraMap K (InfiniteAdeleRing K) c)) =
      Real.fourierChar (-∑ v, r v * (v.embedding c).re) := by
  simp only [infiniteAdeleAddChar_half_mul, map_mul, infiniteAdeleToComplex_infiniteAdeleOfReals,
    Complex.re_ofReal_mul]
  simp only [infiniteAdeleToComplex_apply, InfiniteAdeleRing.extensionEmbedding_algebraMap_apply]

/-! ### The standard character of the adeles -/

variable (K)

/-- **The standard additive character `ψ` of the adeles** of a number field `K`:
`ψ (x) = ψ_∞ (x_∞) · ψ_f (x_f)`, with `ψ_∞ (x_∞) = exp (-2πi ∑_w Tr_{K_w/ℝ} x_w)` and `ψ_f` the
standard character of the finite adeles. It is trivial on the diagonal copy of `K`
(`adeleAddChar_algebraMap`). -/
def adeleAddChar : AddChar 𝔸[K] Circle :=
  AddChar.coprodEquiv (infiniteAdeleAddChar K, finiteAdeleAddChar K)

variable {K}

/-- The standard character of the adeles is the product of its infinite and finite parts. -/
theorem adeleAddChar_apply (x : 𝔸[K]) :
    adeleAddChar K x = infiniteAdeleAddChar K x.1 * finiteAdeleAddChar K x.2 :=
  AddChar.coprodEquiv_apply _ x

/-- On a multiple `ξ y` with `ξ ∈ K`, the standard character splits into its infinite and finite
factors `ψ_∞ (ξ y_∞) · ψ_f (ξ y_f)`. -/
theorem adeleAddChar_algebraMap_mul (ξ : K) (y : 𝔸[K]) :
    adeleAddChar K (algebraMap K 𝔸[K] ξ * y) =
      infiniteAdeleAddChar K (algebraMap K (InfiniteAdeleRing K) ξ * y.1) *
        finiteAdeleAddChar K (algebraMap K (FiniteAdeleRing (𝓞 K) K) ξ * y.2) := by
  rw [adeleAddChar_apply, Prod.fst_mul, Prod.snd_mul, AdeleRing.algebraMap_fst_def,
    AdeleRing.algebraMap_snd_def]

/-- **The standard character of the adeles is trivial on `K`**: at `x ∈ K` its infinite and finite
parts are `exp (-2πi Tr_{K/ℚ} x)` and `exp (2πi Tr_{K/ℚ} x)`. -/
@[simp]
theorem adeleAddChar_algebraMap (x : K) : adeleAddChar K (algebraMap K 𝔸[K] x) = 1 := by
  rw [adeleAddChar_apply, AdeleRing.algebraMap_fst_def, AdeleRing.algebraMap_snd_def,
    infiniteAdeleAddChar_algebraMap, finiteAdeleAddChar_algebraMap, inv_mul_cancel]

/-- Let `ψ' = ψ (a ·)` with `a ∈ K`, and let `m` lie in the different of `K`. If `ψ' (t c) = 1` for
all adeles `t` which are zero at the infinite places and lie in `b Ô` at the finite places, then
`m a b c` is an algebraic integer. -/
theorem isIntegral_mul_of_forall_adeleAddChar_mulShift_eq_one {ψ : AddChar 𝔸[K] Circle} {a : K}
    (hψ : ψ = (adeleAddChar K).mulShift (algebraMap K 𝔸[K] a)) {m : 𝓞 K}
    (hm : m ∈ differentIdeal ℤ (𝓞 K)) {b c : K}
    (h : ∀ t : 𝔸[K], t.1 = 0 → (∃ u ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K,
      t.2 = algebraMap K 𝔸ᶠ[K] b * u) → ψ (t * algebraMap K 𝔸[K] c) = 1) :
    IsIntegral ℤ (m * (a * b * c)) := by
  have h' := algebraMap_mul_mem_integralAdeles_of_mem_differentIdeal
    (z := algebraMap K 𝔸ᶠ[K] (a * b * c)) (fun u hu ↦ ?_) hm
  · rw [IsScalarTower.algebraMap_apply (𝓞 K) K, ← map_mul,
      FiniteAdeleRing.algebraMap_mem_integralAdeles_iff] at h'
    exact (IsIntegralClosure.isIntegral_iff (A := 𝓞 K)).2 h'
  · let t : 𝔸[K] := (0, algebraMap K 𝔸ᶠ[K] b * u)
    have h1 := h t rfl ⟨u, hu, rfl⟩
    rw [hψ, AddChar.mulShift_apply, adeleAddChar_algebraMap_mul] at h1
    rw [← h1, AdeleRing.fst_mul, zero_mul, mul_zero, AddChar.map_zero_eq_one, one_mul,
      AdeleRing.snd_mul, AdeleRing.algebraMap_snd_def]
    congr 1
    simp only [map_mul]
    ring

/-- Let `ψ' = ψ (a ·)` with `a ∈ K`, let `c ∈ K` with `a c ≠ 0` and let `w` be an infinite place of
`K`. There is an adele `t`, zero at the finite places and of norm at most `|a c|_w⁻¹` at every
infinite place, with `ψ' (t c) = -1`. -/
theorem exists_adeleAddChar_mulShift_eq_neg_one {ψ : AddChar 𝔸[K] Circle} {a : K}
    (hψ : ψ = (adeleAddChar K).mulShift (algebraMap K 𝔸[K] a)) {c : K} (hc : a * c ≠ 0)
    (w : InfinitePlace K) :
    ∃ t : 𝔸[K], t.2 = 0 ∧ (∀ w', ‖t.1 w'‖ ≤ (w (a * c))⁻¹) ∧
      ψ (t * algebraMap K 𝔸[K] c) = -1 := by
  classical
  have hw : 0 < w (a * c) := InfinitePlace.pos_iff.2 hc
  -- An adele is by definition a pair of an infinite and a finite adele, and an infinite adele is by
  -- definition a family over the completions, so the lemmas on `Pi.single` apply to `t`.
  let t : 𝔸[K] :=
    (Pi.single w (algebraMap K (InfiniteAdeleRing K) (((2 * w.mult : ℚ)⁻¹ : ℚ) * (a * c)⁻¹) w), 0)
  have ht : t.1 w = algebraMap K (InfiniteAdeleRing K) (((2 * w.mult : ℚ)⁻¹ : ℚ) * (a * c)⁻¹) w :=
    Pi.single_eq_same _ _
  have ht' {w' : InfinitePlace K} (h : w' ≠ w) : t.1 w' = 0 := Pi.single_eq_of_ne h _
  refine ⟨t, rfl, fun w' ↦ ?_, ?_⟩
  · rcases eq_or_ne w' w with rfl | h
    · rw [ht, InfiniteAdeleRing.norm_algebraMap_apply, map_mul, map_inv₀]
      refine mul_le_of_le_one_left (inv_nonneg.2 hw.le) ?_
      have h1 : (1 : ℝ) ≤ 2 * w'.mult := by
        have : (1 : ℝ) ≤ w'.mult := by exact_mod_cast w'.mult_pos
        linarith
      rw [InfinitePlace.map_ratCast, ← Rat.norm_cast_real, Real.norm_of_nonneg (by positivity)]
      push_cast
      exact inv_le_one_of_one_le₀ h1
    · rw [ht' h, norm_zero]
      positivity
  · -- the only component of `a t c` that is not zero is the one at `w`, which is `(2 [K_w : ℝ])⁻¹`
    have hmul : algebraMap K (InfiniteAdeleRing K) a w *
        (t.1 w * algebraMap K (InfiniteAdeleRing K) c w) =
          algebraMap K (InfiniteAdeleRing K) ((2 * w.mult : ℚ)⁻¹ : ℚ) w := by
      have h : a * (((2 * w.mult : ℚ)⁻¹ : ℚ) * (a * c)⁻¹ * c) = ((2 * w.mult : ℚ)⁻¹ : ℚ) := by
        have ha := left_ne_zero_of_mul hc
        have hc' := right_ne_zero_of_mul hc
        field_simp
      simpa only [ht, map_mul, InfiniteAdeleRing.mul_apply] using
        congrArg (fun x : K ↦ algebraMap K (InfiniteAdeleRing K) x w) h
    have htrace : infiniteAdeleTrace K
        (algebraMap K (InfiniteAdeleRing K) a * (t.1 * algebraMap K (InfiniteAdeleRing K) c)) =
          1 / 2 := by
      have hm : (w.mult : ℝ) ≠ 0 := by exact_mod_cast w.mult_ne_zero
      rw [infiniteAdeleTrace_apply, Finset.sum_eq_single w (fun w' _ h ↦ by simp [ht' h]) (by simp)]
      simp only [InfiniteAdeleRing.mul_apply, hmul,
        InfiniteAdeleRing.extensionEmbedding_algebraMap_apply, map_ratCast, Complex.ratCast_re]
      push_cast
      field_simp
    have hhalf := fourierChar_halfInteger 1 (x := -(1 / 2)) ⟨-1, by norm_num⟩
    have hψt : ψ (t * algebraMap K 𝔸[K] c) = Real.fourierChar (-(1 / 2)) := by
      rw [hψ, AddChar.mulShift_apply, adeleAddChar_algebraMap_mul, ← htrace,
        ← infiniteAdeleAddChar_apply]
      simp [t]
    exact hψt.trans (Circle.ext (by simpa using hhalf))

/-- The standard character of the adeles is continuous. -/
@[continuity, fun_prop]
theorem continuous_adeleAddChar : Continuous (adeleAddChar K) :=
  ((continuous_infiniteAdeleAddChar.comp continuous_fst).mul
    (continuous_finiteAdeleAddChar.comp continuous_snd)).congr fun x ↦ (adeleAddChar_apply x).symm

/-- **The standard character of the adeles of a totally complex field**:
`ψ (x) = exp (-2πi ∑_w 2 Re x_w) · ψ_f (x_f)`, with `x_w` read in `ℂ` through the embedding of the
completion at the infinite place `w`. -/
theorem adeleAddChar_apply_of_isTotallyComplex [IsTotallyComplex K] (x : 𝔸[K]) :
    adeleAddChar K x = Real.fourierChar
      (-∑ w, 2 * (Completion.extensionEmbedding w (x.1 w)).re) * finiteAdeleAddChar K x.2 := by
  simp [adeleAddChar_apply, infiniteAdeleAddChar_apply, infiniteAdeleTrace_apply,
    IsTotallyComplex.mult_eq]

/-- The restriction of the standard character `ψ` of the adeles to the finite adeles is the standard
character `ψ_f` of the finite adeles. -/
@[simp]
theorem adeleAddChar_compAddMonoidHom_inr :
    (adeleAddChar K).compAddMonoidHom (AddMonoidHom.inr _ _) = finiteAdeleAddChar K := by
  refine DFunLike.ext _ _ fun a ↦ ?_
  rw [AddChar.compAddMonoidHom_apply, AddMonoidHom.inr_apply, adeleAddChar_apply,
    AddChar.map_zero_eq_one, one_mul]

end TauCeti.GlobalNumberFields
