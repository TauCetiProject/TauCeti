/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ReadsAt
public import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.CharacterAnnihilator

/-!
# Fourier integration over the integers away from a finite set

Scale the standard finite-adelic character by a generator of the inverse different. The
integers away from a finite set of places are then their own annihilator in the away ring.
Consequently, extending a test function by the indicator of these integers restricts the
Fourier integral to frequencies integral at every place outside `S`. On that support the factor
away from `S` contributes just the volume of its integer subring.

For finite adeles `y` and `a` integral outside `S`, with `a` zero at the places of `S`, the shifted
character at the product of their components outside `S` is `ψ_f (t y a)`
(`shiftedFiniteAdeleAddCharAway_restrictAway_mul`), so `ψ_f (t y a) = 1`
(`finiteAdeleAddChar_mul_mul_eq_one`).

This is the finite-place calculation used in the proof of
`New.Filling.sum_ratPoint_le_mul_add_integral_of_fourier_le` in lsernau/grh-lean, revision
`72fead1`, `grh/src/New/Spanning/MainTerm/GlobalSieve.lean`.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField MeasureTheory
open scoped nonZeroDivisors

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}

/-- The standard finite-adelic character restricted to the away factor using extension by
zero, with a multiplicative shift by the finite idele `t`. -/
noncomputable def shiftedFiniteAdeleAddCharAway (hS : S.Finite)
    (t : (FiniteAdeleRing (𝓞 K) K)ˣ) : AddChar (Away (𝓞 K) K S) Circle :=
  ((finiteAdeleAddChar K).mulShift (t : FiniteAdeleRing (𝓞 K) K)).compAddMonoidHom
    (extendByZero hS)

/-- Evaluation of the away character is evaluation of the shifted character at the extension
by zero. -/
theorem shiftedFiniteAdeleAddCharAway_apply (hS : S.Finite)
    (t : (FiniteAdeleRing (𝓞 K) K)ˣ) (x : Away (𝓞 K) K S) :
    shiftedFiniteAdeleAddCharAway hS t x =
      finiteAdeleAddChar K ((t : FiniteAdeleRing (𝓞 K) K) *
        (awayEquiv (𝓞 K) K hS).symm (0, x)) := by
  rw [shiftedFiniteAdeleAddCharAway, AddChar.compAddMonoidHom_apply, AddChar.mulShift_apply,
    extendByZero_apply]

/-- The away character is the character `TauCeti.ReadsAt.addChar` of the restriction away from
`S`, read through extension by zero. -/
theorem shiftedFiniteAdeleAddCharAway_eq_addChar (hS : S.Finite) (t : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    shiftedFiniteAdeleAddCharAway hS t =
      (readsAt_restrictAway hS).addChar ((finiteAdeleAddChar K).mulShift t) := by
  rw [shiftedFiniteAdeleAddCharAway]
  exact (readsAt_restrictAway hS).compAddMonoidHom_eq_addChar _ (extendByZero hS) fun x ↦ by
    rw [RingHom.coe_coe, extendByZero_restrictAway]

/-- Extending the away coordinates by zero gives a continuous character. -/
@[fun_prop] theorem continuous_shiftedFiniteAdeleAddCharAway (hS : S.Finite)
    (t : (FiniteAdeleRing (𝓞 K) K)ˣ) : Continuous (shiftedFiniteAdeleAddCharAway hS t) := by
  rw [shiftedFiniteAdeleAddCharAway_eq_addChar]
  exact (readsAt_restrictAway hS).continuous_addChar _
    (continuous_finiteAdeleAddChar.comp (continuous_const.mul continuous_id))

/-- When the shift generates the inverse different, being integral off `S` is equivalent to
annihilating the integers of the away ring under the shifted character. -/
theorem forall_shiftedFiniteAdeleAddCharAway_mul_eq_one_iff (hS : S.Finite)
    (t : (FiniteAdeleRing (𝓞 K) K)ˣ)
    (ht : (toFractionalIdeal t : FractionalIdeal (𝓞 K)⁰ K) = FractionalIdeal.dual ℤ ℚ 1)
    (z : Away (𝓞 K) K S) :
    (∀ x ∈ Away.integers, shiftedFiniteAdeleAddCharAway hS t (z * x) = 1) ↔
      z ∈ Away.integers := by
  rw [shiftedFiniteAdeleAddCharAway_eq_addChar]
  refine (readsAt_restrictAway hS).forall_addChar_mul_eq_one_iff _ (fun y ↦ ?_) z
  simp_rw [AddChar.mulShift_apply, ← mul_assoc]
  rw [forall_finiteAdeleAddChar_mul_eq_one_iff, mem_finiteAdelicIdeal_iff t (Units.ext ht),
    Units.inv_mul_cancel_left]

/-- Let `a` be a finite adele whose components at the places of `S` vanish. The shifted away
character at the product of the components outside `S` of `y` and `a` is `ψ_f (t (y a))`. -/
theorem shiftedFiniteAdeleAddCharAway_restrictAway_mul (hS : S.Finite)
    (t : (FiniteAdeleRing (𝓞 K) K)ˣ) (y : FiniteAdeleRing (𝓞 K) K)
    {a : FiniteAdeleRing (𝓞 K) K} (ha : restrictAt K S a = 0) :
    shiftedFiniteAdeleAddCharAway hS t (IsDedekindDomain.FiniteAdeleRing.restrictAway K S y *
      IsDedekindDomain.FiniteAdeleRing.restrictAway K S a) =
      finiteAdeleAddChar K ((t : FiniteAdeleRing (𝓞 K) K) * (y * a)) := by
  rw [shiftedFiniteAdeleAddCharAway_apply, ← map_mul, awayEquiv_symm_zero_restrictAway hS,
    ← one_sub_indicatorOne, sub_mul, one_mul, mul_left_comm, ← extendByZeroAt_restrictAt hS a, ha,
    map_zero, mul_zero, sub_zero]

/-- Let the finite idele `t` generate the inverse different, and let `y` and `a` be finite adeles
integral at every place outside a finite set `S`, with the components of `a` at `S` zero. Then
the standard character `ψ_f` is trivial at `t y a`. -/
theorem finiteAdeleAddChar_mul_mul_eq_one (hS : S.Finite) (t : (FiniteAdeleRing (𝓞 K) K)ˣ)
    (ht : (toFractionalIdeal t : FractionalIdeal (𝓞 K)⁰ K) = FractionalIdeal.dual ℤ ℚ 1)
    {y a : FiniteAdeleRing (𝓞 K) K} (hy : y ∈ sIntegralAdeles (𝓞 K) K S)
    (ha : a ∈ sIntegralAdeles (𝓞 K) K S) (ha₀ : restrictAt K S a = 0) :
    finiteAdeleAddChar K ((t : FiniteAdeleRing (𝓞 K) K) * (y * a)) = 1 := by
  rw [← shiftedFiniteAdeleAddCharAway_restrictAway_mul hS t y ha₀]
  exact (forall_shiftedFiniteAdeleAddCharAway_mul_eq_one_iff hS t ht _).2
    (restrictAway_mem_integers_iff.2 hy) _ (restrictAway_mem_integers_iff.2 ha)

variable [MeasurableSpace (Away (𝓞 K) K S)] [OpensMeasurableSpace (Away (𝓞 K) K S)]
  [MeasurableAdd (Away (𝓞 K) K S)]

/-- Integrating the Fourier phase over the away integers gives their volume if the frequency
is integral, and zero otherwise. The shift by an inverse different generator makes the same
subring appear on both sides. -/
theorem setIntegral_shiftedFiniteAdeleAddCharAway (hS : S.Finite)
    (t : (FiniteAdeleRing (𝓞 K) K)ˣ)
    (ht : (toFractionalIdeal t : FractionalIdeal (𝓞 K)⁰ K) = FractionalIdeal.dual ℤ ℚ 1)
    (μ : Measure (Away (𝓞 K) K S)) [μ.IsAddRightInvariant] (z : Away (𝓞 K) K S) :
    let U : Subring (Away (𝓞 K) K S) := Away.integers
    ∫ x in (U : Set (Away (𝓞 K) K S)),
      (shiftedFiniteAdeleAddCharAway hS t (-(x * z)) : ℂ) ∂μ =
      (U : Set (Away (𝓞 K) K S)).indicator (fun _ ↦ (μ.real U : ℂ)) z := by
  let U : AddSubgroup (Away (𝓞 K) K S) := Away.integers.toAddSubgroup
  let ψ := shiftedFiniteAdeleAddCharAway hS t
  have hm : MeasurableSet (U : Set (Away (𝓞 K) K S)) := Away.isOpen_integers.measurableSet
  have han : U.characterAnnihilator ψ (LinearMap.mul _ _) = U := by
    ext w
    rw [AddSubgroup.mem_characterAnnihilator]
    simpa only [U, Subring.mem_toAddSubgroup, LinearMap.mul_apply', mul_comm _ w] using
      forall_shiftedFiniteAdeleAddCharAway_mul_eq_one_iff hS t ht w
  have h := congrFun (VectorFourier.fourierIntegral_indicator_addSubgroup ψ μ
    (LinearMap.mul _ _) hm (1 : ℂ)) z
  rw [han, VectorFourier.fourierIntegral] at h
  dsimp only
  rw [← integral_indicator Away.isOpen_integers.measurableSet]
  convert h using 1
  · congr 1 with x
    by_cases hx : x ∈ Away.integers (R := 𝓞 K) (K := K) (S := S) <;>
      simp [hx, Circle.smul_def, U, ψ]
  · simp [U, Complex.real_smul]

/-- In split coordinates, the Fourier integral of a test function extended by the away
integer indicator is zero off the integral frequencies away from `S`. At integral frequencies
it is the integral over the retained coordinates times the volume of the away integers.
The test function can also have arbitrary additional variables, for instance the infinite
adelic coordinates with their Fourier phase already included in `f`. -/
theorem setIntegral_prod_finiteAdeleAddChar_mul (hS : S.Finite)
    (t : (FiniteAdeleRing (𝓞 K) K)ˣ)
    (ht : (toFractionalIdeal t : FractionalIdeal (𝓞 K)⁰ K) = FractionalIdeal.dual ℤ ℚ 1)
    {X : Type*} [MeasurableSpace X] (ν : Measure X) [SFinite ν]
    (μ : Measure (Away (𝓞 K) K S)) [SFinite μ] [μ.IsAddRightInvariant]
    (a : X → ∀ v : S, v.val.adicCompletion K) (f : X → ℂ) (z : FiniteAdeleRing (𝓞 K) K) :
    let e := awayEquiv (𝓞 K) K hS
    let U : Subring (Away (𝓞 K) K S) := Away.integers
    (∫ p in Set.univ ×ˢ (U : Set (Away (𝓞 K) K S)),
      f p.1 * (finiteAdeleAddChar K ((t : FiniteAdeleRing (𝓞 K) K) *
        -(e.symm (a p.1, p.2) * z)) : ℂ) ∂ν.prod μ) =
      (U : Set (Away (𝓞 K) K S)).indicator (fun _ ↦ (μ.real U : ℂ) *
        ∫ x, f x * (finiteAdeleAddChar K ((t : FiniteAdeleRing (𝓞 K) K) *
          e.symm (-(a x * (e z).1), 0)) : ℂ) ∂ν) (e z).2 := by
  dsimp only
  let e := awayEquiv (𝓞 K) K hS
  let U : Subring (Away (𝓞 K) K S) := Away.integers
  let g (x : X) : ℂ :=
    f x * (finiteAdeleAddChar K ((t : FiniteAdeleRing (𝓞 K) K) *
      e.symm (-(a x * (e z).1), 0)) : ℂ)
  let k (y : Away (𝓞 K) K S) : ℂ := shiftedFiniteAdeleAddCharAway hS t (-(y * (e z).2))
  have hphase (x : X) (y : Away (𝓞 K) K S) :
      f x * (finiteAdeleAddChar K ((t : FiniteAdeleRing (𝓞 K) K) *
        -(e.symm (a x, y) * z)) : ℂ) = g x * k y := by
    have hsplit : -(e.symm (a x, y) * z) =
        e.symm (-(a x * (e z).1), 0) + e.symm (0, -(y * (e z).2)) := by
      rw [← map_add, ← e.symm_apply_apply z, ← map_mul, ← map_neg]
      congr 1
      simp only [e.apply_symm_apply, Prod.mk_add_mk, add_zero, zero_add]
      cases e z
      rfl
    simp only [hsplit, mul_add, AddChar.map_add_eq_mul, Circle.coe_mul, g, k,
      shiftedFiniteAdeleAddCharAway_apply, mul_assoc, e]
  have h := setIntegral_prod_mul (μ := ν) (ν := μ) g k Set.univ (U : Set (Away (𝓞 K) K S))
  simp only [Measure.restrict_univ] at h
  calc
    _ = ∫ p in Set.univ ×ˢ (U : Set (Away (𝓞 K) K S)), g p.1 * k p.2 ∂ν.prod μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun p ↦ hphase p.1 p.2)
    _ = (∫ x, g x ∂ν) * ∫ y in (U : Set (Away (𝓞 K) K S)), k y ∂μ := h
    _ = _ := by
      have hk : (∫ y in (U : Set (Away (𝓞 K) K S)), k y ∂μ) =
          (U : Set (Away (𝓞 K) K S)).indicator (fun _ ↦ (μ.real U : ℂ)) (e z).2 :=
        setIntegral_shiftedFiniteAdeleAddCharAway hS t ht μ (e z).2
      rw [hk]
      by_cases hz : (e z).2 ∈ U
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, mul_comm]
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, mul_zero]

end TauCeti.GlobalNumberFields
