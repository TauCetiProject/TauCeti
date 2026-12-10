/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Decomposition
public import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.CharacterAnnihilator

/-!
# Fourier integration over the integers away from a finite set

Scale the standard finite-adelic character by a generator of the inverse different. The
integers away from a finite set of places are then their own annihilator in the away ring.
Consequently, extending a test function by the indicator of these integers restricts the
Fourier integral to frequencies integral at every place outside `S`. On that support the factor
away from `S` contributes just the volume of its integer subring.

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
    ((awayEquiv (𝓞 K) K hS).symm.toAlgEquiv.toRingEquiv.toAddMonoidHom.comp
      (AddMonoidHom.inr _ _))

/-- Evaluation of the away character is evaluation of the shifted character at the extension
by zero. -/
theorem shiftedFiniteAdeleAddCharAway_apply (hS : S.Finite)
    (t : (FiniteAdeleRing (𝓞 K) K)ˣ) (x : Away (𝓞 K) K S) :
    shiftedFiniteAdeleAddCharAway hS t x =
      finiteAdeleAddChar K ((t : FiniteAdeleRing (𝓞 K) K) *
        (awayEquiv (𝓞 K) K hS).symm (0, x)) := (rfl)

/-- Extending the away coordinates by zero gives a continuous character. -/
@[fun_prop] theorem continuous_shiftedFiniteAdeleAddCharAway (hS : S.Finite)
    (t : (FiniteAdeleRing (𝓞 K) K)ˣ) : Continuous (shiftedFiniteAdeleAddCharAway hS t) := by
  simp only [funext (shiftedFiniteAdeleAddCharAway_apply hS t)]
  exact continuous_finiteAdeleAddChar.comp (continuous_const.mul
    ((awayEquiv (𝓞 K) K hS).symm.continuous.comp (continuous_const.prodMk continuous_id)))

/-- When the shift generates the inverse different, being integral off `S` is equivalent to
annihilating the integers of the away ring under the shifted character. -/
theorem forall_shiftedFiniteAdeleAddCharAway_mul_eq_one_iff (hS : S.Finite)
    (t : (FiniteAdeleRing (𝓞 K) K)ˣ)
    (ht : (toFractionalIdeal t : FractionalIdeal (𝓞 K)⁰ K) = FractionalIdeal.dual ℤ ℚ 1)
    (z : Away (𝓞 K) K S) :
    (∀ x ∈ Away.integers, shiftedFiniteAdeleAddCharAway hS t (z * x) = 1) ↔
      z ∈ Away.integers := by
  let e := awayEquiv (𝓞 K) K hS
  have hfull : (∀ u ∈ integralAdeles (𝓞 K) K,
      finiteAdeleAddChar K ((t : FiniteAdeleRing (𝓞 K) K) * (e.symm (0, z) * u)) = 1) ↔
      z ∈ Away.integers := by
    simp_rw [← mul_assoc]
    have ht' : toFractionalIdeal t = Units.mk0 (FractionalIdeal.dual ℤ ℚ 1)
        (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero) := Units.ext ht
    rw [forall_finiteAdeleAddChar_mul_eq_one_iff, mem_finiteAdelicIdeal_iff t ht',
      Units.inv_mul_cancel_left, Away.awayEquiv_symm_zero_mem_integralAdeles_iff]
  have hmul (u : FiniteAdeleRing (𝓞 K) K) :
      e.symm (0, z * (e u).2) = e.symm (0, z) * u := by
    calc
      e.symm (0, z * (e u).2) = e.symm ((0, z) * e u) := by
        congr 1
        exact Prod.ext (zero_mul _).symm rfl
      _ = _ := by rw [map_mul, e.symm_apply_apply]
  constructor
  · intro h
    apply hfull.mp
    intro u hu
    have huS : u ∈ sIntegralAdeles (𝓞 K) K S :=
      sIntegralAdeles_mono (𝓞 K) K (Set.empty_subset S) (by rwa [sIntegralAdeles_empty])
    have hu' : (e u).2 ∈ Away.integers := by
      simpa only [e, awayEquiv_apply_snd, restrictAway_mem_integers_iff] using huS
    simpa only [shiftedFiniteAdeleAddCharAway_apply, ← hmul] using h _ hu'
  · intro hz x hx
    have hx' : e.symm (0, x) ∈ integralAdeles (𝓞 K) K :=
      (Away.awayEquiv_symm_zero_mem_integralAdeles_iff hS x).mpr hx
    have h := hfull.mpr hz _ hx'
    rwa [← hmul, e.apply_symm_apply, ← shiftedFiniteAdeleAddCharAway_apply] at h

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
theorem setIntegral_prod_shiftedFiniteAdeleAddChar (hS : S.Finite)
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
