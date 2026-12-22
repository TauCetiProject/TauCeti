/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.FourierAway
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Haar.Places
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Sampling.Basic
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup

/-!
# One-sided Poisson summation at the infinite places and finitely many finite places

Let `K` be a number field, `T` a finite set of finite places of `K`, and
`K_T = ∏_{v ∈ T} K_v` (`∀ v : T, v.adicCompletion K`, read from the finite adeles by
`IsDedekindDomain.FiniteAdeleRing.restrictAt`). This file bounds the sum of a nonnegative
function `F` on `K_∞ × K_T` over finitely many rational points by the integral of `F` and the
decay of its Fourier transform at the rational frequencies. Here `K_∞` is the mixed space
`ℝ^{r₁} × ℂ^{r₂}`, and `K_∞ × K_T` carries the measure `TauCeti.GlobalNumberFields.placesVolume T`,
Lebesgue measure times the normalized local Haar measures.

The function `F` is extended to the adeles (`TauCeti.GlobalNumberFields.extendToAdeles`): at an
adele `w` whose finite part is integral at every place outside `T` the extension is
`F (r w_∞, w_T)` for a unit `r` of the mixed space, and elsewhere it is zero.

* With the scaling at infinity, the self-dual measure on the adeles integral outside `T` is
  carried to `vol(Ô) / N(r)` times the measure `TauCeti.GlobalNumberFields.placesVolume T` on
  `K_∞ × K_T` (`TauCeti.GlobalNumberFields.measurePreserving_mul_restrictAt_adeleSelfDualHaar`),
  where `vol(Ô) = volIntegralAdeles K` and `N(r)` is the mixed norm of `r`.
* Let `δ ∈ Kˣ` generate the inverse different. The extension is invariant under the integral
  finite adeles that vanish at `T`, so its self-dual transform at `y δ` vanishes unless `y` is
  integral outside `T`
  (`TauCeti.GlobalNumberFields.mem_sIntegralAdeles_of_adeleSelfDualFourier_ne_zero`). For such
  `y`, the transform is `vol(Ô) / N(r)` times the integral of `F` against the phase
  `ψ_∞ (-(y δ r⁻¹ x_∞)) ψ_f (-(y δ x_T))` (`TauCeti.GlobalNumberFields.placesPhase`): the
  frequency is `y δ r⁻¹` at infinity and `y δ` at `T`
  (`TauCeti.GlobalNumberFields.adeleSelfDualFourier_extendToAdeles_algebraMap_mul_eq_mul_integral`).
* One-sided adelic Poisson summation
  (`TauCeti.GlobalNumberFields.sum_le_of_sum_norm_adeleSelfDualFourier_le`) then gives
  `∑_{t ∈ V} F (r t, t) ≤ vol(Ô) / N(r) * (ε B₀ + ∫ F)` when the integrals against the phases of
  the nonzero frequencies are bounded by `β y * B₀` and `ε` bounds the finite sums of `β`
  (`TauCeti.GlobalNumberFields.sum_le_mul_add_integral_of_norm_integral_le`).

For a totally complex field the infinite factor of the character is the product of the phases
`exp (u - conj u)` over the complex places
(`NumberField.mixedEmbedding.mixedSpace.coe_infiniteAdeleAddChar_neg_ringEquiv_mixedSpace_symm`),
and `N(r) = ∏_w ‖r_w‖ ^ 2` (`NumberField.mixedEmbedding.mixedSpace.norm_eq_prod_norm_sq`).

## References

This is adapted from `New.Filling.sum_ratPoint_le_mul_add_integral_of_fourier_le`,
`New.Filling.extendToAdeles`, `New.Filling.measurePreserving_scale_evalPlaces`,
`New.Filling.mem_ratIntegralOff_of_transform_ne_zero` and
`New.Filling.integral_stdAddChar_mul_extendToAdeles` in
`src/New/Spanning/MainTerm/GlobalSieve.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean). There the
field is a CM field, the frequencies are `y / ϖ` for a generator `ϖ` of the different, and the
infinite variable lies in `ℂ^{places}`.

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels
  and A. Fröhlich, eds., *Algebraic Number Theory* (1967), §4.2.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory NumberField
  NumberField.mixedEmbedding Set
open scoped NumberField.AdeleRing nonZeroDivisors NNReal ENNReal

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] (T : Finset (HeightOneSpectrum (𝓞 K)))

local notation "ιK" => algebraMap K 𝔸[K]
local notation "ιf" => algebraMap K (FiniteAdeleRing (𝓞 K) K)
local notation "resA" =>
  IsDedekindDomain.FiniteAdeleRing.restrictAway K (T : Set (HeightOneSpectrum (𝓞 K)))
local notation "eK" => InfiniteAdeleRing.continuousAddEquivMixedSpace K

/-! ### The phase of a frequency -/

/-- The phase of a frequency `ξ ∈ K` on `K_∞ × ∏_{v ∈ T} K_v`, with the infinite coordinate
scaled by a unit `r` of the mixed space: `x ↦ ψ_∞ (-(ξ r⁻¹ x_∞)) ψ_f (-(ξ x_T))`, where `ψ_∞` and
`ψ_f` are the standard characters and `x_T` is extended by zero to a finite adele. -/
def placesPhase (r : (mixedSpace K)ˣ) (ξ : K)
    (x : mixedSpace K × ∀ v : (T : Set (HeightOneSpectrum (𝓞 K))), v.val.adicCompletion K) :
    Circle :=
  infiniteAdeleAddChar K (-(InfiniteAdeleRing.ringEquiv_mixedSpace K).symm
      (mixedEmbedding K ξ * ((r⁻¹ : (mixedSpace K)ˣ) : mixedSpace K) * x.1)) *
    finiteAdeleAddChar K (-(ιf ξ * extendByZeroAt T.finite_toSet x.2))

theorem placesPhase_apply (r : (mixedSpace K)ˣ) (ξ : K)
    (x : mixedSpace K × ∀ v : (T : Set (HeightOneSpectrum (𝓞 K))), v.val.adicCompletion K) :
    placesPhase T r ξ x =
      infiniteAdeleAddChar K (-(InfiniteAdeleRing.ringEquiv_mixedSpace K).symm
          (mixedEmbedding K ξ * ((r⁻¹ : (mixedSpace K)ˣ) : mixedSpace K) * x.1)) *
        finiteAdeleAddChar K (-(ιf ξ * extendByZeroAt T.finite_toSet x.2)) :=
  (rfl)

/-- The phase of a frequency is continuous. -/
@[fun_prop]
theorem continuous_placesPhase (r : (mixedSpace K)ˣ) (ξ : K) : Continuous (placesPhase T r ξ) := by
  have := InfiniteAdeleRing.continuous_ringEquiv_mixedSpace_symm K
  unfold placesPhase
  fun_prop

/-- The phase of the frequency `0` is `1`. -/
@[simp]
theorem placesPhase_zero (r : (mixedSpace K)ˣ) : placesPhase T r 0 = 1 := by
  funext x
  simp only [placesPhase_apply, map_zero, zero_mul, neg_zero, AddChar.map_zero_eq_one, mul_one,
    Pi.one_apply]

/-! ### The extension to the adeles -/

section Extension

variable (r : (mixedSpace K)ˣ)
  (F : mixedSpace K × (∀ v : (T : Set (HeightOneSpectrum (𝓞 K))), v.val.adicCompletion K) → ℝ)

/-- The extension of a function `F` on `K_∞ × ∏_{v ∈ T} K_v` to the adeles, for a unit `r` of the
mixed space `K_∞`: at an adele `w` whose finite part is integral at every place outside `T` it is
`F (r w_∞, w_T)`, and it is zero at the other adeles. -/
def extendToAdeles : 𝔸[K] → ℝ :=
  (univ ×ˢ (sIntegralAdeles (𝓞 K) K T : Set (FiniteAdeleRing (𝓞 K) K))).indicator
    fun w ↦ F ((r : mixedSpace K) * eK w.1, restrictAt K (T : Set _) w.2)

variable {T r F}

/-- At an adele whose finite part is integral outside `T`, the extension of `F` is
`F (r w_∞, w_T)`. -/
@[simp]
theorem extendToAdeles_of_mem {w : 𝔸[K]} (hw : w.2 ∈ sIntegralAdeles (𝓞 K) K T) :
    extendToAdeles T r F w = F ((r : mixedSpace K) * eK w.1, restrictAt K (T : Set _) w.2) :=
  Set.indicator_of_mem (show w ∈ univ ×ˢ _ from ⟨mem_univ _, hw⟩) _

/-- At an adele whose finite part is not integral outside `T`, the extension of `F` is zero. -/
@[simp]
theorem extendToAdeles_of_notMem {w : 𝔸[K]} (hw : w.2 ∉ sIntegralAdeles (𝓞 K) K T) :
    extendToAdeles T r F w = 0 :=
  Set.indicator_of_notMem (show w ∉ (univ ×ˢ (sIntegralAdeles (𝓞 K) K T :
    Set (FiniteAdeleRing (𝓞 K) K)) : Set 𝔸[K]) from fun h ↦ hw h.2) _

/-- At a number `t` integral outside `T`, the extension of `F` is `F (r t, t)`. -/
@[simp]
theorem extendToAdeles_algebraMap {t : K} (ht : ιf t ∈ sIntegralAdeles (𝓞 K) K T) :
    extendToAdeles T r F (ιK t) =
      F ((r : mixedSpace K) * mixedEmbedding K t, restrictAt K (T : Set _) (ιf t)) := by
  rw [extendToAdeles_of_mem ht, AdeleRing.continuousAddEquivMixedSpace_algebraMap_fst,
    AdeleRing.algebraMap_snd_def]

/-- The extension of a nonnegative function is nonnegative. -/
theorem extendToAdeles_nonneg (hF₀ : 0 ≤ F) : 0 ≤ extendToAdeles T r F :=
  Set.indicator_nonneg fun _ _ ↦ hF₀ _

/-- The extension of `F` is invariant under translation by an adele `a` with infinite part zero
whose finite part is integral outside `T` and vanishes at `T`. -/
theorem extendToAdeles_add_of_mem_sIntegralAdeles {a : 𝔸[K]} (ha₁ : a.1 = 0)
    (ha : a.2 ∈ sIntegralAdeles (𝓞 K) K T) (ha₀ : restrictAt K (T : Set _) a.2 = 0) (w : 𝔸[K]) :
    extendToAdeles T r F (w + a) = extendToAdeles T r F w := by
  -- The adeles are the product `K_∞ × 𝔸_f` with componentwise addition.
  have h1 : (w + a).1 = w.1 := (Prod.fst_add w a).trans (by rw [ha₁, add_zero])
  have h2 : (w + a).2 = w.2 + a.2 := Prod.snd_add w a
  by_cases hw : w.2 ∈ sIntegralAdeles (𝓞 K) K T
  · rw [extendToAdeles_of_mem hw, extendToAdeles_of_mem (by rw [h2]; exact add_mem hw ha), h1,
      h2, map_add, ha₀, add_zero]
  · rw [extendToAdeles_of_notMem hw, extendToAdeles_of_notMem (by
      rw [h2]
      exact fun h ↦ hw ((add_mem_cancel_right ha).1 h))]

/-- The extension of an integrable function is integrable for the self-dual measure. -/
theorem integrable_extendToAdeles (hF : Integrable F (placesVolume T)) :
    Integrable (extendToAdeles T r F) (adeleSelfDualHaar K) :=
  (integrable_indicator_iff
      ((isOpen_univ.prod (isOpen_sIntegralAdeles (𝓞 K) K _)).measurableSet)).2
    ((measurePreserving_mul_restrictAt_adeleSelfDualHaar T r).integrable_comp_of_integrable
      (hF.smul_measure ENNReal.ofReal_ne_top))

/-- If `F` is lower semicontinuous at `(r w_∞, w_T)` for an adele `w`, the extension of `F` is
lower semicontinuous at `w`. -/
theorem lowerSemicontinuousAt_extendToAdeles {w : 𝔸[K]}
    (hF : LowerSemicontinuousAt F ((r : mixedSpace K) * eK w.1, restrictAt K (T : Set _) w.2)) :
    LowerSemicontinuousAt (extendToAdeles T r F) w := by
  by_cases hw : w.2 ∉ sIntegralAdeles (𝓞 K) K T
  · -- Off the adeles integral outside `T` the extension vanishes on an open set.
    intro s hs
    rw [extendToAdeles_of_notMem hw] at hs
    filter_upwards [((isClosed_sIntegralAdeles (𝓞 K) K _).isOpen_compl.preimage
      continuous_snd).mem_nhds hw] with w' hw'
    rwa [extendToAdeles_of_notMem hw']
  rw [not_not] at hw
  let m (w' : 𝔸[K]) := ((r : mixedSpace K) * eK w'.1, restrictAt K (T : Set _) w'.2)
  have hcomp : LowerSemicontinuousAt (F ∘ m) w := by
    refine LowerSemicontinuousAt.comp ?_ (by fun_prop)
    exact hF
  intro s hs
  rw [extendToAdeles_of_mem hw] at hs
  filter_upwards [((isOpen_sIntegralAdeles (𝓞 K) K _).preimage continuous_snd).mem_nhds hw,
    hcomp s hs] with w' hw' hlt
  rwa [extendToAdeles_of_mem hw']

end Extension

/-! ### The transform of the extension -/

section Fourier

variable {T} {δ : Kˣ}

omit [NumberField K] in
/-- A generator `δ` of the inverse different, as a finite idele: `toFractionalIdeal` of its
image is the inverse different. -/
private theorem toFractionalIdeal_unitEmbedding_eq_dual [NumberField K]
    (hδ : (toPrincipalIdeal (𝓞 K) K δ : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ 1) :
    (toFractionalIdeal (unitEmbedding (𝓞 K) K δ) : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ 1 := by
  rw [toFractionalIdeal_unitEmbedding]
  exact hδ

/-- The character `ψ_f` is trivial at `y δ a` when `δ` generates the inverse different, `y ∈ K`
is integral outside `T`, and `a` is integral outside `T` and vanishes at `T`. -/
private theorem finiteAdeleAddChar_algebraMap_mul_eq_one
    (hδ : (toPrincipalIdeal (𝓞 K) K δ : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ 1)
    {y : K} (hy : ιf y ∈ sIntegralAdeles (𝓞 K) K T) {a : FiniteAdeleRing (𝓞 K) K}
    (ha : a ∈ sIntegralAdeles (𝓞 K) K T) (ha₀ : restrictAt K (T : Set _) a = 0) :
    finiteAdeleAddChar K (ιf (y * δ) * a) = 1 := by
  have h := finiteAdeleAddChar_mul_mul_eq_one T.finite_toSet _
    (toFractionalIdeal_unitEmbedding_eq_dual hδ) hy ha ha₀
  rwa [unitEmbedding_apply, ← mul_assoc, ← map_mul, mul_comm (δ : K)] at h

/-- Let `δ ∈ Kˣ` generate the inverse different, and let `G` be a function on the adeles that is
invariant under translation by every adele `a` with infinite part zero whose finite part is
integral outside `T` and vanishes at `T`. If the self-dual transform of `G` at `y δ` is not zero,
then `y` is integral outside `T`. -/
theorem mem_sIntegralAdeles_of_adeleSelfDualFourier_ne_zero
    (hδ : (toPrincipalIdeal (𝓞 K) K δ : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ 1)
    {G : 𝔸[K] → ℂ} (hG : ∀ a : 𝔸[K], a.1 = 0 → a.2 ∈ sIntegralAdeles (𝓞 K) K T →
      restrictAt K (T : Set _) a.2 = 0 → ∀ w, G (w + a) = G w)
    {y : K} (hy : adeleSelfDualFourier K G (ιK (y * δ)) ≠ 0) :
    ιf y ∈ sIntegralAdeles (𝓞 K) K T := by
  have hS : (T : Set (HeightOneSpectrum (𝓞 K))).Finite := T.finite_toSet
  rw [← restrictAway_mem_integers_iff]
  refine (forall_shiftedFiniteAdeleAddCharAway_mul_eq_one_iff hS _
    (toFractionalIdeal_unitEmbedding_eq_dual hδ) _).1 fun x hx ↦ ?_
  set a : FiniteAdeleRing (𝓞 K) K := (awayEquiv (𝓞 K) K hS).symm (0, x) with ha_def
  have ha₀ : restrictAt K (T : Set _) a = 0 := restrictAt_awayEquiv_symm hS (0, x)
  have hax : resA a = x := by
    rw [ha_def, ← awayEquiv_apply_snd (𝓞 K) K hS, ContinuousAlgEquiv.apply_symm_apply]
  have ha : a ∈ sIntegralAdeles (𝓞 K) K T := by
    rw [← restrictAway_mem_integers_iff, hax]
    exact hx
  -- `G` is invariant under translation by the adele `a' = (0, a)`, so translating multiplies
  -- the transform by the phase `ψ (a' y δ)`, which must therefore be `1`.
  let a' : 𝔸[K] := (0, a)
  -- The components of the pair `a'` are `0` and `a` by definition.
  have ha'₁ : a'.1 = 0 := rfl
  have hGa : (G ∘ fun w ↦ w + a') = G := funext (hG a' ha'₁ ha ha₀)
  have hfix := congrFun (VectorFourier.fourierIntegral_comp_add_right (adeleAddChar K)
    (adeleSelfDualHaar K) (LinearMap.mul 𝔸[K] 𝔸[K]) G a') (ιK (y * δ))
  rw [hGa, ← adeleSelfDualFourier_eq_fourierIntegral, LinearMap.mul_apply',
    Circle.smul_def, smul_eq_mul] at hfix
  have h1 : adeleAddChar K (ιK (y * δ) * a') = 1 := by
    rw [mul_comm]
    exact Circle.ext ((mul_right_cancel₀ hy (hfix.symm.trans (one_mul _).symm)).trans
      Circle.coe_one.symm)
  rw [adeleAddChar_algebraMap_mul, ha'₁, mul_zero, AddChar.map_zero_eq_one, one_mul] at h1
  rw [← hax, shiftedFiniteAdeleAddCharAway_restrictAway_mul hS _ _ ha₀, unitEmbedding_apply,
    ← mul_assoc, ← map_mul, mul_comm (δ : K)]
  exact h1

/-- At a finite adele `z` integral outside `T`, the phase `ψ_f (-(y δ z))` of a frequency `y δ`
with `y` integral outside `T` only depends on the components of `z` at `T`. -/
private theorem finiteAdeleAddChar_algebraMap_mul_neg
    (hδ : (toPrincipalIdeal (𝓞 K) K δ : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ 1)
    {y : K} (hy : ιf y ∈ sIntegralAdeles (𝓞 K) K T) {z : FiniteAdeleRing (𝓞 K) K}
    (hz : z ∈ sIntegralAdeles (𝓞 K) K T) :
    finiteAdeleAddChar K (ιf (y * δ) * -z) = finiteAdeleAddChar K
      (-(ιf (y * δ) * extendByZeroAt T.finite_toSet (restrictAt K (T : Set _) z))) := by
  set b := extendByZeroAt T.finite_toSet (restrictAt K (T : Set _) z)
  have hb : b ∈ sIntegralAdeles (𝓞 K) K T := mem_sIntegralAdeles.2 fun v hv ↦ by
    rw [extendByZeroAt_apply_of_notMem T.finite_toSet _ hv]
    exact zero_mem _
  have ha₀ : restrictAt K (T : Set _) (z - b) = 0 := by
    rw [map_sub, restrictAt_extendByZeroAt, sub_self]
  have h := finiteAdeleAddChar_algebraMap_mul_eq_one hδ hy (sub_mem hz hb) ha₀
  calc finiteAdeleAddChar K (ιf (y * δ) * -z)
    _ = finiteAdeleAddChar K (-(ιf (y * δ) * b) + -(ιf (y * δ) * (z - b))) := by
      congr 1
      ring
    _ = _ := by rw [AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv _ (ιf (y * δ) * (z - b)), h,
        inv_one, mul_one]

/-- At an adele `w` whose finite part is integral outside `T`, the phase `ψ (-(w y δ))` of a
frequency `y δ` with `y` integral outside `T` is the phase `placesPhase T r (y δ)` at
`(r w_∞, w_T)`. -/
private theorem adeleAddChar_neg_mul_algebraMap
    (hδ : (toPrincipalIdeal (𝓞 K) K δ : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ 1)
    (r : (mixedSpace K)ˣ) {y : K} (hy : ιf y ∈ sIntegralAdeles (𝓞 K) K T) {w : 𝔸[K]}
    (hw : w.2 ∈ sIntegralAdeles (𝓞 K) K T) :
    adeleAddChar K (-(w * ιK (y * δ))) =
      placesPhase T r (y * δ) ((r : mixedSpace K) * eK w.1, restrictAt K (T : Set _) w.2) := by
  have hn1 : (-w).1 = -w.1 := Prod.fst_neg w
  have hn2 : (-w).2 = -w.2 := Prod.snd_neg w
  have hinf : (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm
      (mixedEmbedding K (y * δ) * ((r⁻¹ : (mixedSpace K)ˣ) : mixedSpace K) *
        ((r : mixedSpace K) * eK w.1)) = algebraMap K (InfiniteAdeleRing K) (y * δ) * w.1 := by
    rw [mul_assoc, Units.inv_mul_cancel_left,
      InfiniteAdeleRing.continuousAddEquivMixedSpace_apply,
      InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp, ← map_mul,
      RingEquiv.symm_apply_apply]
  rw [show -(w * ιK (y * δ)) = ιK (y * δ) * -w by ring, adeleAddChar_algebraMap_mul, hn1, hn2,
    finiteAdeleAddChar_algebraMap_mul_neg hδ hy hw, placesPhase_apply, hinf, mul_neg]

/-- Let `δ ∈ Kˣ` generate the inverse different and let `y ∈ K` be integral outside `T`. The
self-dual transform at `y δ` of the extension of an a.e.-strongly measurable `F` is `vol(Ô) / N(r)`
times the integral of `F` against the phase `placesPhase T r (y δ)`, which is
`ψ_∞ (-(y δ r⁻¹ x_∞)) ψ_f (-(y δ x_T))`. Here `vol(Ô) = volIntegralAdeles K` and `N(r)` is the
mixed norm of `r`. -/
theorem adeleSelfDualFourier_extendToAdeles_algebraMap_mul_eq_mul_integral
    (hδ : (toPrincipalIdeal (𝓞 K) K δ : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ 1)
    (r : (mixedSpace K)ˣ)
    {F : mixedSpace K × (∀ v : (T : Set (HeightOneSpectrum (𝓞 K))), v.val.adicCompletion K) → ℝ}
    (hF : AEStronglyMeasurable F (placesVolume T)) {y : K}
    (hy : ιf y ∈ sIntegralAdeles (𝓞 K) K T) :
    adeleSelfDualFourier K (fun x ↦ (extendToAdeles T r F x : ℂ)) (ιK (y * δ)) =
      ((volIntegralAdeles K / mixedEmbedding.norm (r : mixedSpace K) : ℝ) : ℂ) *
        ∫ x, (placesPhase T r (y * δ) x : ℂ) * F x ∂placesVolume T := by
  let m (w : 𝔸[K]) := ((r : mixedSpace K) * eK w.1, restrictAt K (T : Set _) w.2)
  let U : Set 𝔸[K] := univ ×ˢ (sIntegralAdeles (𝓞 K) K T : Set (FiniteAdeleRing (𝓞 K) K))
  let χ (x : mixedSpace K × (∀ v : (T : Set (HeightOneSpectrum (𝓞 K))),
      v.val.adicCompletion K)) : ℂ := placesPhase T r (y * δ) x
  set c : ℝ := volIntegralAdeles K / mixedEmbedding.norm (r : mixedSpace K)
  have hc : 0 ≤ c := div_nonneg (NNReal.coe_nonneg _) (mixedEmbedding.norm_nonneg _)
  have hm := measurePreserving_mul_restrictAt_adeleSelfDualHaar T r
  have hχ : Continuous χ := by fun_prop
  have hH : AEStronglyMeasurable (fun x ↦ χ x * (F x : ℂ)) (placesVolume T) :=
    hχ.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hF)
  calc adeleSelfDualFourier K (fun x ↦ (extendToAdeles T r F x : ℂ)) (ιK (y * δ))
    _ = ∫ w, U.indicator (fun w ↦ χ (m w) * F (m w)) w ∂adeleSelfDualHaar K := by
      simp only [adeleSelfDualFourier_apply]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
      beta_reduce
      by_cases hw : w.2 ∈ sIntegralAdeles (𝓞 K) K T
      · rw [Set.indicator_of_mem (show w ∈ U from ⟨mem_univ _, hw⟩), Circle.smul_def,
          smul_eq_mul, adeleAddChar_neg_mul_algebraMap hδ r hy hw, extendToAdeles_of_mem hw]
      · rw [Set.indicator_of_notMem (show w ∉ U from fun h ↦ hw h.2),
          extendToAdeles_of_notMem hw]
        simp
    _ = ∫ w in U, χ (m w) * F (m w) ∂adeleSelfDualHaar K :=
      integral_indicator (isOpen_univ.prod (isOpen_sIntegralAdeles (𝓞 K) K _)).measurableSet
    _ = ∫ x, χ x * F x ∂(Measure.map m ((adeleSelfDualHaar K).restrict U)) :=
      (integral_map hm.aemeasurable (by rw [hm.map_eq]; exact hH.smul_measure _)).symm
    _ = _ := by
      rw [hm.map_eq, integral_smul_measure, ENNReal.toReal_ofReal hc, Complex.real_smul]

end Fourier

/-! ### One-sided Poisson summation -/

/-- The sum over the frequencies `y δ`, `y ∈ Y`, of the moduli of the self-dual transform of the
extension is at most `vol(Ô) / N(r) * (ε B₀ + ∫ F)`. -/
private theorem sum_norm_adeleSelfDualFourier_extendToAdeles_le {δ : Kˣ}
    (hδ : (toPrincipalIdeal (𝓞 K) K δ : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ 1)
    (r : (mixedSpace K)ˣ)
    {F : mixedSpace K × (∀ v : (T : Set (HeightOneSpectrum (𝓞 K))), v.val.adicCompletion K) → ℝ}
    (hF : Integrable F (placesVolume T)) (hF₀ : 0 ≤ F) {β : K → ℝ} {ε B₀ : ℝ} (hB₀ : 0 ≤ B₀)
    (hF_hat : ∀ y : K, y ≠ 0 → ιf y ∈ sIntegralAdeles (𝓞 K) K T →
      ‖∫ x, (placesPhase T r (y * δ) x : ℂ) * F x ∂placesVolume T‖ ≤ β y * B₀)
    (hβ : ∀ X : Finset K, (∀ y ∈ X, y ≠ 0) → (∀ y ∈ X, ιf y ∈ sIntegralAdeles (𝓞 K) K T) →
      ∑ y ∈ X, β y ≤ ε)
    (Y : Finset K) :
    ∑ y ∈ Y, ‖adeleSelfDualFourier K (fun x ↦ (extendToAdeles T r F x : ℂ)) (ιK (y * δ))‖ ≤
      volIntegralAdeles K / mixedEmbedding.norm (r : mixedSpace K) *
        (ε * B₀ + ∫ x, F x ∂placesVolume T) := by
  classical
  set c : ℝ := volIntegralAdeles K / mixedEmbedding.norm (r : mixedSpace K)
  have hc : 0 ≤ c := div_nonneg (NNReal.coe_nonneg _) (mixedEmbedding.norm_nonneg _)
  let Ghat (ξ : K) : ℂ := adeleSelfDualFourier K (fun x ↦ (extendToAdeles T r F x : ℂ)) (ιK ξ)
  have hval (y : K) (hy : ιf y ∈ sIntegralAdeles (𝓞 K) K T) : Ghat (y * δ) = _ :=
    adeleSelfDualFourier_extendToAdeles_algebraMap_mul_eq_mul_integral hδ r
      hF.aestronglyMeasurable hy
  have hsupp (y : K) (hy : Ghat (y * δ) ≠ 0) : ιf y ∈ sIntegralAdeles (𝓞 K) K T :=
    mem_sIntegralAdeles_of_adeleSelfDualFourier_ne_zero hδ
      (fun a ha₁ ha ha₀ w ↦
        congrArg Complex.ofReal (extendToAdeles_add_of_mem_sIntegralAdeles ha₁ ha ha₀ w)) hy
  have h0 : ‖Ghat (0 * δ)‖ = c * ∫ x, F x ∂placesVolume T := by
    rw [hval 0 (by rw [map_zero]; exact zero_mem _)]
    simp only [zero_mul, placesPhase_zero, Pi.one_apply, Circle.coe_one, one_mul]
    rw [integral_complex_ofReal, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hc, Real.norm_of_nonneg (integral_nonneg hF₀)]
  let X : Finset K := ({y ∈ Y | ιf y ∈ sIntegralAdeles (𝓞 K) K T}).erase 0
  have hX₀ (y : K) (hy : y ∈ X) : y ≠ 0 := Finset.ne_of_mem_erase hy
  have hXT (y : K) (hy : y ∈ X) : ιf y ∈ sIntegralAdeles (𝓞 K) K T :=
    (Finset.mem_filter.1 (Finset.mem_of_mem_erase hy)).2
  have hX : ∑ y ∈ X, ‖Ghat (y * δ)‖ ≤ c * (ε * B₀) :=
    calc ∑ y ∈ X, ‖Ghat (y * δ)‖
      _ ≤ ∑ y ∈ X, c * (β y * B₀) := Finset.sum_le_sum fun y hy ↦ by
        rw [hval y (hXT y hy), norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
        exact mul_le_mul_of_nonneg_left (hF_hat y (hX₀ y hy) (hXT y hy)) hc
      _ = c * ((∑ y ∈ X, β y) * B₀) := by rw [Finset.sum_mul, Finset.mul_sum]
      _ ≤ c * (ε * B₀) := by
        gcongr
        exact hβ X hX₀ hXT
  calc ∑ y ∈ Y, ‖Ghat (y * δ)‖
    _ = ∑ y ∈ Y with ιf y ∈ sIntegralAdeles (𝓞 K) K T, ‖Ghat (y * δ)‖ :=
      (Finset.sum_filter_of_ne fun y _ hne ↦ hsupp y (norm_ne_zero_iff.1 hne)).symm
    _ ≤ ∑ y ∈ insert 0 X, ‖Ghat (y * δ)‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_erase_subset 0 _)
        fun _ _ _ ↦ norm_nonneg _
    _ = ‖Ghat (0 * δ)‖ + ∑ y ∈ X, ‖Ghat (y * δ)‖ := Finset.sum_insert (Finset.notMem_erase 0 _)
    _ ≤ c * ∫ x, F x ∂placesVolume T + c * (ε * B₀) := by rw [h0]; exact add_le_add_right hX _
    _ = c * (ε * B₀ + ∫ x, F x ∂placesVolume T) := by ring

/-- **One-sided Poisson summation at the infinite places and a finite set of places.** Let `T` be
a finite set of finite places of a number field `K`, let `δ ∈ Kˣ` generate the inverse different,
and let `r` be a unit of the mixed space `K_∞ = ℝ^{r₁} × ℂ^{r₂}`. Let `F ≥ 0` be integrable on
`K_∞ × ∏_{v ∈ T} K_v` for `placesVolume T`, Lebesgue measure times the normalized local Haar
measures, and lower semicontinuous at the points `(r t, t)` for `t` in a finite set `V` of numbers
integral at every place outside `T`. Suppose that for every nonzero `y ∈ K` integral outside `T`
the integral of `F` against the phase `placesPhase T r (y δ)`,
`x ↦ ψ_∞ (-(y δ r⁻¹ x_∞)) ψ_f (-(y δ x_T))`, has modulus at most `β y * B₀`, where `B₀ ≥ 0`, and
that `ε` bounds the sum of `β` over every finite set of such `y`. Then
`∑_{t ∈ V} F (r t, t) ≤ vol(Ô) / N(r) * (ε B₀ + ∫ F)`, with `vol(Ô) = volIntegralAdeles K` and
`N(r)` the mixed norm of `r`. -/
theorem sum_le_mul_add_integral_of_norm_integral_le {δ : Kˣ}
    (hδ : (toPrincipalIdeal (𝓞 K) K δ : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ 1)
    (r : (mixedSpace K)ˣ) {V : Finset K} (hV : ∀ t ∈ V, ιf t ∈ sIntegralAdeles (𝓞 K) K T)
    {F : mixedSpace K × (∀ v : (T : Set (HeightOneSpectrum (𝓞 K))), v.val.adicCompletion K) → ℝ}
    (hF : Integrable F (placesVolume T)) (hF₀ : 0 ≤ F)
    (hF_lsc : ∀ t ∈ V, LowerSemicontinuousAt F
      ((r : mixedSpace K) * mixedEmbedding K t, restrictAt K (T : Set _) (ιf t)))
    {β : K → ℝ} {ε B₀ : ℝ} (hB₀ : 0 ≤ B₀)
    (hF_hat : ∀ y : K, y ≠ 0 → ιf y ∈ sIntegralAdeles (𝓞 K) K T →
      ‖∫ x, (placesPhase T r (y * δ) x : ℂ) * F x ∂placesVolume T‖ ≤ β y * B₀)
    (hβ : ∀ X : Finset K, (∀ y ∈ X, y ≠ 0) → (∀ y ∈ X, ιf y ∈ sIntegralAdeles (𝓞 K) K T) →
      ∑ y ∈ X, β y ≤ ε) :
    ∑ t ∈ V, F ((r : mixedSpace K) * mixedEmbedding K t, restrictAt K (T : Set _) (ιf t)) ≤
      volIntegralAdeles K / mixedEmbedding.norm (r : mixedSpace K) *
        (ε * B₀ + ∫ x, F x ∂placesVolume T) := by
  rw [← Finset.sum_congr rfl fun t ht ↦ extendToAdeles_algebraMap (r := r) (F := F) (hV t ht)]
  refine sum_le_of_sum_norm_adeleSelfDualFourier_le V (integrable_extendToAdeles hF)
    (Filter.Eventually.of_forall (extendToAdeles_nonneg hF₀))
    (fun t ht ↦ lowerSemicontinuousAt_extendToAdeles (by
      simpa only [AdeleRing.continuousAddEquivMixedSpace_algebraMap_fst,
        AdeleRing.algebraMap_snd_def] using hF_lsc t ht)) fun s ↦ ?_
  -- Reindex the frequencies by `ξ = y δ`.
  calc _
    _ = ∑ y ∈ s.map (Units.mulRight δ⁻¹).toEmbedding,
        ‖adeleSelfDualFourier K (fun x ↦ (extendToAdeles T r F x : ℂ)) (ιK (y * δ))‖ := by
      rw [Finset.sum_map]
      simp [Units.mulRight_apply]
    _ ≤ _ := sum_norm_adeleSelfDualFourier_extendToAdeles_le T hδ r hF hF₀ hB₀ hF_hat hβ _

end TauCeti.GlobalNumberFields
