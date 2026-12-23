/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import TauCeti.NumberTheory.LocalField.Haar.AdicCompletion
public import TauCeti.NumberTheory.NumberField.Global.Adeles.BorelSpace
public import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Haar
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Borel
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.FiniteIndexIdeal
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Haar
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Haar.DistribChar.FiniteProduct

/-!
# Normalized Haar measures on the adeles and the idele norm as a Haar character

Let `K` be a number field with `r₂` complex places. This file fixes the normalized additive Haar
measures of the adelic rings of `K` and computes how multiplication by an idele scales them. A
unit `x` scales images by its Haar character, `μ (x • s) = distribHaarChar _ x * μ s`, and so
pushes `μ` forward to `(distribHaarChar _ x)⁻¹ • μ`.

* **The finite adeles.** `μ_f` is the additive Haar measure on `𝔸_{K,f}` giving the integral
  adeles `∏_v 𝒪_v` mass `1`. It is the restricted product of the local Haar measures `μ_v` with
  `μ_v(𝒪_v) = 1` (`TauCeti.GlobalNumberFields.finiteAdeleHaar_eq_restrictedAddHaar`). A finite
  idele `a` has Haar character `∏ᶠ_v ‖a_v‖`, so multiplication by `a` pushes `μ_f` forward to
  `(∏ᶠ_v ‖a_v‖)⁻¹ • μ_f`. These are the general results of
  `TauCeti/RingTheory/DedekindDomain/FiniteAdeleRing/Haar.lean`, specialized to `𝓞 K`. The adelic
  ideal `t Ô` of a finite idele `t` therefore has volume the Haar character of `t`; an integral
  ideal `N` has `μ_f(N Ô) = N(N)⁻¹`, since `N Ô` has index `[𝓞 K : N]` in `Ô`, and with
  Mathlib's `N(𝔇) = |d_K|` the inverse different gives `μ_f(𝔇⁻¹ Ô) = |d_K|`.
* **The infinite adeles.** `μ_∞` on `K_∞ = ∏_{w | ∞} K_w` is `2^{r₂}` times the transport of the
  volume of the Minkowski space `ℝ^{r₁} × ℂ^{r₂}`; it is Lebesgue measure at the real places and
  twice Lebesgue measure at the complex places. A unit `x` of `K_∞` has Haar character
  `∏_w ‖x_w‖^{m_w}`, the multiplicity `m_w` being `2` at complex places.
* **The adeles.** `μ_𝔸 = μ_∞ × μ_f` on `𝔸_K = K_∞ × 𝔸_{K,f}`.
* **The idele norm is the Haar character.** For an idele `x`, the Haar character of `x` on the
  additive group of `𝔸_K` is the idele norm `‖x‖`, so multiplication by `x` pushes `μ_𝔸` forward to
  `‖x‖⁻¹ • μ_𝔸`. Its kernel is the norm-one subgroup, and by the product formula every principal
  idele preserves `μ_𝔸`.

The Haar characters do not depend on the normalizations; those enter only in the descriptions of
`μ_f` and `μ_∞`.

## Main definitions

* `TauCeti.GlobalNumberFields.finiteAdeleHaar`, `TauCeti.GlobalNumberFields.infiniteAdeleHaar`,
  `TauCeti.GlobalNumberFields.adeleHaar`.

## Main results

* `TauCeti.GlobalNumberFields.finiteAdeleHaar_integralAdeles`,
  `TauCeti.GlobalNumberFields.finiteAdeleHaar_eq_restrictedAddHaar`.
* `TauCeti.GlobalNumberFields.finiteAdeleHaar_finiteAdelicIdeal`: the volume of the adelic ideal
  `t Ô` is the Haar character of the finite idele `t`.
* `TauCeti.GlobalNumberFields.finiteAdeleHaar_finiteAdelicIdeal_mk0`,
  `TauCeti.GlobalNumberFields.finiteAdeleHaar_real_finiteAdelicIdeal_dual_one`:
  `μ_f(N Ô) = N(N)⁻¹` for a nonzero integral ideal `N`, and `μ_f(𝔇⁻¹ Ô) = |d_K|` for the inverse
  different `𝔇⁻¹`.
* `TauCeti.GlobalNumberFields.finiteAdeleHaar_real_finiteAdelicIdeal`: `μ_f(I Ô) = N(I)⁻¹` for
  every nonzero fractional ideal `I`.
* `TauCeti.GlobalNumberFields.coe_distribHaarChar_finiteAdeleRing_eq_inv_absNorm`: the Haar
  character of a finite idele `t`, its idele norm, is `N(t)⁻¹` for the fractional ideal of `t`.
* `TauCeti.GlobalNumberFields.infiniteAdeleHaar_eq_map_pi`: `μ_∞` is the product of `dx` at the
  real places and `2 dx dy` at the complex places.
* `TauCeti.GlobalNumberFields.infiniteAdeleHaar_apply`, `TauCeti.GlobalNumberFields.adeleHaar_prod`:
  evaluation of the infinite and full adelic measures.
* `TauCeti.GlobalNumberFields.map_infiniteAdeleHaar`: `μ_∞` transported to `ℝ^{r₁} × ℂ^{r₂}` is
  `2 ^ r₂` times its volume.
* `TauCeti.GlobalNumberFields.distribHaarChar_finiteAdeleRing`: main's
  `IsDedekindDomain.FiniteAdeleRing.distribHaarChar_eq_finprod`, with the local factors written as
  norms.
* `TauCeti.GlobalNumberFields.coe_distribHaarChar_finiteAdeleRing_algebraMap`: an element
  `x ∈ Kˣ` scales Haar measure on the finite adeles by `|N_{K/ℚ}(x)|⁻¹`.
* `TauCeti.GlobalNumberFields.distribHaarChar_infiniteAdeleRing`, from the local characters
  `NumberField.InfinitePlace.distribHaarChar_completion`.
* `TauCeti.GlobalNumberFields.distribHaarChar_adeleRing_eq_mul`: the Haar character of `𝔸_K`
  is the product of those of `K_∞` and `𝔸_{K,f}`.
* `TauCeti.GlobalNumberFields.distribHaarChar_adeleRing`: the idele norm is the Haar character of
  `𝔸_K`.
* `TauCeti.GlobalNumberFields.map_adeleHaar_mul`,
  `TauCeti.GlobalNumberFields.distribHaarChar_adeleRing_eq_one_iff`,
  `TauCeti.GlobalNumberFields.map_adeleHaar_mul_eq_self_iff`,
  `TauCeti.GlobalNumberFields.map_adeleHaar_mul_unitEmbedding`.

## References

* V. Platonov, A. Rapinchuk and I. Rapinchuk, *Algebraic Groups and Number Theory*, Vol. I,
  2nd ed., §3.5, pp. 186–189 (the modulus of an automorphism, and restricted Haar products).
* A. V. Sutherland, *Number Theory I*, MIT 18.785 lecture notes, Lecture 23, §23.3, p. 6.
* The FLT project (`ImperialCollegeLondon/FLT`, Apache 2.0) computes Haar characters on adele
  rings in `FLT/HaarMeasure/HaarChar/FiniteAdeleRing.lean` (by Kevin Buzzard, Bryan Wang Peng Jun
  and Pietro Monticone) and `FLT/HaarMeasure/HaarChar/AdeleRing.lean` (by Kevin Buzzard, Bryan Wang
  Peng Jun, Salvatore Mercuri, Pietro Monticone and Ruben Van de Velde).
-/

public section

noncomputable section

open IsDedekindDomain MeasureTheory Measure NumberField RestrictedProduct TauCeti
  TopologicalSpace
open scoped NNReal ENNReal

namespace TauCeti.GlobalNumberFields

variable (K : Type*) [Field K] [NumberField K]

/-! ### The finite adeles -/

/-- **The normalized Haar measure on the finite adeles**: the additive Haar measure on `𝔸_{K,f}`
giving the integral adeles `∏_v 𝒪_v` mass `1`. -/
def finiteAdeleHaar : Measure (FiniteAdeleRing (𝓞 K) K) :=
  addHaarMeasure (FiniteAdeleRing.integralAdelesPositiveCompacts (𝓞 K) K)

theorem finiteAdeleHaar_def :
    finiteAdeleHaar K = addHaarMeasure (FiniteAdeleRing.integralAdelesPositiveCompacts (𝓞 K) K) :=
  (rfl)

instance isAddHaarMeasure_finiteAdeleHaar : (finiteAdeleHaar K).IsAddHaarMeasure := by
  rw [finiteAdeleHaar_def]
  infer_instance

instance regular_finiteAdeleHaar : (finiteAdeleHaar K).Regular := by
  rw [finiteAdeleHaar_def]
  infer_instance

/-- The integral adeles have mass `1` for `finiteAdeleHaar`. -/
@[simp]
theorem finiteAdeleHaar_integralAdeles :
    finiteAdeleHaar K (FiniteAdeleRing.integralAdeles (𝓞 K) K) = 1 :=
  FiniteAdeleRing.coe_integralAdelesPositiveCompacts (𝓞 K) K ▸ addHaarMeasure_self

section AdelicIdeal

/-! ### Volumes of adelic ideals -/

open FiniteAdeleRing
open scoped nonZeroDivisors

variable {K}

local notation "𝔸f" => FiniteAdeleRing (𝓞 K) K

/-- The inverse different `𝔇⁻¹ = FractionalIdeal.dual ℤ ℚ 1` of `K`, as a unit. -/
local notation "𝔇⁻¹" => Units.mk0 (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K))
  (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)

/-- The normalized Haar measure of `t Ô` is the Haar character of the finite idele `t`. -/
theorem finiteAdeleHaar_finiteAdelicIdeal (t : 𝔸fˣ) :
    finiteAdeleHaar K (finiteAdelicIdeal (toFractionalIdeal t)) = distribHaarChar 𝔸f t := by
  have h : (fun x : 𝔸f ↦ (t : 𝔸f) * x) = (t • ·) := funext fun x ↦ (Units.smul_def t x).symm
  rw [t.coe_finiteAdelicIdeal_eq_image rfl, h, Set.image_smul, ← distribHaarChar_mul,
    finiteAdeleHaar_integralAdeles, mul_one]

/-- **The normalized volume of an integral adelic ideal**: for a nonzero ideal `N` of `𝓞 K`,
`μ_f(N Ô) = N(N)⁻¹`, because `N Ô` has index `[𝓞 K : N]` in `Ô`. -/
theorem finiteAdeleHaar_finiteAdelicIdeal_mk0 {N : Ideal (𝓞 K)} (hN : N ≠ ⊥) :
    finiteAdeleHaar K
        (finiteAdelicIdeal (FractionalIdeal.mk0 K ⟨N, mem_nonZeroDivisors_of_ne_zero hN⟩)) =
      (Ideal.absNorm N : ENNReal)⁻¹ := by
  have _ : Finite (𝓞 K ⧸ N) := Ring.HasFiniteQuotients.finiteQuotient hN
  have h := natCard_mul_measure_image_completedIdeal (finiteAdeleHaar K) hN
  rw [image_coe_completedIdeal hN, finiteAdeleHaar_integralAdeles, ← Submodule.cardQuot_apply,
    ← Ideal.absNorm_apply] at h
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm] at h)

/-- **The volume of the adelic inverse different is the discriminant**: `μ_f(𝔇⁻¹ Ô) = |d_K|`.
Indeed `𝔇 Ô` has volume `N(𝔇)⁻¹ = |d_K|⁻¹`, and `𝔇⁻¹ Ô` and `𝔇 Ô` are `d Ô` and `d⁻¹ Ô` for one
finite idele `d`, whose volumes are inverse Haar characters. -/
theorem finiteAdeleHaar_real_finiteAdelicIdeal_dual_one :
    (finiteAdeleHaar K).real (finiteAdelicIdeal 𝔇⁻¹) = |(discr K : ℝ)| := by
  set D := differentIdeal ℤ (𝓞 K)
  have hD : D ≠ ⊥ := differentIdeal_ne_bot
  obtain ⟨d, hd⟩ := toFractionalIdeal_surjective (𝔇⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
  have hDd : FractionalIdeal.mk0 K ⟨D, mem_nonZeroDivisors_of_ne_zero hD⟩ =
      toFractionalIdeal d⁻¹ := by
    refine Units.ext ?_
    rw [map_inv, hd, FractionalIdeal.coe_mk0, Units.val_inv_eq_inv_val, Units.val_mk0,
      coeIdeal_differentIdeal ℤ ℚ]
  have h := finiteAdeleHaar_finiteAdelicIdeal_mk0 hD
  rw [hDd, finiteAdeleHaar_finiteAdelicIdeal, map_inv, ENNReal.coe_inv
    (distribHaarChar_pos (A := 𝔸f)).ne', inv_inj, absNorm_differentIdeal (K := K)] at h
  rw [measureReal_def, ← hd, finiteAdeleHaar_finiteAdelicIdeal, h]
  simp [Nat.cast_natAbs]

/-- `μ_f(t Ô)` is the Haar character of `t`, as a real number. -/
private theorem finiteAdeleHaar_real_finiteAdelicIdeal_toFractionalIdeal (t : 𝔸fˣ) :
    (finiteAdeleHaar K).real (finiteAdelicIdeal (toFractionalIdeal t)) =
      distribHaarChar 𝔸f t := by
  rw [measureReal_def, finiteAdeleHaar_finiteAdelicIdeal, ENNReal.coe_toReal]

/-- `μ_f(I Ô) = N(I)⁻¹` for an integral ideal `I`. -/
private theorem finiteAdeleHaar_real_finiteAdelicIdeal_of_le_one
    {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ} (hI : (I : FractionalIdeal (𝓞 K)⁰ K) ≤ 1) :
    (finiteAdeleHaar K).real (finiteAdelicIdeal I) =
      ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ)⁻¹ := by
  obtain ⟨N, hN⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.1 hI
  have hN0 : N ≠ ⊥ := by
    rintro rfl
    exact I.ne_zero (by rw [← hN, FractionalIdeal.coeIdeal_bot])
  have hI' : I = FractionalIdeal.mk0 K ⟨N, mem_nonZeroDivisors_of_ne_zero hN0⟩ :=
    Units.ext (by rw [FractionalIdeal.coe_mk0, hN])
  rw [measureReal_def, hI', finiteAdeleHaar_finiteAdelicIdeal_mk0 hN0, FractionalIdeal.coe_mk0,
    FractionalIdeal.coeIdeal_absNorm, ENNReal.toReal_inv, ENNReal.toReal_natCast, Rat.cast_natCast]

/-- **The normalized volume of an adelic ideal**: `μ_f(I Ô) = N(I)⁻¹` for every nonzero
fractional ideal `I`, where `N(I)` is its absolute norm. -/
theorem finiteAdeleHaar_real_finiteAdelicIdeal (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (finiteAdeleHaar K).real (finiteAdelicIdeal I) =
      ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ)⁻¹ := by
  -- With `d ∈ 𝓞 K` the denominator of `I`, the ideals `D = (d)` and `D I` are integral. Both
  -- sides are multiplicative in the ideal and agree on integral ideals, so the claim for `I`
  -- follows from the claims for `D` and `D I`.
  set d : K := algebraMap (𝓞 K) K (I : FractionalIdeal (𝓞 K)⁰ K).den
  have hd : d ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (I : FractionalIdeal (𝓞 K)⁰ K).den.property
  set D : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
    Units.mk0 (FractionalIdeal.spanSingleton (𝓞 K)⁰ d)
      ((FractionalIdeal.spanSingleton_ne_zero_iff).2 hd)
  have hD : (D : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 := by
    rw [Units.val_mk0, ← FractionalIdeal.coeIdeal_span_singleton]
    exact FractionalIdeal.coeIdeal_le_one
  have hDI : ((D * I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 := by
    rw [Units.val_mul, Units.val_mk0, FractionalIdeal.den_mul_self_eq_num']
    exact FractionalIdeal.coeIdeal_le_one
  obtain ⟨t, rfl⟩ := toFractionalIdeal_surjective I
  obtain ⟨u, hu⟩ := toFractionalIdeal_surjective D
  -- `μ_f(D I) = χ(u t)` and `μ_f(D) = χ(u)`, where `χ` is the Haar character.
  have h1 := finiteAdeleHaar_real_finiteAdelicIdeal_of_le_one hDI
  rw [← hu, ← map_mul, finiteAdeleHaar_real_finiteAdelicIdeal_toFractionalIdeal] at h1
  have h2 := finiteAdeleHaar_real_finiteAdelicIdeal_of_le_one hD
  rw [← hu, finiteAdeleHaar_real_finiteAdelicIdeal_toFractionalIdeal] at h2
  rw [finiteAdeleHaar_real_finiteAdelicIdeal_toFractionalIdeal]
  simp only [map_mul, NNReal.coe_mul, Units.val_mul, Rat.cast_mul, mul_inv] at h1
  have hN : ((FractionalIdeal.absNorm ((toFractionalIdeal u : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
      FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ) ≠ 0 := by
    exact_mod_cast FractionalIdeal.absNorm_eq_zero_iff.not.2 (toFractionalIdeal u).ne_zero
  rw [h2] at h1
  exact mul_left_cancel₀ (inv_ne_zero hN) h1

/-- **The idele norm of a finite idele is the inverse norm of its ideal.** Multiplication by a
finite idele `t` scales additive Haar measure on the finite adeles by
`|t| = ∏_v |t_v|_v = N(t)⁻¹`, where `N(t)` is the absolute norm of the fractional ideal of `t`. -/
theorem coe_distribHaarChar_finiteAdeleRing_eq_inv_absNorm (t : 𝔸fˣ) :
    (distribHaarChar 𝔸f t : ℝ) =
      ((FractionalIdeal.absNorm (toFractionalIdeal t : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ)⁻¹ := by
  rw [← finiteAdeleHaar_real_finiteAdelicIdeal_toFractionalIdeal,
    finiteAdeleHaar_real_finiteAdelicIdeal]

end AdelicIdeal

/-- An additive Haar measure on `𝔸_{K,f}` giving the integral adeles mass `1` is
`finiteAdeleHaar`. -/
theorem eq_finiteAdeleHaar {μ : Measure (FiniteAdeleRing (𝓞 K) K)} [μ.IsAddHaarMeasure]
    (hμ : μ (FiniteAdeleRing.integralAdeles (𝓞 K) K) = 1) : μ = finiteAdeleHaar K :=
  ((addHaarMeasure_eq_iff (FiniteAdeleRing.integralAdelesPositiveCompacts (𝓞 K) K) μ).2
    (by rwa [FiniteAdeleRing.coe_integralAdelesPositiveCompacts])).symm

/-- **`finiteAdeleHaar` is a restricted product of local Haar measures**: it is the restricted
product of the normalized additive Haar measures `μ_v` on the local fields `K_v`, those with
`μ_v(𝒪_v) = 1` (`TauCeti.existsUnique_isAddHaarMeasure_measure_integer_eq_one`). This is
`IsDedekindDomain.FiniteAdeleRing.addHaarMeasure_eq_restrictedAddHaar` for these measures. -/
theorem finiteAdeleHaar_eq_restrictedAddHaar :
    finiteAdeleHaar K =
      restrictedAddHaar (G := fun v : HeightOneSpectrum (𝓞 K) ↦ v.adicCompletion K)
        (fun v ↦ v.adicCompletionIntegers K)
        (fun v ↦ localAddHaar (v.adicCompletion K))
        (.of_forall fun v ↦ v.localAddHaar_adicCompletionIntegers) :=
  FiniteAdeleRing.addHaarMeasure_eq_restrictedAddHaar (𝓞 K) K _
    (fun v ↦ v.localAddHaar_adicCompletionIntegers)

/-- **The Haar character of a finite idele**, in terms of the norms of the local fields: a finite
idele `a` scales Haar measure on `𝔸_{K,f}` by `∏ᶠ_v ‖a_v‖`. This is
`IsDedekindDomain.FiniteAdeleRing.distribHaarChar_eq_finprod`, whose local factors `|a_v|_v` are
the norms `‖a_v‖`
(`IsDedekindDomain.HeightOneSpectrum.normalizedAbsoluteValue_adicCompletion_eq_nnnorm`).
-/
theorem distribHaarChar_finiteAdeleRing (a : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    distribHaarChar (FiniteAdeleRing (𝓞 K) K) a =
      ∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖(a : FiniteAdeleRing (𝓞 K) K) v‖₊ := by
  rw [FiniteAdeleRing.distribHaarChar_eq_finprod]
  exact finprod_congr fun v ↦ v.normalizedAbsoluteValue_adicCompletion_eq_nnnorm _

variable {K} in
/-- **The Haar character of a principal finite idele.** An element `x ∈ Kˣ` scales Haar measure
on `𝔸_{K,f}` by `|N_{K/ℚ}(x)|⁻¹`, by `distribHaarChar_finiteAdeleRing` and the product formula
`TauCeti.GlobalNumberFields.finprod_normalizedAbsValue_inl`. -/
theorem coe_distribHaarChar_finiteAdeleRing_algebraMap (x : Kˣ) :
    (distribHaarChar (FiniteAdeleRing (𝓞 K) K)
        (Units.map (algebraMap K (FiniteAdeleRing (𝓞 K) K) : K →* FiniteAdeleRing (𝓞 K) K) x) :
          ℝ) =
      |(Algebra.norm ℚ (x : K) : ℝ)|⁻¹ := by
  rw [distribHaarChar_finiteAdeleRing, ← Rat.cast_abs, ← Rat.cast_inv,
    ← finprod_normalizedAbsValue_inl x.ne_zero]
  refine ((NNReal.toRealHom : ℝ≥0 →* ℝ).map_finprod_of_injective NNReal.coe_injective _).trans ?_
  refine finprod_congr fun v ↦ ?_
  rw [normalizedAbsValue_inl_eq_norm_coe]
  simp [FiniteAdeleRing.algebraMap_apply]

/-! ### The infinite adeles -/

/-- **The Haar character of the infinite adeles.** A unit `x` of `K_∞` scales Haar measure by
`∏_w ‖x_w‖ ^ m_w`. -/
@[simp]
theorem distribHaarChar_infiniteAdeleRing (x : (InfiniteAdeleRing K)ˣ) :
    distribHaarChar (InfiniteAdeleRing K) x =
      ∏ w : InfinitePlace K, ‖(x : InfiniteAdeleRing K) w‖₊ ^ w.mult := by
  let coord (w : InfinitePlace K) : (InfiniteAdeleRing K)ˣ →* w.Completionˣ :=
    Units.map (Pi.evalRingHom (fun w : InfinitePlace K ↦ w.Completion) w).toMonoidHom
  let (w : InfinitePlace K) : DistribMulAction (InfiniteAdeleRing K)ˣ w.Completion :=
    DistribMulAction.compHom _ (coord w)
  let (w : InfinitePlace K) : ContinuousConstSMul (InfiniteAdeleRing K)ˣ w.Completion :=
    ⟨fun a ↦ continuous_const_smul (coord w a)⟩
  have h : distribHaarChar (InfiniteAdeleRing K) x =
      ∏ w : InfinitePlace K, distribHaarChar w.Completion x :=
    distribHaarChar_pi (A := fun w : InfinitePlace K ↦ w.Completion) x
  rw [h]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [distribHaarChar_compHom (coord w), InfinitePlace.distribHaarChar_completion]
  rfl

open scoped Classical in
/-- **The normalized Haar measure on the infinite adeles**: `2 ^ r₂` times the transport of the
volume of the Minkowski space `ℝ^{r₁} × ℂ^{r₂}`, that is, Lebesgue measure at the real places and
twice Lebesgue measure at the complex places. The transport along
`NumberField.InfiniteAdeleRing.continuousAddEquivMixedSpace` is an additive Haar measure by
Mathlib's `ContinuousAddEquiv.isAddHaarMeasure_map`. -/
def infiniteAdeleHaar : Measure (InfiniteAdeleRing K) :=
  (2 : ℝ≥0∞) ^ InfinitePlace.nrComplexPlaces K •
    (volume : Measure (mixedEmbedding.mixedSpace K)).map
      (InfiniteAdeleRing.continuousAddEquivMixedSpace K).symm

open scoped Classical in
theorem infiniteAdeleHaar_def :
    infiniteAdeleHaar K = (2 : ℝ≥0∞) ^ InfinitePlace.nrComplexPlaces K •
      (volume : Measure (mixedEmbedding.mixedSpace K)).map
        (InfiniteAdeleRing.continuousAddEquivMixedSpace K).symm :=
  (rfl)

open scoped Classical in
/-- **`μ_∞` is a product of local measures**: transported to the mixed space `ℝ^{r₁} × ℂ^{r₂}`, it
is the product of Lebesgue measure `dx` at the real places and of `2 dx dy` at the complex places.
These are the self-dual measures of the standard archimedean characters
(`Real.fourierIntegral_fourierIntegral_fourierChar`,
`TauCeti.fourierIntegral_fourierIntegral_complexTraceChar`). -/
theorem infiniteAdeleHaar_eq_map_pi :
    infiniteAdeleHaar K =
      ((Measure.pi fun _ : {w : InfinitePlace K // w.IsReal} ↦ (volume : Measure ℝ)).prod
        (Measure.pi fun _ : {w : InfinitePlace K // w.IsComplex} ↦
          (2 : ℝ≥0) • (volume : Measure ℂ))).map
        (InfiniteAdeleRing.continuousAddEquivMixedSpace K).symm := by
  have hpi : (Measure.pi fun _ : {w : InfinitePlace K // w.IsComplex} ↦
      (2 : ℝ≥0) • (volume : Measure ℂ)) =
      (2 : ℝ≥0∞) ^ InfinitePlace.nrComplexPlaces K •
        Measure.pi fun _ : {w : InfinitePlace K // w.IsComplex} ↦ (volume : Measure ℂ) := by
    rw [Measure.pi_smul (fun _ ↦ (2 : ℝ≥0)) (fun _ ↦ (volume : Measure ℂ)), Finset.prod_const,
      Finset.card_univ, ENNReal.smul_def, ENNReal.coe_pow, ENNReal.coe_ofNat]
  rw [hpi, Measure.prod_smul_right, Measure.map_smul, infiniteAdeleHaar_def,
    Measure.volume_eq_prod, volume_pi, volume_pi]
  exact (InfiniteAdeleRing.continuousAddEquivMixedSpace K).symm.continuous.aemeasurable

open scoped Classical in
/-- `infiniteAdeleHaar` evaluated on a set: `2 ^ r₂` times the volume of its image in the
Minkowski space. -/
theorem infiniteAdeleHaar_apply (s : Set (InfiniteAdeleRing K)) :
    infiniteAdeleHaar K s = 2 ^ InfinitePlace.nrComplexPlaces K *
      volume (InfiniteAdeleRing.continuousAddEquivMixedSpace K '' s) := by
  have he : MeasurableEmbedding (InfiniteAdeleRing.continuousAddEquivMixedSpace K).symm :=
    (InfiniteAdeleRing.continuousAddEquivMixedSpace K).symm.toHomeomorph.measurableEmbedding
  rw [infiniteAdeleHaar_def, _root_.smul_apply, he.map_apply, smul_eq_mul]
  exact congrArg (_ * volume ·)
    ((InfiniteAdeleRing.continuousAddEquivMixedSpace K).toHomeomorph.image_eq_preimage_symm s).symm

open scoped Classical in
/-- `μ_∞` transported to the Minkowski space `ℝ^{r₁} × ℂ^{r₂}` is `2 ^ r₂` times its volume. -/
theorem map_infiniteAdeleHaar :
    (infiniteAdeleHaar K).map (InfiniteAdeleRing.continuousAddEquivMixedSpace K) =
      ((2 : ℝ≥0) ^ InfinitePlace.nrComplexPlaces K) •
        (volume : Measure (mixedEmbedding.mixedSpace K)) := by
  let e := InfiniteAdeleRing.continuousAddEquivMixedSpace K
  have hm : Measurable (e : InfiniteAdeleRing K → mixedEmbedding.mixedSpace K) :=
    e.continuous.measurable
  have hm' : Measurable (e.symm : mixedEmbedding.mixedSpace K → InfiniteAdeleRing K) :=
    e.symm.continuous.measurable
  rw [infiniteAdeleHaar_def, Measure.map_smul, Measure.map_map hm hm',
    show ⇑e ∘ ⇑e.symm = id from funext e.apply_symm_apply, Measure.map_id, ENNReal.smul_def,
    ENNReal.coe_pow, ENNReal.coe_ofNat]
  exact hm.aemeasurable

open scoped Classical in
instance isAddHaarMeasure_infiniteAdeleHaar : (infiniteAdeleHaar K).IsAddHaarMeasure := by
  have : ((volume : Measure (mixedEmbedding.mixedSpace K)).map
      (InfiniteAdeleRing.continuousAddEquivMixedSpace K).symm).IsAddHaarMeasure :=
    (InfiniteAdeleRing.continuousAddEquivMixedSpace K).symm.isAddHaarMeasure_map _
  rw [infiniteAdeleHaar_def]
  exact IsAddHaarMeasure.smul _ (by simp) (by simp)

/-! ### The adeles and the ideles -/

/-- **The normalized Haar measure on the adeles**: the product `μ_∞ × μ_f` of
`infiniteAdeleHaar` and `finiteAdeleHaar` on `𝔸_K = K_∞ × 𝔸_{K,f}`. -/
def adeleHaar : Measure (AdeleRing (𝓞 K) K) :=
  (infiniteAdeleHaar K).prod (finiteAdeleHaar K)

theorem adeleHaar_def : adeleHaar K = (infiniteAdeleHaar K).prod (finiteAdeleHaar K) :=
  (rfl)

/-- `adeleHaar` on a box `s × t` is the product of the masses of its two factors. -/
@[simp]
theorem adeleHaar_prod (s : Set (InfiniteAdeleRing K)) (t : Set (FiniteAdeleRing (𝓞 K) K)) :
    adeleHaar K (s ×ˢ t) = infiniteAdeleHaar K s * finiteAdeleHaar K t := by
  rw [adeleHaar_def]
  exact prod_prod s t

instance isAddHaarMeasure_adeleHaar : (adeleHaar K).IsAddHaarMeasure :=
  inferInstanceAs <|
    ((infiniteAdeleHaar K).prod (finiteAdeleHaar K)).IsAddHaarMeasure

/-- **The Haar character of the adeles factors through `𝔸_K = K_∞ × 𝔸_{K,f}`.** The Haar
character of an idele on `𝔸_K` is the product of the Haar characters of its infinite part on
`K_∞` and of its finite part on `𝔸_{K,f}`. -/
theorem distribHaarChar_adeleRing_eq_mul (x : IdeleGroup (𝓞 K) K) :
    distribHaarChar (AdeleRing (𝓞 K) K) x =
      distribHaarChar (InfiniteAdeleRing K)
          (Units.map (MonoidHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)) x) *
        distribHaarChar (FiniteAdeleRing (𝓞 K) K) (IdeleGroup.toFiniteIdele (𝓞 K) K x) := by
  let fi : IdeleGroup (𝓞 K) K →* (InfiniteAdeleRing K)ˣ :=
    Units.map (MonoidHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K))
  let ff : IdeleGroup (𝓞 K) K →* (FiniteAdeleRing (𝓞 K) K)ˣ :=
    Units.map (MonoidHom.snd (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K))
  let : DistribMulAction (IdeleGroup (𝓞 K) K) (InfiniteAdeleRing K) :=
    DistribMulAction.compHom _ fi
  let : DistribMulAction (IdeleGroup (𝓞 K) K) (FiniteAdeleRing (𝓞 K) K) :=
    DistribMulAction.compHom _ ff
  let : ContinuousConstSMul (IdeleGroup (𝓞 K) K) (InfiniteAdeleRing K) :=
    ⟨fun a ↦ continuous_const_smul (fi a)⟩
  let : ContinuousConstSMul (IdeleGroup (𝓞 K) K) (FiniteAdeleRing (𝓞 K) K) :=
    ⟨fun a ↦ continuous_const_smul (ff a)⟩
  have h : distribHaarChar (AdeleRing (𝓞 K) K) x =
      distribHaarChar (InfiniteAdeleRing K) x *
        distribHaarChar (FiniteAdeleRing (𝓞 K) K) x :=
    distribHaarChar_prod (A := InfiniteAdeleRing K) (B := FiniteAdeleRing (𝓞 K) K) x
  have hf : IdeleGroup.toFiniteIdele (𝓞 K) K x = ff x :=
    Units.ext (IdeleGroup.coe_toFiniteIdele (𝓞 K) K x)
  rw [h, distribHaarChar_compHom fi, distribHaarChar_compHom ff, hf]

/-- **The idele norm is the Haar character of the adeles.** Multiplication by an idele `x`
scales additive Haar measure on `𝔸_K` by the idele norm `‖x‖`: `μ (x • s) = ‖x‖ * μ s` for
regular additive Haar measures `μ`. -/
@[simp]
theorem distribHaarChar_adeleRing (x : IdeleGroup (𝓞 K) K) :
    distribHaarChar (AdeleRing (𝓞 K) K) x = ideleNorm x := by
  rw [distribHaarChar_adeleRing_eq_mul, distribHaarChar_infiniteAdeleRing,
    distribHaarChar_finiteAdeleRing]
  refine NNReal.eq ?_
  rw [coe_ideleNorm, NNReal.coe_mul, NNReal.coe_prod]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    simp [InfinitePlace.completionNormalizedAbsValue_apply, InfinitePlace.coe_ideleInfiniteCoord]
  · refine ((NNReal.toRealHom : ℝ≥0 →* ℝ).map_finprod_of_injective NNReal.coe_injective _).trans
      (finprod_congr fun v ↦ ?_)
    simp [HeightOneSpectrum.coe_ideleFiniteCoord]

/-- **Pushforward of the adelic Haar measure.** Multiplication by an idele `x` pushes `adeleHaar`
forward to `‖x‖⁻¹ • adeleHaar`. -/
theorem map_adeleHaar_mul (x : IdeleGroup (𝓞 K) K) :
    (adeleHaar K).map ((x : AdeleRing (𝓞 K) K) * ·) = (ideleNorm x : ℝ≥0)⁻¹ • adeleHaar K := by
  simp_rw [← smul_eq_mul, ← Units.smul_def]
  rw [map_smul_eq_inv_distribHaarChar_smul, distribHaarChar_adeleRing]

/-- The kernel of the Haar character of the adeles is the norm-one subgroup of the ideles. -/
theorem distribHaarChar_adeleRing_eq_one_iff (x : IdeleGroup (𝓞 K) K) :
    distribHaarChar (AdeleRing (𝓞 K) K) x = 1 ↔ ideleNorm x = 1 := by
  rw [distribHaarChar_adeleRing, Units.val_eq_one]

/-- An idele preserves `adeleHaar` under multiplication exactly when its idele norm is `1`. -/
theorem map_adeleHaar_mul_eq_self_iff (x : IdeleGroup (𝓞 K) K) :
    (adeleHaar K).map ((x : AdeleRing (𝓞 K) K) * ·) = adeleHaar K ↔ ideleNorm x = 1 := by
  simp_rw [← smul_eq_mul, ← Units.smul_def]
  rw [map_smul_eq_self_iff_distribHaarChar_eq_one, distribHaarChar_adeleRing_eq_one_iff]

/-- **The product formula, measure-theoretically.** Multiplication by a principal idele preserves
`adeleHaar`. -/
theorem map_adeleHaar_mul_unitEmbedding (a : Kˣ) :
    (adeleHaar K).map ((IdeleGroup.unitEmbedding (𝓞 K) K a : AdeleRing (𝓞 K) K) * ·) =
      adeleHaar K := by
  rw [map_adeleHaar_mul, ideleNorm_unitEmbedding, Units.val_one, inv_one, one_smul]

end TauCeti.GlobalNumberFields
