/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.ChangeOfVariables
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory

/-!
# Fourier multipliers on Bochner spaces

Let `V` be a finite-dimensional real inner product space and `X`, `Y` complex normed spaces. An
operator-valued symbol `m : V → (X →L[ℂ] Y)` defines the Fourier multiplier `f ↦ 𝓕⁻ (m • 𝓕 f)`
from `X`-valued to `Y`-valued functions on `V`. The symbols of interest jump, as the symbol
`-i sgn ξ` of the Hilbert transform does, so they need not have temperate growth, and the
multiplier is tested on the inverse Fourier transforms `𝓕⁻ a` of integrable frequency data `a`,
where it acts by `𝓕⁻ a ↦ 𝓕⁻ (ξ ↦ m ξ (a ξ))`. A bound `C` on `Lᵖ` asks for the
estimate `‖𝓕⁻ (ξ ↦ m ξ (a ξ))‖_p ≤ C ‖𝓕⁻ a‖_p` on every such test function in `Lᵖ`.

The symbol is only asked to be essentially bounded in operator norm and almost everywhere strongly
measurable on each vector, which is weaker than strong measurability in operator norm when `X` is
not separable. Because of this, the product `ξ ↦ m ξ (a ξ)` with integrable data is also asked to
be integrable as part of the bound.

## Main declarations

* `TauCeti.IsFourierSymbol m`: `m` is essentially bounded in operator norm and almost everywhere
  strongly measurable on each vector.
* `TauCeti.FourierMultiplierBound p m C`: `m` is such a symbol and the multiplier is bounded by `C`
  on `Lᵖ`, tested on inverse Fourier transforms of integrable data.
* `TauCeti.fourierMultiplierNorm p m`: the least such bound, `∞` if there is none. It is attained
  when finite (`TauCeti.fourierMultiplierBound_toNNReal_fourierMultiplierNorm`), so
  `fourierMultiplierNorm p m ≤ C` exactly when `C` is a bound
  (`TauCeti.fourierMultiplierNorm_le_iff`).

## Main results

* `TauCeti.fourierMultiplierNorm_const_le`: a constant symbol `T` has norm at most `‖T‖`.
* `TauCeti.fourierMultiplierNorm_add_le`, `TauCeti.fourierMultiplierNorm_comp_le`: the norm is
  subadditive for `1 ≤ p`, and submultiplicative under composition of finite-norm symbols.
* `TauCeti.fourierMultiplierNorm_comp_sub_const`,
  `TauCeti.fourierMultiplierNorm_fourierChar_smul`,
  `TauCeti.fourierMultiplierNorm_comp_continuousLinearEquiv`: translating the symbol, multiplying
  it by a character `𝐞 ⟪·, c⟫`, or precomposing it with a linear automorphism does not change the
  norm. On the physical side these are a modulation, a translation, and a linear change of
  variables.

The three invariances rest on how these operations act on the inverse Fourier transform in `Lᵖ`:
translating `f` multiplies `𝓕⁻ f` by a character and so preserves its `Lᵖ` seminorm
(`TauCeti.eLpNorm_fourierInv_comp_sub_const`), multiplying `f` by `𝐞 ⟪·, c⟫` translates `𝓕⁻ f`
(`TauCeti.fourierInv_fourierChar_smul`), and precomposing `f` with a linear automorphism `A`
multiplies the `Lᵖ` seminorm of `𝓕⁻ f` by `|det A| ^ (1 / p - 1)`
(`TauCeti.eLpNorm_fourierInv_comp_continuousLinearEquiv`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I:
  Martingales and Littlewood–Paley Theory*, §§5.2–5.3.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal FourierTransform RealInnerProductSpace

namespace TauCeti

variable {V X Y Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-! ### Translations and linear changes of variables of inverse Fourier transforms in `Lᵖ` -/

section FourierInv

/-- Translating a function does not change whether its inverse Fourier transform is almost
everywhere strongly measurable: the transform is only multiplied by the character `𝐞 ⟪a, ·⟫`. -/
private theorem aestronglyMeasurable_fourierInv_comp_sub_const_iff {f : V → X} (a : V) :
    AEStronglyMeasurable (𝓕⁻ fun ξ ↦ f (ξ - a)) volume ↔ AEStronglyMeasurable (𝓕⁻ f) volume := by
  have key (g : V → X) (b : V) (hg : AEStronglyMeasurable (𝓕⁻ g) volume) :
      AEStronglyMeasurable (𝓕⁻ fun ξ ↦ g (ξ - b)) volume := by
    have h : (𝓕⁻ fun ξ ↦ g (ξ - b)) = fun x ↦ 𝐞 ⟪b, x⟫ • 𝓕⁻ g x :=
      funext (fourierInv_comp_sub_const g b)
    rw [h]
    exact (Real.continuous_fourierChar.comp (continuous_const.inner continuous_id)
      ).aestronglyMeasurable.smul hg
  refine ⟨fun h ↦ ?_, key f a⟩
  simpa using key _ (-a) h

/-- Translating a function does not change the `Lᵖ` seminorm of its inverse Fourier transform:
`‖𝓕⁻ (f (· - a))‖_p = ‖𝓕⁻ f‖_p`. -/
theorem eLpNorm_fourierInv_comp_sub_const (f : V → X) (a : V) (p : ℝ≥0∞) :
    eLpNorm (𝓕⁻ fun ξ ↦ f (ξ - a)) p volume = eLpNorm (𝓕⁻ f) p volume := by
  by_cases hf : AEStronglyMeasurable (𝓕⁻ f) volume
  · exact eLpNorm_congr_norm_ae ((aestronglyMeasurable_fourierInv_comp_sub_const_iff a).2 hf) hf
      (.of_forall fun x ↦ by rw [fourierInv_comp_sub_const, Circle.norm_smul])
  · rw [eLpNorm_of_not_aestronglyMeasurable hf, eLpNorm_of_not_aestronglyMeasurable
      (mt (aestronglyMeasurable_fourierInv_comp_sub_const_iff a).1 hf)]

/-- Translating a function preserves membership of its inverse Fourier transform in `Lᵖ`. -/
theorem memLp_fourierInv_comp_sub_const_iff {f : V → X} (a : V) {p : ℝ≥0∞} :
    MemLp (𝓕⁻ fun ξ ↦ f (ξ - a)) p volume ↔ MemLp (𝓕⁻ f) p volume := by
  by_cases hf : AEStronglyMeasurable (𝓕⁻ f) volume
  · exact memLp_congr_norm ((aestronglyMeasurable_fourierInv_comp_sub_const_iff a).2 hf) hf
      (.of_forall fun x ↦ by rw [fourierInv_comp_sub_const, Circle.norm_smul])
  · exact iff_of_false
      (fun h ↦ hf ((aestronglyMeasurable_fourierInv_comp_sub_const_iff a).1 h.aestronglyMeasurable))
      (fun h ↦ hf h.aestronglyMeasurable)

/-- **Modulation and the inverse transform**: multiplying a function by the character `𝐞 ⟪·, c⟫`
translates its inverse Fourier transform by `-c`, `𝓕⁻ (𝐞 ⟪·, c⟫ • f) x = 𝓕⁻ f (x + c)`. -/
theorem fourierInv_fourierChar_smul (f : V → X) (c x : V) :
    𝓕⁻ (fun ξ ↦ 𝐞 ⟪ξ, c⟫ • f ξ) x = 𝓕⁻ f (x + c) := by
  rw [Real.fourierInv_eq_fourier_neg, fourier_fourierChar_smul, Real.fourierInv_eq_fourier_neg,
    neg_add']

/-- **Linear change of variables in the `Lᵖ` seminorm of the inverse Fourier transform:**
precomposing a function with a linear automorphism `A` multiplies the `Lᵖ` seminorm of its inverse
Fourier transform by `|det A| ^ (1 / p - 1)`. The exponent `1 / p` is `(1 / p).toReal`, which is
`0` at `p = 0` and `p = ∞`. -/
theorem eLpNorm_fourierInv_comp_continuousLinearEquiv (A : V ≃L[ℝ] V) (f : V → X) (p : ℝ≥0∞) :
    eLpNorm (𝓕⁻ (f ∘ A)) p volume =
      ENNReal.ofReal (|LinearMap.det (A : V →ₗ[ℝ] V)| ^ ((1 / p).toReal - 1)) *
        eLpNorm (𝓕⁻ f) p volume := by
  set d := LinearMap.det (A : V →ₗ[ℝ] V)
  have hd : 0 < |d| := abs_pos.2 (LinearEquiv.isUnit_det' (A : V ≃ₗ[ℝ] V)).ne_zero
  -- The frequency map `(A⁻¹)†` has determinant `d⁻¹`.
  have hdet : LinearMap.det (A.symm.adjointEquiv : V →ₗ[ℝ] V) = d⁻¹ := by
    rw [ContinuousLinearEquiv.det_adjointEquiv, star_trivial]
    exact LinearEquiv.det_coe_symm (A : V ≃ₗ[ℝ] V)
  have h : 𝓕⁻ (f ∘ A) = |d|⁻¹ • (𝓕⁻ f ∘ A.symm.adjointEquiv) := by
    ext y
    simp [A.fourierInv_comp, d]
  rw [h, eLpNorm_const_smul, Measure.eLpNorm_comp_continuousLinearEquiv, hdet, inv_inv,
    ← mul_assoc, Real.eNorm_of_nonneg (inv_nonneg.2 hd.le), ENNReal.ofReal_rpow_of_nonneg hd.le
      ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (inv_nonneg.2 hd.le),
    Real.rpow_sub hd, Real.rpow_one, inv_mul_eq_div]

/-- Precomposing a function with a linear automorphism preserves membership of its inverse Fourier
transform in `Lᵖ`. -/
theorem memLp_fourierInv_comp_continuousLinearEquiv_iff (A : V ≃L[ℝ] V) {f : V → X}
    {p : ℝ≥0∞} : MemLp (𝓕⁻ (f ∘ A)) p volume ↔ MemLp (𝓕⁻ f) p volume := by
  -- Precomposition with a linear automorphism `B` multiplies `𝓕⁻ g` by a constant and
  -- precomposes it with `(B⁻¹)†`.
  have key (B : V ≃L[ℝ] V) (g : V → X) (hg : MemLp (𝓕⁻ g) p volume) :
      MemLp (𝓕⁻ (g ∘ B)) p volume := by
    have h : 𝓕⁻ (g ∘ B) =
        |LinearMap.det (B : V →ₗ[ℝ] V)|⁻¹ • fun y ↦ 𝓕⁻ g (B.symm.adjointEquiv y) := by
      ext y
      simp [B.fourierInv_comp]
    rw [h]
    exact (hg.comp_continuousLinearEquiv _).const_smul _
  refine ⟨fun h ↦ ?_, key A f⟩
  simpa [Function.comp_def] using key A.symm _ h

end FourierInv

/-! ### Symbols -/

/-- An operator-valued **Fourier symbol**: `m` is essentially bounded in operator norm, and
`ξ ↦ m ξ x` is almost everywhere strongly measurable for every vector `x`. -/
structure IsFourierSymbol (m : V → X →L[ℂ] Y) : Prop where
  /-- The symbol is essentially bounded in operator norm. -/
  exists_ae_norm_le : ∃ B : ℝ, ∀ᵐ ξ, ‖m ξ‖ ≤ B
  /-- The symbol is almost everywhere strongly measurable on each vector. -/
  aestronglyMeasurable_apply (x : X) : AEStronglyMeasurable (fun ξ ↦ m ξ x)

namespace IsFourierSymbol

/-- A constant operator is a Fourier symbol. -/
theorem const (T : X →L[ℂ] Y) : IsFourierSymbol fun _ : V ↦ T :=
  ⟨⟨‖T‖, .of_forall fun _ ↦ le_rfl⟩, fun _ ↦ aestronglyMeasurable_const⟩

/-- Evaluating a Fourier symbol along almost everywhere strongly measurable data is almost
everywhere strongly measurable. -/
theorem aestronglyMeasurable_apply_of_aestronglyMeasurable {m : V → X →L[ℂ] Y}
    (hm : IsFourierSymbol m) {a : V → X} (ha : AEStronglyMeasurable a) :
    AEStronglyMeasurable fun ξ ↦ m ξ (a ξ) :=
  ha.apply_of_forall_of_continuousAt (g := fun ξ x ↦ m ξ x) hm.aestronglyMeasurable_apply
    (.of_forall fun ξ ↦ (m ξ).continuous.continuousAt)

/-- The sum of two Fourier symbols is a Fourier symbol. -/
protected theorem add {m n : V → X →L[ℂ] Y} (hm : IsFourierSymbol m) (hn : IsFourierSymbol n) :
    IsFourierSymbol (m + n) := by
  obtain ⟨B, hB⟩ := hm.exists_ae_norm_le
  obtain ⟨D, hD⟩ := hn.exists_ae_norm_le
  refine ⟨⟨B + D, ?_⟩, fun x ↦ ?_⟩
  · filter_upwards [hB, hD] with ξ hBξ hDξ
    exact (norm_add_le _ _).trans (add_le_add hBξ hDξ)
  · exact (hm.aestronglyMeasurable_apply x).add (hn.aestronglyMeasurable_apply x)

/-- The pointwise composition of two Fourier symbols is a Fourier symbol. -/
protected theorem comp {m : V → X →L[ℂ] Y} {n : V → Y →L[ℂ] Z} (hm : IsFourierSymbol m)
    (hn : IsFourierSymbol n) : IsFourierSymbol fun ξ ↦ (n ξ).comp (m ξ) := by
  obtain ⟨B, hB⟩ := hm.exists_ae_norm_le
  obtain ⟨D, hD⟩ := hn.exists_ae_norm_le
  refine ⟨⟨D * B, ?_⟩, fun x ↦ hn.aestronglyMeasurable_apply_of_aestronglyMeasurable
    (hm.aestronglyMeasurable_apply x)⟩
  filter_upwards [hB, hD] with ξ hBξ hDξ
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hDξ hBξ (norm_nonneg _) ((norm_nonneg _).trans hDξ))

/-- Precomposing a Fourier symbol with a quasi-measure-preserving map of the frequency space gives
a Fourier symbol. -/
theorem comp_quasiMeasurePreserving {m : V → X →L[ℂ] Y} (hm : IsFourierSymbol m) {f : V → V}
    (hf : QuasiMeasurePreserving f volume volume) : IsFourierSymbol (m ∘ f) := by
  obtain ⟨B, hB⟩ := hm.exists_ae_norm_le
  exact ⟨⟨B, hf.ae hB⟩, fun x ↦ (hm.aestronglyMeasurable_apply x).comp_quasiMeasurePreserving hf⟩

/-- Multiplying a Fourier symbol by the character `𝐞 ⟪·, c⟫` gives a Fourier symbol. -/
theorem fourierChar_smul {m : V → X →L[ℂ] Y} (hm : IsFourierSymbol m) (c : V) :
    IsFourierSymbol fun ξ ↦ (𝐞 ⟪ξ, c⟫ : ℂ) • m ξ := by
  obtain ⟨B, hB⟩ := hm.exists_ae_norm_le
  refine ⟨⟨B, ?_⟩, fun x ↦ ?_⟩
  · filter_upwards [hB] with ξ hBξ
    rwa [norm_smul, Circle.norm_coe, one_mul]
  · exact ((by fun_prop : Continuous fun ξ : V ↦ (𝐞 ⟪ξ, c⟫ : ℂ)).aestronglyMeasurable.smul
      (hm.aestronglyMeasurable_apply x))

end IsFourierSymbol

/-! ### Multiplier bounds -/

/-- `FourierMultiplierBound p m C`: `m` is a Fourier symbol and the Fourier multiplier with
symbol `m` is bounded by `C` on `Lᵖ`, tested on inverse Fourier transforms of integrable
frequency data. For every integrable `a : V → X` whose inverse Fourier transform lies in `Lᵖ`, the
product `ξ ↦ m ξ (a ξ)` is integrable, its inverse Fourier transform lies in `Lᵖ`, and
`‖𝓕⁻ (ξ ↦ m ξ (a ξ))‖_p ≤ C ‖𝓕⁻ a‖_p`. -/
structure FourierMultiplierBound (p : ℝ≥0∞) (m : V → X →L[ℂ] Y) (C : ℝ≥0) : Prop where
  /-- The symbol is a Fourier symbol. -/
  isFourierSymbol : IsFourierSymbol m
  /-- The product of the symbol with tested data is integrable. -/
  integrable_apply {a : V → X} (ha : Integrable a) (hpa : MemLp (𝓕⁻ a) p) :
    Integrable fun ξ ↦ m ξ (a ξ)
  /-- The multiplier maps tested data to `Lᵖ`. -/
  memLp_fourierInv {a : V → X} (ha : Integrable a) (hpa : MemLp (𝓕⁻ a) p) :
    MemLp (𝓕⁻ fun ξ ↦ m ξ (a ξ)) p
  /-- The multiplier is bounded by `C` on tested data. -/
  eLpNorm_fourierInv_le {a : V → X} (ha : Integrable a) (hpa : MemLp (𝓕⁻ a) p) :
    eLpNorm (𝓕⁻ fun ξ ↦ m ξ (a ξ)) p volume ≤ C * eLpNorm (𝓕⁻ a) p volume

namespace FourierMultiplierBound

variable {p : ℝ≥0∞}

/-- A multiplier bound may be enlarged. -/
theorem mono {m : V → X →L[ℂ] Y} {C D : ℝ≥0} (h : FourierMultiplierBound p m C) (hCD : C ≤ D) :
    FourierMultiplierBound p m D where
  isFourierSymbol := h.isFourierSymbol
  integrable_apply := h.integrable_apply
  memLp_fourierInv := h.memLp_fourierInv
  eLpNorm_fourierInv_le ha hpa := (h.eLpNorm_fourierInv_le ha hpa).trans <|
    mul_le_mul_left (by exact_mod_cast hCD) _

/-- A constant operator `T` is a Fourier multiplier on `Lᵖ` with bound `‖T‖`: it acts on every
function by applying `T` to its values. -/
theorem const [CompleteSpace X] (T : X →L[ℂ] Y) :
    FourierMultiplierBound p (fun _ : V ↦ T) ‖T‖₊ := by
  by_cases hY : CompleteSpace Y
  · -- The inverse Fourier transform commutes with `T` on integrable data.
    have hT {a : V → X} (ha : Integrable a) : (𝓕⁻ fun ξ ↦ T (a ξ)) = fun x ↦ T (𝓕⁻ a x) :=
      funext (T.fourierInv_comp ha)
    refine ⟨.const T, fun ha _ ↦ T.integrable_comp ha, fun {a} ha hpa ↦ ?_,
      fun {a} ha hpa ↦ ?_⟩
    · rw [hT ha]
      exact hpa.continuousLinearMap_comp T
    · rw [hT ha]
      exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul' ((T.continuous.comp_aestronglyMeasurable
        hpa.aestronglyMeasurable)) (.of_forall fun x ↦ by
          simpa [eNorm_eq_nnNorm, ← ENNReal.coe_mul] using T.le_opNNNorm (𝓕⁻ a x)) p
  · -- Over an incomplete target every Bochner integral vanishes, so the multiplier is zero.
    have h0 (b : V → Y) : 𝓕⁻ b = 0 := funext fun x ↦ by
      rw [Real.fourierInv_eq, integral_of_not_completeSpace hY, Pi.zero_apply]
    refine ⟨.const T, fun ha _ ↦ T.integrable_comp ha, fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩
    · rw [h0]
      exact .zero
    · simp [h0]

/-- The sum of two Fourier multipliers on `Lᵖ`, `1 ≤ p`, is bounded by the sum of their
bounds. -/
protected theorem add (hp : 1 ≤ p) {m n : V → X →L[ℂ] Y} {C D : ℝ≥0}
    (hm : FourierMultiplierBound p m C) (hn : FourierMultiplierBound p n D) :
    FourierMultiplierBound p (m + n) (C + D) := by
  -- On integrable data the inverse transform of the sum is the sum of the inverse transforms.
  have hsum {a : V → X} (ha : Integrable a) (hpa : MemLp (𝓕⁻ a) p) :
      (𝓕⁻ fun ξ ↦ (m + n) ξ (a ξ)) =
        (𝓕⁻ fun ξ ↦ m ξ (a ξ)) + 𝓕⁻ fun ξ ↦ n ξ (a ξ) := by
    rw [← (hm.integrable_apply ha hpa).fourierInv_add (hn.integrable_apply ha hpa)]
    rfl
  refine ⟨hm.isFourierSymbol.add hn.isFourierSymbol, fun {a} ha hpa ↦ ?_, fun {a} ha hpa ↦ ?_,
    fun {a} ha hpa ↦ ?_⟩
  · exact (hm.integrable_apply ha hpa).add (hn.integrable_apply ha hpa)
  · rw [hsum ha hpa]
    exact (hm.memLp_fourierInv ha hpa).add (hn.memLp_fourierInv ha hpa)
  · rw [hsum ha hpa, ENNReal.coe_add, add_mul]
    exact (eLpNorm_add_le hp).trans
      (add_le_add (hm.eLpNorm_fourierInv_le ha hpa) (hn.eLpNorm_fourierInv_le ha hpa))

/-- The composition of two Fourier multipliers on `Lᵖ` is bounded by the product of their
bounds. -/
protected theorem comp {m : V → X →L[ℂ] Y} {n : V → Y →L[ℂ] Z} {C D : ℝ≥0}
    (hm : FourierMultiplierBound p m C) (hn : FourierMultiplierBound p n D) :
    FourierMultiplierBound p (fun ξ ↦ (n ξ).comp (m ξ)) (D * C) where
  isFourierSymbol := hm.isFourierSymbol.comp hn.isFourierSymbol
  integrable_apply ha hpa :=
    hn.integrable_apply (hm.integrable_apply ha hpa) (hm.memLp_fourierInv ha hpa)
  memLp_fourierInv ha hpa :=
    hn.memLp_fourierInv (hm.integrable_apply ha hpa) (hm.memLp_fourierInv ha hpa)
  eLpNorm_fourierInv_le ha hpa := by
    refine (hn.eLpNorm_fourierInv_le (hm.integrable_apply ha hpa)
      (hm.memLp_fourierInv ha hpa)).trans ?_
    rw [ENNReal.coe_mul, mul_assoc]
    exact mul_le_mul_right (hm.eLpNorm_fourierInv_le ha hpa) _

/-- Translating the symbol by `v` preserves a multiplier bound. On the physical side the
translation is the modulation by the character `𝐞 ⟪v, ·⟫`. -/
theorem comp_sub_const {m : V → X →L[ℂ] Y} {C : ℝ≥0} (h : FourierMultiplierBound p m C)
    (v : V) : FourierMultiplierBound p (fun ξ ↦ m (ξ - v)) C := by
  -- Test the bound for `m` on the translated data `a (· + v)`.
  have htest {a : V → X} (ha : Integrable a) (hpa : MemLp (𝓕⁻ a) p) :
      Integrable (fun ξ ↦ a (ξ + v)) ∧ MemLp (𝓕⁻ fun ξ ↦ a (ξ + v)) p :=
    ⟨ha.comp_add_right v, by simpa using (memLp_fourierInv_comp_sub_const_iff (-v)).2 hpa⟩
  refine ⟨h.isFourierSymbol.comp_quasiMeasurePreserving
    (measurePreserving_sub_right volume v).quasiMeasurePreserving, fun {a} ha hpa ↦ ?_,
    fun {a} ha hpa ↦ ?_, fun {a} ha hpa ↦ ?_⟩
  · simpa using (h.integrable_apply (htest ha hpa).1 (htest ha hpa).2).comp_sub_right v
  · simpa using (memLp_fourierInv_comp_sub_const_iff (f := fun η ↦ m η (a (η + v))) v).2
      (h.memLp_fourierInv (htest ha hpa).1 (htest ha hpa).2)
  · have h₁ : eLpNorm (𝓕⁻ fun ξ ↦ m (ξ - v) (a ξ)) p volume =
        eLpNorm (𝓕⁻ fun ξ ↦ m ξ (a (ξ + v))) p volume := by
      simpa using eLpNorm_fourierInv_comp_sub_const (fun η ↦ m η (a (η + v))) v p
    have h₂ := eLpNorm_fourierInv_comp_sub_const (fun η ↦ a (η + v)) v p
    simp only [sub_add_cancel] at h₂
    rw [h₁]
    exact (h.eLpNorm_fourierInv_le (htest ha hpa).1 (htest ha hpa).2).trans_eq
      (congrArg _ h₂.symm)

/-- Multiplying the symbol by the character `𝐞 ⟪·, c⟫` preserves a multiplier bound. On the
physical side this is the translation by `-c`. -/
theorem fourierChar_smul {m : V → X →L[ℂ] Y} {C : ℝ≥0} (h : FourierMultiplierBound p m C)
    (c : V) : FourierMultiplierBound p (fun ξ ↦ (𝐞 ⟪ξ, c⟫ : ℂ) • m ξ) C := by
  have hmod (a : V → X) :
      (fun ξ ↦ ((𝐞 ⟪ξ, c⟫ : ℂ) • m ξ) (a ξ)) = fun ξ ↦ 𝐞 ⟪ξ, c⟫ • m ξ (a ξ) := by
    simp [Circle.smul_def]
  have htr (b : V → Y) : (𝓕⁻ fun ξ ↦ 𝐞 ⟪ξ, c⟫ • b ξ) = fun x ↦ 𝓕⁻ b (x + c) :=
    funext (fourierInv_fourierChar_smul b c)
  refine ⟨h.isFourierSymbol.fourierChar_smul c, fun {a} ha hpa ↦ ?_, fun {a} ha hpa ↦ ?_,
    fun {a} ha hpa ↦ ?_⟩
  · rw [hmod]
    exact (h.integrable_apply ha hpa).fourierChar_smul (by fun_prop)
  · rw [hmod, htr]
    exact (h.memLp_fourierInv ha hpa).comp_measurePreserving (measurePreserving_add_right _ c)
  · rw [hmod, htr, eLpNorm_comp_add_right]
    exact h.eLpNorm_fourierInv_le ha hpa

/-- Precomposing the symbol with a linear automorphism `A` preserves a multiplier bound. On the
physical side this is the linear change of variables by `(A⁻¹)†`. -/
theorem comp_continuousLinearEquiv {m : V → X →L[ℂ] Y} {C : ℝ≥0}
    (h : FourierMultiplierBound p m C) (A : V ≃L[ℝ] V) :
    FourierMultiplierBound p (m ∘ A) C := by
  -- Test the bound for `m` on the data `a ∘ A⁻¹`.
  have htest {a : V → X} (ha : Integrable a) (hpa : MemLp (𝓕⁻ a) p) :
      Integrable (a ∘ A.symm) ∧ MemLp (𝓕⁻ (a ∘ A.symm)) p :=
    ⟨memLp_one_iff_integrable.1 ((memLp_one_iff_integrable.2 ha).comp_continuousLinearEquiv
      (μ := volume) A.symm), (memLp_fourierInv_comp_continuousLinearEquiv_iff A.symm).2 hpa⟩
  have hcomp (a : V → X) :
      (fun ξ ↦ (m ∘ A) ξ (a ξ)) = (fun η ↦ m η ((a ∘ A.symm) η)) ∘ A := by
    ext ξ
    simp
  have hdet : (LinearMap.det (A : V →ₗ[ℝ] V)) ≠ 0 :=
    (LinearEquiv.isUnit_det' (A : V ≃ₗ[ℝ] V)).ne_zero
  refine ⟨h.isFourierSymbol.comp_quasiMeasurePreserving
    (Measure.LinearMap.quasiMeasurePreserving volume (A : V →ₗ[ℝ] V) hdet), fun {a} ha hpa ↦ ?_,
    fun {a} ha hpa ↦ ?_, fun {a} ha hpa ↦ ?_⟩
  · rw [hcomp]
    exact memLp_one_iff_integrable.1 ((memLp_one_iff_integrable.2
      (h.integrable_apply (htest ha hpa).1 (htest ha hpa).2)).comp_continuousLinearEquiv A)
  · rw [hcomp, memLp_fourierInv_comp_continuousLinearEquiv_iff]
    exact h.memLp_fourierInv (htest ha hpa).1 (htest ha hpa).2
  · have hra : eLpNorm (𝓕⁻ a) p volume = ENNReal.ofReal
        (|LinearMap.det (A : V →ₗ[ℝ] V)| ^ ((1 / p).toReal - 1)) *
          eLpNorm (𝓕⁻ (a ∘ A.symm)) p volume := by
      simpa [Function.comp_def] using
        eLpNorm_fourierInv_comp_continuousLinearEquiv A (a ∘ A.symm) p
    rw [hcomp, eLpNorm_fourierInv_comp_continuousLinearEquiv, hra, mul_left_comm]
    exact mul_le_mul_right (h.eLpNorm_fourierInv_le (htest ha hpa).1 (htest ha hpa).2) _

end FourierMultiplierBound

/-! ### The multiplier norm -/

/-- The **norm of the Fourier multiplier** with symbol `m` on `Lᵖ`: the least bound `C` with
`FourierMultiplierBound p m C`, and `∞` if there is none. -/
noncomputable def fourierMultiplierNorm (p : ℝ≥0∞) (m : V → X →L[ℂ] Y) : ℝ≥0∞ :=
  ⨅ (C : ℝ≥0) (_ : FourierMultiplierBound p m C), (C : ℝ≥0∞)

variable {p : ℝ≥0∞}

/-- The multiplier norm is at most any multiplier bound. -/
theorem FourierMultiplierBound.fourierMultiplierNorm_le {m : V → X →L[ℂ] Y} {C : ℝ≥0}
    (h : FourierMultiplierBound p m C) : fourierMultiplierNorm p m ≤ C :=
  iInf₂_le C h

/-- The multiplier norm is finite exactly when the multiplier has some bound. -/
theorem fourierMultiplierNorm_lt_top_iff {m : V → X →L[ℂ] Y} :
    fourierMultiplierNorm p m < ∞ ↔ ∃ C, FourierMultiplierBound p m C := by
  refine ⟨fun h ↦ ?_, fun ⟨C, hC⟩ ↦ hC.fourierMultiplierNorm_le.trans_lt ENNReal.coe_lt_top⟩
  obtain ⟨C, hC⟩ := iInf_lt_iff.1 h
  obtain ⟨hb, -⟩ := iInf_lt_iff.1 hC
  exact ⟨C, hb⟩

/-- A finite multiplier norm is attained: it is itself a multiplier bound. -/
theorem fourierMultiplierBound_toNNReal_fourierMultiplierNorm {m : V → X →L[ℂ] Y}
    (h : fourierMultiplierNorm p m ≠ ∞) :
    FourierMultiplierBound p m (fourierMultiplierNorm p m).toNNReal := by
  obtain ⟨C₀, hC₀⟩ := fourierMultiplierNorm_lt_top_iff.1 (lt_top_iff_ne_top.2 h)
  refine ⟨hC₀.isFourierSymbol, hC₀.integrable_apply, hC₀.memLp_fourierInv, fun {a} ha hpa ↦ ?_⟩
  rw [ENNReal.coe_toNNReal h]
  rcases eq_or_ne (eLpNorm (𝓕⁻ a) p volume) 0 with hR | hR
  · exact (hC₀.eLpNorm_fourierInv_le ha hpa).trans (by simp [hR])
  -- A strictly smaller right-hand side would come from a bound `C` below the infimum.
  refine le_of_not_gt fun hlt ↦ ?_
  obtain ⟨C, hC⟩ := iInf_lt_iff.1 <|
    (ENNReal.lt_div_iff_mul_lt (.inl hR) (.inl hpa.eLpNorm_ne_top)).2 hlt
  obtain ⟨hb, hClt⟩ := iInf_lt_iff.1 hC
  exact (hb.eLpNorm_fourierInv_le ha hpa).not_gt
    ((ENNReal.lt_div_iff_mul_lt (.inl hR) (.inl hpa.eLpNorm_ne_top)).1 hClt)

/-- The multiplier norm is at most `C` exactly when `C` is a multiplier bound. -/
theorem fourierMultiplierNorm_le_iff {m : V → X →L[ℂ] Y} {C : ℝ≥0} :
    fourierMultiplierNorm p m ≤ C ↔ FourierMultiplierBound p m C := by
  refine ⟨fun h ↦ ?_, FourierMultiplierBound.fourierMultiplierNorm_le⟩
  have hne : fourierMultiplierNorm p m ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top h
  exact (fourierMultiplierBound_toNNReal_fourierMultiplierNorm hne).mono
    (by simpa using ENNReal.toNNReal_mono ENNReal.coe_ne_top h)

/-- The multiplier norm of a constant operator is at most its operator norm. -/
theorem fourierMultiplierNorm_const_le [CompleteSpace X] (T : X →L[ℂ] Y) :
    fourierMultiplierNorm p (fun _ : V ↦ T) ≤ ‖T‖ₑ :=
  (FourierMultiplierBound.const T).fourierMultiplierNorm_le

/-- The zero symbol has multiplier norm zero. -/
@[simp]
theorem fourierMultiplierNorm_zero : fourierMultiplierNorm p (0 : V → X →L[ℂ] Y) = 0 := by
  have h0 : (𝓕⁻ fun _ : V ↦ (0 : Y)) = 0 := funext fun x ↦ by simp [Real.fourierInv_eq]
  exact le_antisymm (iInf₂_le 0 ⟨.const 0, fun _ _ ↦ by simp, fun _ _ ↦ by simp [h0],
    fun _ _ ↦ by simp [h0]⟩) bot_le

/-- **Subadditivity of the multiplier norm** on `Lᵖ`, `1 ≤ p`. -/
theorem fourierMultiplierNorm_add_le (hp : 1 ≤ p) (m n : V → X →L[ℂ] Y) :
    fourierMultiplierNorm p (m + n) ≤ fourierMultiplierNorm p m + fourierMultiplierNorm p n := by
  by_cases hm : fourierMultiplierNorm p m = ∞
  · simp [hm]
  by_cases hn : fourierMultiplierNorm p n = ∞
  · simp [hn]
  have h := ((fourierMultiplierBound_toNNReal_fourierMultiplierNorm hm).add hp
    (fourierMultiplierBound_toNNReal_fourierMultiplierNorm hn)).fourierMultiplierNorm_le
  rwa [ENNReal.coe_add, ENNReal.coe_toNNReal hm, ENNReal.coe_toNNReal hn] at h

/-- **Submultiplicativity of the multiplier norm** under composition of symbols with finite
multiplier norms. -/
theorem fourierMultiplierNorm_comp_le {m : V → X →L[ℂ] Y} {n : V → Y →L[ℂ] Z}
    (hm : fourierMultiplierNorm p m ≠ ∞) (hn : fourierMultiplierNorm p n ≠ ∞) :
    fourierMultiplierNorm p (fun ξ ↦ (n ξ).comp (m ξ)) ≤
      fourierMultiplierNorm p n * fourierMultiplierNorm p m := by
  have h := ((fourierMultiplierBound_toNNReal_fourierMultiplierNorm hm).comp
    (fourierMultiplierBound_toNNReal_fourierMultiplierNorm hn)).fourierMultiplierNorm_le
  rwa [ENNReal.coe_mul, ENNReal.coe_toNNReal hm, ENNReal.coe_toNNReal hn] at h

/-- If every bound for `m` is a bound for `m'`, the norm of `m'` is at most that of `m`. -/
private theorem fourierMultiplierNorm_le_of_forall {m m' : V → X →L[ℂ] Y}
    (h : ∀ C, FourierMultiplierBound p m C → FourierMultiplierBound p m' C) :
    fourierMultiplierNorm p m' ≤ fourierMultiplierNorm p m :=
  le_iInf₂ fun C hC ↦ (h C hC).fourierMultiplierNorm_le

/-- **Translation invariance**: translating the symbol does not change the multiplier norm. -/
@[simp]
theorem fourierMultiplierNorm_comp_sub_const (m : V → X →L[ℂ] Y) (v : V) :
    fourierMultiplierNorm p (fun ξ ↦ m (ξ - v)) = fourierMultiplierNorm p m := by
  refine le_antisymm (fourierMultiplierNorm_le_of_forall fun C hC ↦ hC.comp_sub_const v)
    (fourierMultiplierNorm_le_of_forall fun C hC ↦ ?_)
  simpa using hC.comp_sub_const (-v)

/-- **Modulation invariance**: multiplying the symbol by the character `𝐞 ⟪·, c⟫` does not change
the multiplier norm. -/
@[simp]
theorem fourierMultiplierNorm_fourierChar_smul (m : V → X →L[ℂ] Y) (c : V) :
    fourierMultiplierNorm p (fun ξ ↦ (𝐞 ⟪ξ, c⟫ : ℂ) • m ξ) = fourierMultiplierNorm p m := by
  refine le_antisymm (fourierMultiplierNorm_le_of_forall fun C hC ↦ hC.fourierChar_smul c)
    (fourierMultiplierNorm_le_of_forall fun C hC ↦ ?_)
  convert hC.fourierChar_smul (-c) using 2 with ξ
  rw [smul_smul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, inner_neg_right, neg_add_cancel,
    AddChar.map_zero_eq_one, Circle.coe_one, one_smul]

/-- **Invariance under linear changes of variables**: precomposing the symbol with a linear
automorphism does not change the multiplier norm. -/
@[simp]
theorem fourierMultiplierNorm_comp_continuousLinearEquiv (m : V → X →L[ℂ] Y) (A : V ≃L[ℝ] V) :
    fourierMultiplierNorm p (m ∘ A) = fourierMultiplierNorm p m := by
  refine le_antisymm (fourierMultiplierNorm_le_of_forall fun C hC ↦ hC.comp_continuousLinearEquiv A)
    (fourierMultiplierNorm_le_of_forall fun C hC ↦ ?_)
  simpa [Function.comp_def] using hC.comp_continuousLinearEquiv A.symm

end TauCeti
