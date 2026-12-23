/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.MeasureTheory.Measure.Haar.DistribChar.Matrix
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.EquivariantLift
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Topology
import TauCeti.MeasureTheory.Integral.Bochner.LocallyConstant
import TauCeti.MeasureTheory.Measure.Haar.DistribChar
import TauCeti.NumberTheory.LocalField.Haar.AdicCompletion
import TauCeti.NumberTheory.LocalField.Topology

/-!
# Integration against Haar measure is an equivariant lift

Let `X` be a hermitian space of rank `m` over a CM field `E` and `S` a finite set of finite places.
Integration of functions on the `m × b` matrices over `E_S = ∏_{v ∈ S} E_v`, with values in the
constant functions on `U(X)(𝔸)`, is an equivariant lift for the character `|·|^{#b}` on every
space `M` of functions supported on the left invertible matrices and stable under the translations
`Ψ ↦ Ψ(g_S⁻¹ ·)`. Since `∫ Ψ(g⁻¹ y) dy = |det g|^{#b} ∫ Ψ(y) dy`, the exponent and its sign are
those of these translations. So the definition of equivariant lifts is not vacuous, and this fixes
the sign convention of its character.

## Main results

* `TauCeti.FramedHermitianSpace.isEquivariantLift_of_eq_integral`: integration is an equivariant
  lift for `|·|^{#b}` on every translation-stable space of functions supported on the left
  invertible matrices.
* `TauCeti.FramedHermitianSpace.exists_isEquivariantLift_normPow_ne_zero`: for `#b ≤ #m` there is
  a nonzero equivariant lift for `|·|^{#b}`.

## Attribution

The definition `TauCeti.FramedHermitianSpace.IsEquivariantLift` is adapted from
`New.Exchange.IsEquivariantLift` in `src/Lib/SiegelWeil/SingularForms/CentreCoefficients.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean); the statements and proofs in this file have
no counterpart there.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix Matrix.GeneralLinearGroup NumberField MeasureTheory
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing NNReal

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E]
  {m b : Type*} [Fintype m] [DecidableEq m] [Fintype b] [DecidableEq b]

variable [IsCMField E] {s : m → ℤˣ}

namespace FramedHermitianSpace

/-- **Integration is an equivariant lift.** Let `M` be a space of functions supported on the left
invertible matrices and stable under the translations by the points integral outside
`S ∪ conj S`. If `𝒟 Ψ` is the constant function `∫ Ψ` for `Ψ ∈ M`, the integral being for a Haar
measure on the `m × b` matrices over `E_S`, then `𝒟` is an equivariant lift on `M` for the
character `|·|^{#b}`. -/
theorem isEquivariantLift_of_eq_integral (X : FramedHermitianSpace E s)
    {S : Set (HeightOneSpectrum (𝓞 E))} [Finite S]
    [MeasurableSpace (m × b → ∀ w : S, w.val.adicCompletion E)]
    [BorelSpace (m × b → ∀ w : S, w.val.adicCompletion E)]
    (μ : Measure (m × b → ∀ w : S, w.val.adicCompletion E)) [μ.IsAddHaarMeasure]
    {M : Submodule ℂ
      (LocallyConstant.compactlySupported ℂ (m × b → ∀ w : S, w.val.adicCompletion E) ℂ)}
    (hM : ∀ Ψ ∈ M, ∀ y, Ψ.val y ≠ 0 →
      of (Function.curry y) ∈ unimodularFrames (∀ w : S, w.val.adicCompletion E) m b)
    (hM' : ∀ Ψ ∈ M, ∀ g ∈ finiteAdelicUnitaryGroup.integralOn E m (S ∪ conjPlace ⁻¹' S)ᶜ,
      compactlySupportedRep ℂ (GL (m × b) (∀ w : S, w.val.adicCompletion E)) _ ℂ
        (kroneckerHom (GeneralLinearGroup.map (restrictAt E S) (g : GL m 𝔸ᶠ[E]), 1)) Ψ ∈ M)
    {𝒟 : LocallyConstant.compactlySupported ℂ (m × b → ∀ w : S, w.val.adicCompletion E) ℂ →ₗ[ℂ]
      adelicUnitaryGroup E s → ℂ}
    (h𝒟 : ∀ Ψ ∈ M, ∀ x, 𝒟 Ψ x = ∫ y, Ψ.val y ∂μ) :
    X.IsEquivariantLift S (normPow E (Fintype.card b)) M 𝒟 where
  mem_unimodularFrames hΨ _ hy := hM _ hΨ _ hy
  isAutomorphicFunction {Ψ} hΨ := by
    have h : 𝒟 Ψ = fun _ ↦ ∫ y, Ψ.val y ∂μ := funext (h𝒟 Ψ hΨ)
    rw [h]
    exact X.isAutomorphicFunction_const _
  translate_mem hΨ g hg := hM' _ hΨ g hg
  map_translate {Ψ} hΨ g hg x := by
    have := Fintype.ofFinite S
    have hdet (w : S) : (Units.map (Pi.evalRingHom (fun w : S ↦ w.val.adicCompletion E) w :
        (∀ w : S, w.val.adicCompletion E) →* w.val.adicCompletion E) (GeneralLinearGroup.det
          (GeneralLinearGroup.map (restrictAt E S) (g : GL m 𝔸ᶠ[E])))).val =
        (GeneralLinearGroup.det (g : GL m 𝔸ᶠ[E]) : 𝔸ᶠ[E]) w := by
      simp [GeneralLinearGroup.map_det]
    -- The factor by which `g_S` scales Haar measure on the `m × b` matrices.
    have hscale : ((distribHaarChar (m × b → ∀ w : S, w.val.adicCompletion E)
        (kroneckerHom (GeneralLinearGroup.map (restrictAt E S) (g : GL m 𝔸ᶠ[E]),
          (1 : GL b (∀ w : S, w.val.adicCompletion E)))) : ℝ≥0) : ℝ) =
        (∏ w : S, ‖(GeneralLinearGroup.det (g : GL m 𝔸ᶠ[E]) : 𝔸ᶠ[E]) w‖) ^ Fintype.card b := by
      simp only [distribHaarChar_pi_kroneckerHom, map_one, one_pow, mul_one, Finset.prod_pow,
        distribHaarChar_adicCompletion_eq_nnnorm, hdet, NNReal.coe_pow, NNReal.coe_prod,
        coe_nnNorm]
    rw [h𝒟 _ (hM' _ hΨ g hg), h𝒟 _ hΨ, finitePart_normPow_det_cutGL, finprod_eq_prod_of_fintype,
      Complex.cpow_natCast]
    simp only [compactlySupportedRep_apply_coe, integral_comp_smul_eq_inv_distribHaarChar_smul,
      map_inv, NNReal.coe_inv, inv_inv, hscale, Complex.real_smul, Complex.ofReal_pow]

/-- **A nonzero equivariant lift.** If `#b ≤ #m`, there are a space `M` of functions and an
equivariant lift `𝒟` on `M` for the character `|·|^{#b}`, such that `𝒟 Ψ` vanishes nowhere for some
`Ψ ∈ M`. It is obtained from integration against Haar measure
(`TauCeti.FramedHermitianSpace.isEquivariantLift_of_eq_integral`). -/
theorem exists_isEquivariantLift_normPow_ne_zero (X : FramedHermitianSpace E s)
    (S : Set (HeightOneSpectrum (𝓞 E))) [Finite S] (hbm : Fintype.card b ≤ Fintype.card m) :
    ∃ (M : Submodule ℂ
        (LocallyConstant.compactlySupported ℂ (m × b → ∀ w : S, w.val.adicCompletion E) ℂ))
      (𝒟 : LocallyConstant.compactlySupported ℂ (m × b → ∀ w : S, w.val.adicCompletion E) ℂ →ₗ[ℂ]
        adelicUnitaryGroup E s → ℂ),
      X.IsEquivariantLift S (normPow E (Fintype.card b)) M 𝒟 ∧ ∃ Ψ ∈ M, ∀ x, 𝒟 Ψ x ≠ 0 := by
  have := Fintype.ofFinite S
  borelize (m × b → ∀ w : S, w.val.adicCompletion E)
  let μ : Measure (m × b → ∀ w : S, w.val.adicCompletion E) := .addHaar
  have hint (Ψ : LocallyConstant.compactlySupported ℂ
      (m × b → ∀ w : S, w.val.adicCompletion E) ℂ) : Integrable Ψ.val μ :=
    Ψ.val.continuous.integrable_of_hasCompactSupport
      (LocallyConstant.mem_compactlySupported.1 Ψ.property)
  let U : Set (m × b → ∀ w : S, w.val.adicCompletion E) :=
    {y | of (Function.curry y) ∈ unimodularFrames (∀ w : S, w.val.adicCompletion E) m b}
  -- The compactly supported functions vanishing off the frames.
  let M : Submodule ℂ
      (LocallyConstant.compactlySupported ℂ (m × b → ∀ w : S, w.val.adicCompletion E) ℂ) :=
    (LocallyConstant.compactlySupportedIn ℂ ℂ U).comap
      (LocallyConstant.compactlySupported ℂ _ ℂ).subtype
  have hM (Ψ : LocallyConstant.compactlySupported ℂ (m × b → ∀ w : S, w.val.adicCompletion E) ℂ) :
      Ψ ∈ M ↔ ∀ y, Ψ.val y ≠ 0 → y ∈ U := by
    rw [Submodule.mem_comap, Submodule.subtype_apply,
      LocallyConstant.mem_compactlySupportedIn_iff_support_subset, Function.support_subset_iff]
    exact and_iff_right (LocallyConstant.mem_compactlySupported.1 Ψ.property)
  let 𝒟 : LocallyConstant.compactlySupported ℂ (m × b → ∀ w : S, w.val.adicCompletion E) ℂ →ₗ[ℂ]
      adelicUnitaryGroup E s → ℂ :=
    LinearMap.pi fun _ ↦
      { toFun Ψ := ∫ y, Ψ.val y ∂μ
        map_add' Ψ Φ := integral_add (hint Ψ) (hint Φ)
        map_smul' c Ψ := integral_const_mul c _ }
  -- The frames form a nonempty open set, so they support a function with nonzero integral.
  have hU : IsOpen U := (isOpen_unimodularFrames
    IsOpenUnits.isOpenEmbedding_unitsVal.isOpen_range).preimage
    (continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply (i, j))
  obtain ⟨f⟩ : Nonempty (b ↪ m) := Function.Embedding.nonempty_of_card_le hbm
  have hy₀ : (fun p ↦ (1 : Matrix m m _).submatrix id f p.1 p.2) ∈ U := by
    rw [Set.mem_ofPred_eq]
    -- `of (curry ·)` of this family is the matrix `(1 : Matrix m m _).submatrix id f` itself.
    exact submatrix_one_mem_unimodularFrames f.injective
  obtain ⟨Ψ, hΨU, hΨ⟩ :=
    LocallyConstant.exists_mem_compactlySupportedIn_integral_ne_zero ℂ ℂ μ hU ⟨_, hy₀⟩
  refine ⟨M, 𝒟, X.isEquivariantLift_of_eq_integral μ (fun Ψ hΨ ↦ (hM Ψ).1 hΨ)
    (fun Ψ hΨ g _ ↦ (hM _).2 fun y hy ↦ ?_) (fun _ _ _ ↦ rfl),
    ⟨Ψ, LocallyConstant.compactlySupportedIn_le_compactlySupported U hΨU⟩, hΨU, fun _ ↦ hΨ⟩
  -- A left inverse of `g_S⁻¹ y` gives one of `y`.
  rw [compactlySupportedRep_apply_coe] at hy
  have h := mul_mem_unimodularFrames
    (GeneralLinearGroup.map (restrictAt E S) (g : GL m 𝔸ᶠ[E]))
    ((hM Ψ).1 hΨ _ hy)
  -- `y = (g_S, 1) • ((g_S, 1)⁻¹ • y)`, read as `m × b` matrices.
  set k := kroneckerHom (GeneralLinearGroup.map (restrictAt E S) (g : GL m 𝔸ᶠ[E]),
    (1 : GL b (∀ w : S, w.val.adicCompletion E))) with hk
  have hy' : of (Function.curry y) =
      HMul.hMul (γ := Matrix m b (∀ w : S, w.val.adicCompletion E))
        (GeneralLinearGroup.map (restrictAt E S) (g : GL m 𝔸ᶠ[E])).val
        (of (Function.curry (k⁻¹ • y))) := by
    conv_lhs => rw [← smul_inv_smul k y]
    rw [hk, of_curry_kroneckerHom_smul, Units.val_one, transpose_one, Matrix.mul_one]
  rw [Set.mem_ofPred_eq, hy']
  exact h

end FramedHermitianSpace

end TauCeti
