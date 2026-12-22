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
import TauCeti.MeasureTheory.Measure.Haar.DistribChar
import TauCeti.NumberTheory.LocalField.Haar.AdicCompletion
import TauCeti.NumberTheory.LocalField.Topology

/-!
# Integration against Haar measure is an equivariant lift

Let `X` be a hermitian space of rank `m` over a CM field `E` and `S` a finite set of finite places.
Integration of functions on the `m × b` matrices over `E_S = ∏_{v ∈ S} E_v`, with values in the
constant functions on `U(X)(𝔸)`, is an equivariant lift for the character `|·|^{#b}`. Since
`∫ Ψ(g⁻¹ y) dy = |det g|^{#b} ∫ Ψ(y) dy`, the exponent and its sign are those of the translation
`Ψ ↦ Ψ(g_S⁻¹ ·)`.

## Main results

* `TauCeti.exists_support_mem_unimodularFrames_and_integral_ne_zero`: for `#b ≤ #m`, some function
  supported on the left invertible matrices has nonzero integral.
* `TauCeti.FramedHermitianSpace.isEquivariantLift_of_eq_integral`: integration is an equivariant
  lift for `|·|^{#b}`.
* `TauCeti.FramedHermitianSpace.exists_isEquivariantLift_normPow_ne_zero`: for `#b ≤ #m` there is
  a nonzero equivariant lift for `|·|^{#b}`.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix Matrix.GeneralLinearGroup NumberField MeasureTheory
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing NNReal

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E]
  {m b : Type*} [Fintype m] [DecidableEq m] [Fintype b] [DecidableEq b]

omit [DecidableEq m] in
/-- If `#b ≤ #m`, some locally constant function with compact support on the `m × b` matrices over
`E_S`, supported on the left invertible matrices, has nonzero integral for a Haar measure. -/
theorem exists_support_mem_unimodularFrames_and_integral_ne_zero (S : Set (HeightOneSpectrum (𝓞 E)))
    [Finite S] (hbm : Fintype.card b ≤ Fintype.card m)
    [MeasurableSpace (m × b → ∀ w : S, w.val.adicCompletion E)]
    [BorelSpace (m × b → ∀ w : S, w.val.adicCompletion E)]
    (μ : Measure (m × b → ∀ w : S, w.val.adicCompletion E)) [μ.IsAddHaarMeasure] :
    ∃ Ψ : LocallyConstant.compactlySupported ℂ (m × b → ∀ w : S, w.val.adicCompletion E) ℂ,
      (∀ y, Ψ.val y ≠ 0 →
        of (Function.curry y) ∈ unimodularFrames (∀ w : S, w.val.adicCompletion E) m b) ∧
      ∫ y, Ψ.val y ∂μ ≠ 0 := by
  classical
  -- The frames form an open set, which therefore contains a nonempty compact open set.
  have hunits : IsOpen {u : ∀ w : S, w.val.adicCompletion E | IsUnit u} := by
    simp only [Pi.isUnit_iff, isUnit_iff_ne_zero, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun w ↦ isOpen_ne.preimage (continuous_apply w)
  let U : Set (m × b → ∀ w : S, w.val.adicCompletion E) :=
    {y | of (Function.curry y) ∈ unimodularFrames (∀ w : S, w.val.adicCompletion E) m b}
  have hU : IsOpen U := (isOpen_unimodularFrames hunits).preimage
    (continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply (i, j))
  obtain ⟨f⟩ : Nonempty (b ↪ m) := Function.Embedding.nonempty_of_card_le hbm
  let y₀ : m × b → ∀ w : S, w.val.adicCompletion E :=
    fun p ↦ (1 : Matrix m m (∀ w : S, w.val.adicCompletion E)).submatrix id f p.1 p.2
  have hy₀ : y₀ ∈ U := submatrix_one_mem_unimodularFrames f.injective
  obtain ⟨C, hC, hy₀C⟩ := exists_compact_mem_nhds y₀
  obtain ⟨K, hK, hyK, hKU⟩ :=
    (isTopologicalBasis_isClopen (X := m × b → ∀ w : S, w.val.adicCompletion E)).mem_nhds_iff.1
      (Filter.inter_mem hy₀C (hU.mem_nhds hy₀))
  let K' : TopologicalSpace.CompactOpens (m × b → ∀ w : S, w.val.adicCompletion E) :=
    ⟨⟨K, hC.of_isClosed_subset hK.isClosed fun _ h ↦ (hKU h).1⟩, hK.isOpen⟩
  refine ⟨⟨LocallyConstant.compactOpenIndicator K' 1,
    LocallyConstant.compactOpenIndicator_mem_compactlySupported K' 1⟩, fun y hy ↦ ?_, ?_⟩
  · by_contra h
    exact hy (LocallyConstant.compactOpenIndicator_of_notMem (fun hyK ↦ h (hKU hyK).2) 1)
  · -- The integral of the indicator of `K'` is its measure, positive as `K'` is open and nonempty.
    dsimp only
    rw [LocallyConstant.coe_compactOpenIndicator, integral_indicator K'.isOpen.measurableSet]
    simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter,
      Complex.real_smul, mul_one, ne_eq, Complex.ofReal_eq_zero]
    exact (ENNReal.toReal_pos (hK.isOpen.measure_pos μ ⟨y₀, hyK⟩).ne'
      K'.isCompact.measure_ne_top).ne'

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
    exact isAutomorphicFunction_const (∫ y, Ψ.val y ∂μ)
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
      simp only [distribHaarChar_kroneckerHom_one_right, Finset.prod_pow,
        distribHaarChar_adicCompletion_eq_nnnorm, hdet, NNReal.coe_pow, NNReal.coe_prod,
        coe_nnNorm]
    rw [h𝒟 _ (hM' _ hΨ g hg), h𝒟 _ hΨ, finitePart_normPow_det_cutGL, Complex.cpow_natCast]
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
  let M : Submodule ℂ
      (LocallyConstant.compactlySupported ℂ (m × b → ∀ w : S, w.val.adicCompletion E) ℂ) :=
    { carrier := {Ψ | ∀ y, Ψ.val y ≠ 0 → y ∈ U}
      zero_mem' y hy := absurd rfl hy
      add_mem' {Ψ Φ} hΨ hΦ y hy := by
        by_cases h : Ψ.val y = 0
        · exact hΦ y fun h' ↦ hy (by simp [h, h'])
        · exact hΨ y h
      smul_mem' c Ψ hΨ y hy := hΨ y fun h ↦ hy (by simp [h]) }
  let 𝒟 : LocallyConstant.compactlySupported ℂ (m × b → ∀ w : S, w.val.adicCompletion E) ℂ →ₗ[ℂ]
      adelicUnitaryGroup E s → ℂ :=
    LinearMap.pi fun _ ↦
      { toFun Ψ := ∫ y, Ψ.val y ∂μ
        map_add' Ψ Φ := integral_add (hint Ψ) (hint Φ)
        map_smul' c Ψ := integral_const_mul c _ }
  obtain ⟨Ψ, hΨU, hΨ⟩ := exists_support_mem_unimodularFrames_and_integral_ne_zero S hbm μ
  refine ⟨M, 𝒟, X.isEquivariantLift_of_eq_integral μ (fun Ψ hΨ ↦ hΨ) (fun Ψ hΨ g _ y hy ↦ ?_)
    (fun _ _ _ ↦ rfl), Ψ, hΨU, fun _ ↦ hΨ⟩
  -- A left inverse of `g_S⁻¹ y` gives one of `y`.
  rw [compactlySupportedRep_apply_coe] at hy
  have h := mul_mem_unimodularFrames
    (GeneralLinearGroup.map (restrictAt E S) (g : GL m 𝔸ᶠ[E])) (hΨ _ hy)
  rwa [← of_curry_kroneckerHom_one_right_smul, smul_inv_smul] at h

end FramedHermitianSpace

end TauCeti
