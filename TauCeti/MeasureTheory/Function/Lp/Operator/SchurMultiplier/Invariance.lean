/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.AbsolutelyContinuous
public import TauCeti.MeasureTheory.Function.Lp.Operator.SchurMultiplier.CompletelyBounded
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Kernel.ChangeOfMeasure

/-!
# Schur multipliers under changes of the measure space

Let `‖S_M‖_p` and `‖S_M‖_{cb,p}` be the norm and the completely bounded norm of the Schur
multiplier `S_M : S₂(L²(ν₂), L²(ν₁)) → S₂(L²(ν₂), L²(ν₁))` with symbol `M ∈ L^∞(ν₁ ⊗ ν₂)`, for
σ-finite `ν₁` and `ν₂` and `1 ≤ p ≤ ∞`. This file compares them when the measures change and when
the symbol is composed with a map in each variable. Each statement holds for both norms.

* **Change of measure.** If `ν₁ ≪ μ₁` and `ν₂ ≪ μ₂`, the norms of a symbol for `ν₁ ⊗ ν₂` are at
  most those for `μ₁ ⊗ μ₂` (`TauCeti.schurMultiplierNorm_le_of_absolutelyContinuous`), with
  equality for equivalent measures (`TauCeti.schurMultiplierNorm_eq_of_absolutelyContinuous`).
  The restriction of a symbol to a rectangle `E × F` is the case `μ₁.restrict E ≪ μ₁`,
  `μ₂.restrict F ≪ μ₂` (`TauCeti.schurMultiplierNorm_restrict_le`).
* **Composition with maps onto.** If the measure classes of `ν₁` and `ν₂` are the images of those of
  `μ₁` and `μ₂` under `φ` and `ψ`, then the norms of `M` are at most those of `M ∘ (φ × ψ)`
  (`TauCeti.schurMultiplierNorm_le_of_ae_eq_comp`). Measure-preserving maps are an example. For
  the projection `Ω × {1, …, m} → Ω` the symbol `M ∘ (φ × φ)` is the amplified symbol `M_m`, so
  equality in this case for all `m` would give `‖S_M‖_p = ‖S_M‖_{cb,p}`.
* **Composition with one-to-one maps.** If `φ` and `ψ` are quasi-measure-preserving and have
  measurable left inverses almost everywhere, then the norms of `M ∘ (φ × ψ)` are at most those of
  `M` (`TauCeti.schurMultiplierNorm_comp_le_of_leftInverse`). So the norms agree for
  isomorphisms of measure spaces modulo null sets
  (`TauCeti.schurMultiplierNorm_compQuasiMeasurePreservingTop_eq`).

The operators are rectangular, and the two variables carry unrelated measures and maps; the square
case is `μ₁ = μ₂`, `φ = ψ`. The underlying principle is
`TauCeti.schurMultiplierNorm_le_of_isometry`: if isometries `V` and `W` satisfy
`S_N(V A W†) = V S_M(A) W†` for all `A`, then `‖S_M‖_p ≤ ‖S_N‖_p`.

## References

* V. Lafforgue and M. de la Salle, *Noncommutative Lp-spaces without the completely bounded
  approximation property*, Duke Math. J. **160** (2011), 71–116, Lemma 1.9.
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Lp Filter
open scoped ENNReal InnerProduct

namespace TauCeti

variable {α₁ α₂ β₁ β₂ 𝕜 : Type*} [RCLike 𝕜] {mα₁ : MeasurableSpace α₁}
  {mα₂ : MeasurableSpace α₂} {mβ₁ : MeasurableSpace β₁} {mβ₂ : MeasurableSpace β₂}

section Isometry

variable {μ₁ : Measure α₁} {μ₂ : Measure α₂} {ν₁ : Measure β₁} {ν₂ : Measure β₂}
  [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite ν₁] [SigmaFinite ν₂]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Schur multipliers intertwined by isometries.** If isometries `V` and `W` satisfy
`S_N(V A W†) = V S_M(A) W†` for every Hilbert–Schmidt `A`, then `‖S_M‖_p ≤ ‖S_N‖_p`. -/
theorem schurMultiplierNorm_le_of_isometry {M : Lp 𝕜 ∞ (ν₁.prod ν₂)} {N : Lp 𝕜 ∞ (μ₁.prod μ₂)}
    (V : Lp 𝕜 2 ν₁ →ₗᵢ[𝕜] Lp 𝕜 2 μ₁) (W : Lp 𝕜 2 ν₂ →ₗᵢ[𝕜] Lp 𝕜 2 μ₂)
    (h : ∀ A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν₂) (Lp 𝕜 2 ν₁),
      schurMultiplierOperator N (SchattenClass.compCompₗ V.toContinuousLinearMap
          (W.toContinuousLinearMap†) A) =
        SchattenClass.compCompₗ V.toContinuousLinearMap (W.toContinuousLinearMap†)
          (schurMultiplierOperator M A)) :
    schurMultiplierNorm p M ≤ schurMultiplierNorm p N := by
  have hgauge (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν₂) (Lp 𝕜 2 ν₁)) :
      schattenGauge p (SchattenClass.compCompₗ V.toContinuousLinearMap
        (W.toContinuousLinearMap†) A).toContinuousLinearMap =
        schattenGauge p A.toContinuousLinearMap := by
    rw [SchattenClass.toContinuousLinearMap_compCompₗ,
      schattenGauge_linearIsometry_comp_comp_adjoint]
  refine schurMultiplierNorm_le fun A hA ↦ ?_
  rw [← hgauge, ← h]
  refine (schattenGauge_schurMultiplierOperator_le N ?_).trans ?_
  · rw [hgauge]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hA
  · rw [hgauge]
    exact mul_le_of_le_one_right' hA

end Isometry

/-! ### Change of measure -/

section AbsolutelyContinuous

variable {μ₁ ν₁ : Measure α₁} {μ₂ ν₂ : Measure α₂} [SigmaFinite μ₁] [SigmaFinite μ₂]
  [SigmaFinite ν₁] [SigmaFinite ν₂] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {M : Lp 𝕜 ∞ (μ₁.prod μ₂)} {N : Lp 𝕜 ∞ (ν₁.prod ν₂)}

/-- **Change of measure.** If `ν₁ ≪ μ₁` and `ν₂ ≪ μ₂`, and `N` is the class for `ν₁ ⊗ ν₂` of the
symbol `M ∈ L^∞(μ₁ ⊗ μ₂)`, then `‖S_N‖_p ≤ ‖S_M‖_p`. -/
theorem schurMultiplierNorm_le_of_absolutelyContinuous (h₁ : ν₁ ≪ μ₁) (h₂ : ν₂ ≪ μ₂)
    (hN : N =ᵐ[ν₁.prod ν₂] M) : schurMultiplierNorm p N ≤ schurMultiplierNorm p M := by
  refine schurMultiplierNorm_le_of_isometry (rnDerivL2Isometry 𝕜 h₁) (rnDerivL2Isometry 𝕜 h₂)
    fun A ↦ SchattenClass.kernel_injective (Lp.ext ?_)
  have hker : ∀ᵐ z ∂μ₁.prod μ₂, (ν₁.prod ν₂).rnDeriv (μ₁.prod μ₂) z ≠ 0 →
      SchattenClass.kernel (schurMultiplierOperator N A) z = M z * SchattenClass.kernel A z := by
    -- The kernels are classes for `ν₁ ⊗ ν₂`, so rewrite that measure as a density for a property
    -- of points only.
    have key {q : α₁ × α₂ → Prop} (hq : ∀ᵐ z ∂ν₁.prod ν₂, q z) :
        ∀ᵐ z ∂μ₁.prod μ₂, (ν₁.prod ν₂).rnDeriv (μ₁.prod μ₂) z ≠ 0 → q z := by
      rw [← Measure.withDensity_rnDeriv_eq _ _ (h₁.prod h₂)] at hq
      exact (ae_withDensity_iff (Measure.measurable_rnDeriv _ _)).1 hq
    refine key ?_
    filter_upwards [SchattenClass.kernel_schurMultiplierOperator_ae N A, hN] with z hz hz'
    rw [hz, hz']
  filter_upwards [SchattenClass.kernel_schurMultiplierOperator_ae M _,
    SchattenClass.kernel_compCompₗ_rnDerivL2Isometry h₁ h₂ A,
    SchattenClass.kernel_compCompₗ_rnDerivL2Isometry h₁ h₂ (schurMultiplierOperator N A),
    Measure.rnDeriv_prod_ae_eq h₁ h₂, hker] with z hM hA hNA hd hk
  rw [hM, hA, hNA]
  -- Where one of the densities vanishes both sides are `0`; elsewhere `N = M`.
  rcases eq_or_ne (ν₁.rnDeriv μ₁ z.1) 0 with h0 | h0
  · simp [h0]
  rcases eq_or_ne (ν₂.rnDeriv μ₂ z.2) 0 with h0' | h0'
  · simp [h0']
  rw [hk (by rw [hd]; exact mul_ne_zero h0 h0')]
  ring

/-- **Equivalent measures.** If `ν₁` and `μ₁` have the same null sets, and so do `ν₂` and `μ₂`,
then a symbol has the same `S_p` norm for `ν₁ ⊗ ν₂` and for `μ₁ ⊗ μ₂`. -/
theorem schurMultiplierNorm_eq_of_absolutelyContinuous (h₁ : ν₁ ≪ μ₁) (h₁' : μ₁ ≪ ν₁)
    (h₂ : ν₂ ≪ μ₂) (h₂' : μ₂ ≪ ν₂) (hN : N =ᵐ[ν₁.prod ν₂] M) :
    schurMultiplierNorm p N = schurMultiplierNorm p M :=
  (schurMultiplierNorm_le_of_absolutelyContinuous h₁ h₂ hN).antisymm <|
    schurMultiplierNorm_le_of_absolutelyContinuous h₁' h₂' ((h₁'.prod h₂').ae_eq hN.symm)

omit [SigmaFinite μ₁] [SigmaFinite ν₁] in
/-- The amplified symbols of two almost everywhere equal symbols for `ν₁ ≪ μ₁`, `ν₂ ≪ μ₂` are
almost everywhere equal. -/
private theorem amplifySymbol_ae_eq (hN : N =ᵐ[ν₁.prod ν₂] M) (h₁ : ν₁ ≪ μ₁) (h₂ : ν₂ ≪ μ₂)
    (m : ℕ) :
    amplifySymbol (Measure.count : Measure (Fin m)) (Measure.count : Measure (Fin m)) N
      =ᵐ[(ν₁.prod Measure.count).prod (ν₂.prod Measure.count)]
        amplifySymbol (Measure.count : Measure (Fin m)) (Measure.count : Measure (Fin m)) M := by
  filter_upwards [coeFn_amplifySymbol (𝕜 := 𝕜) (Measure.count : Measure (Fin m))
      (Measure.count : Measure (Fin m)) N,
    ((h₁.prod .rfl).prod (h₂.prod .rfl)).ae_le (coeFn_amplifySymbol (𝕜 := 𝕜)
      (Measure.count : Measure (Fin m)) (Measure.count : Measure (Fin m)) M),
    (Measure.quasiMeasurePreserving_prodMap_fst_fst ν₁ ν₂ (Measure.count : Measure (Fin m))
      (Measure.count : Measure (Fin m))).ae hN] with q hq hq' h
  rw [hq, hq']
  exact h

/-- **Change of measure**, for the completely bounded norm. If `ν₁ ≪ μ₁` and `ν₂ ≪ μ₂`, and `N` is
the class for `ν₁ ⊗ ν₂` of the symbol `M ∈ L^∞(μ₁ ⊗ μ₂)`, then
`‖S_N‖_{cb,p} ≤ ‖S_M‖_{cb,p}`. -/
theorem schurMultiplierCbNorm_le_of_absolutelyContinuous (h₁ : ν₁ ≪ μ₁) (h₂ : ν₂ ≪ μ₂)
    (hN : N =ᵐ[ν₁.prod ν₂] M) : schurMultiplierCbNorm p N ≤ schurMultiplierCbNorm p M :=
  schurMultiplierCbNorm_le_iff.2 fun m ↦
    (schurMultiplierNorm_le_of_absolutelyContinuous (h₁.prod .rfl) (h₂.prod .rfl)
      (amplifySymbol_ae_eq hN h₁ h₂ m)).trans
      (schurMultiplierNorm_amplifySymbol_le_schurMultiplierCbNorm M m)

/-- **Equivalent measures**, for the completely bounded norm. -/
theorem schurMultiplierCbNorm_eq_of_absolutelyContinuous (h₁ : ν₁ ≪ μ₁) (h₁' : μ₁ ≪ ν₁)
    (h₂ : ν₂ ≪ μ₂) (h₂' : μ₂ ≪ ν₂) (hN : N =ᵐ[ν₁.prod ν₂] M) :
    schurMultiplierCbNorm p N = schurMultiplierCbNorm p M :=
  (schurMultiplierCbNorm_le_of_absolutelyContinuous h₁ h₂ hN).antisymm <|
    schurMultiplierCbNorm_le_of_absolutelyContinuous h₁' h₂' ((h₁'.prod h₂').ae_eq hN.symm)

variable (p M)

/-- **Restriction.** For any sets `E` and `F`, the restriction of the symbol `M` to `E × F` has
`‖S_{M|_{E × F}}‖_p ≤ ‖S_M‖_p`. -/
theorem schurMultiplierNorm_restrict_le (E : Set α₁) (F : Set α₂) :
    schurMultiplierNorm p (linftyOfAbsolutelyContinuous 𝕜
      ((Measure.restrict_le_self (μ := μ₁) (s := E)).absolutelyContinuous.prod
        (Measure.restrict_le_self (μ := μ₂) (s := F)).absolutelyContinuous) M) ≤
      schurMultiplierNorm p M :=
  schurMultiplierNorm_le_of_absolutelyContinuous Measure.restrict_le_self.absolutelyContinuous
    Measure.restrict_le_self.absolutelyContinuous (coeFn_linftyOfAbsolutelyContinuous _ M)

/-- **Restriction**, for the completely bounded norm. -/
theorem schurMultiplierCbNorm_restrict_le (E : Set α₁) (F : Set α₂) :
    schurMultiplierCbNorm p (linftyOfAbsolutelyContinuous 𝕜
      ((Measure.restrict_le_self (μ := μ₁) (s := E)).absolutelyContinuous.prod
        (Measure.restrict_le_self (μ := μ₂) (s := F)).absolutelyContinuous) M) ≤
      schurMultiplierCbNorm p M :=
  schurMultiplierCbNorm_le_of_absolutelyContinuous Measure.restrict_le_self.absolutelyContinuous
    Measure.restrict_le_self.absolutelyContinuous (coeFn_linftyOfAbsolutelyContinuous _ M)

end AbsolutelyContinuous

/-! ### Composition with maps -/

/-- If `g = f ∘ (φ × ψ)` almost everywhere, and `φ` and `ψ` have left inverses `φ'` and `ψ'` almost
everywhere, then `f = g ∘ (φ' × ψ')` almost everywhere for the product of the image measures. -/
private theorem ae_eq_comp_prodMap_of_leftInverse {μ₁ : Measure α₁} {μ₂ : Measure α₂} [SFinite μ₁]
    [SFinite μ₂] {φ : α₁ → β₁} {ψ : α₂ → β₂} {φ' : β₁ → α₁} {ψ' : β₂ → α₂} {f : β₁ × β₂ → 𝕜}
    {g : α₁ × α₂ → 𝕜} (hf : StronglyMeasurable f) (hg : StronglyMeasurable g)
    (hφ : AEMeasurable φ μ₁) (hψ : AEMeasurable ψ μ₂) (hφ' : AEMeasurable φ' (μ₁.map φ))
    (hψ' : AEMeasurable ψ' (μ₂.map ψ)) (hφφ' : φ' ∘ φ =ᵐ[μ₁] id) (hψψ' : ψ' ∘ ψ =ᵐ[μ₂] id)
    (h : g =ᵐ[μ₁.prod μ₂] fun z ↦ f (φ z.1, ψ z.2)) :
    f =ᵐ[(μ₁.map φ).prod (μ₂.map ψ)] g ∘ Prod.map φ' ψ' := by
  -- Compare the two sides along `φ × ψ`, for measurable representatives of `φ'` and `ψ'`.
  have hmk : ∀ᵐ w ∂(μ₁.map φ).prod (μ₂.map ψ), f w = (g ∘ Prod.map (hφ'.mk φ') (hψ'.mk ψ')) w := by
    rw [Measure.map_prod_map_of_aemeasurable _ _ hφ hψ, ae_map_iff (hφ.prodMap hψ)
      (measurableSet_eq_fun hf.measurable
        (hg.measurable.comp (hφ'.measurable_mk.prodMap hψ'.measurable_mk)))]
    filter_upwards [h, Measure.quasiMeasurePreserving_fst.ae hφφ',
      Measure.quasiMeasurePreserving_snd.ae hψψ',
      Measure.quasiMeasurePreserving_fst.ae (hφ.quasiMeasurePreserving.ae hφ'.ae_eq_mk),
      Measure.quasiMeasurePreserving_snd.ae (hψ.quasiMeasurePreserving.ae hψ'.ae_eq_mk)]
      with z hz h₃ h₄ h₅ h₆
    simp only [Function.comp_apply, id_eq] at h₃ h₄
    rw [Function.comp_apply, Prod.map_apply', Prod.map_apply', ← h₅, ← h₆, h₃, h₄, hz]
  filter_upwards [hmk, Measure.quasiMeasurePreserving_fst.ae hφ'.ae_eq_mk,
    Measure.quasiMeasurePreserving_snd.ae hψ'.ae_eq_mk] with w hw h₃ h₄
  rw [hw, Function.comp_apply, Function.comp_apply, Prod.map_apply', Prod.map_apply', h₃, h₄]

section Comp

variable {μ₁ : Measure α₁} {μ₂ : Measure α₂} {ν₁ : Measure β₁} {ν₂ : Measure β₂}
  [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite ν₁] [SigmaFinite ν₂]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {φ : α₁ → β₁} {ψ : α₂ → β₂}
  {M : Lp 𝕜 ∞ (ν₁.prod ν₂)} {N : Lp 𝕜 ∞ (μ₁.prod μ₂)}

/-- For measure-preserving maps `φ` and `ψ`, `‖S_M‖_p ≤ ‖S_{M ∘ (φ × ψ)}‖_p`. -/
private theorem schurMultiplierNorm_le_of_measurePreserving (hφ : MeasurePreserving φ μ₁ ν₁)
    (hψ : MeasurePreserving ψ μ₂ ν₂) (hN : N =ᵐ[μ₁.prod μ₂] fun z ↦ M (φ z.1, ψ z.2)) :
    schurMultiplierNorm p M ≤ schurMultiplierNorm p N := by
  refine schurMultiplierNorm_le_of_isometry (compMeasurePreservingₗᵢ 𝕜 φ hφ)
    (compMeasurePreservingₗᵢ 𝕜 ψ hψ) fun A ↦ SchattenClass.kernel_injective (Lp.ext ?_)
  filter_upwards [SchattenClass.kernel_schurMultiplierOperator_ae N _,
    SchattenClass.kernel_compCompₗ_compMeasurePreservingₗᵢ hφ hψ A,
    SchattenClass.kernel_compCompₗ_compMeasurePreservingₗᵢ hφ hψ (schurMultiplierOperator M A),
    (hφ.prod hψ).quasiMeasurePreserving.ae
      (SchattenClass.kernel_schurMultiplierOperator_ae M A), hN] with z h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂, h₃, h₅]
  exact h₄.symm

/-- **Composition with maps onto.** Let `φ` and `ψ` carry the measure classes of `μ₁` and `μ₂` to
those of `ν₁` and `ν₂`: `φ_* μ₁ ≪ ν₁ ≪ φ_* μ₁`, and the same for `ψ`. If `N` is the class of
`(x, y) ↦ M (φ x, ψ y)`, then `‖S_M‖_p ≤ ‖S_N‖_p`. -/
theorem schurMultiplierNorm_le_of_ae_eq_comp (hφ : QuasiMeasurePreserving φ μ₁ ν₁)
    (hφ' : ν₁ ≪ μ₁.map φ) (hψ : QuasiMeasurePreserving ψ μ₂ ν₂) (hψ' : ν₂ ≪ μ₂.map ψ)
    (hN : N =ᵐ[μ₁.prod μ₂] fun z ↦ M (φ z.1, ψ z.2)) :
    schurMultiplierNorm p M ≤ schurMultiplierNorm p N := by
  -- Replace `μ₁` and `μ₂` by equivalent finite measures, whose images are finite, and `φ` and `ψ`
  -- by measurable representatives.
  have h₁ := toFinite_absolutelyContinuous μ₁
  have h₂ := toFinite_absolutelyContinuous μ₂
  have hφν := (hφ.mono_left h₁).absolutelyContinuous
  have hψν := (hψ.mono_left h₂).absolutelyContinuous
  have hφ₀ : MeasurePreserving (hφ.aemeasurable.mk φ) μ₁.toFinite (μ₁.toFinite.map φ) :=
    ⟨hφ.aemeasurable.measurable_mk, (Measure.map_congr (h₁.ae_eq hφ.aemeasurable.ae_eq_mk)).symm⟩
  have hψ₀ : MeasurePreserving (hψ.aemeasurable.mk ψ) μ₂.toFinite (μ₂.toFinite.map ψ) :=
    ⟨hψ.aemeasurable.measurable_mk, (Measure.map_congr (h₂.ae_eq hψ.aemeasurable.ae_eq_mk)).symm⟩
  have h₁' : ν₁ ≪ μ₁.toFinite.map φ := hφ'.trans
    (((hφ.mono_left h₁).aemeasurable.quasiMeasurePreserving.mono_left
      (absolutelyContinuous_toFinite μ₁)).absolutelyContinuous)
  have h₂' : ν₂ ≪ μ₂.toFinite.map ψ := hψ'.trans
    (((hψ.mono_left h₂).aemeasurable.quasiMeasurePreserving.mono_left
      (absolutelyContinuous_toFinite μ₂)).absolutelyContinuous)
  have hM' := coeFn_linftyOfAbsolutelyContinuous (𝕜 := 𝕜) (hφν.prod hψν) M
  have hN' := coeFn_linftyOfAbsolutelyContinuous (𝕜 := 𝕜) (h₁.prod h₂) N
  calc schurMultiplierNorm p M
      ≤ schurMultiplierNorm p (linftyOfAbsolutelyContinuous 𝕜 (hφν.prod hψν) M) :=
        schurMultiplierNorm_le_of_absolutelyContinuous h₁' h₂' ((h₁'.prod h₂').ae_eq hM'.symm)
    _ ≤ schurMultiplierNorm p (linftyOfAbsolutelyContinuous 𝕜 (h₁.prod h₂) N) := by
        refine schurMultiplierNorm_le_of_measurePreserving hφ₀ hψ₀ ?_
        filter_upwards [hN', (h₁.prod h₂).ae_le hN,
          (hφ₀.prod hψ₀).quasiMeasurePreserving.ae hM',
          Measure.quasiMeasurePreserving_fst.ae (h₁.ae_le hφ.aemeasurable.ae_eq_mk),
          Measure.quasiMeasurePreserving_snd.ae (h₂.ae_le hψ.aemeasurable.ae_eq_mk)]
          with z hz hz' hz'' hφz hψz
        rw [hz, hz', hφz, hψz]
        exact hz''.symm
    _ ≤ schurMultiplierNorm p N := schurMultiplierNorm_le_of_absolutelyContinuous h₁ h₂ hN'

omit [SigmaFinite μ₁] [SigmaFinite ν₁] in
/-- For `N = M ∘ (φ × ψ)`, the amplified symbol of `N` is that of `M`, composed with `φ × id` and
`ψ × id`. -/
private theorem amplifySymbol_ae_eq_comp (hφ : QuasiMeasurePreserving φ μ₁ ν₁)
    (hψ : QuasiMeasurePreserving ψ μ₂ ν₂) (hN : N =ᵐ[μ₁.prod μ₂] fun z ↦ M (φ z.1, ψ z.2))
    (m : ℕ) :
    amplifySymbol (Measure.count : Measure (Fin m)) (Measure.count : Measure (Fin m)) N
      =ᵐ[(μ₁.prod Measure.count).prod (μ₂.prod Measure.count)] fun q ↦
        amplifySymbol (Measure.count : Measure (Fin m)) (Measure.count : Measure (Fin m)) M
          (Prod.map φ id q.1, Prod.map ψ id q.2) := by
  filter_upwards [coeFn_amplifySymbol (𝕜 := 𝕜) (Measure.count : Measure (Fin m))
      (Measure.count : Measure (Fin m)) N,
    ((hφ.prodMap (.id Measure.count)).prodMap (hψ.prodMap (.id Measure.count))).ae
      (coeFn_amplifySymbol (𝕜 := 𝕜) (Measure.count : Measure (Fin m))
        (Measure.count : Measure (Fin m)) M),
    (Measure.quasiMeasurePreserving_prodMap_fst_fst μ₁ μ₂ (Measure.count : Measure (Fin m))
      (Measure.count : Measure (Fin m))).ae hN] with q hq hq' h
  -- `h` and `hq'` are stated at the values of the product maps, which reduce to pairs.
  exact hq.trans (h.trans hq'.symm)

/-- **Composition with maps onto**, for the completely bounded norm. -/
theorem schurMultiplierCbNorm_le_of_ae_eq_comp (hφ : QuasiMeasurePreserving φ μ₁ ν₁)
    (hφ' : ν₁ ≪ μ₁.map φ) (hψ : QuasiMeasurePreserving ψ μ₂ ν₂) (hψ' : ν₂ ≪ μ₂.map ψ)
    (hN : N =ᵐ[μ₁.prod μ₂] fun z ↦ M (φ z.1, ψ z.2)) :
    schurMultiplierCbNorm p M ≤ schurMultiplierCbNorm p N := by
  refine schurMultiplierCbNorm_le_iff.2 fun m ↦
    (schurMultiplierNorm_le_of_ae_eq_comp (hφ.prodMap (.id _)) ?_ (hψ.prodMap (.id _)) ?_
      (amplifySymbol_ae_eq_comp hφ hψ hN m)).trans
      (schurMultiplierNorm_amplifySymbol_le_schurMultiplierCbNorm N m)
  · rw [← Measure.map_prod_map_of_aemeasurable _ _ hφ.aemeasurable aemeasurable_id, Measure.map_id]
    exact hφ'.prod .rfl
  · rw [← Measure.map_prod_map_of_aemeasurable _ _ hψ.aemeasurable aemeasurable_id, Measure.map_id]
    exact hψ'.prod .rfl

/-- **Composition with one-to-one maps.** Let `φ` and `ψ` be quasi-measure-preserving, with left
inverses `φ'` and `ψ'` almost everywhere. If `N` is the class of `(x, y) ↦ M (φ x, ψ y)`, then
`‖S_N‖_p ≤ ‖S_M‖_p`. -/
theorem schurMultiplierNorm_comp_le_of_leftInverse (hφ : QuasiMeasurePreserving φ μ₁ ν₁)
    (hψ : QuasiMeasurePreserving ψ μ₂ ν₂) {φ' : β₁ → α₁} {ψ' : β₂ → α₂}
    (hφ' : AEMeasurable φ' (μ₁.map φ)) (hψ' : AEMeasurable ψ' (μ₂.map ψ))
    (hφφ' : φ' ∘ φ =ᵐ[μ₁] id) (hψψ' : ψ' ∘ ψ =ᵐ[μ₂] id)
    (hN : N =ᵐ[μ₁.prod μ₂] fun z ↦ M (φ z.1, ψ z.2)) :
    schurMultiplierNorm p N ≤ schurMultiplierNorm p M := by
  -- Give `β₁` and `β₂` the images of finite measures equivalent to `μ₁` and `μ₂`. For these
  -- `φ'` and `ψ'` are maps onto, and `M = N ∘ (φ' × ψ')`.
  have h₁ := toFinite_absolutelyContinuous μ₁
  have h₂ := toFinite_absolutelyContinuous μ₂
  have hφf := hφ.mono_left h₁
  have hψf := hψ.mono_left h₂
  have hφν := hφf.absolutelyContinuous
  have hψν := hψf.absolutelyContinuous
  have hφ'f : AEMeasurable φ' (μ₁.toFinite.map φ) := hφ'.mono_ac
    (hφ.aemeasurable.quasiMeasurePreserving.mono_left h₁).absolutelyContinuous
  have hψ'f : AEMeasurable ψ' (μ₂.toFinite.map ψ) := hψ'.mono_ac
    (hψ.aemeasurable.quasiMeasurePreserving.mono_left h₂).absolutelyContinuous
  have hφm : (μ₁.toFinite.map φ).map φ' = μ₁.toFinite := by
    rw [hφ'f.map_map_of_aemeasurable hφf.aemeasurable, Measure.map_congr (h₁.ae_eq hφφ'),
      Measure.map_id]
  have hψm : (μ₂.toFinite.map ψ).map ψ' = μ₂.toFinite := by
    rw [hψ'f.map_map_of_aemeasurable hψf.aemeasurable, Measure.map_congr (h₂.ae_eq hψψ'),
      Measure.map_id]
  have hM' := coeFn_linftyOfAbsolutelyContinuous (𝕜 := 𝕜) (hφν.prod hψν) M
  have hN' := coeFn_linftyOfAbsolutelyContinuous (𝕜 := 𝕜) (h₁.prod h₂) N
  calc schurMultiplierNorm p N
      ≤ schurMultiplierNorm p (linftyOfAbsolutelyContinuous 𝕜 (h₁.prod h₂) N) :=
        schurMultiplierNorm_le_of_absolutelyContinuous (absolutelyContinuous_toFinite μ₁)
          (absolutelyContinuous_toFinite μ₂) (((absolutelyContinuous_toFinite μ₁).prod
            (absolutelyContinuous_toFinite μ₂)).ae_eq hN'.symm)
    _ ≤ schurMultiplierNorm p (linftyOfAbsolutelyContinuous 𝕜 (hφν.prod hψν) M) := by
        have hφ'q : QuasiMeasurePreserving φ' (μ₁.toFinite.map φ) μ₁.toFinite :=
          ⟨hφ'f, hφm.absolutelyContinuous⟩
        have hψ'q : QuasiMeasurePreserving ψ' (μ₂.toFinite.map ψ) μ₂.toFinite :=
          ⟨hψ'f, hψm.absolutelyContinuous⟩
        refine schurMultiplierNorm_le_of_ae_eq_comp hφ'q hφm.symm.absolutelyContinuous hψ'q
          hψm.symm.absolutelyContinuous ?_
        exact hM'.trans <| (ae_eq_comp_prodMap_of_leftInverse (Lp.stronglyMeasurable M)
          (Lp.stronglyMeasurable N) hφf.aemeasurable hψf.aemeasurable hφ'f hψ'f (h₁.ae_eq hφφ')
          (h₂.ae_eq hψψ') ((h₁.prod h₂).ae_eq hN)).trans
          ((hφ'q.prodMap hψ'q).ae_eq_comp hN').symm
    _ ≤ schurMultiplierNorm p M := schurMultiplierNorm_le_of_absolutelyContinuous hφν hψν hM'

/-- **Composition with one-to-one maps**, for the completely bounded norm. -/
theorem schurMultiplierCbNorm_comp_le_of_leftInverse (hφ : QuasiMeasurePreserving φ μ₁ ν₁)
    (hψ : QuasiMeasurePreserving ψ μ₂ ν₂) {φ' : β₁ → α₁} {ψ' : β₂ → α₂}
    (hφ' : AEMeasurable φ' (μ₁.map φ)) (hψ' : AEMeasurable ψ' (μ₂.map ψ))
    (hφφ' : φ' ∘ φ =ᵐ[μ₁] id) (hψψ' : ψ' ∘ ψ =ᵐ[μ₂] id)
    (hN : N =ᵐ[μ₁.prod μ₂] fun z ↦ M (φ z.1, ψ z.2)) :
    schurMultiplierCbNorm p N ≤ schurMultiplierCbNorm p M := by
  refine schurMultiplierCbNorm_le_iff.2 fun m ↦
    (schurMultiplierNorm_comp_le_of_leftInverse (φ' := Prod.map φ' id) (ψ' := Prod.map ψ' id)
      (hφ.prodMap (.id _)) (hψ.prodMap (.id _)) ?_ ?_ ?_ ?_
      (amplifySymbol_ae_eq_comp hφ hψ hN m)).trans
      (schurMultiplierNorm_amplifySymbol_le_schurMultiplierCbNorm M m)
  · rw [← Measure.map_prod_map_of_aemeasurable _ _ hφ.aemeasurable aemeasurable_id, Measure.map_id]
    exact hφ'.prodMap aemeasurable_id
  · rw [← Measure.map_prod_map_of_aemeasurable _ _ hψ.aemeasurable aemeasurable_id, Measure.map_id]
    exact hψ'.prodMap aemeasurable_id
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hφφ'] with z hz
    exact Prod.ext hz rfl
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hψψ'] with z hz
    exact Prod.ext hz rfl

/-- **Restriction along measurable embeddings.** Let `φ` and `ψ` be measurable embeddings that are
quasi-measure-preserving, for example the inclusions of measurable subsets with the measures
`μ.comap (↑)`. If `N` is the class of `(x, y) ↦ M (φ x, ψ y)`, then `‖S_N‖_p ≤ ‖S_M‖_p`. -/
theorem schurMultiplierNorm_comp_le_of_measurableEmbedding (hφ : QuasiMeasurePreserving φ μ₁ ν₁)
    (hψ : QuasiMeasurePreserving ψ μ₂ ν₂) (hφe : MeasurableEmbedding φ)
    (hψe : MeasurableEmbedding ψ) (hN : N =ᵐ[μ₁.prod μ₂] fun z ↦ M (φ z.1, ψ z.2)) :
    schurMultiplierNorm p N ≤ schurMultiplierNorm p M := by
  rcases isEmpty_or_nonempty (α₁ × α₂) with h | h
  · have h0 : N = 0 := Lp.ext (.of_forall fun z ↦ h.elim z)
    simp [h0]
  obtain ⟨φ', hφ', hφφ'⟩ :=
    hφe.exists_measurable_extend measurable_id fun _ ↦ ⟨(Classical.arbitrary (α₁ × α₂)).1⟩
  obtain ⟨ψ', hψ', hψψ'⟩ :=
    hψe.exists_measurable_extend measurable_id fun _ ↦ ⟨(Classical.arbitrary (α₁ × α₂)).2⟩
  exact schurMultiplierNorm_comp_le_of_leftInverse hφ hψ hφ'.aemeasurable hψ'.aemeasurable
    (.of_eq hφφ') (.of_eq hψψ') hN

/-- **Restriction along measurable embeddings**, for the completely bounded norm. -/
theorem schurMultiplierCbNorm_comp_le_of_measurableEmbedding (hφ : QuasiMeasurePreserving φ μ₁ ν₁)
    (hψ : QuasiMeasurePreserving ψ μ₂ ν₂) (hφe : MeasurableEmbedding φ)
    (hψe : MeasurableEmbedding ψ) (hN : N =ᵐ[μ₁.prod μ₂] fun z ↦ M (φ z.1, ψ z.2)) :
    schurMultiplierCbNorm p N ≤ schurMultiplierCbNorm p M :=
  schurMultiplierCbNorm_le_iff.2 fun m ↦
    (schurMultiplierNorm_comp_le_of_measurableEmbedding (hφ.prodMap (.id _)) (hψ.prodMap (.id _))
      (hφe.prodMap .id) (hψe.prodMap .id) (amplifySymbol_ae_eq_comp hφ hψ hN m)).trans
      (schurMultiplierNorm_amplifySymbol_le_schurMultiplierCbNorm M m)

variable (p M)

/-- **Isomorphisms modulo null sets.** Let `φ` carry the measure class of `μ₁` to that of `ν₁` and
have a left inverse `φ'` almost everywhere, and let `ψ` and `ψ'` do the same for `μ₂` and `ν₂`.
Then `‖S_{M ∘ (φ × ψ)}‖_p = ‖S_M‖_p`. -/
theorem schurMultiplierNorm_compQuasiMeasurePreservingTop_eq
    (hφ : QuasiMeasurePreserving φ μ₁ ν₁) (hφ₁ : ν₁ ≪ μ₁.map φ)
    (hψ : QuasiMeasurePreserving ψ μ₂ ν₂) (hψ₁ : ν₂ ≪ μ₂.map ψ)
    {φ' : β₁ → α₁} {ψ' : β₂ → α₂} (hφ' : AEMeasurable φ' (μ₁.map φ))
    (hψ' : AEMeasurable ψ' (μ₂.map ψ)) (hφφ' : φ' ∘ φ =ᵐ[μ₁] id) (hψψ' : ψ' ∘ ψ =ᵐ[μ₂] id) :
    schurMultiplierNorm p (Lp.compQuasiMeasurePreservingTop 𝕜 (hφ.prodMap hψ) M) =
      schurMultiplierNorm p M :=
  have h := Lp.coeFn_compQuasiMeasurePreservingTop (𝕜 := 𝕜) (hφ.prodMap hψ) M
  (schurMultiplierNorm_comp_le_of_leftInverse hφ hψ hφ' hψ' hφφ' hψψ' h).antisymm
    (schurMultiplierNorm_le_of_ae_eq_comp hφ hφ₁ hψ hψ₁ h)

/-- **Isomorphisms modulo null sets**, for the completely bounded norm. -/
theorem schurMultiplierCbNorm_compQuasiMeasurePreservingTop_eq
    (hφ : QuasiMeasurePreserving φ μ₁ ν₁) (hφ₁ : ν₁ ≪ μ₁.map φ)
    (hψ : QuasiMeasurePreserving ψ μ₂ ν₂) (hψ₁ : ν₂ ≪ μ₂.map ψ)
    {φ' : β₁ → α₁} {ψ' : β₂ → α₂} (hφ' : AEMeasurable φ' (μ₁.map φ))
    (hψ' : AEMeasurable ψ' (μ₂.map ψ)) (hφφ' : φ' ∘ φ =ᵐ[μ₁] id) (hψψ' : ψ' ∘ ψ =ᵐ[μ₂] id) :
    schurMultiplierCbNorm p (Lp.compQuasiMeasurePreservingTop 𝕜 (hφ.prodMap hψ) M) =
      schurMultiplierCbNorm p M :=
  have h := Lp.coeFn_compQuasiMeasurePreservingTop (𝕜 := 𝕜) (hφ.prodMap hψ) M
  (schurMultiplierCbNorm_comp_le_of_leftInverse hφ hψ hφ' hψ' hφφ' hψψ' h).antisymm
    (schurMultiplierCbNorm_le_of_ae_eq_comp hφ hφ₁ hψ hψ₁ h)

/-- **Measure-preserving isomorphisms.** For measurable bijections `e` and `f` with measurable
inverses that preserve the measures, `‖S_{M ∘ (e × f)}‖_p = ‖S_M‖_p`. -/
theorem schurMultiplierNorm_comp_measurableEquiv {e : α₁ ≃ᵐ β₁} {f : α₂ ≃ᵐ β₂}
    (he : MeasurePreserving e μ₁ ν₁) (hf : MeasurePreserving f μ₂ ν₂) :
    schurMultiplierNorm p (Lp.compQuasiMeasurePreservingTop 𝕜
      (he.quasiMeasurePreserving.prodMap hf.quasiMeasurePreserving) M) =
      schurMultiplierNorm p M :=
  schurMultiplierNorm_compQuasiMeasurePreservingTop_eq p M he.quasiMeasurePreserving
    he.map_eq.symm.absolutelyContinuous hf.quasiMeasurePreserving
    hf.map_eq.symm.absolutelyContinuous
    e.symm.measurable.aemeasurable f.symm.measurable.aemeasurable
    (.of_eq e.symm_comp_self) (.of_eq f.symm_comp_self)

/-- **Measure-preserving isomorphisms**, for the completely bounded norm. -/
theorem schurMultiplierCbNorm_comp_measurableEquiv {e : α₁ ≃ᵐ β₁} {f : α₂ ≃ᵐ β₂}
    (he : MeasurePreserving e μ₁ ν₁) (hf : MeasurePreserving f μ₂ ν₂) :
    schurMultiplierCbNorm p (Lp.compQuasiMeasurePreservingTop 𝕜
      (he.quasiMeasurePreserving.prodMap hf.quasiMeasurePreserving) M) =
      schurMultiplierCbNorm p M :=
  schurMultiplierCbNorm_compQuasiMeasurePreservingTop_eq p M he.quasiMeasurePreserving
    he.map_eq.symm.absolutelyContinuous hf.quasiMeasurePreserving
    hf.map_eq.symm.absolutelyContinuous
    e.symm.measurable.aemeasurable f.symm.measurable.aemeasurable
    (.of_eq e.symm_comp_self) (.of_eq f.symm_comp_self)

end Comp

end TauCeti
