/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Disintegration
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Quadric
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.ContinuousFamily

/-!
# Disintegration along an orthogonal sum of hermitian forms

Let `A` be a place (`TauCeti.HermitianPlace`), `J` and `J'` hermitian forms on `A^ι` and `A^κ`, and
let the measures `l_β` disintegrate `μ` along `J` (`TauCeti.HermitianPlace.IsDisintegration`). On
the quadric `x*Jx + z*J'z = δ⁻¹β` of the orthogonal sum one lets `z` run freely and solves for `x`.
This gives the measures `∫ (l_{β - δ z*J'z} × ε_z) dμ'(z)`, with `ε_z` the point mass at `z`, which
disintegrate `μ × μ'` along the sum. No condition is needed on `J'`, for which there may be no
disintegration: it may be a form in one variable, or zero.

The integral formula is Tonelli's theorem and the invariance of the Haar measure on the skew
elements. The continuity in `β` for every test function, which makes the family unique, uses that
the integral of `f (x, z)` against `l_β` is continuous in `(β, z)`
(`TauCeti.continuous_lintegral_prodMk`).

## Main results

* `TauCeti.HermitianPlace.IsDisintegration.fromBlocks`: the disintegration of `μ × μ'` along the
  orthogonal sum of `J` and `J'`.
* `TauCeti.HermitianPlace.IsDisintegration.fromBlocks_volume`: the case of the Haar measures.

## References

* A. Weil, *Sur la formule de Siegel dans la théorie des groupes classiques*, Acta Math. 113
  (1965), 1–87: measures on the fibres of a form over a local field.

## Attribution

Solving the equation of a quadric in one summand follows grh-lean
(https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0,
Copyright 2026 Anthropic, PBC), file `grh/src/Lib/DiscreteSeries/Bruhat/QuadricBlocks.lean`,
declaration `New.Floors.Place.IsDisintegration.isSolvedIn_quadricMeasure`, which treats an
orthonormal summand. The statement for two arbitrary summands and the continuity are added here.
-/

public section

open MeasureTheory Matrix Set ProbabilityTheory
open scoped ENNReal NNReal CompactlySupported ProbabilityTheory

namespace TauCeti.HermitianPlace

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] (P : HermitianPlace A) {ι κ : Type*} [Fintype ι]
  [Fintype κ]

/-- The value of a hermitian form at `x` is `δ⁻¹` times its index
(`TauCeti.HermitianPlace.quadricIndex`). -/
theorem δ_inv_mul_quadricIndex_form {J : Matrix ι ι A} (hJ : J.IsHermitian) (x : ι → A) :
    ↑P.δ⁻¹ * (P.quadricIndex (star x ⬝ᵥ J *ᵥ x) : A) = star x ⬝ᵥ J *ᵥ x := by
  rw [P.coe_quadricIndex_of_isSelfAdjoint (hJ.star_dotProduct_mulVec_comm x x),
    Units.inv_mul_cancel_left]

/-- Joining two vectors is continuous. -/
private theorem continuous_sumElim {X ι κ : Type*} [TopologicalSpace X] :
    Continuous fun p : (ι → X) × (κ → X) ↦ (Sum.elim p.1 p.2 : ι ⊕ κ → X) :=
  continuous_pi fun i ↦ by cases i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop

omit [Fintype κ] in
/-- Let `(l_β)` disintegrate `μ` along `J`, and let `q` be a continuous map from `A^κ` to the skew
elements. For a test function `f`, the integral over `z` of the integral of `f (x, z)` against
`l_{β - q z}` is finite and continuous in `β`. -/
private theorem IsDisintegration.lintegral_sumElim [Finite κ] [ContinuousStar A]
    [PolishSpace A] [BorelSpace A] {J : Matrix ι ι A} {μ : Measure (ι → A)} {μ' : Measure (κ → A)}
    [IsLocallyFiniteMeasure μ'] {l : skewAdjoint A → Measure (ι → A)}
    (hl : P.IsDisintegration J μ l) {q : (κ → A) → skewAdjoint A} (hq : Continuous q)
    (f : C_c(ι ⊕ κ → A, ℝ≥0)) :
    (∀ β, ∫⁻ z, ∫⁻ x, f (Sum.elim x z) ∂l (β - q z) ∂μ' < ∞) ∧
      Continuous fun β ↦ ∫⁻ z, ∫⁻ x, f (Sum.elim x z) ∂l (β - q z) ∂μ' := by
  have h_join := continuous_sumElim (X := A) (ι := ι) (κ := κ)
  have hfc := f.hasCompactSupport.isCompact
  have h_zero {x : ι → A} {z : κ → A} (h : Sum.elim x z ∉ tsupport f) : f (Sum.elim x z) = 0 :=
    image_eq_zero_of_notMem_tsupport h
  -- the projections of the support of `f` to the two factors are compact
  have hK : IsCompact ((· ∘ Sum.inl) '' tsupport f : Set (ι → A)) := hfc.image (by fun_prop)
  have hK' : IsCompact ((· ∘ Sum.inr) '' tsupport f : Set (κ → A)) := hfc.image (by fun_prop)
  -- so the inner integral is continuous in `(β, z)`, and zero for `z` off a compact set
  have h_inner := continuous_lintegral_prodMk hl.lintegral_lt_top hl.continuous_lintegral
    (f := fun p : (ι → A) × (κ → A) ↦ f (Sum.elim p.1 p.2)) (f.continuous.comp h_join) hK
    fun x hx z ↦ h_zero fun h ↦ hx ⟨_, h, Sum.elim_comp_inl x z⟩
  refine continuous_lintegral_of_forall_notMem_eq_zero
    (Φ := fun p : skewAdjoint A × (κ → A) ↦ ∫⁻ x, f (Sum.elim x p.2) ∂l (p.1 - q p.2))
    (h_inner.comp (f := fun p : skewAdjoint A × (κ → A) ↦ (p.1 - q p.2, p.2)) (by fun_prop))
    (fun p ↦ ?_) hK' fun β z hz ↦ ?_
  · let g : C_c(ι → A, ℝ≥0) := ⟨⟨fun x ↦ f (Sum.elim x p.2),
      f.continuous.comp (h_join.comp (Continuous.prodMk_left p.2))⟩,
      .intro hK fun x hx ↦ h_zero fun h ↦ hx ⟨_, h, Sum.elim_comp_inl x p.2⟩⟩
    exact (hl.lintegral_lt_top g _).ne
  · have (x : ι → A) : f (Sum.elim x z) = 0 := h_zero fun h ↦ hz ⟨_, h, Sum.elim_comp_inr x z⟩
    simp [this]

/-- **Disintegration along an orthogonal sum.** Let `(l_β)` disintegrate `μ` along the hermitian
form `J` on `A^ι`, and let `J'` be a hermitian form on `A^κ` with a measure `μ'`, finite on compact
sets. Then `μ × μ'` is disintegrated along the orthogonal sum of `J` and `J'` by the measures under
which `z ∈ A^κ` runs over `μ'` and `x ∈ A^ι` over `l_{β - δ z*J'z}`. -/
theorem IsDisintegration.fromBlocks [ContinuousStar A] [PolishSpace A] [BorelSpace A]
    {J : Matrix ι ι A} (hJ : J.IsHermitian) {J' : Matrix κ κ A} (hJ' : J'.IsHermitian)
    {μ : Measure (ι → A)} [SFinite μ] {μ' : Measure (κ → A)} [SFinite μ']
    [IsLocallyFiniteMeasure μ'] {l : Kernel (skewAdjoint A) (ι → A)} [IsSFiniteKernel l]
    (hl : P.IsDisintegration J μ l) :
    P.IsDisintegration (Matrix.fromBlocks J 0 0 J')
      ((μ.prod μ').map fun p ↦ Sum.elim p.1 p.2) fun β ↦
        (μ' ⊗ₘ l.comap (fun z ↦ β - P.quadricIndex (star z ⬝ᵥ J' *ᵥ z)) (by fun_prop)).map
          fun p ↦ Sum.elim p.2 p.1 := by
  have := P.isAddHaarMeasure_ν
  have := P.isAddHaarMeasure_volume
  have hq : Continuous fun z : κ → A ↦ P.quadricIndex (star z ⬝ᵥ J' *ᵥ z) := by fun_prop
  have h_join : Continuous fun p : (ι → A) × (κ → A) ↦ (Sum.elim p.1 p.2 : ι ⊕ κ → A) :=
    continuous_sumElim
  have h_join' : Continuous fun p : (κ → A) × (ι → A) ↦ (Sum.elim p.2 p.1 : ι ⊕ κ → A) :=
    h_join.comp continuous_swap
  have h_iterated (β : skewAdjoint A) {f : (ι ⊕ κ → A) → ℝ≥0∞} (hf : Measurable f) :
      ∫⁻ x, f x ∂(μ' ⊗ₘ l.comap (fun z ↦ β - P.quadricIndex (star z ⬝ᵥ J' *ᵥ z))
          (by fun_prop)).map (fun p ↦ Sum.elim p.2 p.1) =
        ∫⁻ z, ∫⁻ x, f (Sum.elim x z) ∂l (β - P.quadricIndex (star z ⬝ᵥ J' *ᵥ z)) ∂μ' := by
    rw [lintegral_map hf h_join'.measurable,
      Measure.lintegral_compProd (f := fun p ↦ f (Sum.elim p.2 p.1)) (hf.comp h_join'.measurable)]
    simp only [Kernel.comap_apply]
  refine ⟨fun f β ↦ ?_, fun f ↦ ?_, fun f hf ↦ ?_⟩
  · rw [h_iterated β (by fun_prop)]
    exact (hl.lintegral_sumElim P hq f).1 β
  · simp only [h_iterated _ (f := fun x ↦ (f x : ℝ≥0∞)) (by fun_prop)]
    exact (hl.lintegral_sumElim P hq f).2
  · -- the integral formula is that for the sum of two maps to the skew elements
    have h_meas : Measurable fun p : (ι → A) × (κ → A) ↦ (Sum.elim p.1 p.2 : ι ⊕ κ → A) :=
      h_join.measurable
    rw [lintegral_map (by fun_prop) h_meas, ← lintegral_prod_swap]
    have h_sum := Measurable.lintegral_prod_add_eq (μ := μ') (μ' := μ) (ν := P.ν)
      (π := fun z ↦ P.quadricIndex (star z ⬝ᵥ J' *ᵥ z)) (by fun_prop)
      (π' := fun x ↦ P.quadricIndex (star x ⬝ᵥ J *ᵥ x)) (by fun_prop) (l' := l)
      (fun F hF ↦ P.lintegral_quadricIndex hl.lintegral_eq hF)
      (F := fun p ↦ f (↑P.δ⁻¹ * (p.1 : A), Sum.elim p.2.2 p.2.1))
      (hf.comp (by fun_prop))
    refine (lintegral_congr fun p ↦ ?_).trans (h_sum.trans (lintegral_congr fun β ↦ ?_))
    · simp [mul_add, P.δ_inv_mul_quadricIndex_form hJ, P.δ_inv_mul_quadricIndex_form hJ',
        fromBlocks_mulVec, Function.star_sumElim, sumElim_dotProduct_sumElim]
    · rw [lintegral_map (by fun_prop) h_join'.measurable]

/-- **Disintegration of the Haar measure along an orthogonal sum.** Let `(l_β)` disintegrate the
Haar measure of `A^ι` along the hermitian form `J`, and let `J'` be a hermitian form on `A^κ`. Then
the measures under which `z ∈ A^κ` runs over the Haar measure and `x ∈ A^ι` over `l_{β - δ z*J'z}`
disintegrate the Haar measure of `A^(ι ⊕ κ)` along the orthogonal sum of `J` and `J'`. -/
theorem IsDisintegration.fromBlocks_volume [ContinuousStar A] [PolishSpace A] [BorelSpace A]
    {J : Matrix ι ι A} (hJ : J.IsHermitian) {J' : Matrix κ κ A} (hJ' : J'.IsHermitian)
    {l : Kernel (skewAdjoint A) (ι → A)} [IsSFiniteKernel l] (hl : P.IsDisintegration J volume l) :
    P.IsDisintegration (Matrix.fromBlocks J 0 0 J') volume fun β ↦
      (volume ⊗ₘ l.comap (fun z ↦ β - P.quadricIndex (star z ⬝ᵥ J' *ᵥ z)) (by fun_prop)).map
        fun p ↦ Sum.elim p.2 p.1 := by
  have := P.isAddHaarMeasure_volume
  have h_vol : ((volume : Measure (ι → A)).prod (volume : Measure (κ → A))).map
      (fun p ↦ (Sum.elim p.1 p.2 : ι ⊕ κ → A)) = volume :=
    (volume_measurePreserving_sumElim_comp_symm (A := A) (.refl (ι ⊕ κ))).map_eq
  exact h_vol ▸ hl.fromBlocks P hJ hJ'

end TauCeti.HermitianPlace
