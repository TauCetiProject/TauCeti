/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import TauCeti.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.Topology.ContinuousMap.CompactlySupported
import TauCeti.Topology.TietzeExtension

/-!
# The Riesz–Markov–Kakutani theorem for tight functionals on `E →ᵇ ℝ`

On a Tychonoff (`T35Space`) space `E`, a positive linear functional `L : (E →ᵇ ℝ) →ₗ[ℝ] ℝ` that is
tight — meaning that for every `ε > 0` there is a compact set `K ⊆ E` such that `L f ≤ ε` whenever
`0 ≤ f ≤ 1` vanishes on `K` — is represented by integration against a finite, regular, tight
Borel measure `μ` on `E` (`LinearMap.exists_isTightMeasureSet_integral_eq`).

The construction restricts `L` to each compact set `K` via the infimum of `L f` over nonnegative
`f : E →ᵇ ℝ` dominating a given `g : C(K, ℝ)` on `K`, extends it to `C_c(K, ℝ) →ₚ[ℝ] ℝ` via
`CompactlySupportedContinuousMap.toRealPositiveLinear`, applies the compact-space
Riesz–Markov–Kakutani theorem (`MeasureTheory.RealRMK.rieszMeasure`), and takes the monotone limit
along a nested exhaustion `K₀ ⊆ K₁ ⊆ …` given by tightness.

## Main results

* `LinearMap.exists_isTightMeasureSet_integral_eq`: a tight positive linear functional on
  `E →ᵇ ℝ` is integration against a finite, regular, tight Borel measure on `E`.

## References

* A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes*, 2nd ed.,
  Springer, 2023, §1.3, proof of Theorem 1.3.9.
* D. H. Fremlin, *Measure Theory*, Vol. 4, §436.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction CompactlySupported

namespace LinearMap

section CompactUpper

variable {E : Type*} [TopologicalSpace E]

/-- The upper envelope functional on continuous functions on a compact set `K`: the infimum of
`L f` over nonnegative `f : E →ᵇ ℝ` dominating `g` on `K`. -/
private def compactUpper (L : (E →ᵇ ℝ) →ₗ[ℝ] ℝ) (K : Set E) (g : C(K, ℝ)) : ℝ :=
  sInf {r : ℝ | ∃ f : E →ᵇ ℝ, 0 ≤ f ∧ (∀ x : K, g x ≤ f x) ∧ L f = r}

private theorem compactUpper_nonempty (L : (E →ᵇ ℝ) →ₗ[ℝ] ℝ) {K : Set E} (hK : IsCompact K)
    (g : C(K, ℝ)) :
    {r : ℝ | ∃ f : E →ᵇ ℝ, 0 ≤ f ∧ (∀ x : K, g x ≤ f x) ∧ L f = r}.Nonempty := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let C : ℝ := ‖BoundedContinuousFunction.mkOfCompact g‖
  refine ⟨L (BoundedContinuousFunction.const E C), BoundedContinuousFunction.const E C,
    fun _ ↦ norm_nonneg _, fun x ↦ ?_, rfl⟩
  exact (BoundedContinuousFunction.mkOfCompact g).apply_le_norm x

private theorem compactUpper_bddBelow (L : (E →ᵇ ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ f : E →ᵇ ℝ, 0 ≤ f → 0 ≤ L f) (K : Set E) (g : C(K, ℝ)) :
    BddBelow {r : ℝ | ∃ f : E →ᵇ ℝ, 0 ≤ f ∧ (∀ x : K, g x ≤ f x) ∧ L f = r} :=
  ⟨0, by rintro _ ⟨f, hf, -, rfl⟩; exact hpos f hf⟩

private theorem compactUpper_nonneg (L : (E →ᵇ ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ f : E →ᵇ ℝ, 0 ≤ f → 0 ≤ L f) (K : Set E) (g : C(K, ℝ)) :
    0 ≤ compactUpper L K g :=
  Real.sInf_nonneg <| by rintro _ ⟨f, hf, -, rfl⟩; exact hpos f hf

private theorem compactUpper_le (L : (E →ᵇ ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ f : E →ᵇ ℝ, 0 ≤ f → 0 ≤ L f) {K : Set E} {g : C(K, ℝ)} {f : E →ᵇ ℝ}
    (hf : 0 ≤ f) (hgf : ∀ x : K, g x ≤ f x) :
    compactUpper L K g ≤ L f :=
  csInf_le (compactUpper_bddBelow L hpos K g) ⟨f, hf, hgf, rfl⟩

private theorem le_compactUpper (L : (E →ᵇ ℝ) →ₗ[ℝ] ℝ) {K : Set E} (hK : IsCompact K)
    {g : C(K, ℝ)} {c : ℝ} (h : ∀ f : E →ᵇ ℝ, 0 ≤ f → (∀ x : K, g x ≤ f x) → c ≤ L f) :
    c ≤ compactUpper L K g :=
  le_csInf (compactUpper_nonempty L hK g) <| by rintro _ ⟨f, hf, hgf, rfl⟩; exact h f hf hgf

private theorem compactUpper_add [T35Space E] (L : (E →ᵇ ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ f : E →ᵇ ℝ, 0 ≤ f → 0 ≤ L f) {K : Set E} (hK : IsCompact K)
    {g₁ g₂ : C(K, ℝ)} (hg₁ : ∀ x, 0 ≤ g₁ x) (hg₂ : ∀ x, 0 ≤ g₂ x) :
    compactUpper L K (g₁ + g₂) = compactUpper L K g₁ + compactUpper L K g₂ := by
  refine le_antisymm ?_ ?_
  · rw [← sub_le_iff_le_add]
    refine le_compactUpper L hK fun f₁ hf₁ hgf₁ ↦ ?_
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    refine le_compactUpper L hK fun f₂ hf₂ hgf₂ ↦ ?_
    rw [sub_le_iff_le_add', ← map_add]
    exact compactUpper_le L hpos (fun x ↦ add_nonneg (hf₁ x) (hf₂ x))
      fun x ↦ add_le_add (hgf₁ x) (hgf₂ x)
  · refine le_compactUpper L hK fun f hf hgf ↦ ?_
    obtain ⟨g1Ext, hg1Ext_nn, hx⟩ :=
      hK.exists_boundedContinuousFunction_extension_forall_mem g₁ (t := Ici 0) hg₁ nonempty_Ici
    let f₁ : E →ᵇ ℝ := f ⊓ g1Ext
    let f₂ : E →ᵇ ℝ := f - f₁
    have hf₁_nn : 0 ≤ f₁ := fun x ↦ le_min (hf x) (mem_Ici.1 (hg1Ext_nn x))
    have hf₂_nn : 0 ≤ f₂ := fun x ↦ sub_nonneg.2 (min_le_left _ _)
    have hmin (x : K) : f₁ x = g₁ x := by
      simp only [f₁, BoundedContinuousFunction.coe_inf, Pi.inf_apply, hx x]
      exact min_eq_right (le_trans (le_add_of_nonneg_right (hg₂ x)) (hgf x))
    have hgf₁ : ∀ x : K, g₁ x ≤ f₁ x := fun x ↦ (hmin x).ge
    have hgf₂ : ∀ x : K, g₂ x ≤ f₂ x := fun x ↦ by
      have hsum : g₁ x + g₂ x ≤ f x := by simpa only [add_apply] using hgf x
      simp only [f₂, FunLike.coe_sub, Pi.sub_apply, hmin x]
      linarith
    calc compactUpper L K g₁ + compactUpper L K g₂
        ≤ L f₁ + L f₂ := add_le_add (compactUpper_le L hpos hf₁_nn hgf₁)
          (compactUpper_le L hpos hf₂_nn hgf₂)
      _ = L (f₁ + f₂) := (map_add L f₁ f₂).symm
      _ = L f := by congr 1; ext x; simp [f₂]

private theorem compactUpper_smul (L : (E →ᵇ ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ f : E →ᵇ ℝ, 0 ≤ f → 0 ≤ L f) {K : Set E} (hK : IsCompact K)
    {c : ℝ} (hc : 0 ≤ c) (g : C(K, ℝ)) :
    compactUpper L K (c • g) = c * compactUpper L K g := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · rw [zero_smul, zero_mul]
    exact le_antisymm (by simpa using compactUpper_le L hpos (f := 0) le_rfl (fun _ ↦ le_rfl))
      (compactUpper_nonneg L hpos K 0)
  · refine le_antisymm ?_ ?_
    · rw [← inv_mul_le_iff₀ hcpos]
      refine le_compactUpper L hK fun f hf hgf ↦ ?_
      rw [inv_mul_le_iff₀ hcpos, ← smul_eq_mul, ← map_smul]
      exact compactUpper_le L hpos (fun x ↦ mul_nonneg hc (hf x)) fun x ↦
        mul_le_mul_of_nonneg_left (hgf x) hc
    · refine le_compactUpper L hK fun f hf hgf ↦ ?_
      have hle := compactUpper_le L hpos (f := c⁻¹ • f)
        (fun x ↦ mul_nonneg (inv_nonneg.2 hc) (hf x)) fun x ↦ by
          have hx : c * g x ≤ f x := by
            simpa only [smul_apply, smul_eq_mul] using hgf x
          simpa only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] using
            (le_inv_mul_iff₀ hcpos).2 hx
      rw [map_smul, smul_eq_mul] at hle
      exact (le_inv_mul_iff₀ hcpos).1 hle

/-- The `ℝ≥0`-linear upper envelope functional on `C_c(K, ℝ≥0)` induced by `compactUpper L K`. -/
private def compactUpperNNReal [T35Space E] (L : (E →ᵇ ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ f : E →ᵇ ℝ, 0 ≤ f → 0 ≤ L f) {K : Set E} (hK : IsCompact K) :
    C_c(K, ℝ≥0) →ₗ[ℝ≥0] ℝ≥0 where
  toFun g := Real.toNNReal (compactUpper L K g.toReal.toContinuousMap)
  map_add' g₁ g₂ := NNReal.eq <| by
    rw [NNReal.coe_add, Real.coe_toNNReal _ (compactUpper_nonneg L hpos K _),
      Real.coe_toNNReal _ (compactUpper_nonneg L hpos K _),
      Real.coe_toNNReal _ (compactUpper_nonneg L hpos K _),
      CompactlySupportedContinuousMap.toReal_add,
      CompactlySupportedContinuousMap.toContinuousMap_add]
    exact compactUpper_add L hpos hK (fun x ↦ by simp) (fun x ↦ by simp)
  map_smul' c g := NNReal.eq <| by
    rw [RingHom.id_apply, smul_eq_mul, NNReal.coe_mul,
      Real.coe_toNNReal _ (compactUpper_nonneg L hpos K _),
      Real.coe_toNNReal _ (compactUpper_nonneg L hpos K _),
      CompactlySupportedContinuousMap.toReal_smul,
      CompactlySupportedContinuousMap.toContinuousMap_smul, NNReal.smul_def]
    exact compactUpper_smul L hpos hK c.coe_nonneg g.toReal.toContinuousMap

private theorem compactUpperNNReal_apply [T35Space E] (L : (E →ᵇ ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ f : E →ᵇ ℝ, 0 ≤ f → 0 ≤ L f) {K : Set E} (hK : IsCompact K)
    (g : C_c(K, ℝ≥0)) :
    (compactUpperNNReal L hpos hK g : ℝ) = compactUpper L K g.toReal.toContinuousMap :=
  Real.coe_toNNReal _ (compactUpper_nonneg L hpos K _)

/-- The positive linear functional on `C_c(K, ℝ)` induced by `compactUpper L K`, obtained by
extending `compactUpperNNReal` from `C_c(K, ℝ≥0)` via
`CompactlySupportedContinuousMap.toRealPositiveLinear`. -/
private def compactFunctional [T35Space E] (L : (E →ᵇ ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ f : E →ᵇ ℝ, 0 ≤ f → 0 ≤ L f) {K : Set E} (hK : IsCompact K) :
    C_c(K, ℝ) →ₚ[ℝ] ℝ :=
  CompactlySupportedContinuousMap.toRealPositiveLinear (compactUpperNNReal L hpos hK)

/-- Evaluation of `compactFunctional` on a nonnegative compactly supported function recovers
`compactUpper`. -/
private theorem compactFunctional_apply_of_nonneg [T35Space E] (L : (E →ᵇ ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ f : E →ᵇ ℝ, 0 ≤ f → 0 ≤ L f) {K : Set E} (hK : IsCompact K)
    {g : C_c(K, ℝ)} (hg : 0 ≤ g) :
    compactFunctional L hpos hK g = compactUpper L K g.toContinuousMap := by
  rw [compactFunctional, CompactlySupportedContinuousMap.toRealPositiveLinear_apply,
    CompactlySupportedContinuousMap.nnrealPart_neg_eq_zero_of_nonneg hg, map_zero,
    NNReal.coe_zero, sub_zero, compactUpperNNReal_apply,
    CompactlySupportedContinuousMap.toReal_nnrealPart_of_nonneg hg]

/-- The inclusion `K₁ ↪ K₂` from a compact subset as a cocompact map. -/
private def inclusionCocompactMap {K₁ K₂ : Set E} [CompactSpace K₁]
    (h₁₂ : K₁ ⊆ K₂) : CocompactMap K₁ K₂ :=
  ⟨⟨Set.inclusion h₁₂, continuous_inclusion h₁₂⟩, by rw [cocompact_eq_bot]; exact tendsto_bot⟩

private theorem inclusionCocompactMap_apply {K₁ K₂ : Set E} [CompactSpace K₁]
    (h₁₂ : K₁ ⊆ K₂) (x : K₁) : inclusionCocompactMap h₁₂ x = Set.inclusion h₁₂ x :=
  rfl

/-- Monotonicity of `compactFunctional` under inclusion of compact sets. -/
private theorem compactFunctional_comp_inclusion_le [T35Space E]
    (L : (E →ᵇ ℝ) →ₗ[ℝ] ℝ) (hpos : ∀ f : E →ᵇ ℝ, 0 ≤ f → 0 ≤ L f) {K₁ K₂ : Set E}
    [CompactSpace K₁] [CompactSpace K₂] (h₁₂ : K₁ ⊆ K₂) {g : C_c(K₂, ℝ)} (hg : 0 ≤ g) :
    compactFunctional L hpos (isCompact_iff_compactSpace.2 ‹CompactSpace K₁›)
        (g.comp (inclusionCocompactMap h₁₂)) ≤
      compactFunctional L hpos (isCompact_iff_compactSpace.2 ‹CompactSpace K₂›) g := by
  have hcomp (x : K₁) : g.comp (inclusionCocompactMap h₁₂) x = g (Set.inclusion h₁₂ x) := by
    rw [congrFun (g.coe_comp_to_continuous_fun (inclusionCocompactMap h₁₂)) x,
      Function.comp_apply, inclusionCocompactMap_apply]
  rw [compactFunctional_apply_of_nonneg L hpos _ (fun x ↦ by rw [hcomp]; exact hg _),
    compactFunctional_apply_of_nonneg L hpos _ hg]
  exact le_compactUpper L (isCompact_iff_compactSpace.2 ‹CompactSpace K₂›) fun f hf hgf ↦
    compactUpper_le L hpos hf fun x ↦ by
      simpa only [CompactlySupportedContinuousMap.coe_toContinuousMap, hcomp] using
        hgf ⟨x.val, h₁₂ x.property⟩

/-- Lower bound for `compactUpper` on `K` using the tightness of `L` on `K`. -/
private theorem sub_le_compactUpper_of_tight (L : (E →ᵇ ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ f : E →ᵇ ℝ, 0 ≤ f → 0 ≤ L f) {K : Set E} (hK : IsCompact K) {ε : ℝ}
    (hKt : ∀ w : E →ᵇ ℝ, 0 ≤ w → (∀ x, w x ≤ 1) → (∀ x ∈ K, w x = 0) → L w ≤ ε)
    {f : E →ᵇ ℝ} (hf : 0 ≤ f) :
    L f - ε * ‖f‖ ≤
      compactUpper L K (f.toContinuousMap.comp ⟨Subtype.val, continuous_subtypeVal⟩) := by
  refine le_compactUpper L hK fun h hh hfh ↦ ?_
  let w : E →ᵇ ℝ := f - (f ⊓ h)
  have hw_nn : 0 ≤ w := fun x ↦ sub_nonneg.2 (min_le_left _ _)
  have hw_le : ∀ x, w x ≤ ‖f‖ := fun x ↦ by
    have hmin : 0 ≤ min (f x) (h x) := le_min (hf x) (hh x)
    have hf_le : f x ≤ ‖f‖ := f.apply_le_norm x
    simp only [w, FunLike.coe_sub, BoundedContinuousFunction.coe_inf,
      Pi.sub_apply, Pi.inf_apply]
    linarith
  have hw_zero : ∀ x ∈ K, w x = 0 := fun x hx ↦ by
    have hle : f x ≤ h x := hfh ⟨x, hx⟩
    simp only [w, FunLike.coe_sub, BoundedContinuousFunction.coe_inf,
      Pi.sub_apply, Pi.inf_apply, min_eq_left hle, sub_self]
  have hLw : L w ≤ ε * ‖f‖ := by
    rcases eq_or_lt_of_le (norm_nonneg f) with hf0 | hfpos
    · have hw0 : w = 0 := by
        ext x; exact le_antisymm ((hw_le x).trans_eq hf0.symm) (hw_nn x)
      rw [hw0, map_zero, ← hf0, mul_zero]
    · have h1 := hKt (‖f‖⁻¹ • w) (fun x ↦ mul_nonneg (inv_nonneg.2 hfpos.le) (hw_nn x))
        (fun x ↦ by
          simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
          rw [inv_mul_le_iff₀ hfpos, mul_one]
          exact hw_le x)
        (fun x hx ↦ by simp [hw_zero x hx])
      rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ hfpos] at h1
      linarith
  have hLmin : L (f ⊓ h) ≤ L h := (monotone_iff_map_nonneg L).2 hpos inf_le_right
  simp only [w, map_sub] at hLw
  linarith

end CompactUpper

section TightMeasure

variable {E : Type*} [TopologicalSpace E] [T35Space E] [MeasurableSpace E] [BorelSpace E]

/-- Difference decomposition between the representing measures on nested compacts `K₁ ⊆ K₂`. -/
private theorem exists_add_measure_of_subset (L : (E →ᵇ ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ f : E →ᵇ ℝ, 0 ≤ f → 0 ≤ L f) {K₁ K₂ : Set E}
    [CompactSpace K₁] [CompactSpace K₂] (h₁₂ : K₁ ⊆ K₂) :
    ∃ ρ : Measure K₂, ρ.Regular ∧
      RealRMK.rieszMeasure
          (compactFunctional L hpos (isCompact_iff_compactSpace.2 ‹CompactSpace K₂›)) =
        (RealRMK.rieszMeasure
          (compactFunctional L hpos (isCompact_iff_compactSpace.2 ‹CompactSpace K₁›))).map
            (Set.inclusion h₁₂) + ρ := by
  have hK₁ : IsCompact K₁ := isCompact_iff_compactSpace.2 inferInstance
  have hK₂ : IsCompact K₂ := isCompact_iff_compactSpace.2 inferInstance
  let A : C_c(K₂, ℝ) →ₚ[ℝ] ℝ := compactFunctional L hpos hK₂
  let B : C_c(K₁, ℝ) →ₚ[ℝ] ℝ := compactFunctional L hpos hK₁
  let μ₁ := RealRMK.rieszMeasure B
  let μ₂ := RealRMK.rieszMeasure A
  let pull : C_c(K₂, ℝ) →ₗ[ℝ] C_c(K₁, ℝ) :=
    CompactlySupportedContinuousMap.compLinearMap (inclusionCocompactMap h₁₂)
  -- Unfolds `CompactlySupportedContinuousMap.compLinearMap` (no apply lemma in Mathlib).
  have hpull_eq (g : C_c(K₂, ℝ)) : pull g = g.comp (inclusionCocompactMap h₁₂) := rfl
  let Δ_lin : C_c(K₂, ℝ) →ₗ[ℝ] ℝ := A.toLinearMap - B.toLinearMap.comp pull
  have hΔ_lin (g : C_c(K₂, ℝ)) : Δ_lin g = A g - B (pull g) := by
    simp only [Δ_lin, LinearMap.sub_apply, LinearMap.comp_apply, PositiveLinearMap.coe_toLinearMap]
  let Δ : C_c(K₂, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ Δ_lin fun g hg ↦ by
    rw [hΔ_lin, hpull_eq, sub_nonneg]
    exact compactFunctional_comp_inclusion_le L hpos h₁₂ hg
  let ρ := RealRMK.rieszMeasure Δ
  have : IsFiniteMeasure (μ₁.map (Set.inclusion h₁₂)) :=
    Measure.isFiniteMeasure_map μ₁ (Set.inclusion h₁₂)
  have : (μ₁.map (Set.inclusion h₁₂)).InnerRegular :=
    Measure.InnerRegular.map_of_continuous (continuous_inclusion h₁₂)
  have : (μ₁.map (Set.inclusion h₁₂) + ρ).Regular := inferInstance
  refine ⟨ρ, inferInstance, Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_⟩
  have hint₁ : Integrable f (μ₁.map (Set.inclusion h₁₂)) :=
    f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hint₂ : Integrable f ρ :=
    f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  rw [integral_add_measure hint₁ hint₂,
    integral_map (f := fun x : K₂ ↦ f x) (continuous_inclusion h₁₂).aemeasurable
      f.continuous.aestronglyMeasurable]
  have hpull (x : K₁) : pull f x = f (Set.inclusion h₁₂ x) := by
    rw [hpull_eq, congrFun (f.coe_comp_to_continuous_fun (inclusionCocompactMap h₁₂)) x,
      Function.comp_apply, inclusionCocompactMap_apply]
  have h2 : ∫ x, f x ∂μ₂ = A f := RealRMK.integral_rieszMeasure A f
  have h1 : ∫ x, f (Set.inclusion h₁₂ x) ∂μ₁ = B (pull f) := by
    simp_rw [← hpull]
    exact RealRMK.integral_rieszMeasure B (pull f)
  have h3 : ∫ x, f x ∂ρ = Δ f := RealRMK.integral_rieszMeasure Δ f
  -- Unfolds `PositiveLinearMap.mk₀` (no apply lemma in Mathlib).
  have hΔ_apply : Δ f = Δ_lin f := rfl
  rw [h2, h1, h3, hΔ_apply, hΔ_lin]
  ring

/-- Construct telescoping inner-regular finite measures `ν (m + 1) = ν m + ρ m` whose integrals
approximate `L f` from below within `(1 / (m + 1)) * ‖f‖` on every nonnegative `f : E →ᵇ ℝ`. -/
private theorem exists_telescoping_measures (L : (E →ᵇ ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ f : E →ᵇ ℝ, 0 ≤ f → 0 ≤ L f)
    (htight : ∀ ε > 0, ∃ K : Set E, IsCompact K ∧
      ∀ f : E →ᵇ ℝ, 0 ≤ f → (∀ x, f x ≤ 1) → (∀ x ∈ K, f x = 0) → L f ≤ ε) :
    ∃ ν ρ : ℕ → Measure E,
      (∀ m, IsFiniteMeasure (ν m)) ∧
      (∀ m, (ν m).InnerRegular) ∧
      (∀ m, (ρ m).InnerRegular) ∧
      (∀ m, ν (m + 1) = ν m + ρ m) ∧
      (∀ (m : ℕ) (f : E →ᵇ ℝ), 0 ≤ f →
        L f - (1 / (m + 1 : ℝ)) * ‖f‖ ≤ ∫ x, f x ∂(ν m) ∧ ∫ x, f x ∂(ν m) ≤ L f) := by
  choose K₀ hK₀_comp hK₀_tight using fun m : ℕ ↦ htight (1 / (m + 1 : ℝ)) (by positivity)
  let K : ℕ → Set E := Set.accumulate K₀
  have hK_comp (m : ℕ) : IsCompact (K m) := isCompact_accumulate hK₀_comp m
  have (m : ℕ) : CompactSpace (K m) := isCompact_iff_compactSpace.1 (hK_comp m)
  have hK_tight (m : ℕ) : ∀ f : E →ᵇ ℝ, 0 ≤ f → (∀ x, f x ≤ 1) → (∀ x ∈ K m, f x = 0) →
      L f ≤ 1 / (m + 1 : ℝ) := fun f hf hf1 hfK ↦
    hK₀_tight m f hf hf1 fun x hx ↦ hfK x (Set.subset_accumulate (x := m) hx)
  let μK (m : ℕ) : Measure (K m) := RealRMK.rieszMeasure (compactFunctional L hpos (hK_comp m))
  choose ρK hρK_reg hρK_eq using fun m ↦ exists_add_measure_of_subset L hpos
    (Set.monotone_accumulate (s := K₀) (Nat.le_succ m))
  let ν : ℕ → Measure E := fun m ↦ (μK m).map Subtype.val
  let ρ : ℕ → Measure E := fun m ↦ (ρK m).map Subtype.val
  refine ⟨ν, ρ, fun _ ↦ inferInstance,
    fun _ ↦ Measure.InnerRegular.map_of_continuous continuous_subtypeVal,
    fun _ ↦ Measure.InnerRegular.map_of_continuous continuous_subtypeVal,
    fun m ↦ ?_, fun m f hf ↦ ?_⟩
  · dsimp only [ν, ρ, μK]
    rw [hρK_eq m, Measure.map_add _ _ measurable_subtypeVal,
      Measure.map_map (g := (Subtype.val : K (m + 1) → E)) measurable_subtypeVal
        (continuous_inclusion _).measurable,
      show (Subtype.val : K (m + 1) → E) ∘ Set.inclusion (Set.monotone_accumulate (Nat.le_succ m)) =
        (Subtype.val : K m → E) by ext x; simp]
  · let fK : C_c(K m, ℝ) := CompactlySupportedContinuousMap.continuousMapEquiv
      (f.toContinuousMap.comp ⟨Subtype.val, continuous_subtypeVal⟩)
    have hfK_eq : (fun x : K m ↦ f x.val) = fK := by ext x; simp [fK]
    have hν_int : ∫ x, f x ∂(ν m) =
        compactUpper L (K m) (f.toContinuousMap.comp ⟨Subtype.val, continuous_subtypeVal⟩) := by
      rw [integral_map continuous_subtypeVal.aemeasurable f.continuous.aestronglyMeasurable,
        hfK_eq, RealRMK.integral_rieszMeasure,
        compactFunctional_apply_of_nonneg L hpos (hK_comp m)
          (fun x ↦ by rw [← congrFun hfK_eq x]; exact hf x.val),
        show fK.toContinuousMap = f.toContinuousMap.comp ⟨Subtype.val, continuous_subtypeVal⟩ by
          ext x; simp [fK]]
    rw [hν_int]
    exact ⟨sub_le_compactUpper_of_tight L hpos (hK_comp m) (hK_tight m) hf,
      compactUpper_le L hpos hf fun _ ↦ le_rfl⟩

/-- **Riesz–Markov–Kakutani theorem for tight positive linear functionals on `E →ᵇ ℝ`.**
On a Tychonoff (`T35Space`) space `E`, every positive linear functional `L : (E →ᵇ ℝ) →ₗ[ℝ] ℝ`
that is tight — for every `ε > 0`, there is a compact set `K ⊆ E` such that `L f ≤ ε` whenever
`0 ≤ f ≤ 1` vanishes on `K` — is represented by integration against a finite, regular, tight Borel
measure on `E`. -/
theorem exists_isTightMeasureSet_integral_eq (L : (E →ᵇ ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ f : E →ᵇ ℝ, 0 ≤ f → 0 ≤ L f)
    (htight : ∀ ε > 0, ∃ K : Set E, IsCompact K ∧
      ∀ f : E →ᵇ ℝ, 0 ≤ f → (∀ x, f x ≤ 1) → (∀ x ∈ K, f x = 0) → L f ≤ ε) :
    ∃ μ : Measure E, IsFiniteMeasure μ ∧ μ.Regular ∧ IsTightMeasureSet {μ} ∧
      ∀ f : E →ᵇ ℝ, ∫ x, f x ∂μ = L f := by
  obtain ⟨ν, ρ, hν_fin, hν_ir, hρ_ir, hν_step, hν_bounds⟩ :=
    exists_telescoping_measures L hpos htight
  let μ : Measure E := ν 0 + Measure.sum ρ
  have hμ_lintegral (f : E →ᵇ ℝ) (hf : 0 ≤ f) :
      ∫⁻ x, ENNReal.ofReal (f x) ∂μ = ENNReal.ofReal (L f) := by
    have hlow : Tendsto (fun m : ℕ ↦ L f - (1 / (m + 1 : ℝ)) * ‖f‖) atTop (𝓝 (L f)) := by
      simpa [sub_zero, zero_mul] using tendsto_const_nhds.sub
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const ‖f‖)
    have hlim : Tendsto (fun m ↦ ∫ x, f x ∂(ν m)) atTop (𝓝 (L f)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
        (fun m ↦ (hν_bounds m f hf).1) (fun m ↦ (hν_bounds m f hf).2)
    have hlim_l : Tendsto (fun m ↦ ∫⁻ x, ENNReal.ofReal (f x) ∂(ν m)) atTop
        (𝓝 (ENNReal.ofReal (L f))) := by
      have hconv (m : ℕ) : ∫⁻ x, ENNReal.ofReal (f x) ∂(ν m) =
          ENNReal.ofReal (∫ x, f x ∂(ν m)) :=
        (ofReal_integral_eq_lintegral_ofReal (f.integrable (ν m)) (ae_of_all _ hf)).symm
      simp_rw [hconv]
      exact (ENNReal.continuous_ofReal.tendsto _).comp hlim
    exact tendsto_nhds_unique (TauCeti.tendsto_lintegral_of_add_step hν_step _) hlim_l
  have hμ_univ : μ univ = ENNReal.ofReal (L 1) := by
    simpa using hμ_lintegral 1 (fun _ ↦ zero_le_one)
  have hμ_fin : IsFiniteMeasure μ := ⟨by rw [hμ_univ]; exact ENNReal.ofReal_lt_top⟩
  have hμ_int_nonneg (f : E →ᵇ ℝ) (hf : 0 ≤ f) : ∫ x, f x ∂μ = L f :=
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hf) (hpos f hf)).1 <|
      (ofReal_integral_eq_lintegral_ofReal (f.integrable μ) (ae_of_all _ hf)).trans
        (hμ_lintegral f hf)
  refine ⟨μ, hμ_fin, inferInstance, isTightMeasureSet_singleton_of_innerRegular, fun f ↦ ?_⟩
  let c : E →ᵇ ℝ := BoundedContinuousFunction.const E ‖f‖
  have h1 := hμ_int_nonneg (f + c) f.add_norm_nonneg
  have h2 := hμ_int_nonneg c fun _ ↦ norm_nonneg f
  simp only [c, BoundedContinuousFunction.const_apply, integral_const] at h2
  rw [f.integral_add_const ‖f‖, map_add, ← h2] at h1
  linarith

end TightMeasure

end LinearMap
