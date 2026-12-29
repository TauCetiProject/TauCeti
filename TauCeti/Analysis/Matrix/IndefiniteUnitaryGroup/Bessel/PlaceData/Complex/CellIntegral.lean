/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData.FloorForm
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.System
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.TopFloor.Cartan
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Inclusion
import TauCeti.LinearAlgebra.Matrix.GramSize.Basic
import TauCeti.LinearAlgebra.Matrix.GramSize.Head.Basic
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.SplitWeyl
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Bessel
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable

/-!
# The normalized cell integral on the top floor at `ℂ`

Let `G₁` be the unitary group of the split form of `diag(1_κ, -1)` over `ℂ`
(`TauCeti.splitGram ϱ (TauCeti.middleGram (κ := κ) (1 : ℂ))`), let `k₀ ∈ κ`, and let `W : G₁ → ℂ^I`
be a function into a finite-dimensional Hilbert space.

The **normalized cell integral** `Ξ(p)` (`TauCeti.besselNormalizedCellIntegral`) is the normalized
orbital integral `TauCeti.besselNormalizedOrbitalIntegral` of `W` at the top-floor chart
`σ_p = TauCeti.floorChart ϱ k₀ ϱ (p ϱ)`. Its Gram matrix `(p, q) ↦ ⟪Ξ(p), Ξ(q)⟫` supplies the top
form `J_{ϱ+1}` of the local bounds `TauCeti.HasLocalBounds` at `ℂ`.

This file proves the three properties of the top floor needed to assemble `TauCeti.HasLocalBounds`
at `ℂ`:

* `TauCeti.continuous_besselNormalizedCellIntegral`: when `W` is continuous and vanishes off the
  translates by `besselU` of a bounded ball, `Ξ(p)` is continuous in `p : ℕ → ℂˣ`.
* `TauCeti.inner_besselNormalizedCellIntegral_eq_of_last_entry`: when `W` is strongly measurable,
  bounded, transforms by a unitary representation of `U(κ)` under `splitInclusion ϱ 1`, and
  vanishes off the translates by `besselU` of a bounded ball, the Gram form `⟪Ξ(p), Ξ(q)⟫` agrees
  with the inner product of the normalized orbital integrals at any `σ ∈ H_ϱ` with
  `h(z, σ z) = p ϱ = q ϱ`.
* `TauCeti.PlaceData.partialCorrelationProduct_top_eq`: for any place datum at `ℂ` whose measure
  `μ_H` is the pushforward of a probability measure on `U(κ)` under `splitInclusion ϱ 1`, the
  partial correlation product above the top floor `ϱ` reduces to
  `⟪W y, W (y x)⟫ * ⟪W (σ⁻¹ w_q⁻¹ (y x)), W (σ⁻¹ w_p⁻¹ y)⟫`.

## Main definitions

* `TauCeti.besselNormalizedCellIntegral ϱ k₀ μ W p`: the normalized cell integral `Ξ(p)`.

## Main results

* `TauCeti.continuous_besselNormalizedCellIntegral`: continuity of `Ξ`.
* `TauCeti.inner_besselNormalizedCellIntegral_eq_of_last_entry`: independence of `⟪Ξ(p), Ξ(q)⟫`
  from the top-floor representative `σ ∈ H_ϱ` with `h(z, σ z) = p ϱ = q ϱ`.
* `TauCeti.PlaceData.partialCorrelationProduct_top_eq`: formula for the partial correlation product
  at floor `ϱ + 1`.

## Attribution

Adapted from leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean), file
`src/New/Spanning/Frames/RealBandLimits.lean`, declarations `New.Floors.normalizedCellIntegral`,
`New.Floors.IsCutBessel.continuous_normalizedCellIntegral`,
`New.Floors.IsCutBessel.inner_normalizedCellIntegral_eq_of_last_entry` and
`New.Floors.IsCutBessel.partialCorrelationProduct_top_eq`. There the results are stated for a cut
Bessel function carrying full numerical hypotheses; here they are stated with the minimal
measurability, cut, and `U(κ)`-equivariance assumptions each proof uses.
-/

public section

open Matrix MeasureTheory Finset Filter Topology ComplexConjugate
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {I : Type*} [Fintype I]

/-- The split form with middle block `diag(1_κ, -1)` over `ℂ`. -/
local notation "J" => splitGram ϱ (middleGram (κ := κ) (1 : ℂ))

/-! ### The normalized cell integral -/

section CellIntegral

variable (ϱ) in
/-- The **normalized cell integral** `Ξ(p)`: the normalized orbital integral of `W` at the
top-floor chart `floorChart ϱ k₀ ϱ (p ϱ)`. -/
noncomputable def besselNormalizedCellIntegral [MeasurableSpace (unitaryGroupOf J)]
    (k₀ : κ) (μ : Measure (unitaryGroupOf J))
    (W : unitaryGroupOf J → EuclideanSpace ℂ I) (p : ℕ → ℂˣ) : EuclideanSpace ℂ (I × I) :=
  besselNormalizedOrbitalIntegral ϱ 1 μ W (floorChart ϱ k₀ ϱ (p ϱ)) p

/-- The defining formula of `TauCeti.besselNormalizedCellIntegral`. -/
theorem besselNormalizedCellIntegral_def [MeasurableSpace (unitaryGroupOf J)]
    (k₀ : κ) (μ : Measure (unitaryGroupOf J))
    (W : unitaryGroupOf J → EuclideanSpace ℂ I) (p : ℕ → ℂˣ) :
    besselNormalizedCellIntegral ϱ k₀ μ W p =
      besselNormalizedOrbitalIntegral ϱ 1 μ W (floorChart ϱ k₀ ϱ (p ϱ)) p :=
  (rfl)

/-! ### Norm-based `GramSize` and compact support of orbital integrands -/

/-- The `GramSize` on `J` of scale `L`: entries have size `j` when their norm is at most `L ^ j`. -/
private noncomputable def complexNormSize (L : ℝ)
    (hL : (Fintype.card (BesselIndex ϱ κ) : ℝ) + 1 ≤ L) : GramSize J :=
  have h_gram (a b : BesselIndex ϱ κ) : ‖J a b‖ ≤ L :=
    (entry_norm_bound_of_unitary splitGram_middleGram_one_mem_unitary a b).trans
      ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hL)
  .ofNorm L hL h_gram (by rwa [inv_splitGram_middleGram_one])

private theorem mem_matsOfSize_complexNormSize {L : ℝ}
    {hL : (Fintype.card (BesselIndex ϱ κ) : ℝ) + 1 ≤ L} {j : ℕ} {M : Matrix (BesselIndex ϱ κ)
      (BesselIndex ϱ κ) ℂ} :
    M ∈ (complexNormSize L hL).matsOfSize j ↔ ∀ a b, ‖M a b‖ ≤ L ^ j := by
  simp [GramSize.mem_matsOfSize, complexNormSize, GramSize.mem_ofNorm_ofSize]

private theorem isCompact_setOf_mem_matsOfSize_complexNormSize {L : ℝ}
    {hL : (Fintype.card (BesselIndex ϱ κ) : ℝ) + 1 ≤ L} (j : ℕ) :
    IsCompact {y : unitaryGroupOf J |
      ((y : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) ∈
        (complexNormSize L hL).matsOfSize j} := by
  have h_emb := unitaryGroupOf.isClosedEmbedding_val
    (isUnit_splitGram ϱ (isUnit_middleGram (κ := κ) (isUnit_one (M := ℂ))))
  refine h_emb.isCompact_preimage ?_
  have h_eq : ((complexNormSize L hL).matsOfSize j :
      Set (Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)) =
      Set.pi Set.univ fun _ : BesselIndex ϱ κ ↦
        Set.pi Set.univ fun _ : BesselIndex ϱ κ ↦ Metric.closedBall (0 : ℂ) (L ^ j) := by
    ext M
    rw [mem_matsOfSize_complexNormSize]
    exact ⟨fun h a _ b _ ↦ by simpa using h a b, fun h a b ↦ by simpa using h a trivial b trivial⟩
  rw [h_eq]
  exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 _

omit [DecidableEq κ] in
/-- Given a radius `ρ` and a list `p`, there is a scale `L ≥ max ρ (#(BesselIndex ϱ κ) + 1)`
strictly exceeding the inverse norms of the first `ϱ` partial products of `p`. -/
private theorem exists_scale_lt_isHead (ρ : ℝ) (p : ℕ → ℂˣ) :
    ∃ L : ℝ, ρ ≤ L ∧ (Fintype.card (BesselIndex ϱ κ) : ℝ) + 1 ≤ L ∧
      ∀ l ≤ ϱ, ‖(((∏ a ∈ range l, p a)⁻¹ : ℂˣ) : ℂ)‖ < L := by
  let M : ℝ := (range (ϱ + 1)).sup' nonempty_range_add_one
    fun l ↦ ‖(((∏ a ∈ range l, p a)⁻¹ : ℂˣ) : ℂ)‖
  let L : ℝ := max (max ρ ((Fintype.card (BesselIndex ϱ κ) : ℝ) + 1)) (M + 1)
  refine ⟨L, le_max_of_le_left (le_max_left _ _), le_max_of_le_left (le_max_right _ _),
    fun l hl ↦ ?_⟩
  have hle : ‖(((∏ a ∈ range l, p a)⁻¹ : ℂˣ) : ℂ)‖ ≤ M :=
    le_sup' (f := fun l ↦ ‖(((∏ a ∈ range l, p a)⁻¹ : ℂˣ) : ℂ)‖)
      (mem_range.2 (Nat.lt_succ_of_le hl))
  exact lt_of_lt_of_le (by linarith) (le_max_right _ _)

omit [Fintype I] in
/-- If `W` vanishes off `besselU`-translates of the operator-norm ball of radius `ρ ≤ L`, `c` is a
head of length `ϱ` for `complexNormSize L hL`, and `σ ∈ H_ϱ`, then every `y` where both `W y` and
`W ((w_c σ)⁻¹ y)` are nonzero has entries of size `60 (ϱ + 1)²`. -/
private theorem mem_matsOfSize_of_ne_zero_of_isHead {L ρ : ℝ}
    {hL : (Fintype.card (BesselIndex ϱ κ) : ℝ) + 1 ≤ L} (hρ : ρ ≤ L)
    {W : unitaryGroupOf J → EuclideanSpace ℂ I}
    (hcut : ∀ y, W y ≠ 0 → ∃ u ∈ besselU ϱ (middleGram 1),
      ‖(((u * y : unitaryGroupOf J) : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)‖ ≤ ρ)
    {c : ℕ → ℂˣ} (hc : (complexNormSize L hL).IsHead ϱ c)
    {σ : unitaryGroupOf J} (hσ : σ ∈ floorFixingSubgroup ϱ (middleGram 1) ϱ)
    {y : unitaryGroupOf J} (hy : W y ≠ 0)
    (hy' : W ((splitWeylElement ϱ (fun a : Fin ϱ ↦ c a) (middleGram 1) * σ)⁻¹ * y) ≠ 0) :
    ((y : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) ∈
      (complexNormSize L hL).matsOfSize (60 * (ϱ + 1) ^ 2) := by
  obtain ⟨u, hu, hu_norm⟩ := hcut y hy
  obtain ⟨u', hu', hu'_norm⟩ := hcut _ hy'
  have h_box (g : unitaryGroupOf J)
      (hg : ‖((g : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)‖ ≤ ρ) :
      ((g : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) ∈
        (complexNormSize L hL).matsOfSize 1 := by
    rw [mem_matsOfSize_complexNormSize, pow_one]
    exact fun a b ↦ (norm_apply_le_l2_opNorm _ a b).trans (hg.trans hρ)
  have hη : u' * σ⁻¹ ∈ partialUnitriangularSubgroup ϱ (middleGram 1) ϱ :=
    mul_mem (besselU_le_partialUnitriangularSubgroup ϱ hu')
      (floorFixingSubgroup_le_partialUnitriangularSubgroup ϱ (inv_mem hσ))
  refine (hc.mem_matsOfSize_of_splitWeylElement (complexNormSize L hL)
    (isHermitian_middleGram (star_one ℂ)) (isUnit_middleGram isUnit_one) le_rfl hη ?_
    ((unipotentBelow_eq_besselU le_rfl).ge hu) (h_box _ hu_norm)).1
  have h := h_box _ hu'_norm
  rwa [_root_.mul_inv_rev, ← mul_assoc, ← mul_assoc] at h

/-- Continuity of `c ↦ splitWeylElement ϱ (fun a : Fin ϱ ↦ c a) (middleGram 1)`. -/
private theorem continuous_splitWeylElement_complex :
    Continuous fun c : ℕ → ℂˣ ↦
      splitWeylElement ϱ (fun a : Fin ϱ ↦ c a) (middleGram (κ := κ) (1 : ℂ)) := by
  have hind := unitaryGroupOf.isInducing_val
    (isUnit_splitGram ϱ (isUnit_middleGram (κ := κ) (isUnit_one (M := ℂ))))
  rw [hind.continuous_iff]
  simp only [Function.comp_def, coe_splitWeylElement]
  refine continuous_matrix fun i j ↦ ?_
  rcases i with a | m | a <;> rcases j with b | n | b <;>
    simp only [splitWeylMatrix_inl_inl, splitWeylMatrix_inl_middle, splitWeylMatrix_inl_eStar,
      splitWeylMatrix_middle_inl, splitWeylMatrix_middle_middle, splitWeylMatrix_middle_eStar,
      splitWeylMatrix_eStar_inl, splitWeylMatrix_eStar_middle, splitWeylMatrix_eStar_eStar,
      Fin.is_lt, ↓reduceIte, diagonal_apply] <;>
    first | exact continuous_const | split_ifs <;> fun_prop (disch := simp)

/-! ### Continuity of the normalized cell integral -/

omit [Fintype I] in
/-- On the set of heads of length `ϱ` for `complexNormSize L hL`, the orbital integral at
`w_c * floorChart ϱ k₀ ϱ (c ϱ)` is continuous in `c`. -/
private theorem continuousOn_besselOrbitalIntegral_floorChart [MeasurableSpace (unitaryGroupOf J)]
    [OpensMeasurableSpace (unitaryGroupOf J)]
    (k₀ : κ) {μ : Measure (unitaryGroupOf J)} [IsFiniteMeasureOnCompacts μ]
    {W : unitaryGroupOf J → EuclideanSpace ℂ I} (hW : Continuous W) {L ρ : ℝ}
    {hL : (Fintype.card (BesselIndex ϱ κ) : ℝ) + 1 ≤ L} (hρ : ρ ≤ L)
    (hcut : ∀ y, W y ≠ 0 → ∃ u ∈ besselU ϱ (middleGram 1),
      ‖(((u * y : unitaryGroupOf J) : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)‖ ≤ ρ) :
    ContinuousOn (fun c : ℕ → ℂˣ ↦
      besselOrbitalIntegral μ W
        (splitWeylElement ϱ (fun a : Fin ϱ ↦ c a) (middleGram 1) * floorChart ϱ k₀ ϱ (c ϱ)))
      {c | (complexNormSize L hL).IsHead ϱ c} := by
  let S := complexNormSize (ϱ := ϱ) (κ := κ) L hL
  have hchart_cont : Continuous fun c : ℕ → ℂˣ ↦ floorChart ϱ k₀ ϱ (c ϱ) :=
    (continuousOn_floorChart ϱ k₀ ϱ).comp_continuous
      (Units.continuous_val.comp (continuous_apply ϱ)) fun c ↦ (c ϱ).ne_zero
  let K : Set (unitaryGroupOf J) := {y |
    ((y : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) ∈
      S.matsOfSize (60 * (ϱ + 1) ^ 2)}
  have hK : IsCompact K := isCompact_setOf_mem_matsOfSize_complexNormSize (60 * (ϱ + 1) ^ 2)
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i ↦ ?_)
  let F : (ℕ → ℂˣ) → unitaryGroupOf J → ℂ := fun c y ↦
    W y i.1 * conj (W ((splitWeylElement ϱ (fun a : Fin ϱ ↦ c a) (middleGram 1) *
      floorChart ϱ k₀ ϱ (c ϱ))⁻¹ * y) i.2)
  have h_int_cont : Continuous (Function.uncurry F) := by
    have h1 : Continuous fun q : (ℕ → ℂˣ) × unitaryGroupOf J ↦ W q.2 i.1 :=
      (PiLp.continuous_apply 2 _ i.1).comp (hW.comp continuous_snd)
    have h2 : Continuous fun q : (ℕ → ℂˣ) × unitaryGroupOf J ↦
        (splitWeylElement ϱ (fun a : Fin ϱ ↦ q.1 a) (middleGram 1) *
          floorChart ϱ k₀ ϱ (q.1 ϱ))⁻¹ * q.2 :=
      ((continuous_splitWeylElement_complex.comp continuous_fst).mul
        (hchart_cont.comp continuous_fst)).inv.mul continuous_snd
    exact h1.mul (Complex.continuous_conj.comp
      ((PiLp.continuous_apply 2 _ i.2).comp (hW.comp h2)))
  have h_fn : (fun c : ℕ → ℂˣ ↦
      (besselOrbitalIntegral μ W
        (splitWeylElement ϱ (fun a : Fin ϱ ↦ c a) (middleGram 1) *
          floorChart ϱ k₀ ϱ (c ϱ))).ofLp i) = fun c ↦ ∫ y, F c y ∂μ :=
    funext fun c ↦ besselOrbitalIntegral_apply μ W _ i
  rw [h_fn]
  refine continuousOn_integral_of_compact_support (μ := μ) (f := F) hK h_int_cont.continuousOn
    fun c y hc hy ↦ ?_
  have h_zero : W y = 0 ∨
      W ((splitWeylElement ϱ (fun a : Fin ϱ ↦ c a) (middleGram 1) *
        floorChart ϱ k₀ ϱ (c ϱ))⁻¹ * y) = 0 := by
    by_contra! hne
    exact hy (mem_matsOfSize_of_ne_zero_of_isHead hρ hcut hc
      (floorChart_mem_floorFixingSubgroup k₀ ϱ (c ϱ)) hne.1 hne.2)
  rcases h_zero with h | h <;> simp only [F, h, PiLp.zero_apply, map_zero, zero_mul, mul_zero]

/-- **Continuity of the normalized cell integral.** If `W` is continuous and vanishes off the
`besselU`-translates of the operator-norm ball of radius `ρ`, and `μ` is finite on compact sets,
then `p ↦ besselNormalizedCellIntegral ϱ k₀ μ W p` is continuous on `ℕ → ℂˣ`. -/
theorem continuous_besselNormalizedCellIntegral [MeasurableSpace (unitaryGroupOf J)]
    [OpensMeasurableSpace (unitaryGroupOf J)]
    (k₀ : κ) {μ : Measure (unitaryGroupOf J)} [IsFiniteMeasureOnCompacts μ]
    {W : unitaryGroupOf J → EuclideanSpace ℂ I} (hW : Continuous W) {ρ : ℝ}
    (hcut : ∀ y, W y ≠ 0 → ∃ u ∈ besselU ϱ (middleGram 1),
      ‖(((u * y : unitaryGroupOf J) : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)‖ ≤ ρ) :
    Continuous (besselNormalizedCellIntegral ϱ k₀ μ W) := by
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  obtain ⟨L, hρ, hL, hp⟩ := exists_scale_lt_isHead (ϱ := ϱ) (κ := κ) ρ p
  let S := complexNormSize (ϱ := ϱ) (κ := κ) L hL
  have hheads : {c : ℕ → ℂˣ | S.IsHead ϱ c} ∈ 𝓝 p := by
    have h_ev : ∀ᶠ c in 𝓝 p, ∀ l ≤ ϱ, ‖(((∏ a ∈ range l, c a)⁻¹ : ℂˣ) : ℂ)‖ ≤ L := by
      refine (Set.finite_Iic ϱ).eventually_all.2 fun l hl ↦ ?_
      have hc : Continuous fun c : ℕ → ℂˣ ↦ ‖(((∏ a ∈ range l, c a)⁻¹ : ℂˣ) : ℂ)‖ := by fun_prop
      exact hc.continuousAt.eventually_le_const (hp l hl)
    exact h_ev.mono fun c hc ↦ GramSize.isHead_iff.2 fun l hl ↦ by
      simpa [S, complexNormSize, GramSize.mem_ofNorm_ofSize, pow_one] using hc l hl
  have hJ_cont := continuousOn_besselOrbitalIntegral_floorChart (μ := μ) (hL := hL) k₀ hW hρ hcut
  have hscalar_cont : Continuous fun c : ℕ → ℂˣ ↦
      √(besselOpenCellConstant ϱ (Fintype.card κ)) *
        √(‖(c ϱ : ℂ)‖ ^ 2 - 1) ^ (Fintype.card κ - 1) / Fintype.card I *
        ∏ a ∈ range ϱ, ‖(c a : ℂ)‖ ^ (Fintype.card κ + 1 + 2 * (ϱ - (a + 1))) := by
    fun_prop
  have h_eq : besselNormalizedCellIntegral ϱ k₀ μ W = fun c ↦
      (√(besselOpenCellConstant ϱ (Fintype.card κ)) *
          √(‖(c ϱ : ℂ)‖ ^ 2 - 1) ^ (Fintype.card κ - 1) / Fintype.card I *
          ∏ a ∈ range ϱ, ‖(c a : ℂ)‖ ^ (Fintype.card κ + 1 + 2 * (ϱ - (a + 1)))) •
        besselOrbitalIntegral μ W
          (splitWeylElement ϱ (fun a : Fin ϱ ↦ c a) (middleGram 1) * floorChart ϱ k₀ ϱ (c ϱ)) :=
    funext fun c ↦ by rw [besselNormalizedCellIntegral_def, besselNormalizedOrbitalIntegral_def]
  rw [h_eq]
  exact hscalar_cont.continuousAt.smul (hJ_cont.continuousAt hheads)

/-! ### Independence of the top-floor representative -/

/-- Left action of a linear isometry `A` on the first coordinate of `EuclideanSpace ℂ (I × I)`. -/
private noncomputable def tensorLeftIsometry (A : EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ I) :
    EuclideanSpace ℂ (I × I) →ₗᵢ[ℂ] EuclideanSpace ℂ (I × I) where
  toFun u := WithLp.toLp 2 fun x ↦ A (WithLp.toLp 2 fun i ↦ u (i, x.2)) x.1
  map_add' u v := by
    ext ⟨i, j⟩
    have h : (WithLp.toLp 2 fun i' ↦ (u + v) (i', j)) =
        (WithLp.toLp 2 fun i' ↦ u (i', j)) + (WithLp.toLp 2 fun i' ↦ v (i', j)) := rfl
    simp only [PiLp.add_apply]
    simpa only [WithLp.ofLp_toLp, map_add, PiLp.add_apply] using congrArg (fun w ↦ (A w).ofLp i) h
  map_smul' c u := by
    ext ⟨i, j⟩
    have h : (WithLp.toLp 2 fun i' ↦ (c • u) (i', j)) =
        c • (WithLp.toLp 2 fun i' ↦ u (i', j)) := rfl
    simp only [RingHom.id_apply, PiLp.smul_apply]
    simpa only [WithLp.ofLp_toLp, map_smul, PiLp.smul_apply] using
      congrArg (fun w ↦ (A w).ofLp i) h
  norm_map' u := by
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.1 ?_
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h := congrArg (· ^ 2) (A.norm_map (WithLp.toLp 2 fun i ↦ u (i, j)))
    simpa only [EuclideanSpace.norm_sq_eq, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
      using h

/-- Conjugate-linear-induced `ℂ`-linear action of a linear isometry `B` on the second coordinate of
`EuclideanSpace ℂ (I × I)`. -/
private noncomputable def tensorRightConjIsometry
    (B : EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ I) :
    EuclideanSpace ℂ (I × I) →ₗᵢ[ℂ] EuclideanSpace ℂ (I × I) where
  toFun u := WithLp.toLp 2 fun x ↦ conj (B (WithLp.toLp 2 fun j ↦ conj (u (x.1, j))) x.2)
  map_add' u v := by
    ext ⟨i, j⟩
    have h : (WithLp.toLp 2 fun j' ↦ conj ((u + v) (i, j'))) =
        (WithLp.toLp 2 fun j' ↦ conj (u (i, j'))) + (WithLp.toLp 2 fun j' ↦ conj (v (i, j'))) := by
      ext j'; simp
    simp only [PiLp.add_apply]
    simpa only [WithLp.ofLp_toLp, map_add, PiLp.add_apply] using
      congrArg (fun w ↦ conj ((B w).ofLp j)) h
  map_smul' c u := by
    ext ⟨i, j⟩
    have h : (WithLp.toLp 2 fun j' ↦ conj ((c • u) (i, j'))) =
        conj c • (WithLp.toLp 2 fun j' ↦ conj (u (i, j'))) := by
      ext j'; simp
    simp only [RingHom.id_apply, PiLp.smul_apply]
    simpa only [WithLp.ofLp_toLp, map_smul, PiLp.smul_apply, smul_eq_mul, map_mul,
      Complex.conj_conj] using congrArg (fun w ↦ conj ((B w).ofLp j)) h
  norm_map' u := by
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.1 ?_
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h := congrArg (· ^ 2) (B.norm_map (WithLp.toLp 2 fun j ↦ conj (u (i, j))))
    simpa only [EuclideanSpace.norm_sq_eq, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
      RCLike.norm_conj] using h

/-- Integrability of the tensor integrand of `besselOrbitalIntegral μ W (w_p * τ)` when `W` is
strongly measurable, bounded, and vanishes off `besselU`-translates of a bounded ball. -/
private theorem integrable_besselOrbitalIntegrand [MeasurableSpace (unitaryGroupOf J)]
    [BorelSpace (unitaryGroupOf J)]
    {μ : Measure (unitaryGroupOf J)} [IsFiniteMeasureOnCompacts μ]
    {W : unitaryGroupOf J → EuclideanSpace ℂ I}
    (hW_meas : StronglyMeasurable W) (hW_bdd : ∃ C, ∀ y, ‖W y‖ ≤ C)
    {ρ : ℝ} (hcut : ∀ y, W y ≠ 0 → ∃ u ∈ besselU ϱ (middleGram 1),
      ‖(((u * y : unitaryGroupOf J) : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)‖ ≤ ρ)
    {τ : unitaryGroupOf J} (hτ : τ ∈ floorFixingSubgroup ϱ (middleGram 1) ϱ) (p : ℕ → ℂˣ) :
    Integrable (fun y : unitaryGroupOf J ↦ WithLp.toLp (p := 2) fun x : I × I ↦
      W y x.1 * conj (W ((splitWeylElement ϱ (fun a : Fin ϱ ↦ p a) (middleGram 1) * τ)⁻¹ * y) x.2))
      μ := by
  obtain ⟨L, hρ, hL, hp⟩ := exists_scale_lt_isHead (ϱ := ϱ) (κ := κ) ρ p
  let S := complexNormSize (ϱ := ϱ) (κ := κ) L hL
  have hp_head : S.IsHead ϱ p := GramSize.isHead_iff.2 fun l hl ↦ by
    simpa [S, complexNormSize, GramSize.mem_ofNorm_ofSize, pow_one] using (hp l hl).le
  let K : Set (unitaryGroupOf J) := {y |
    ((y : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) ∈
      S.matsOfSize (60 * (ϱ + 1) ^ 2)}
  have hK : IsCompact K := isCompact_setOf_mem_matsOfSize_complexNormSize (60 * (ϱ + 1) ^ 2)
  obtain ⟨C, hC⟩ := hW_bdd
  refine Integrable.of_eval_piLp fun x ↦ ?_
  have hmeas : StronglyMeasurable fun y : unitaryGroupOf J ↦
      W y x.1 * conj (W ((splitWeylElement ϱ (fun a : Fin ϱ ↦ p a) (middleGram 1) * τ)⁻¹ * y)
        x.2) :=
    ((PiLp.continuous_apply 2 _ x.1).comp_stronglyMeasurable hW_meas).mul
      (Complex.continuous_conj.comp_stronglyMeasurable
        ((PiLp.continuous_apply 2 _ x.2).comp_stronglyMeasurable
          (hW_meas.comp_measurable (measurable_const_mul _))))
  have hsupp : Function.support (fun y : unitaryGroupOf J ↦
      W y x.1 * conj (W ((splitWeylElement ϱ (fun a : Fin ϱ ↦ p a) (middleGram 1) * τ)⁻¹ * y)
        x.2)) ⊆ K := fun y hy ↦ by
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hy
    exact mem_matsOfSize_of_ne_zero_of_isHead hρ hcut hp_head hτ
      (fun h0 ↦ h1 (by rw [h0, PiLp.zero_apply]))
      (fun h0 ↦ h2 (by rw [h0, PiLp.zero_apply, map_zero]))
  refine (integrableOn_iff_integrable_of_support_subset hsupp).1
    (Measure.integrableOn_of_bounded hK.measure_lt_top.ne hmeas.aestronglyMeasurable (M := C * C)
      (.of_forall fun y ↦ ?_))
  rw [norm_mul, RCLike.norm_conj]
  exact mul_le_mul ((PiLp.norm_apply_le _ _).trans (hC _))
    ((PiLp.norm_apply_le _ _).trans (hC _)) (norm_nonneg _) ((norm_nonneg _).trans (hC y))

/-- Multiplying the top-floor element `τ ∈ H_ϱ` on the left by `ι(k)` and on the right by `ι(k')`
applies the unitary operator `tensorLeftIsometry (π k) ∘ tensorRightConjIsometry (π k'⁻¹)` to the
orbital integral `besselOrbitalIntegral μ W (w_p * τ)`. -/
private theorem besselOrbitalIntegral_mul_splitInclusion [MeasurableSpace (unitaryGroupOf J)]
    [BorelSpace (unitaryGroupOf J)]
    {μ : Measure (unitaryGroupOf J)} [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    {π : unitaryGroup κ ℂ →* (EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ I)}
    {W : unitaryGroupOf J → EuclideanSpace ℂ I}
    (hW_meas : StronglyMeasurable W) (hW_bdd : ∃ C, ∀ y, ‖W y‖ ≤ C)
    (hW_unitary : ∀ h y, W (splitInclusion ϱ 1 h * y) = π h (W y))
    {ρ : ℝ} (hcut : ∀ y, W y ≠ 0 → ∃ u ∈ besselU ϱ (middleGram 1),
      ‖(((u * y : unitaryGroupOf J) : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)‖ ≤ ρ)
    (k k' : unitaryGroup κ ℂ) {τ : unitaryGroupOf J}
    (hτ : τ ∈ floorFixingSubgroup ϱ (middleGram 1) ϱ) (p : ℕ → ℂˣ) :
    besselOrbitalIntegral μ W
        (splitWeylElement ϱ (fun a : Fin ϱ ↦ p a) (middleGram 1) *
          (splitInclusion ϱ 1 k * τ * splitInclusion ϱ 1 k')) =
      tensorLeftIsometry (π k) (tensorRightConjIsometry (π k'⁻¹)
        (besselOrbitalIntegral μ W
          (splitWeylElement ϱ (fun a : Fin ϱ ↦ p a) (middleGram 1) * τ))) := by
  let wp := splitWeylElement ϱ (fun a : Fin ϱ ↦ p a) (middleGram (κ := κ) (1 : ℂ))
  let f (y : unitaryGroupOf J) : EuclideanSpace ℂ (I × I) :=
    WithLp.toLp 2 fun x ↦ W y x.1 * conj (W ((wp * τ)⁻¹ * y) x.2)
  have hf_int : Integrable f μ := integrable_besselOrbitalIntegrand hW_meas hW_bdd hcut hτ p
  have hJ_eq : besselOrbitalIntegral μ W (wp * τ) = ∫ y, f y ∂μ := by
    ext x
    rw [besselOrbitalIntegral_apply, eval_integral_piLp fun x' ↦ hf_int.eval_piLp x']
  have hk_comm : wp * splitInclusion ϱ 1 k = splitInclusion ϱ 1 k * wp :=
    (commute_splitWeylElement (fun a : Fin ϱ ↦ p a)
      (floorFixingSubgroup_antitone ϱ.le_succ (splitInclusion_mem_floorFixingSubgroup 1 k))).eq
  have h_trans (y : unitaryGroupOf J) :
      (wp * (splitInclusion ϱ 1 k * τ * splitInclusion ϱ 1 k'))⁻¹ * (splitInclusion ϱ 1 k * y) =
        splitInclusion ϱ 1 k'⁻¹ * ((wp * τ)⁻¹ * y) := by
    rw [← mul_assoc wp, ← mul_assoc wp, hk_comm, mul_assoc (splitInclusion ϱ 1 k),
      mul_assoc (splitInclusion ϱ 1 k), _root_.mul_inv_rev, _root_.mul_inv_rev, map_inv]
    group
  let T : EuclideanSpace ℂ (I × I) →L[ℂ] EuclideanSpace ℂ (I × I) :=
    (tensorLeftIsometry (π k)).toContinuousLinearMap.comp
      (tensorRightConjIsometry (π k'⁻¹)).toContinuousLinearMap
  have hTf (y : unitaryGroupOf J) (x : I × I) :
      T (f y) x = (π k (W y)) x.1 * conj ((π k'⁻¹ (W ((wp * τ)⁻¹ * y))) x.2) := by
    have h1 : (WithLp.toLp 2 fun i ↦
        (tensorRightConjIsometry (π k'⁻¹) (f y)) (i, x.2)) =
        conj ((π k'⁻¹ (W ((wp * τ)⁻¹ * y))) x.2) • W y := by
      ext i
      have h2 : (WithLp.toLp 2 fun j ↦ conj (f y (i, j))) =
          conj (W y i) • W ((wp * τ)⁻¹ * y) := by
        ext j; simp [f]
      simpa only [WithLp.ofLp_toLp, tensorRightConjIsometry, LinearIsometry.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk, map_smul, PiLp.smul_apply, smul_eq_mul, map_mul,
        Complex.conj_conj, mul_comm] using congrArg (fun w ↦ conj ((π k'⁻¹ w).ofLp x.2)) h2
    simpa only [T, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      tensorLeftIsometry, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
      map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm] using
      congrArg (fun w ↦ (π k w).ofLp x.1) h1
  have hT_int : tensorLeftIsometry (π k) (tensorRightConjIsometry (π k'⁻¹) (∫ y, f y ∂μ)) =
      ∫ y, T (f y) ∂μ :=
    (T.integral_comp_comm hf_int).symm
  rw [hJ_eq, hT_int]
  ext x
  rw [besselOrbitalIntegral_apply, ← integral_mul_left_eq_self _ (splitInclusion ϱ 1 k),
    eval_integral_piLp fun x' ↦ (T.integrable_comp hf_int).eval_piLp x']
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [show splitWeylElement ϱ (fun a : Fin ϱ ↦ p a) (middleGram (κ := κ) (1 : ℂ)) = wp from rfl,
    h_trans y, hW_unitary k y, hW_unitary k'⁻¹ _, ← hTf y x]

/-- **Independence of the top-floor representative.** Let `σ ∈ H_ϱ` have
`h(z, σ z) = p ϱ` and let `q ϱ = p ϱ`. Under `U(κ)`-equivariance, boundedness, strong
measurability, and compact support modulo `besselU`, the Gram form of the normalized cell integral
`besselNormalizedCellIntegral` at `(p, q)` equals the inner product of the normalized orbital
integrals at `σ`. -/
theorem inner_besselNormalizedCellIntegral_eq_of_last_entry [MeasurableSpace (unitaryGroupOf J)]
    [BorelSpace (unitaryGroupOf J)]
    (k₀ : κ) {μ : Measure (unitaryGroupOf J)} [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    {π : unitaryGroup κ ℂ →* (EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ I)}
    {W : unitaryGroupOf J → EuclideanSpace ℂ I}
    (hW_meas : StronglyMeasurable W) (hW_bdd : ∃ C, ∀ y, ‖W y‖ ≤ C)
    (hW_unitary : ∀ h y, W (splitInclusion ϱ 1 h * y) = π h (W y))
    {ρ : ℝ} (hcut : ∀ y, W y ≠ 0 → ∃ u ∈ besselU ϱ (middleGram 1),
      ‖(((u * y : unitaryGroupOf J) : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)‖ ≤ ρ)
    {σ : unitaryGroupOf J} (hσ : σ ∈ floorFixingSubgroup ϱ (middleGram 1) ϱ)
    {p q : ℕ → ℂˣ}
    (hp : frameGram (middleGram 1) ((σ : GL (BesselIndex ϱ κ) ℂ) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) (Fin.last ϱ) (Fin.last ϱ) = p ϱ)
    (hq : q ϱ = p ϱ) :
    ⟪besselNormalizedCellIntegral ϱ k₀ μ W p, besselNormalizedCellIntegral ϱ k₀ μ W q⟫_ℂ =
      ⟪besselNormalizedOrbitalIntegral ϱ 1 μ W σ p,
        besselNormalizedOrbitalIntegral ϱ 1 μ W σ q⟫_ℂ := by
  obtain ⟨k, k', rfl⟩ := exists_eq_splitInclusion_mul_floorChart_mul k₀ hσ hp
  simp only [besselNormalizedCellIntegral_def, besselNormalizedOrbitalIntegral_def, hq,
    ← Complex.coe_smul, inner_smul_left, inner_smul_right]
  rw [besselOrbitalIntegral_mul_splitInclusion hW_meas hW_bdd hW_unitary hcut k k'
      (floorChart_mem_floorFixingSubgroup k₀ ϱ (p ϱ)) p,
    besselOrbitalIntegral_mul_splitInclusion hW_meas hW_bdd hW_unitary hcut k k'
      (floorChart_mem_floorFixingSubgroup k₀ ϱ (p ϱ)) q,
    (tensorLeftIsometry (π k)).inner_map_map, (tensorRightConjIsometry (π k'⁻¹)).inner_map_map]

end CellIntegral

/-! ### Partial correlation product above the top floor -/

namespace PlaceData

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- **Partial correlation product above the top floor.** Let `F` be a place datum at `ℂ` whose
measure `μ_H` is the pushforward of a probability measure `μ` on `U(κ)` under `splitInclusion ϱ 1`,
and let `W` transform by a unitary representation `π` of `U(κ)` under `splitInclusion ϱ 1`. Then
for any `σ ∈ H_ϱ`, the partial correlation product at floor `ϱ + 1` with `w_p`, `w_q` and `σ` is
`⟪W y, W (y * x)⟫ * ⟪W (σ⁻¹ * w_q⁻¹ * (y * x)), W (σ⁻¹ * w_p⁻¹ * y)⟫`. -/
theorem partialCorrelationProduct_top_eq
    {hT : (middleGram (κ := κ) (1 : ℂ)).IsHermitian}
    (F : PlaceData HermitianPlace.complex ϱ hT ι m)
    [MeasurableSpace (unitaryGroup κ ℂ)] [OpensMeasurableSpace (unitaryGroup κ ℂ)]
    {μ : Measure (unitaryGroup κ ℂ)} [IsProbabilityMeasure μ]
    (hμ : F.measureH = μ.map (splitInclusion ϱ 1))
    {π : unitaryGroup κ ℂ →* (EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ I)}
    {W : unitaryGroupOf J → EuclideanSpace ℂ I}
    (hW : ∀ h y, W (splitInclusion ϱ 1 h * y) = π h (W y))
    (p q : ℕ → ℂˣ) {σ : unitaryGroupOf J} (hσ : σ ∈ floorFixingSubgroup ϱ (middleGram 1) ϱ)
    (x y : unitaryGroupOf J) :
    let wp := splitWeylElement ϱ (fun a : Fin ϱ ↦ p a) (middleGram (κ := κ) (1 : ℂ))
    let wq := splitWeylElement ϱ (fun a : Fin ϱ ↦ q a) (middleGram (κ := κ) (1 : ℂ))
    F.partialCorrelationProduct (ϱ + 1) W x (wq⁻¹ * wp) (wp * σ) y =
      ⟪W y, W (y * x)⟫_ℂ * ⟪W (σ⁻¹ * wq⁻¹ * (y * x)), W (σ⁻¹ * wp⁻¹ * y)⟫_ℂ := by
  intro wp wq
  have hq_meas : F.quotientMeasureFrom (ϱ + 1) = μ.map (splitInclusion ϱ 1) := by
    rw [quotientMeasureFrom_def, show ϱ + 2 - (ϱ + 1) = 1 by omega, descConv_one,
      F.floorMeasure_succ_top, hμ]
  have h_inc : Measurable (splitInclusion ϱ (1 : ℂ) : unitaryGroup κ ℂ → unitaryGroupOf J) :=
    (continuous_splitInclusion ϱ (1 : ℂ)).measurable
  have h_ae_range : ∀ᵐ g ∂(μ.map (splitInclusion ϱ 1)),
      g ∈ Set.range (splitInclusion ϱ (1 : ℂ) : unitaryGroup κ ℂ → unitaryGroupOf J) := by
    have h_meas : MeasurableSet (Set.range (splitInclusion ϱ (1 : ℂ) :
        unitaryGroup κ ℂ → unitaryGroupOf J)) :=
      Set.image_univ ▸
        (isCompact_univ.image (continuous_splitInclusion ϱ (1 : ℂ))).isClosed.measurableSet
    rw [ae_iff, show {a | a ∉ Set.range (splitInclusion ϱ (1 : ℂ))} =
      (Set.range (splitInclusion ϱ (1 : ℂ)))ᶜ from rfl, Measure.map_apply h_inc h_meas.compl]
    simp [Set.preimage_compl, Set.preimage_range]
  have h_avg (d : unitaryGroupOf J)
      (hd : ∀ h : unitaryGroup κ ℂ, d * splitInclusion ϱ 1 h = splitInclusion ϱ 1 h * d)
      (u v : unitaryGroupOf J) :
      F.partialCorrelation (ϱ + 1) (frameCorrelation W d) u v = ⟪W u, W (d * v)⟫_ℂ := by
    rw [partialCorrelation_def, hq_meas]
    have h_ae : (fun g ↦ frameCorrelation W d (g * u) (g * v)) =ᵐ[μ.map (splitInclusion ϱ 1)]
        fun _ ↦ ⟪W u, W (d * v)⟫_ℂ := by
      filter_upwards [h_ae_range] with g hg
      obtain ⟨h, rfl⟩ := hg
      simp only [frameCorrelation_def, ← mul_assoc d, hd h, mul_assoc (splitInclusion ϱ 1 h),
        hW h, (π h).inner_map_map]
    rw [integral_congr_ae h_ae, integral_const, Measure.real_def,
      Measure.map_apply h_inc MeasurableSet.univ]
    simp [measure_univ]
  have hcomm_d (h : unitaryGroup κ ℂ) :
      wq⁻¹ * wp * splitInclusion ϱ 1 h = splitInclusion ϱ 1 h * (wq⁻¹ * wp) := by
    have hh := floorFixingSubgroup_antitone ϱ.le_succ (splitInclusion_mem_floorFixingSubgroup 1 h)
    exact (((commute_splitWeylElement (fun a : Fin ϱ ↦ q a) hh).inv_left).mul_left
      (commute_splitWeylElement (fun a : Fin ϱ ↦ p a) hh)).eq
  rw [partialCorrelationProduct_def, h_avg 1 (fun _ ↦ by simp), h_avg (wq⁻¹ * wp) hcomm_d, one_mul,
    inner_conj_symm]
  have hσ_comm_p : wp * σ = σ * wp := (commute_splitWeylElement (fun a : Fin ϱ ↦ p a) hσ).eq
  have hσ_comm_q : wq * σ = σ * wq := (commute_splitWeylElement (fun a : Fin ϱ ↦ q a) hσ).eq
  have h1 : wq⁻¹ * wp * ((wp * σ)⁻¹ * y * x) = σ⁻¹ * wq⁻¹ * (y * x) := by
    rw [hσ_comm_p, _root_.mul_inv_rev, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      mul_assoc wq⁻¹ wp wp⁻¹, mul_inv_cancel, mul_one,
      show wq⁻¹ * σ⁻¹ = σ⁻¹ * wq⁻¹ by rw [← _root_.mul_inv_rev, ← _root_.mul_inv_rev, hσ_comm_q],
      mul_assoc]
  rw [h1, _root_.mul_inv_rev]

end PlaceData

end TauCeti
