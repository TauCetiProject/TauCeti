/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.System
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.TopFloor.Cartan
import TauCeti.Analysis.InnerProductSpace.PiL2.Tensor
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.ComplexSize
import TauCeti.Analysis.Matrix.RowMajor.Frobenius
import TauCeti.LinearAlgebra.Matrix.GramSize.Head.Basic
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Bessel

/-!
# The normalized cell integral on the top floor at `ℂ`

Let `G₁` be the unitary group of the split form of `diag(1_κ, -1)` over `ℂ`
(`TauCeti.splitGram ϱ (TauCeti.middleGram (κ := κ) (1 : ℂ))`), let `k₀ ∈ κ`, and let `W : G₁ → ℂ^I`
be a function into a finite-dimensional Hilbert space.

The **normalized cell integral** `Ξ(p)` (`TauCeti.besselNormalizedCellIntegral`) is the normalized
orbital integral `TauCeti.besselNormalizedOrbitalIntegral` of `W` at the top-floor chart
`σ_p = TauCeti.floorChart ϱ k₀ ϱ (p ϱ)`. Its Gram matrix `(p, q) ↦ ⟪Ξ(p), Ξ(q)⟫` supplies the top
form `J_{ϱ+1}` of the local bounds `TauCeti.HasLocalBounds` at `ℂ`.

This file proves the two cell-integral properties of the top floor needed to assemble
`TauCeti.HasLocalBounds` at `ℂ`:

* `TauCeti.continuous_besselNormalizedCellIntegral`: when `μ` is finite on compact sets and `W` is
  continuous and vanishes off the translates by `besselU` of a bounded ball, `Ξ(p)` is continuous
  in `p : ℕ → ℂˣ`.
* `TauCeti.inner_besselNormalizedCellIntegral_eq_of_frameGram_last_last`: when `μ` is
  left-invariant and finite on compact sets, and `W` is almost everywhere strongly measurable,
  bounded, transforms by a unitary representation of `U(κ)` under `splitInclusion ϱ 1`, and vanishes
  off the translates by `besselU` of a bounded ball, the Gram form `⟪Ξ(p), Ξ(q)⟫` agrees with
  the inner product of the normalized orbital integrals at any `σ ∈ H_ϱ` with
  `h(z, σ z) = p ϱ = q ϱ`.

## Main definitions

* `TauCeti.besselNormalizedCellIntegral ϱ k₀ μ W p`: the normalized cell integral `Ξ(p)`.

## Main results

* `TauCeti.continuous_besselNormalizedCellIntegral`: continuity of `Ξ`.
* `TauCeti.inner_besselNormalizedCellIntegral_eq_of_frameGram_last_last`: independence of
  `⟪Ξ(p), Ξ(q)⟫` from the top-floor representative `σ ∈ H_ϱ` with `h(z, σ z) = p ϱ = q ϱ`.

## Attribution

Adapted from leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean), file
`src/New/Spanning/Frames/RealBandLimits.lean`, declarations `New.Floors.normalizedCellIntegral`,
`New.Floors.IsCutBessel.continuous_normalizedCellIntegral` and
`New.Floors.IsCutBessel.inner_normalizedCellIntegral_eq_of_last_entry`. There the results are
stated for a cut Bessel function carrying full numerical hypotheses; here they are stated with the
minimal measurability, cut, and `U(κ)`-equivariance assumptions each proof uses.
-/

public section

open Matrix MeasureTheory Finset Filter Topology ComplexConjugate
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {I : Type*} [Fintype I]

/-- The split form with middle block `diag(1_κ, -1)` over `ℂ`. -/
local notation "J" => splitGram ϱ (middleGram (κ := κ) (1 : ℂ))

/-! ### The normalized cell integral -/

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

/-! ### Compact support of orbital integrands -/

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
head of length `ϱ` for `complexSize L hL`, and `σ ∈ H_ϱ`, then every `y` where both `W y` and
`W ((w_c σ)⁻¹ y)` are nonzero has entries of size `60 (ϱ + 1)²`. -/
private theorem mem_matsOfSize_of_ne_zero_of_isHead {L ρ : ℝ}
    {hL : (Fintype.card (BesselIndex ϱ κ) : ℝ) + 1 ≤ L} (hρ : ρ ≤ L)
    {W : unitaryGroupOf J → EuclideanSpace ℂ I}
    (hcut : ∀ y, W y ≠ 0 → ∃ u ∈ besselU ϱ (middleGram 1),
      ‖(((u * y : unitaryGroupOf J) : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)‖ ≤ ρ)
    {c : ℕ → ℂˣ} (hc : (complexSize L hL).IsHead ϱ c)
    {σ : unitaryGroupOf J} (hσ : σ ∈ floorFixingSubgroup ϱ (middleGram 1) ϱ)
    {y : unitaryGroupOf J} (hy : W y ≠ 0)
    (hy' : W ((splitWeylElement ϱ (fun a : Fin ϱ ↦ c a) (middleGram 1) * σ)⁻¹ * y) ≠ 0) :
    ((y : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) ∈
      (complexSize L hL).matsOfSize (60 * (ϱ + 1) ^ 2) := by
  obtain ⟨u, hu, hu_norm⟩ := hcut y hy
  obtain ⟨u', hu', hu'_norm⟩ := hcut _ hy'
  exact hc.mem_matsOfSize_of_mul_mem_matsOfSize (complexSize L hL)
    (isUnit_middleGram isUnit_one) hσ hu hu'
    (mem_matsOfSize_complexSize_one_of_norm_le hρ hu_norm)
    (mem_matsOfSize_complexSize_one_of_norm_le hρ hu'_norm)

/-! ### Continuity of the normalized cell integral -/

omit [Fintype I] in
/-- For a measure `μ` finite on compact sets and a continuous `W` vanishing off
`besselU`-translates of the operator-norm ball of radius `ρ ≤ L`, the orbital integral at
`w_c * floorChart ϱ k₀ ϱ (c ϱ)` is continuous in `c` on the set of heads of length `ϱ` for
`complexSize L hL`. -/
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
      {c | (complexSize L hL).IsHead ϱ c} := by
  let S := complexSize (ϱ := ϱ) (κ := κ) L hL
  have hchart_cont : Continuous fun c : ℕ → ℂˣ ↦ floorChart ϱ k₀ ϱ (c ϱ) :=
    (continuousOn_floorChart ϱ k₀ ϱ).comp_continuous
      (Units.continuous_val.comp (continuous_apply ϱ)) fun c ↦ (c ϱ).ne_zero
  have hweyl_cont : Continuous fun c : ℕ → ℂˣ ↦
      splitWeylElement ϱ (fun a : Fin ϱ ↦ c a) (middleGram (κ := κ) (1 : ℂ)) := by
    fun_prop
  let K : Set (unitaryGroupOf J) := {y |
    ((y : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) ∈
      S.matsOfSize (60 * (ϱ + 1) ^ 2)}
  have hK : IsCompact K := isCompact_setOf_mem_matsOfSize_complexSize (60 * (ϱ + 1) ^ 2)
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
      ((hweyl_cont.comp continuous_fst).mul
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
  let S := complexSize (ϱ := ϱ) (κ := κ) L hL
  have hheads : {c : ℕ → ℂˣ | S.IsHead ϱ c} ∈ 𝓝 p := by
    have h_ev : ∀ᶠ c in 𝓝 p, ∀ l ≤ ϱ, ‖(((∏ a ∈ range l, c a)⁻¹ : ℂˣ) : ℂ)‖ ≤ L := by
      refine (Set.finite_Iic ϱ).eventually_all.2 fun l hl ↦ ?_
      have hc : Continuous fun c : ℕ → ℂˣ ↦ ‖(((∏ a ∈ range l, c a)⁻¹ : ℂˣ) : ℂ)‖ := by fun_prop
      exact hc.continuousAt.eventually_le_const (hp l hl)
    exact h_ev.mono fun c hc ↦ GramSize.isHead_iff.2 fun l hl ↦ by
      simpa [S, ofSize_complexSize, pow_one] using hc l hl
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

section Independence

variable [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  {μ : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))}
  [MeasurableMul (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
  {W : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))) → EuclideanSpace ℂ I}

/-- If `W` is almost everywhere strongly measurable, bounded, and vanishes off `besselU`-translates
of a bounded ball, then for `σ ∈ H_ϱ` the tensor integrand of the orbital integral at `w_p * σ` is
integrable. -/
private theorem integrable_besselOrbitalIntegrand_splitWeylElement_mul
    (hW_meas : AEStronglyMeasurable W μ) (hW_bdd : ∃ C, ∀ y, ‖W y‖ ≤ C)
    {ρ : ℝ} (hcut : ∀ y, W y ≠ 0 → ∃ u ∈ besselU ϱ (middleGram 1),
      ‖(((u * y : unitaryGroupOf J) : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)‖ ≤ ρ)
    {σ : unitaryGroupOf J} (hσ : σ ∈ floorFixingSubgroup ϱ (middleGram 1) ϱ) (p : ℕ → ℂˣ) :
    Integrable (fun y ↦ WithLp.toLp (p := 2) fun x : I × I ↦ W y x.1 *
      conj (W ((splitWeylElement ϱ (fun a : Fin ϱ ↦ p a) (middleGram 1) * σ)⁻¹ * y) x.2)) μ := by
  obtain ⟨L, hρ, hL, hp⟩ := exists_scale_lt_isHead (ϱ := ϱ) (κ := κ) ρ p
  have hp_head : (complexSize (ϱ := ϱ) (κ := κ) L hL).IsHead ϱ p :=
    GramSize.isHead_iff.2 fun l hl ↦ by simpa [ofSize_complexSize, pow_one] using (hp l hl).le
  have hK := isCompact_setOf_mem_matsOfSize_complexSize (hL := hL) (60 * (ϱ + 1) ^ 2)
  exact integrable_besselOrbitalIntegrand hW_meas hW_bdd hK.measure_lt_top.ne
    (hW_meas.comp_measurePreserving (measurePreserving_mul_left μ _))
    fun y hy hy' ↦ mem_matsOfSize_of_ne_zero_of_isHead hρ hcut hp_head hσ hy hy'

/-- Let `W` be almost everywhere strongly measurable, bounded, `U(κ)`-equivariant, and vanish off
`besselU`-translates of a bounded ball. Multiplying the element `τ ∈ H_ϱ` on the left by `ι(k)` and
on the right by `ι(k')` changes the orbital integrals of `W` at the points `w_p * τ` by one linear
isometry `U`, the same for all `p` and `τ`: on rank-one tensors, `U` sends `v ⊗ conj w` to
`π k v ⊗ conj (π k'⁻¹ w)`. -/
private theorem exists_besselOrbitalIntegral_mul_splitInclusion
    {π : unitaryGroup κ ℂ →* (EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ I)}
    (hW_meas : AEStronglyMeasurable W μ) (hW_bdd : ∃ C, ∀ y, ‖W y‖ ≤ C)
    (hW_unitary : ∀ h y, W (splitInclusion ϱ 1 h * y) = π h (W y))
    {ρ : ℝ} (hcut : ∀ y, W y ≠ 0 → ∃ u ∈ besselU ϱ (middleGram 1),
      ‖(((u * y : unitaryGroupOf J) : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)‖ ≤ ρ)
    (k k' : unitaryGroup κ ℂ) :
    ∃ U : EuclideanSpace ℂ (I × I) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (I × I),
      ∀ τ ∈ floorFixingSubgroup ϱ (middleGram (κ := κ) (1 : ℂ)) ϱ, ∀ p : ℕ → ℂˣ,
        besselOrbitalIntegral μ W (splitWeylElement ϱ (fun a : Fin ϱ ↦ p a) (middleGram 1) *
            (splitInclusion ϱ 1 k * τ * splitInclusion ϱ 1 k')) =
          U (besselOrbitalIntegral μ W
            (splitWeylElement ϱ (fun a : Fin ϱ ↦ p a) (middleGram 1) * τ)) := by
  -- `U` acts by `π k` on the first coordinate and by the conjugate of `π k'⁻¹` on the second.
  let C : EuclideanSpace ℂ (I × I) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (I × I) :=
    EuclideanSpace.conjTransposeₗᵢ
  let U : EuclideanSpace ℂ (I × I) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (I × I) :=
    ((C.trans ((π k'⁻¹).piLpRTensor I)).trans C).trans ((π k).piLpRTensor I)
  have hC (v w : EuclideanSpace ℂ I) : C (WithLp.toLp 2 fun x ↦ v x.1 * conj (w x.2)) =
      WithLp.toLp 2 fun x ↦ w x.1 * conj (v x.2) := by
    ext ⟨i, j⟩
    simp [C, mul_comm]
  have hU (v w : EuclideanSpace ℂ I) : U (WithLp.toLp 2 fun x ↦ v x.1 * conj (w x.2)) =
      WithLp.toLp 2 fun x ↦ π k v x.1 * conj (π k'⁻¹ w x.2) := by
    simp only [U, LinearIsometryEquiv.trans_apply, hC]
    rw [(π k'⁻¹).piLpRTensor_toLp_mul w fun j ↦ conj (v j), hC,
      (π k).piLpRTensor_toLp_mul v fun j ↦ conj (π k'⁻¹ w j)]
  refine ⟨U, fun τ hτ p ↦ ?_⟩
  have hι (h : unitaryGroup κ ℂ) :
      splitInclusion ϱ 1 h ∈ floorFixingSubgroup ϱ (middleGram (κ := κ) (1 : ℂ)) ϱ :=
    floorFixingSubgroup_antitone ϱ.le_succ (splitInclusion_mem_floorFixingSubgroup 1 h)
  have hint := integrable_besselOrbitalIntegrand_splitWeylElement_mul hW_meas hW_bdd hcut
    (mul_mem (mul_mem (hι k) hτ) (hι k')) p
  have h_trans {w : unitaryGroupOf J} (hw : Commute w (splitInclusion ϱ 1 k))
      (y : unitaryGroupOf J) :
      (w * (splitInclusion ϱ 1 k * τ * splitInclusion ϱ 1 k'))⁻¹ * (splitInclusion ϱ 1 k * y) =
        splitInclusion ϱ 1 k'⁻¹ * ((w * τ)⁻¹ * y) := by
    rw [map_inv, ← mul_assoc w, ← mul_assoc w, hw.eq]
    group
  have hU_int (f : unitaryGroupOf J → EuclideanSpace ℂ (I × I)) :
      U (∫ y, f y ∂μ) = ∫ y, U (f y) ∂μ :=
    (U.toContinuousLinearEquiv.integral_comp_comm f).symm
  rw [besselOrbitalIntegral_eq_integral hint, besselOrbitalIntegral_eq_integral
    (integrable_besselOrbitalIntegrand_splitWeylElement_mul hW_meas hW_bdd hcut hτ p), hU_int,
    ← integral_mul_left_eq_self _ (splitInclusion ϱ 1 k)]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [hU, h_trans (commute_splitWeylElement (fun a : Fin ϱ ↦ p a) (hι k)), hW_unitary]

/-- **Independence of the top-floor representative.** Let `μ` be a left-invariant measure that is
finite on compact sets, let `σ ∈ H_ϱ` have `h(z, σ z) = p ϱ`, and let `q ϱ = p ϱ`. Under
`U(κ)`-equivariance, boundedness, almost everywhere strong measurability, and compact support modulo
`besselU`, the Gram form of the normalized cell integral `besselNormalizedCellIntegral` at `(p, q)`
equals the inner product of the normalized orbital integrals at `σ`. -/
theorem inner_besselNormalizedCellIntegral_eq_of_frameGram_last_last (k₀ : κ)
    {π : unitaryGroup κ ℂ →* (EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ I)}
    (hW_meas : AEStronglyMeasurable W μ) (hW_bdd : ∃ C, ∀ y, ‖W y‖ ≤ C)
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
  obtain ⟨U, hU⟩ := exists_besselOrbitalIntegral_mul_splitInclusion hW_meas hW_bdd hW_unitary hcut
    k k'
  have hτ := floorChart_mem_floorFixingSubgroup (ϱ := ϱ) k₀ ϱ (p ϱ : ℂ)
  simp only [besselNormalizedCellIntegral_def, besselNormalizedOrbitalIntegral_def, hq,
    ← Complex.coe_smul, inner_smul_left, inner_smul_right, hU _ hτ, U.inner_map_map]

end Independence

end TauCeti
