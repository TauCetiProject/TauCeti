/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.System
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.TopFloor.Cartan
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup
import TauCeti.LinearAlgebra.Matrix.GramSize.Head.Basic
import TauCeti.MeasureTheory.Integral.Kernel.Pairing
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Bessel

/-!
# The normalized cell integral on the top floor at `ℂ`

Let `G₁` be the unitary group of the split form of `diag(1_κ, -1)` over `ℂ`, with `ϱ` hyperbolic
planes, unipotent Bessel group `U = TauCeti.besselU ϱ (middleGram 1)`, and top-floor fixer
`H_ϱ = TauCeti.floorFixingSubgroup ϱ (middleGram 1) ϱ`.

For a function `W : G₁ → ℂ^I`, a measure `μ` on `G₁`, an index `k₀ ∈ κ`, and a sequence of complex
units `p : ℕ → ℂˣ`, the **normalized cell integral** `Ξ(p)` (`TauCeti.besselNormalizedCellIntegral`)
is the normalized orbital integral `TauCeti.besselNormalizedOrbitalIntegral` evaluated at the
top-floor chart `w_ϱ(p_ϱ) = TauCeti.floorChart ϱ k₀ ϱ (p ϱ)`.

Its Gram form `(p, q) ↦ ⟪Ξ(p), Ξ(q)⟫` supplies the top form `J (ϱ + 1)` of the local bounds
`TauCeti.HasLocalBounds`:

* `TauCeti.continuous_besselNormalizedCellIntegral`: when `W` is continuous and vanishes off
  `U · K` for a compact set `K ⊂ G₁`, and `μ` is finite on compact sets, `p ↦ Ξ(p)` is continuous
  (hence `(p, q) ↦ ⟪Ξ(p), Ξ(q)⟫` is continuous, and positive semidefinite by
  `Matrix.posSemidef_gram`).
* `TauCeti.inner_besselNormalizedCellIntegral_eq_of_last_entry`: when `W` is strongly measurable,
  bounded, vanishes off `U · K` for a compact set `K ⊂ G₁`, and its inner products are invariant
  under left multiplication by `ι(U(κ))`, and `μ` is left-invariant and finite on compact sets,
  then for every `σ ∈ H_ϱ` with `h(z, σ z) = p_ϱ = q_ϱ`, the pairing `⟪Ξ(p), Ξ(q)⟫` agrees with the
  pairing of the normalized orbital integrals at `σ`.

## Main definitions

* `TauCeti.besselNormalizedCellIntegral ϱ k₀ μ W p`: the normalized cell integral `Ξ(p)`.

## Main results

* `TauCeti.continuous_besselNormalizedCellIntegral`: continuity of `Ξ` in the sequence of units.
* `TauCeti.inner_besselNormalizedCellIntegral_eq_of_last_entry`: agreement of the Gram form of `Ξ`
  with the pairing of normalized orbital integrals at any `σ ∈ H_ϱ` with the same corner entry.

## Attribution

Adapted from `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean), file
`src/New/Spanning/Frames/RealBandLimits.lean`, declarations `New.Floors.normalizedCellIntegral`,
`New.Floors.IsCutBessel.continuous_normalizedCellIntegral` and
`New.Floors.IsCutBessel.inner_normalizedCellIntegral_eq_of_last_entry`. There they are stated for
the bundled cut Bessel predicate `New.Floors.IsCutBessel` and `1 < #κ`; here they are stated
directly under the minimal continuity, support, and `U(κ)`-invariance hypotheses, using
`TauCeti.GramSize.ofNorm` and the unconditional Cartan decomposition
`TauCeti.exists_eq_splitInclusion_mul_floorChart_mul`.
-/

public section

open Matrix MeasureTheory Set Topology
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {I : Type*} [Fintype I]

/-- The **normalized cell integral** `Ξ(p)`: the normalized orbital integral
`TauCeti.besselNormalizedOrbitalIntegral` of `W` at the top-floor chart
`TauCeti.floorChart ϱ k₀ ϱ (p ϱ)`. -/
noncomputable def besselNormalizedCellIntegral (ϱ : ℕ) (k₀ : κ)
    [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
    (μ : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))))
    (W : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))) → EuclideanSpace ℂ I)
    (p : ℕ → ℂˣ) : EuclideanSpace ℂ (I × I) :=
  besselNormalizedOrbitalIntegral ϱ 1 μ W (floorChart ϱ k₀ ϱ (p ϱ)) p

/-- The defining formula of `TauCeti.besselNormalizedCellIntegral`. -/
theorem besselNormalizedCellIntegral_def (ϱ : ℕ) (k₀ : κ)
    [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
    (μ : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))))
    (W : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))) → EuclideanSpace ℂ I)
    (p : ℕ → ℂˣ) :
    besselNormalizedCellIntegral ϱ k₀ μ W p =
      besselNormalizedOrbitalIntegral ϱ 1 μ W (floorChart ϱ k₀ ϱ (p ϱ)) p :=
  (rfl)

@[simp]
theorem besselNormalizedCellIntegral_zero (ϱ : ℕ) (k₀ : κ)
    [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
    (μ : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))))
    (p : ℕ → ℂˣ) :
    besselNormalizedCellIntegral ϱ k₀ μ
      (0 : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))) → EuclideanSpace ℂ I) p =
      0 := by
  ext i
  simp [besselNormalizedCellIntegral, besselNormalizedOrbitalIntegral_def]

/-! ### Compact support of orbital integrands from norm-based `GramSize` -/

section Support

private noncomputable def normGramSize (ϱ : ℕ) (κ : Type*) [Fintype κ] [DecidableEq κ] (L : ℝ)
    (hL : (Fintype.card (BesselIndex ϱ κ) : ℝ) + 1 ≤ L) :
    GramSize (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))) :=
  have h_gram (a b : BesselIndex ϱ κ) :
      ‖splitGram ϱ (middleGram (κ := κ) (1 : ℂ)) a b‖ ≤ L :=
    (entry_norm_bound_of_unitary splitGram_middleGram_one_mem_unitary a b).trans
      ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hL)
  GramSize.ofNorm L hL h_gram (by rwa [inv_splitGram_middleGram_one])

/-- For a compact set `K ⊂ G₁`, there is a norm bound `R` such that every matrix in `K` has
entries of norm at most `R`. -/
private theorem exists_entry_bound_of_isCompact
    {K : Set (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))} (hK : IsCompact K) :
    ∃ R : ℝ, ∀ x ∈ K, ∀ a b,
      ‖((x : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) a b‖ ≤ R := by
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn
    (f := fun x : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))) ↦
      ((x : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ))
    unitaryGroupOf.continuous_val.continuousOn
  exact ⟨R, fun x hx a b ↦ (norm_apply_le_l2_opNorm _ a b).trans (hR x hx)⟩

/-- Given a compact set `K` and two sequences `p, q : ℕ → ℂˣ`, there is a scale `L` making `K` of
size `1` and both `p` and `q` heads of length `ϱ` for `normGramSize ϱ κ L`, with strict inequality
for `p`. -/
private theorem exists_scale_isHead
    {K : Set (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))} (hK : IsCompact K)
    (p q : ℕ → ℂˣ) :
    ∃ (L : ℝ) (hL : (Fintype.card (BesselIndex ϱ κ) : ℝ) + 1 ≤ L),
      (∀ x ∈ K,
        ((x : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) ∈
          (normGramSize ϱ κ L hL).matsOfSize 1) ∧
      (∀ i ≤ ϱ, ‖(((∏ a ∈ Finset.range i, p a)⁻¹ : ℂˣ) : ℂ)‖ < L) ∧
      (normGramSize ϱ κ L hL).IsHead ϱ q := by
  obtain ⟨R, hR⟩ := exists_entry_bound_of_isCompact hK
  let S : ℝ := (Finset.range (ϱ + 1)).sup' ⟨0, by simp⟩ fun i ↦
    max ‖(((∏ a ∈ Finset.range i, p a)⁻¹ : ℂˣ) : ℂ)‖
      ‖(((∏ a ∈ Finset.range i, q a)⁻¹ : ℂˣ) : ℂ)‖
  let M : ℝ := max (max ((Fintype.card (BesselIndex ϱ κ) : ℝ) + 1) R) S
  have hM_card : (Fintype.card (BesselIndex ϱ κ) : ℝ) + 1 ≤ M + 1 := by
    linarith [le_max_left ((Fintype.card (BesselIndex ϱ κ) : ℝ) + 1) R,
      le_max_left (max ((Fintype.card (BesselIndex ϱ κ) : ℝ) + 1) R) S]
  refine ⟨M + 1, hM_card, fun x hx ↦ ?_, fun i hi ↦ ?_, ?_⟩
  · rw [GramSize.mem_matsOfSize]
    intro a b
    rw [normGramSize, GramSize.mem_ofNorm_ofSize, pow_one]
    have hRM : R ≤ M := (le_max_right _ _).trans (le_max_left _ _)
    linarith [hR x hx a b]
  · have hi' : i ∈ Finset.range (ϱ + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hi)
    have hle : ‖(((∏ a ∈ Finset.range i, p a)⁻¹ : ℂˣ) : ℂ)‖ ≤ M :=
      (le_max_left _ _).trans <|
        (Finset.le_sup' (f := fun j ↦
          max ‖(((∏ a ∈ Finset.range j, p a)⁻¹ : ℂˣ) : ℂ)‖
            ‖(((∏ a ∈ Finset.range j, q a)⁻¹ : ℂˣ) : ℂ)‖) hi').trans (le_max_right _ _)
    linarith
  · rw [GramSize.isHead_iff]
    intro i hi
    rw [normGramSize, GramSize.mem_ofNorm_ofSize, pow_one]
    have hi' : i ∈ Finset.range (ϱ + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hi)
    have hle : ‖(((∏ a ∈ Finset.range i, q a)⁻¹ : ℂˣ) : ℂ)‖ ≤ M :=
      (le_max_right _ _).trans <|
        (Finset.le_sup' (f := fun j ↦
          max ‖(((∏ a ∈ Finset.range j, p a)⁻¹ : ℂˣ) : ℂ)‖
            ‖(((∏ a ∈ Finset.range j, q a)⁻¹ : ℂˣ) : ℂ)‖) hi').trans (le_max_right _ _)
    linarith

omit [Fintype I] in
/-- If `W` vanishes off `U · K` with `K` of size `1`, `p` is a head of length `ϱ`, and `σ ∈ H_ϱ`,
then `W y ≠ 0` and `W ((w_p σ)⁻¹ y) ≠ 0` imply that `y` has size `60 (ϱ + 1)²`. -/
private theorem mem_matsOfSize_of_ne_zero {L : ℝ}
    {hL : (Fintype.card (BesselIndex ϱ κ) : ℝ) + 1 ≤ L}
    {K : Set (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))}
    (hK : ∀ x ∈ K,
      ((x : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) ∈
        (normGramSize ϱ κ L hL).matsOfSize 1)
    {W : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))) → EuclideanSpace ℂ I}
    (hsupp : ∀ x, W x ≠ 0 → ∃ u ∈ besselU ϱ (middleGram (κ := κ) (1 : ℂ)), u * x ∈ K)
    {p : ℕ → ℂˣ} (hp : (normGramSize ϱ κ L hL).IsHead ϱ p)
    {σ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))}
    (hσ : σ ∈ floorFixingSubgroup ϱ (middleGram 1) ϱ)
    {y : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))}
    (hy : W y ≠ 0)
    (hy' : W ((splitWeylElement ϱ (fun a : Fin ϱ ↦ p a) (middleGram 1) * σ)⁻¹ * y) ≠ 0) :
    ((y : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) ∈
      (normGramSize ϱ κ L hL).matsOfSize (60 * (ϱ + 1) ^ 2) := by
  obtain ⟨u, hu, huK⟩ := hsupp y hy
  obtain ⟨u', hu', hu'K⟩ := hsupp _ hy'
  have hη : u' * σ⁻¹ ∈ partialUnitriangularSubgroup ϱ (middleGram 1) ϱ :=
    mul_mem (besselU_le_partialUnitriangularSubgroup ϱ hu')
      (floorFixingSubgroup_le_partialUnitriangularSubgroup ϱ (inv_mem hσ))
  refine (hp.mem_matsOfSize_of_splitWeylElement (normGramSize ϱ κ L hL)
    (isHermitian_middleGram (star_one ℂ)) (isUnit_middleGram isUnit_one) le_rfl hη ?_
    ((unipotentBelow_eq_besselU le_rfl).ge hu) (hK _ huK)).1
  have h := hK _ hu'K
  rwa [_root_.mul_inv_rev, ← mul_assoc, ← mul_assoc] at h

/-- The set of group elements whose matrix lies in `(normGramSize ϱ κ L hL).matsOfSize j` is
compact. -/
private theorem isCompact_mem_matsOfSize {L : ℝ}
    (hL : (Fintype.card (BesselIndex ϱ κ) : ℝ) + 1 ≤ L) (j : ℕ) :
    IsCompact {y : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))) |
      ((y : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) ∈
        (normGramSize ϱ κ L hL).matsOfSize j} := by
  have h_emb := unitaryGroupOf.isClosedEmbedding_val
    (isUnit_splitGram ϱ (isUnit_middleGram (κ := κ) (isUnit_one (M := ℂ))))
  refine h_emb.isCompact_preimage ?_
  have h_eq : (normGramSize ϱ κ L hL).matsOfSize j =
      Set.pi Set.univ fun _ : BesselIndex ϱ κ ↦
        Set.pi Set.univ fun _ : BesselIndex ϱ κ ↦ Metric.closedBall (0 : ℂ) (L ^ j) := by
    ext M
    rw [GramSize.mem_matsOfSize]
    simp only [normGramSize, GramSize.mem_ofNorm_ofSize]
    exact ⟨fun h a _ b _ ↦ mem_closedBall_zero_iff.2 (h a b),
      fun h a b ↦ mem_closedBall_zero_iff.1 (h a trivial b trivial)⟩
  rw [h_eq]
  exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _

/-- The Weyl element `p ↦ splitWeylElement ϱ (fun a : Fin ϱ ↦ p a) (middleGram 1)` is continuous
on `ℕ → ℂˣ`. -/
private theorem continuous_splitWeylElement_nat :
    Continuous (fun p : ℕ → ℂˣ ↦
      splitWeylElement ϱ (fun a : Fin ϱ ↦ p a) (middleGram (κ := κ) (1 : ℂ))) := by
  have hind := Matrix.unitaryGroupOf.isInducing_val
    (isUnit_splitGram ϱ (isUnit_middleGram (κ := κ) (isUnit_one (M := ℂ))))
  rw [hind.continuous_iff]
  refine continuous_matrix fun i j ↦ ?_
  simp only [Function.comp_def, coe_splitWeylElement]
  rcases i with a | i | a <;> rcases j with b | j | b
  · simp only [splitWeylMatrix_inl_inl, diagonal_apply, a.isLt, ↓reduceIte]
    exact continuous_const
  · simp only [splitWeylMatrix_inl_middle]
    exact continuous_const
  · simp only [splitWeylMatrix_inl_eStar, diagonal_apply, a.isLt, ↓reduceIte]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, Units.coe_star_inv, Complex.star_def]
      exact Complex.continuous_conj.comp
        (Units.continuous_val.comp (continuous_inv.comp (continuous_apply (a : ℕ))))
    · simp only [hab, ↓reduceIte]
      exact continuous_const
  · simp only [splitWeylMatrix_middle_inl]
    exact continuous_const
  · simp only [splitWeylMatrix_middle_middle]
    exact continuous_const
  · simp only [splitWeylMatrix_middle_eStar]
    exact continuous_const
  · simp only [splitWeylMatrix_eStar_inl, diagonal_apply, a.isLt, ↓reduceIte]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      exact Units.continuous_val.comp (continuous_apply a.val)
    · simp only [hab, ↓reduceIte]
      exact continuous_const
  · simp only [splitWeylMatrix_eStar_middle]
    exact continuous_const
  · simp only [splitWeylMatrix_eStar_eStar, diagonal_apply, a.isLt, ↓reduceIte]
    exact continuous_const

/-- If the inverse partial products of `p` up to `ϱ` have norm strictly below `L`, then every
sequence in a neighborhood of `p` is a head of length `ϱ` for `normGramSize ϱ κ L hL`. -/
private theorem eventually_isHead_normGramSize {L : ℝ}
    (hL : (Fintype.card (BesselIndex ϱ κ) : ℝ) + 1 ≤ L) {p : ℕ → ℂˣ}
    (hp_lt : ∀ i ≤ ϱ, ‖(((∏ a ∈ Finset.range i, p a)⁻¹ : ℂˣ) : ℂ)‖ < L) :
    ∀ᶠ c in 𝓝 p, (normGramSize ϱ κ L hL).IsHead ϱ c := by
  simp_rw [GramSize.isHead_iff]
  refine (Set.finite_Iic ϱ).eventually_all.2 fun i hi ↦ ?_
  have h_val : Continuous fun c : ℕ → ℂˣ ↦ (((∏ a ∈ Finset.range i, c a)⁻¹ : ℂˣ) : ℂ) := by
    simp_rw [Units.val_inv_eq_inv_val]
    refine Continuous.inv₀ ?_ fun c ↦ (∏ a ∈ Finset.range i, c a).ne_zero
    have h_prod : (fun c : ℕ → ℂˣ ↦ ((∏ a ∈ Finset.range i, c a : ℂˣ) : ℂ)) =
        fun c ↦ ∏ a ∈ Finset.range i, (c a : ℂ) := funext fun c ↦ by
      simp
    rw [h_prod]
    fun_prop
  exact (h_val.norm.continuousAt.eventually_lt continuousAt_const (hp_lt i hi)).mono fun c hc ↦ by
    rw [normGramSize, GramSize.mem_ofNorm_ofSize, pow_one]
    exact hc.le

/-- Left multiplication by `ι(h)` commutes with the Weyl element `w_r`, so translating by `ι(h)`
cancels the left factor of a Cartan decomposition `ι(h) τ ι(h')`. -/
private theorem inv_splitWeylElement_mul_cartan_mul (r : ℕ → ℂˣ) (h h' : unitaryGroup κ ℂ)
    (τ y : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) :
    (splitWeylElement ϱ (fun a : Fin ϱ ↦ r a) (middleGram 1) *
      (splitInclusion ϱ 1 h * τ * splitInclusion ϱ 1 h'))⁻¹ * (splitInclusion ϱ 1 h * y) =
    splitInclusion ϱ 1 h'⁻¹ *
      ((splitWeylElement ϱ (fun a : Fin ϱ ↦ r a) (middleGram 1) * τ)⁻¹ * y) := by
  have h_comm :
      splitWeylElement ϱ (fun a : Fin ϱ ↦ r a) (middleGram 1) * splitInclusion ϱ 1 h =
        splitInclusion ϱ 1 h * splitWeylElement ϱ (fun a : Fin ϱ ↦ r a) (middleGram 1) :=
    (commute_splitWeylElement (fun a : Fin ϱ ↦ r a)
      (floorFixingSubgroup_antitone ϱ.le_succ (splitInclusion_mem_floorFixingSubgroup 1 h))).eq
  rw [map_inv]
  calc
    (splitWeylElement ϱ (fun a : Fin ϱ ↦ r a) (middleGram 1) *
        (splitInclusion ϱ 1 h * τ * splitInclusion ϱ 1 h'))⁻¹ * (splitInclusion ϱ 1 h * y)
      = (splitInclusion ϱ 1 h')⁻¹ * τ⁻¹ *
          ((splitWeylElement ϱ (fun a : Fin ϱ ↦ r a) (middleGram 1) *
            splitInclusion ϱ 1 h)⁻¹ * (splitInclusion ϱ 1 h * y)) := by
        simp only [_root_.mul_inv_rev, mul_assoc]
    _ = (splitInclusion ϱ 1 h')⁻¹ * τ⁻¹ *
          ((splitWeylElement ϱ (fun a : Fin ϱ ↦ r a) (middleGram 1))⁻¹ * y) := by
        rw [h_comm]
        simp only [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    _ = (splitInclusion ϱ 1 h')⁻¹ *
          ((splitWeylElement ϱ (fun a : Fin ϱ ↦ r a) (middleGram 1) * τ)⁻¹ * y) := by
        simp only [_root_.mul_inv_rev, mul_assoc]

end Support

/-! ### Continuity of the normalized cell integral -/

section Continuity

variable [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  [OpensMeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]

omit [Fintype I] in
/-- On the set of heads of length `ϱ` for `normGramSize ϱ κ L hL`, the orbital integral at
`w_c w_ϱ(c_ϱ)` is continuous in `c`. -/
private theorem continuousOn_besselOrbitalIntegral_floorChart [Finite I] (k₀ : κ) {L : ℝ}
    {hL : (Fintype.card (BesselIndex ϱ κ) : ℝ) + 1 ≤ L}
    {μ : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))}
    [IsFiniteMeasureOnCompacts μ]
    {W : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))) → EuclideanSpace ℂ I}
    (hW : Continuous W)
    {K : Set (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))}
    (hK_size : ∀ x ∈ K,
      ((x : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) ∈
        (normGramSize ϱ κ L hL).matsOfSize 1)
    (hsupp : ∀ x, W x ≠ 0 → ∃ u ∈ besselU ϱ (middleGram (κ := κ) (1 : ℂ)), u * x ∈ K) :
    ContinuousOn (fun c : ℕ → ℂˣ ↦
      besselOrbitalIntegral μ W (splitWeylElement ϱ (fun a : Fin ϱ ↦ c a) (middleGram 1) *
        floorChart ϱ k₀ ϱ (c ϱ)))
      {c | (normGramSize ϱ κ L hL).IsHead ϱ c} := by
  have := Fintype.ofFinite I
  have h_chart : Continuous fun c : ℕ → ℂˣ ↦ floorChart ϱ k₀ ϱ (c ϱ) :=
    (continuousOn_floorChart ϱ k₀ ϱ).comp_continuous
      (Units.continuous_val.comp (continuous_apply ϱ)) fun c ↦ (c ϱ).ne_zero
  have h_mul : Continuous fun z : (ℕ → ℂˣ) ×
      unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))) ↦
      (splitWeylElement ϱ (fun a : Fin ϱ ↦ z.1 a) (middleGram 1) *
        floorChart ϱ k₀ ϱ (z.1 ϱ))⁻¹ * z.2 :=
    ((continuous_splitWeylElement_nat.comp continuous_fst).mul
      (h_chart.comp continuous_fst)).inv.mul continuous_snd
  have h_orb_eq : (fun c : ℕ → ℂˣ ↦
      besselOrbitalIntegral μ W (splitWeylElement ϱ (fun a : Fin ϱ ↦ c a) (middleGram 1) *
        floorChart ϱ k₀ ϱ (c ϱ))) =
      fun c ↦ WithLp.toLp 2 fun i : I × I ↦
        ∫ y, W y i.1 * conj (W ((splitWeylElement ϱ (fun a : Fin ϱ ↦ c a) (middleGram 1) *
          floorChart ϱ k₀ ϱ (c ϱ))⁻¹ * y) i.2) ∂μ := by
    ext c i; exact besselOrbitalIntegral_apply ..
  rw [h_orb_eq]
  refine (PiLp.continuous_toLp 2 (fun _ : I × I ↦ ℂ)).comp_continuousOn (continuousOn_pi.2
    fun i ↦ continuousOn_integral_of_compact_support
      (isCompact_mem_matsOfSize hL (60 * (ϱ + 1) ^ 2)) ?_ fun c y hc hy_large ↦ ?_)
  · exact (((PiLp.continuous_apply 2 _ i.1).comp hW).comp continuous_snd).mul
      (Complex.continuous_conj.comp (((PiLp.continuous_apply 2 _ i.2).comp hW).comp h_mul))
    |>.continuousOn
  · have h_zero : W y = 0 ∨
        W ((splitWeylElement ϱ (fun a : Fin ϱ ↦ c a) (middleGram 1) *
          floorChart ϱ k₀ ϱ (c ϱ))⁻¹ * y) = 0 := by
      by_contra! ⟨hy, hy'⟩
      exact hy_large (mem_matsOfSize_of_ne_zero hK_size hsupp hc
        (floorChart_mem_floorFixingSubgroup k₀ ϱ _) hy hy')
    rcases h_zero with h | h <;> rw [h] <;> simp

/-- **Continuity of the normalized cell integral.** Let `W : G₁ → ℂ^I` be continuous and vanish off
`U · K` for a compact set `K ⊂ G₁`, and let `μ` be finite on compact sets. Then the normalized cell
integral `p ↦ besselNormalizedCellIntegral ϱ k₀ μ W p` is continuous on `ℕ → ℂˣ`. -/
theorem continuous_besselNormalizedCellIntegral (k₀ : κ)
    {μ : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))}
    [IsFiniteMeasureOnCompacts μ]
    {W : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))) → EuclideanSpace ℂ I}
    (hW : Continuous W)
    {K : Set (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))} (hK : IsCompact K)
    (hsupp : ∀ x, W x ≠ 0 → ∃ u ∈ besselU ϱ (middleGram (κ := κ) (1 : ℂ)), u * x ∈ K) :
    Continuous (besselNormalizedCellIntegral ϱ k₀ μ W) := by
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  obtain ⟨L, hL, hK_size, hp_lt, -⟩ := exists_scale_isHead hK p p
  have h_heads := eventually_isHead_normGramSize hL hp_lt
  have h_orb := continuousOn_besselOrbitalIntegral_floorChart k₀ (μ := μ) hW hK_size hsupp
  have h_factor : Continuous fun c : ℕ → ℂˣ ↦
      √(besselOpenCellConstant ϱ (Fintype.card κ)) *
        √(‖(c ϱ : ℂ)‖ ^ 2 - 1) ^ (Fintype.card κ - 1) / Fintype.card I *
        ∏ a ∈ Finset.range ϱ, ‖(c a : ℂ)‖ ^ (Fintype.card κ + 1 + 2 * (ϱ - (a + 1))) := by
    fun_prop
  have h_eq : besselNormalizedCellIntegral ϱ k₀ μ W = fun c ↦
      (√(besselOpenCellConstant ϱ (Fintype.card κ)) *
        √(‖(c ϱ : ℂ)‖ ^ 2 - 1) ^ (Fintype.card κ - 1) / Fintype.card I *
        ∏ a ∈ Finset.range ϱ, ‖(c a : ℂ)‖ ^ (Fintype.card κ + 1 + 2 * (ϱ - (a + 1)))) •
      besselOrbitalIntegral μ W (splitWeylElement ϱ (fun a : Fin ϱ ↦ c a) (middleGram 1) *
        floorChart ϱ k₀ ϱ (c ϱ)) := by
    ext c i; simp [besselNormalizedCellIntegral_def, besselNormalizedOrbitalIntegral_def]
  rw [h_eq]
  exact h_factor.continuousAt.smul (h_orb.continuousAt h_heads)

end Continuity

/-! ### Pairing with an arbitrary top-floor element -/

section Pairing

variable [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  [BorelSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]

/-- Each coordinate integrand of `besselOrbitalIntegral` at `w_r σ` is integrable when `W` is
strongly measurable, bounded, and vanishes off `U · K` with `K` of size `1`, and `r` is a head of
length `ϱ`. -/
private theorem integrable_orbitalCoord {L : ℝ}
    {hL : (Fintype.card (BesselIndex ϱ κ) : ℝ) + 1 ≤ L}
    {μ : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))}
    [IsFiniteMeasureOnCompacts μ]
    {W : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))) → EuclideanSpace ℂ I}
    (hW : StronglyMeasurable W) {C : ℝ} (hC : ∀ x, ‖W x‖ ≤ C)
    {K : Set (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))}
    (hK_size : ∀ x ∈ K,
      ((x : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) ∈
        (normGramSize ϱ κ L hL).matsOfSize 1)
    (hsupp : ∀ x, W x ≠ 0 → ∃ u ∈ besselU ϱ (middleGram (κ := κ) (1 : ℂ)), u * x ∈ K)
    {σ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))}
    (hσ : σ ∈ floorFixingSubgroup ϱ (middleGram 1) ϱ) {r : ℕ → ℂˣ}
    (hr : (normGramSize ϱ κ L hL).IsHead ϱ r) (i : I × I) :
    Integrable (fun y ↦
      W y i.1 * conj (W ((splitWeylElement ϱ (fun a : Fin ϱ ↦ r a) (middleGram 1) * σ)⁻¹ * y) i.2))
      μ := by
  have hB : IsCompact {y : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))) |
      ((y : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) ∈
        (normGramSize ϱ κ L hL).matsOfSize (60 * (ϱ + 1) ^ 2)} :=
    isCompact_mem_matsOfSize hL (60 * (ϱ + 1) ^ 2)
  have h_meas : StronglyMeasurable (fun y ↦
      W y i.1 *
        conj (W ((splitWeylElement ϱ (fun a : Fin ϱ ↦ r a) (middleGram 1) * σ)⁻¹ * y) i.2)) :=
    ((PiLp.continuous_apply 2 _ i.1).comp_stronglyMeasurable hW).mul
      (Complex.continuous_conj.comp_stronglyMeasurable
        ((PiLp.continuous_apply 2 _ i.2).comp_stronglyMeasurable
          (hW.comp_measurable (measurable_const_mul _))))
  have h_sub : Function.support (fun y ↦
      W y i.1 * conj (W ((splitWeylElement ϱ (fun a : Fin ϱ ↦ r a) (middleGram 1) * σ)⁻¹ * y) i.2))
      ⊆ {y | ((y : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) ∈
          (normGramSize ϱ κ L hL).matsOfSize (60 * (ϱ + 1) ^ 2)} := fun y hy ↦ by
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 hy
    refine mem_matsOfSize_of_ne_zero hK_size hsupp hr hσ (fun h0 ↦ ?_) (fun h0 ↦ ?_)
    · exact h₁ (by rw [h0, PiLp.zero_apply])
    · exact h₂ (by rw [h0, PiLp.zero_apply, map_zero])
  refine (integrableOn_iff_integrable_of_support_subset h_sub).1
    (Measure.integrableOn_of_bounded hB.measure_lt_top.ne h_meas.aestronglyMeasurable
      (M := C * C) (.of_forall fun y ↦ ?_))
  rw [norm_mul, RCLike.norm_conj]
  exact mul_le_mul ((PiLp.norm_apply_le _ _).trans (hC _))
    ((PiLp.norm_apply_le _ _).trans (hC _)) (norm_nonneg _) ((norm_nonneg _).trans (hC y))

/-- For a strongly measurable bounded `W` vanishing off `U · K` (`K` compact), heads `p, q` of
length `ϱ`, and `σ ∈ H_ϱ`, the inner product of the orbital integrals at `w_p σ` and `w_q σ` is a
double integral against `μ.prod μ`. -/
private theorem inner_besselOrbitalIntegral_of_mem_box
    {μ : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))}
    [IsFiniteMeasureOnCompacts μ]
    {W : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))) → EuclideanSpace ℂ I}
    (hW : StronglyMeasurable W) (hbdd : ∃ C : ℝ, ∀ x, ‖W x‖ ≤ C)
    {K : Set (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))} (hK : IsCompact K)
    (hsupp : ∀ x, W x ≠ 0 → ∃ u ∈ besselU ϱ (middleGram (κ := κ) (1 : ℂ)), u * x ∈ K)
    {σ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))}
    (hσ : σ ∈ floorFixingSubgroup ϱ (middleGram 1) ϱ) (p q : ℕ → ℂˣ) :
    ⟪besselOrbitalIntegral μ W (splitWeylElement ϱ (fun a : Fin ϱ ↦ p a) (middleGram 1) * σ),
      besselOrbitalIntegral μ W (splitWeylElement ϱ (fun a : Fin ϱ ↦ q a) (middleGram 1) * σ)⟫_ℂ =
      ∫ z, ⟪W z.1, W z.2⟫_ℂ *
        conj ⟪W ((splitWeylElement ϱ (fun a : Fin ϱ ↦ p a) (middleGram 1) * σ)⁻¹ * z.1),
          W ((splitWeylElement ϱ (fun a : Fin ϱ ↦ q a) (middleGram 1) * σ)⁻¹ * z.2)⟫_ℂ
        ∂μ.prod μ := by
  obtain ⟨L, hL, hK_size, hp_lt, hq⟩ := exists_scale_isHead hK p q
  have hp : (normGramSize ϱ κ L hL).IsHead ϱ p := by
    rw [GramSize.isHead_iff]
    intro i hi
    rw [normGramSize, GramSize.mem_ofNorm_ofSize, pow_one]
    exact (hp_lt i hi).le
  obtain ⟨C, hC⟩ := hbdd
  have h_int {r : ℕ → ℂˣ} (hr : (normGramSize ϱ κ L hL).IsHead ϱ r) (i : I × I) :=
    integrable_orbitalCoord (μ := μ) hW hC hK_size hsupp hσ hr i
  let g (r : ℕ → ℂˣ) (y : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) :
      EuclideanSpace ℂ (I × I) :=
    WithLp.toLp 2 fun i ↦
      W y i.1 * conj (W ((splitWeylElement ϱ (fun a : Fin ϱ ↦ r a) (middleGram 1) * σ)⁻¹ * y) i.2)
  have hg {r : ℕ → ℂˣ} (hr : (normGramSize ϱ κ L hL).IsHead ϱ r) :
      besselOrbitalIntegral μ W (splitWeylElement ϱ (fun a : Fin ϱ ↦ r a) (middleGram 1) * σ) =
        ∫ y, g r y ∂μ := by
    ext i
    rw [besselOrbitalIntegral_apply, eval_integral_piLp (fun i ↦ h_int hr i)]
  rw [hg hp, hg hq, inner_integral_integral_eq_integral_prod
    (Integrable.of_eval_piLp fun i ↦ h_int hp i)
    (Integrable.of_eval_piLp fun i ↦ h_int hq i)]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [g, PiLp.inner_apply, RCLike.inner_apply, Fintype.sum_prod_type, _root_.map_sum,
    map_mul, Complex.conj_conj]
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ by ring

/-- **Agreement of the cell integral pairing with any top-floor element of the same corner entry.**
Let `W : G₁ → ℂ^I` be strongly measurable, bounded, vanish off `U · K` for a compact set `K ⊂ G₁`,
and have inner products invariant under left multiplication by `ι(U(κ))`, and let `μ` be a
left-invariant measure on `G₁` finite on compact sets. If `σ ∈ H_ϱ` satisfies `h(z, σ z) = p_ϱ`
and `q_ϱ = p_ϱ`, then the pairing of the normalized cell integrals `Ξ(p)` and `Ξ(q)` equals the
pairing of the normalized orbital integrals of `W` at `σ`. -/
theorem inner_besselNormalizedCellIntegral_eq_of_last_entry (k₀ : κ)
    {μ : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))}
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
    {W : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))) → EuclideanSpace ℂ I}
    (hW : StronglyMeasurable W) (hbdd : ∃ C : ℝ, ∀ x, ‖W x‖ ≤ C)
    {K : Set (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))} (hK : IsCompact K)
    (hsupp : ∀ x, W x ≠ 0 → ∃ u ∈ besselU ϱ (middleGram (κ := κ) (1 : ℂ)), u * x ∈ K)
    (h_inner : ∀ (h : unitaryGroup κ ℂ) (x y),
      ⟪W (splitInclusion ϱ 1 h * x), W (splitInclusion ϱ 1 h * y)⟫_ℂ = ⟪W x, W y⟫_ℂ)
    {σ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))}
    (hσ : σ ∈ floorFixingSubgroup ϱ (middleGram 1) ϱ) {p q : ℕ → ℂˣ}
    (hp : frameGram (middleGram 1) ((σ : GL (BesselIndex ϱ κ) ℂ) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) (Fin.last ϱ) (Fin.last ϱ) = p ϱ)
    (hq : q ϱ = p ϱ) :
    ⟪besselNormalizedCellIntegral ϱ k₀ μ W p, besselNormalizedCellIntegral ϱ k₀ μ W q⟫_ℂ =
      ⟪besselNormalizedOrbitalIntegral ϱ 1 μ W σ p,
        besselNormalizedOrbitalIntegral ϱ 1 μ W σ q⟫_ℂ := by
  obtain ⟨h, h', rfl⟩ := exists_eq_splitInclusion_mul_floorChart_mul k₀ hσ hp
  simp only [besselNormalizedCellIntegral_def, besselNormalizedOrbitalIntegral_def, hq,
    inner_smul_left_eq_smul, inner_smul_right_eq_smul,
    inner_besselOrbitalIntegral_of_mem_box hW hbdd hK hsupp hσ,
    inner_besselOrbitalIntegral_of_mem_box hW hbdd hK hsupp
      (floorChart_mem_floorFixingSubgroup k₀ ϱ _)]
  congr 2
  have : (μ.prod μ).IsMulLeftInvariant := Measure.prod.instIsMulLeftInvariant
  nth_rw 2 [← integral_mul_left_eq_self _ (splitInclusion ϱ 1 h, splitInclusion ϱ 1 h)]
  simp only [Prod.fst_mul, Prod.snd_mul, inv_splitWeylElement_mul_cartan_mul, h_inner]

end Pairing

end TauCeti
