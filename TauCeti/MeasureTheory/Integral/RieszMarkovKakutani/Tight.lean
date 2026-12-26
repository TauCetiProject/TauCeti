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
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Topology.TietzeExtension
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# The Riesz–Markov–Kakutani theorem for tight functionals on `E →ᵇ ℝ`

On a normal Hausdorff space `E`, a positive linear functional `L : (E →ᵇ ℝ) →ₗ[ℝ] ℝ` that is tight
— meaning that for every `ε > 0` there is a compact set `K ⊆ E` such that `L f ≤ ε` whenever
`0 ≤ f ≤ 1` vanishes on `K` — is represented by integration against a finite, regular, tight
Borel measure `μ` on `E` (`LinearMap.exists_isTightMeasureSet_integral_eq`).

The construction restricts `L` to each compact set `K` via the infimum of `L f` over nonnegative
`f : E →ᵇ ℝ` dominating a given `g : C(K, ℝ)` on `K`, applies the compact-space
Riesz–Markov–Kakutani theorem (`LinearMap.exists_regular_integral_eq`), and takes the monotone
limit along a nested exhaustion `K₀ ⊆ K₁ ⊆ …` given by tightness.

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

private theorem compactUpper_add [T2Space E] [NormalSpace E] (L : (E →ᵇ ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ f : E →ᵇ ℝ, 0 ≤ f → 0 ≤ L f) {K : Set E} (hK : IsCompact K)
    {g₁ g₂ : C(K, ℝ)} (hg₁ : ∀ x, 0 ≤ g₁ x) (hg₂ : ∀ x, 0 ≤ g₂ x) :
    compactUpper L K (g₁ + g₂) = compactUpper L K g₁ + compactUpper L K g₂ := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  refine le_antisymm ?_ ?_
  · rw [← sub_le_iff_le_add]
    refine le_compactUpper L hK fun f₁ hf₁ hgf₁ ↦ ?_
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    refine le_compactUpper L hK fun f₂ hf₂ hgf₂ ↦ ?_
    rw [sub_le_iff_le_add', ← map_add]
    exact compactUpper_le L hpos (fun x ↦ add_nonneg (hf₁ x) (hf₂ x))
      fun x ↦ add_le_add (hgf₁ x) (hgf₂ x)
  · refine le_compactUpper L hK fun f hf hgf ↦ ?_
    obtain ⟨g1Ext, hg1Ext_nn, hg1Ext_eq⟩ :=
      (BoundedContinuousFunction.mkOfCompact g₁).exists_forall_mem_domRestrict_eq_of_closed
        (t := Ici 0) hK.isClosed (fun x ↦ hg₁ x) nonempty_Ici
    let f₁ : E →ᵇ ℝ := f ⊓ g1Ext
    let f₂ : E →ᵇ ℝ := f - f₁
    have hf₁_nn : 0 ≤ f₁ := fun x ↦ le_min (hf x) (hg1Ext_nn x)
    have hf₂_nn : 0 ≤ f₂ := fun x ↦ sub_nonneg.2 (min_le_left _ _)
    have hgf₁ : ∀ x : K, g₁ x ≤ f₁ x := fun x ↦ by
      have hx : g1Ext x = g₁ x := congrArg (fun h : K →ᵇ ℝ ↦ h x) hg1Ext_eq
      simp only [f₁, BoundedContinuousFunction.coe_inf, Pi.inf_apply, hx]
      exact le_min (le_trans (le_add_of_nonneg_right (hg₂ x)) (hgf x)) le_rfl
    have hgf₂ : ∀ x : K, g₂ x ≤ f₂ x := fun x ↦ by
      have hx : g1Ext x = g₁ x := congrArg (fun h : K →ᵇ ℝ ↦ h x) hg1Ext_eq
      have hmin : f₁ x = g₁ x := by
        simp only [f₁, BoundedContinuousFunction.coe_inf, Pi.inf_apply, hx]
        exact min_eq_right (le_trans (le_add_of_nonneg_right (hg₂ x)) (hgf x))
      have hsum : g₁ x + g₂ x ≤ f x := hgf x
      simp only [f₂, FunLike.coe_sub, Pi.sub_apply]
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
          have hx : c * g x ≤ f x := hgf x
          simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
          have h1 := mul_le_mul_of_nonneg_left hx (inv_nonneg.2 hc)
          rwa [inv_mul_cancel_left₀ hcpos.ne'] at h1
      rw [map_smul, smul_eq_mul] at hle
      have h2 := mul_le_mul_of_nonneg_left hle hc
      rwa [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul] at h2

/-- The positive linear functional on `C(K, ℝ)` induced by `compactUpper L K`, defined on general
continuous functions via the positive and negative parts `g ⊔ 0` and `(-g) ⊔ 0`. -/
private def compactFunctional [T2Space E] [NormalSpace E] (L : (E →ᵇ ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ f : E →ᵇ ℝ, 0 ≤ f → 0 ≤ L f) {K : Set E} (hK : IsCompact K) :
    C(K, ℝ) →ₗ[ℝ] ℝ where
  toFun g := compactUpper L K (g ⊔ 0) - compactUpper L K ((-g) ⊔ 0)
  map_add' g₁ g₂ := by
    have hdecomp : ((g₁ + g₂) ⊔ 0) + ((-g₁) ⊔ 0) + ((-g₂) ⊔ 0) =
        ((-(g₁ + g₂)) ⊔ 0) + (g₁ ⊔ 0) + (g₂ ⊔ 0) := by
      ext x
      simp only [FunLike.coe_add, ContinuousMap.sup_apply, FunLike.coe_neg,
        FunLike.coe_zero, Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
      have h0 : max (g₁ x + g₂ x) 0 - max (-(g₁ x + g₂ x)) 0 = g₁ x + g₂ x :=
        max_zero_sub_eq_self _
      have h1 : max (g₁ x) 0 - max (-g₁ x) 0 = g₁ x := max_zero_sub_eq_self _
      have h2 : max (g₂ x) 0 - max (-g₂ x) 0 = g₂ x := max_zero_sub_eq_self _
      linarith
    have heq := congrArg (compactUpper L K) hdecomp
    have hnn (u : C(K, ℝ)) (x : K) : 0 ≤ (u ⊔ 0) x := le_max_right _ _
    rw [compactUpper_add L hpos hK (fun x ↦ add_nonneg (hnn _ x) (hnn _ x)) (hnn _),
      compactUpper_add L hpos hK (hnn _) (hnn _),
      compactUpper_add L hpos hK (fun x ↦ add_nonneg (hnn _ x) (hnn _ x)) (hnn _),
      compactUpper_add L hpos hK (hnn _) (hnn _)] at heq
    linarith
  map_smul' c g := by
    dsimp only [RingHom.id_apply, smul_eq_mul]
    rcases le_total 0 c with hc | hc
    · have hp : (c • g) ⊔ 0 = c • (g ⊔ 0) := by
        ext x
        simp only [ContinuousMap.sup_apply, FunLike.coe_zero, Pi.zero_apply, smul_apply,
          smul_eq_mul]
        rw [← mul_zero c, ← mul_max_of_nonneg (g x) 0 hc, mul_zero]
      have hn : (-(c • g)) ⊔ 0 = c • ((-g) ⊔ 0) := by
        ext x
        simp only [ContinuousMap.sup_apply, FunLike.coe_neg, FunLike.coe_zero,
          Pi.neg_apply, Pi.zero_apply, smul_apply, smul_eq_mul]
        rw [← mul_neg, ← mul_zero c, ← mul_max_of_nonneg (-g x) 0 hc, mul_zero]
      rw [hp, hn, compactUpper_smul L hpos hK hc, compactUpper_smul L hpos hK hc, mul_sub]
    · have hnc : 0 ≤ -c := neg_nonneg.2 hc
      have hp : (c • g) ⊔ 0 = (-c) • ((-g) ⊔ 0) := by
        ext x
        simp only [ContinuousMap.sup_apply, FunLike.coe_neg, FunLike.coe_zero,
          Pi.neg_apply, Pi.zero_apply, smul_apply, smul_eq_mul]
        rw [show c * g x = (-c) * (-g x) by ring, ← mul_zero (-c),
          ← mul_max_of_nonneg (-g x) 0 hnc, mul_zero]
      have hn : (-(c • g)) ⊔ 0 = (-c) • (g ⊔ 0) := by
        ext x
        simp only [ContinuousMap.sup_apply, FunLike.coe_neg, FunLike.coe_zero,
          Pi.neg_apply, Pi.zero_apply, smul_apply, smul_eq_mul]
        rw [show -(c * g x) = (-c) * g x by ring, ← mul_zero (-c),
          ← mul_max_of_nonneg (g x) 0 hnc, mul_zero]
      rw [hp, hn, compactUpper_smul L hpos hK hnc, compactUpper_smul L hpos hK hnc]
      ring

private theorem compactFunctional_eq_of_nonneg [T2Space E] [NormalSpace E] (L : (E →ᵇ ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ f : E →ᵇ ℝ, 0 ≤ f → 0 ≤ L f) {K : Set E} (hK : IsCompact K)
    {g : C(K, ℝ)} (hg : ∀ x, 0 ≤ g x) :
    compactFunctional L hpos hK g = compactUpper L K g := by
  have hp : g ⊔ 0 = g := by ext x; exact max_eq_left (hg x)
  have hn : (-g) ⊔ 0 = 0 := by ext x; exact max_eq_right (neg_nonpos.2 (hg x))
  have h0 : compactUpper L K 0 = 0 :=
    le_antisymm (by simpa using compactUpper_le L hpos (f := 0) le_rfl (fun _ ↦ le_rfl))
      (compactUpper_nonneg L hpos K 0)
  simp [compactFunctional, hp, hn, h0]

private theorem compactFunctional_nonneg [T2Space E] [NormalSpace E] (L : (E →ᵇ ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ f : E →ᵇ ℝ, 0 ≤ f → 0 ≤ L f) {K : Set E} (hK : IsCompact K)
    (g : C(K, ℝ)) (hg : 0 ≤ g) :
    0 ≤ compactFunctional L hpos hK g := by
  rw [compactFunctional_eq_of_nonneg L hpos hK fun x ↦ hg x]
  exact compactUpper_nonneg L hpos K g

/-- Monotonicity of `compactFunctional` under inclusion of compact sets. -/
private theorem compactFunctional_comp_inclusion_le [T2Space E] [NormalSpace E]
    (L : (E →ᵇ ℝ) →ₗ[ℝ] ℝ) (hpos : ∀ f : E →ᵇ ℝ, 0 ≤ f → 0 ≤ L f) {K₁ K₂ : Set E}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (h₁₂ : K₁ ⊆ K₂) {g : C(K₂, ℝ)}
    (hg : ∀ x, 0 ≤ g x) :
    compactFunctional L hpos hK₁ (g.comp ⟨Set.inclusion h₁₂, continuous_inclusion h₁₂⟩) ≤
      compactFunctional L hpos hK₂ g := by
  rw [compactFunctional_eq_of_nonneg L hpos hK₁ (fun x ↦ hg ⟨x.val, h₁₂ x.property⟩),
    compactFunctional_eq_of_nonneg L hpos hK₂ hg]
  exact le_compactUpper L hK₂ fun f hf hgf ↦
    compactUpper_le L hpos hf fun x ↦ hgf ⟨x.val, h₁₂ x.property⟩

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
  have hLmin : L (f ⊓ h) ≤ L h := by
    have := hpos (h - (f ⊓ h)) (fun x ↦ sub_nonneg.2 (min_le_right _ _))
    rw [map_sub] at this
    linarith
  have hsum : L f = L (f ⊓ h) + L w := by
    rw [← map_add]; congr 1; ext x; simp [w]
  linarith

end CompactUpper

section TightMeasure

variable {E : Type*} [TopologicalSpace E] [T2Space E] [NormalSpace E]
  [MeasurableSpace E] [BorelSpace E]

/-- Representing measure on `K`, along with its regularity and integral identity. -/
private theorem exists_measure_on_compact (L : (E →ᵇ ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ f : E →ᵇ ℝ, 0 ≤ f → 0 ≤ L f) {K : Set E} (hK : IsCompact K) :
    ∃ μ : Measure K, μ.Regular ∧ IsFiniteMeasure μ ∧
      ∀ g : C(K, ℝ), ∫ x, g x ∂μ = compactFunctional L hpos hK g := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  obtain ⟨μ, hreg, hμ⟩ := exists_regular_integral_eq (compactFunctional L hpos hK)
    (compactFunctional_nonneg L hpos hK)
  exact ⟨μ, hreg, inferInstance, hμ⟩

/-- Difference decomposition between the representing measures on nested compacts `K₁ ⊆ K₂`. -/
private theorem exists_add_measure_of_subset (L : (E →ᵇ ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ f : E →ᵇ ℝ, 0 ≤ f → 0 ≤ L f) {K₁ K₂ : Set E} (hK₁ : IsCompact K₁)
    (hK₂ : IsCompact K₂) (h₁₂ : K₁ ⊆ K₂)
    {μ₁ : Measure K₁} [μ₁.Regular] [IsFiniteMeasure μ₁]
    (hμ₁ : ∀ g : C(K₁, ℝ), ∫ x, g x ∂μ₁ = compactFunctional L hpos hK₁ g)
    {μ₂ : Measure K₂} [μ₂.Regular]
    (hμ₂ : ∀ g : C(K₂, ℝ), ∫ x, g x ∂μ₂ = compactFunctional L hpos hK₂ g) :
    ∃ ρ : Measure K₂, ρ.Regular ∧ IsFiniteMeasure ρ ∧
      μ₂ = μ₁.map (Set.inclusion h₁₂) + ρ := by
  have : CompactSpace K₁ := isCompact_iff_compactSpace.1 hK₁
  have : CompactSpace K₂ := isCompact_iff_compactSpace.1 hK₂
  let ι : C(K₁, K₂) := ⟨Set.inclusion h₁₂, continuous_inclusion h₁₂⟩
  let Δ : C(K₂, ℝ) →ₗ[ℝ] ℝ :=
    { toFun g := compactFunctional L hpos hK₂ g - compactFunctional L hpos hK₁ (g.comp ι)
      map_add' g₁ g₂ := by
        have hcomp : (g₁ + g₂).comp ι = g₁.comp ι + g₂.comp ι := by ext; rfl
        rw [hcomp, map_add, map_add]; ring
      map_smul' c g := by
        have hcomp : (c • g).comp ι = c • g.comp ι := by ext; rfl
        rw [hcomp, map_smul, map_smul]; dsimp; ring }
  have hΔ : ∀ g : C(K₂, ℝ), 0 ≤ g → 0 ≤ Δ g := fun g hg ↦
    sub_nonneg.2 (compactFunctional_comp_inclusion_le L hpos hK₁ hK₂ h₁₂ fun x ↦ hg x)
  obtain ⟨ρ, hρ_reg, hρ⟩ := exists_regular_integral_eq Δ hΔ
  have : IsFiniteMeasure (μ₁.map (Set.inclusion h₁₂)) :=
    Measure.isFiniteMeasure_map μ₁ (Set.inclusion h₁₂)
  have : (μ₁.map (Set.inclusion h₁₂)).InnerRegular :=
    Measure.InnerRegular.map_of_continuous (continuous_inclusion h₁₂)
  have : (μ₁.map (Set.inclusion h₁₂) + ρ).Regular := inferInstance
  refine ⟨ρ, hρ_reg, inferInstance, Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_⟩
  have hint₁ : Integrable f (μ₁.map (Set.inclusion h₁₂)) :=
    f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hint₂ : Integrable f ρ :=
    f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  rw [integral_add_measure hint₁ hint₂,
    integral_map (f := fun x : K₂ ↦ f x) (continuous_inclusion h₁₂).aemeasurable
      f.continuous.aestronglyMeasurable]
  have h2 : ∫ x, f x ∂μ₂ = compactFunctional L hpos hK₂ f.toContinuousMap := hμ₂ f.toContinuousMap
  have h1 : ∫ x, f (Set.inclusion h₁₂ x) ∂μ₁ =
      compactFunctional L hpos hK₁ (f.toContinuousMap.comp ι) :=
    hμ₁ (f.toContinuousMap.comp ι)
  have h3 : ∫ x, f x ∂ρ = Δ f.toContinuousMap := hρ f.toContinuousMap
  rw [h2, h1, h3]
  dsimp [Δ]
  ring

private theorem sum_shift_eq {ι : Type*} [MeasurableSpace ι] (ρ : ℕ → Measure ι) (m : ℕ) :
    Measure.sum (fun j ↦ ρ (m + j)) = ρ m + Measure.sum (fun j ↦ ρ (m + 1 + j)) := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.sum_apply _ hs, add_apply, Measure.sum_apply _ hs,
    tsum_eq_zero_add' (f := fun i : ℕ ↦ ρ (m + i) s) CompleteLattice.summable, add_zero]
  congr 1
  exact tsum_congr fun j ↦ by rw [add_assoc, add_comm 1 j]

omit [T2Space E] [NormalSpace E] in
/-- Telescoping lower-integral identity for the monotone limit measure `ν 0 + Measure.sum ρ`. -/
private theorem lintegral_ofReal_telescoping {ν ρ : ℕ → Measure E} [∀ m, IsFiniteMeasure (ν m)]
    (hν_step : ∀ m, ν (m + 1) = ν m + ρ m) {f : E →ᵇ ℝ} (hf : 0 ≤ f) {c : ℝ}
    (hlim : Tendsto (fun m ↦ ∫ x, f x ∂(ν m)) atTop (𝓝 c)) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂(ν 0 + Measure.sum ρ) = ENNReal.ofReal c := by
  have hpartial (m : ℕ) :
      ∫⁻ x, ENNReal.ofReal (f x) ∂(ν m) =
        ∫⁻ x, ENNReal.ofReal (f x) ∂(ν 0) +
          ∑ j ∈ Finset.range m, ∫⁻ x, ENNReal.ofReal (f x) ∂(ρ j) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [hν_step m, lintegral_add_measure, ih, Finset.sum_range_succ, add_assoc]
  have hlim_sum : Tendsto (fun m ↦ ∫⁻ x, ENNReal.ofReal (f x) ∂(ν m)) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (f x) ∂(ν 0 + Measure.sum ρ))) := by
    rw [lintegral_add_measure, lintegral_sum_measure]
    exact (tendsto_const_nhds.add (ENNReal.tendsto_nat_tsum _)).congr fun m ↦ (hpartial m).symm
  have hlim_c : Tendsto (fun m ↦ ∫⁻ x, ENNReal.ofReal (f x) ∂(ν m)) atTop
      (𝓝 (ENNReal.ofReal c)) := by
    have hconv (m : ℕ) : ∫⁻ x, ENNReal.ofReal (f x) ∂(ν m) =
        ENNReal.ofReal (∫ x, f x ∂(ν m)) :=
      (ofReal_integral_eq_lintegral_ofReal (f.integrable (ν m)) (ae_of_all _ hf)).symm
    simp_rw [hconv]
    exact (ENNReal.continuous_ofReal.tendsto _).comp hlim
  exact tendsto_nhds_unique hlim_sum hlim_c

omit [T2Space E] [NormalSpace E] [BorelSpace E] in
/-- Tightness of the monotone limit measure `μ = ν 0 + Measure.sum ρ` carried asymptotically by
the compact exhaustion `K`. -/
private theorem isTightMeasureSet_telescoping {K : ℕ → Set E} (hK_comp : ∀ m, IsCompact (K m))
    {ν ρ : ℕ → Measure E} [∀ m, IsFiniteMeasure (ν m)]
    (hν_compl : ∀ m, ν m (K m)ᶜ = 0)
    (hμ_split : ∀ m, ν 0 + Measure.sum ρ = ν m + Measure.sum (fun j ↦ ρ (m + j)))
    {M : ℝ} (hμ_univ : (ν 0 + Measure.sum ρ) univ = ENNReal.ofReal M)
    (hν_low : ∀ m : ℕ, M ≤ ∫ x, (1 : E →ᵇ ℝ) x ∂(ν m) + 1 / (m + 1 : ℝ)) :
    IsTightMeasureSet {ν 0 + Measure.sum ρ} := by
  set μ := ν 0 + Measure.sum ρ
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε hε ↦ ?_
  rcases eq_or_ne ε ⊤ with rfl | hε_top
  · exact ⟨∅, isCompact_empty, fun _ h ↦ h ▸ le_top⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hε.ne' hε_top)
  refine ⟨K m, hK_comp m, fun σ hσ ↦ ?_⟩
  obtain rfl : σ = μ := hσ
  have hνm_univ : ν m univ = ENNReal.ofReal (∫ x, (1 : E →ᵇ ℝ) x ∂(ν m)) := by simp
  have htail_le : Measure.sum (fun j ↦ ρ (m + j)) univ ≤ ENNReal.ofReal (1 / (m + 1 : ℝ)) := by
    have hle_enn : μ univ ≤ ν m univ + ENNReal.ofReal (1 / (m + 1 : ℝ)) := by
      rw [hμ_univ, hνm_univ, ← ENNReal.ofReal_add
        (integral_nonneg (f := fun x ↦ (1 : E →ᵇ ℝ) x) fun _ ↦ zero_le_one) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hν_low m)
    rw [hμ_split m, FunLike.coe_add, Pi.add_apply] at hle_enn
    exact (ENNReal.add_le_add_iff_left (measure_ne_top _ _)).1 hle_enn
  calc μ (K m)ᶜ = ν m (K m)ᶜ + Measure.sum (fun j ↦ ρ (m + j)) (K m)ᶜ := by
        rw [hμ_split m, FunLike.coe_add, Pi.add_apply]
    _ = Measure.sum (fun j ↦ ρ (m + j)) (K m)ᶜ := by rw [hν_compl m, zero_add]
    _ ≤ Measure.sum (fun j ↦ ρ (m + j)) univ := measure_mono (subset_univ _)
    _ ≤ ENNReal.ofReal (1 / (m + 1 : ℝ)) := htail_le
    _ ≤ ε := by
        rw [← ENNReal.ofReal_toReal hε_top]
        exact ENNReal.ofReal_le_ofReal hm.le

/-- Construct a nested compact exhaustion `K m` and telescoping inner-regular finite measures
`ν (m + 1) = ν m + ρ m` representing `compactUpper L (K m)` on nonnegative `f : E →ᵇ ℝ`. -/
private theorem exists_telescoping_measures (L : (E →ᵇ ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ f : E →ᵇ ℝ, 0 ≤ f → 0 ≤ L f)
    (htight : ∀ ε > 0, ∃ K : Set E, IsCompact K ∧
      ∀ f : E →ᵇ ℝ, 0 ≤ f → (∀ x, f x ≤ 1) → (∀ x ∈ K, f x = 0) → L f ≤ ε) :
    ∃ (K : ℕ → Set E) (ν ρ : ℕ → Measure E),
      (∀ m, IsCompact (K m)) ∧
      (∀ m, IsFiniteMeasure (ν m)) ∧
      (∀ m, (ν m).InnerRegular) ∧
      (∀ m, (ρ m).InnerRegular) ∧
      (∀ m, ν (m + 1) = ν m + ρ m) ∧
      (∀ m, ν m (K m)ᶜ = 0) ∧
      (∀ (m : ℕ) (f : E →ᵇ ℝ), 0 ≤ f →
        L f - (1 / (m + 1 : ℝ)) * ‖f‖ ≤ ∫ x, f x ∂(ν m) ∧ ∫ x, f x ∂(ν m) ≤ L f) := by
  choose K₀ hK₀_comp hK₀_tight using fun m : ℕ ↦ htight (1 / (m + 1 : ℝ)) (by positivity)
  let K : ℕ → Set E := Set.accumulate K₀
  have hK_comp (m : ℕ) : IsCompact (K m) := isCompact_accumulate hK₀_comp m
  have hK_tight (m : ℕ) : ∀ f : E →ᵇ ℝ, 0 ≤ f → (∀ x, f x ≤ 1) → (∀ x ∈ K m, f x = 0) →
      L f ≤ 1 / (m + 1 : ℝ) := fun f hf hf1 hfK ↦
    hK₀_tight m f hf hf1 fun x hx ↦ hfK x (Set.subset_accumulate (x := m) hx)
  choose μK hμK_reg hμK_fin hμK_int using fun m ↦ exists_measure_on_compact L hpos (hK_comp m)
  choose ρK hρK_reg hρK_fin hρK_eq using fun m ↦ exists_add_measure_of_subset L hpos
    (hK_comp m) (hK_comp (m + 1)) (Set.monotone_accumulate (Nat.le_succ m))
    (hμK_int m) (hμK_int (m + 1))
  let ν : ℕ → Measure E := fun m ↦ (μK m).map Subtype.val
  let ρ : ℕ → Measure E := fun m ↦ (ρK m).map Subtype.val
  refine ⟨K, ν, ρ, hK_comp, fun _ ↦ inferInstance,
    fun _ ↦ Measure.InnerRegular.map_of_continuous continuous_subtypeVal,
    fun _ ↦ Measure.InnerRegular.map_of_continuous continuous_subtypeVal,
    fun m ↦ ?_, fun m ↦ ?_, fun m f hf ↦ ?_⟩
  · dsimp only [ν, ρ]
    rw [hρK_eq m, Measure.map_add _ _ measurable_subtypeVal,
      Measure.map_map (g := (Subtype.val : K (m + 1) → E)) measurable_subtypeVal
        (continuous_inclusion _).measurable]
    have hcomp : (Subtype.val : K (m + 1) → E) ∘ Set.inclusion (Set.monotone_accumulate
        (Nat.le_succ m)) = (Subtype.val : K m → E) := funext fun _ ↦ rfl
    rw [hcomp]
  · rw [Measure.map_apply measurable_subtypeVal (hK_comp m).isClosed.measurableSet.compl]
    simp [show ((↑) : K m → E) ⁻¹' (K m)ᶜ = ∅ by ext ⟨x, hx⟩; simp]
  · have hν_int : ∫ x, f x ∂(ν m) =
        compactUpper L (K m) (f.toContinuousMap.comp ⟨Subtype.val, continuous_subtypeVal⟩) := by
      rw [integral_map continuous_subtypeVal.aemeasurable f.continuous.aestronglyMeasurable]
      exact (hμK_int m _).trans
        (compactFunctional_eq_of_nonneg L hpos (hK_comp m)
          (g := f.toContinuousMap.comp ⟨Subtype.val, continuous_subtypeVal⟩) fun x ↦ hf x.val)
    rw [hν_int]
    exact ⟨sub_le_compactUpper_of_tight L hpos (hK_comp m) (hK_tight m) hf,
      compactUpper_le L hpos hf fun _ ↦ le_rfl⟩

/-- **Riesz–Markov–Kakutani theorem for tight positive linear functionals on `E →ᵇ ℝ`.**
On a normal Hausdorff space `E`, every positive linear functional `L : (E →ᵇ ℝ) →ₗ[ℝ] ℝ` that is
tight — for every `ε > 0`, there is a compact set `K ⊆ E` such that `L f ≤ ε` whenever
`0 ≤ f ≤ 1` vanishes on `K` — is represented by integration against a finite, regular, tight Borel
measure on `E`. -/
theorem exists_isTightMeasureSet_integral_eq (L : (E →ᵇ ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ f : E →ᵇ ℝ, 0 ≤ f → 0 ≤ L f)
    (htight : ∀ ε > 0, ∃ K : Set E, IsCompact K ∧
      ∀ f : E →ᵇ ℝ, 0 ≤ f → (∀ x, f x ≤ 1) → (∀ x ∈ K, f x = 0) → L f ≤ ε) :
    ∃ μ : Measure E, IsFiniteMeasure μ ∧ μ.Regular ∧ IsTightMeasureSet {μ} ∧
      ∀ f : E →ᵇ ℝ, ∫ x, f x ∂μ = L f := by
  obtain ⟨K, ν, ρ, hK_comp, hν_fin, hν_ir, hρ_ir, hν_step, hν_compl, hν_bounds⟩ :=
    exists_telescoping_measures L hpos htight
  let μ : Measure E := ν 0 + Measure.sum ρ
  have hμ_split (m : ℕ) : μ = ν m + Measure.sum (fun j ↦ ρ (m + j)) := by
    induction m with
    | zero => simp [μ]
    | succ m ih => rw [ih, sum_shift_eq ρ m, ← add_assoc, ← hν_step m]
  have hμ_lintegral (f : E →ᵇ ℝ) (hf : 0 ≤ f) :
      ∫⁻ x, ENNReal.ofReal (f x) ∂μ = ENNReal.ofReal (L f) := by
    have hlow : Tendsto (fun m : ℕ ↦ L f - (1 / (m + 1 : ℝ)) * ‖f‖) atTop (𝓝 (L f)) := by
      simpa [sub_zero, zero_mul] using tendsto_const_nhds.sub
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const ‖f‖)
    exact lintegral_ofReal_telescoping hν_step hf <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
        (fun m ↦ (hν_bounds m f hf).1) (fun m ↦ (hν_bounds m f hf).2)
  have hμ_univ : μ univ = ENNReal.ofReal (L 1) := by
    simpa using hμ_lintegral 1 (fun _ ↦ zero_le_one)
  have hμ_fin : IsFiniteMeasure μ := ⟨by rw [hμ_univ]; exact ENNReal.ofReal_lt_top⟩
  have hμ_tight : IsTightMeasureSet {μ} := isTightMeasureSet_telescoping hK_comp hν_compl
    hμ_split hμ_univ fun m ↦ by
      have hsub := (hν_bounds m 1 (fun _ ↦ zero_le_one)).1
      have hnorm1 : ‖(1 : E →ᵇ ℝ)‖ ≤ 1 :=
        (BoundedContinuousFunction.norm_le zero_le_one).2 fun _ ↦ by simp
      nlinarith [show (0 : ℝ) ≤ 1 / (m + 1 : ℝ) by positivity]
  have hμ_int_nonneg (f : E →ᵇ ℝ) (hf : 0 ≤ f) : ∫ x, f x ∂μ = L f :=
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hf) (hpos f hf)).1 <|
      (ofReal_integral_eq_lintegral_ofReal (f.integrable μ) (ae_of_all _ hf)).trans
        (hμ_lintegral f hf)
  refine ⟨μ, hμ_fin, inferInstance, hμ_tight, fun f ↦ ?_⟩
  let c : E →ᵇ ℝ := BoundedContinuousFunction.const E ‖f‖
  have h1 := hμ_int_nonneg (f + c) fun x ↦ neg_le_iff_add_nonneg.1 (f.neg_norm_le_apply x)
  have h2 := hμ_int_nonneg c fun _ ↦ norm_nonneg f
  rw [show ∫ x, (f + c) x ∂μ = ∫ x, f x ∂μ + ∫ x, c x ∂μ from
    integral_add (f.integrable μ) (c.integrable μ), map_add] at h1
  linarith

end TightMeasure

end LinearMap
