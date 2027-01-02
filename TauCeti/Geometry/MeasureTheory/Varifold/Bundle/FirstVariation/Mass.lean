/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.Bundle.FirstVariation.Basic
import TauCeti.MeasureTheory.Integral.InnerSection

/-!
# Locally bounded first variation on a Riemannian manifold

Let `V` be a `k`-varifold on a Riemannian manifold `M`, a measure on the Grassmann bundle of `TM`,
with first variation `δV` (`TauCeti.grassmannBundle.firstVariation`).

* `V` has **locally bounded first variation**
  (`TauCeti.grassmannBundle.HasLocallyBoundedFirstVariation`) when for each compact `K` there is
  `C` with `|δV(X)| ≤ C` for every `C¹` vector field `X` supported in `K` with `|X| ≤ 1`.
* The **total first variation** of a set `U` is
  `‖δV‖(U) = sup {δV(X) | X ∈ C¹_c(U), |X| ≤ 1} ∈ [0, ∞]`
  (`TauCeti.grassmannBundle.firstVariationMass`). It is defined for every varifold.

Here `‖δV‖(U)` is this supremum for every set `U`, open or not. When `V` has locally bounded first
variation it agrees on open sets with the total variation measure of `δV`, but on other sets it can
be smaller.

## Main results

* `TauCeti.grassmannBundle.abs_firstVariation_le_mul_firstVariationMass`:
  `|δV(X)| ≤ c ‖δV‖(U)` when `‖δV‖(U) < ∞` and `X` is a compactly supported `C¹` vector field
  with support in `U` and `|X| ≤ c`.
* `TauCeti.grassmannBundle.hasLocallyBoundedFirstVariation_iff_forall_isCompact` and
  `TauCeti.grassmannBundle.hasLocallyBoundedFirstVariation_iff_forall_isOpen`: `V` has locally
  bounded first variation if and only if `‖δV‖` is finite on compact sets, or on open sets with
  compact closure.
* `TauCeti.grassmannBundle.isStationary_iff_firstVariationMass_univ_eq_zero`: `V` is stationary if
  and only if `‖δV‖(M) = 0`.
* `TauCeti.grassmannBundle.firstVariationMass_le_measure`: if `|δV(X)| ≤ ∫ |X| dμ` for every
  compactly supported `C¹` field `X` with support in `U`, then `‖δV‖(U) ≤ μ(U)`.
* `TauCeti.grassmannBundle.hasLocallyBoundedFirstVariation_of_eq_integral_inner`: `V` has locally
  bounded first variation if `δV(X) = ∫ ⟪η, X⟫ dμ` for every such `X`, with `|η| ≤ 1` and `μ` finite
  on compact sets.
* `TauCeti.grassmannBundle.firstVariationMass_eq_zero_of_weight_eq_zero` and
  `TauCeti.grassmannBundle.firstVariationMass_compl_support_weight`: the supremum `‖δV‖(U)` is `0`
  when `U` has zero weight, and when `U` is the complement of `spt ‖V‖`. The first is not absolute
  continuity of the total variation measure of `δV` with respect to `‖V‖`, which fails in general.
* `TauCeti.grassmannBundle.firstVariationMass_add_le`,
  `TauCeti.grassmannBundle.firstVariationMass_smul`: `‖δ(V + V')‖ ≤ ‖δV‖ + ‖δV'‖` and
  `‖δ(cV)‖ = c ‖δV‖`.
* `TauCeti.grassmannBundle.HasLocallyBoundedFirstVariation.hasLocallyBoundedFirstVariation_add_iff`:
  if `V₁` has locally bounded first variation, then `V₁ + V₂` does if and only if `V₂` does.
* `TauCeti.grassmannBundle.firstVariationMass_restrict`: the part `V⌞W` of `V` over `W` has the
  total first variation of `V` on every `U ⊆ W`.
* `TauCeti.grassmannBundle.firstVariationMass_le_liminf`: lower semicontinuity of `‖δV‖(U)` under
  varifold convergence, and its consequence
  `TauCeti.grassmannBundle.hasLocallyBoundedFirstVariation_of_varifoldTendsto`.

The Euclidean case, for varifolds on open sets of a Euclidean space, is
`Euclidean.HasLocallyBoundedFirstVariation` and `Euclidean.firstVariationMass`.

## References

* W. K. Allard, *On the first variation of a varifold*, Ann. of Math. 95 (1972), Section 4.
* L. Simon, *Lectures on Geometric Measure Theory*, §39 and §40.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set
open scoped ENNReal Manifold NNReal RealInnerProductSpace Topology

namespace TauCeti.grassmannBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] {k : ℕ}

local notation "G" => grassmannBundle E (TangentSpace I : M → Type _)

/-! ### Definitions -/

/-- A varifold `V` on a Riemannian manifold has **locally bounded first variation** when for each
compact `K` there is `C` with `|δV(X)| ≤ C` for every `C¹` vector field `X` supported in `K` with
`|X| ≤ 1` (Simon, *Lectures on Geometric Measure Theory*, 39.3). -/
def HasLocallyBoundedFirstVariation (V : Measure (G k)) : Prop :=
  ∀ K : Set M, IsCompact K → ∃ C : ℝ, ∀ X : (x : M) → TangentSpace I x,
    ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) →
      tsupport (α := E) X ⊆ K → (∀ x, ‖X x‖ ≤ 1) → |firstVariation I V X| ≤ C

/-- Unfolding lemma for `TauCeti.grassmannBundle.HasLocallyBoundedFirstVariation`. -/
theorem hasLocallyBoundedFirstVariation_def (V : Measure (G k)) :
    HasLocallyBoundedFirstVariation I V ↔
      ∀ K : Set M, IsCompact K → ∃ C : ℝ, ∀ X : (x : M) → TangentSpace I x,
        ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) →
          tsupport (α := E) X ⊆ K → (∀ x, ‖X x‖ ≤ 1) → |firstVariation I V X| ≤ C :=
  (Iff.rfl)

/-- The **total first variation** `‖δV‖(U) = sup {δV(X) | X ∈ C¹_c(U), |X| ≤ 1}` of a set `U`, in
`[0, ∞]`. It is defined for every varifold. By Simon, *Lectures on Geometric Measure Theory*, 39.3,
it agrees on open sets with the total variation measure of `δV` when `V` has locally bounded first
variation. It need not agree on other sets: in positive dimension no nonzero continuous field is
supported in a single point, so it is `0` there, while the measure can have an atom. -/
def firstVariationMass (V : Measure (G k)) (U : Set M) : ℝ≥0∞ :=
  ⨆ (X : (x : M) → TangentSpace I x)
    (_ : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (_ : HasCompactSupport (β := E) X) (_ : tsupport (α := E) X ⊆ U) (_ : ∀ x, ‖X x‖ ≤ 1),
      ENNReal.ofReal (firstVariation I V X)

/-- Unfolding lemma for `TauCeti.grassmannBundle.firstVariationMass`. -/
theorem firstVariationMass_def (V : Measure (G k)) (U : Set M) :
    firstVariationMass I V U = ⨆ (X : (x : M) → TangentSpace I x)
      (_ : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
      (_ : HasCompactSupport (β := E) X) (_ : tsupport (α := E) X ⊆ U) (_ : ∀ x, ‖X x‖ ≤ 1),
        ENNReal.ofReal (firstVariation I V X) :=
  (rfl)

variable {I} {V V₁ V₂ : Measure (grassmannBundle E (TangentSpace I : M → Type _) k)}
  {U U' W : Set M} {X : (x : M) → TangentSpace I x}

/-! ### The total first variation -/

/-- Every admissible vector field bounds the total first variation from below. -/
theorem ofReal_firstVariation_le_firstVariationMass
    (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hXc : HasCompactSupport (β := E) X) (hXU : tsupport (α := E) X ⊆ U) (hX1 : ∀ x, ‖X x‖ ≤ 1) :
    ENNReal.ofReal (firstVariation I V X) ≤ firstVariationMass I V U :=
  le_iSup_of_le X (le_iSup₂_of_le hX hXc (le_iSup₂_of_le hXU hX1 le_rfl))

/-- The total first variation of `U` is at most `a` if and only if every admissible vector field
`X` has `δV(X) ≤ a`. -/
theorem firstVariationMass_le_iff {a : ℝ≥0∞} :
    firstVariationMass I V U ≤ a ↔ ∀ X : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) →
        HasCompactSupport (β := E) X → tsupport (α := E) X ⊆ U → (∀ x, ‖X x‖ ≤ 1) →
          ENNReal.ofReal (firstVariation I V X) ≤ a := by
  simp only [firstVariationMass_def, iSup_le_iff]

/-- The total first variation is monotone in the set. -/
@[gcongr]
theorem firstVariationMass_mono (h : U ⊆ U') :
    firstVariationMass I V U ≤ firstVariationMass I V U' :=
  firstVariationMass_le_iff.2 fun _ hX hXc hXU hX1 ↦
    ofReal_firstVariation_le_firstVariationMass hX hXc (hXU.trans h) hX1

/-- The total first variation of the empty set is `0`. -/
@[simp]
theorem firstVariationMass_empty (V : Measure (G k)) : firstVariationMass I V ∅ = 0 := by
  refine nonpos_iff_eq_zero.1 (firstVariationMass_le_iff.2 fun X _ _ hX _ ↦ ?_)
  have hX0 : X = 0 := funext fun x ↦ image_eq_zero_of_notMem_tsupport (α := E) fun hx ↦ hX hx
  simp [hX0]

/-- **The bound by the total first variation.** If `‖δV‖(U) < ∞` and `X` is a compactly
supported `C¹` vector field with support in `U` and `|X| ≤ c`, then `|δV(X)| ≤ c ‖δV‖(U)`. -/
theorem abs_firstVariation_le_mul_firstVariationMass (hU : firstVariationMass I V U ≠ ∞)
    (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hXc : HasCompactSupport (β := E) X) (hXU : tsupport (α := E) X ⊆ U) {c : ℝ≥0}
    (hc : ∀ x, ‖X x‖ ≤ c) :
    |firstVariation I V X| ≤ c * (firstVariationMass I V U).toReal := by
  rcases eq_or_ne c 0 with rfl | hc0
  · have hX0 : X = 0 := funext fun x ↦ norm_le_zero_iff.1 (by simpa using hc x)
    simp [hX0]
  have hcpos : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc0)
  -- Test with `a • X` for `a = c⁻¹` and `a = -c⁻¹`.
  have key (a : ℝ) (ha : |a| = (c : ℝ)⁻¹) :
      a * firstVariation I V X ≤ (firstVariationMass I V U).toReal := by
    rw [← firstVariation_const_smul I V a (hX.mdifferentiable one_ne_zero)]
    refine (ENNReal.ofReal_le_iff_le_toReal hU).1 (ofReal_firstVariation_le_firstVariationMass
      (hX.const_smul_section (a := a)) (hXc.smul_left (f := fun _ ↦ a))
      ((tsupport_smul_subset_right (fun _ : M ↦ a) (g := (X : M → E))).trans hXU) fun x ↦ ?_)
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, ha]
    exact (inv_mul_le_one₀ hcpos).2 (hc x)
  have h₁ := key (c : ℝ)⁻¹ (abs_of_pos (inv_pos.2 hcpos))
  have h₂ := key (-(c : ℝ)⁻¹) (by rw [abs_neg, abs_of_pos (inv_pos.2 hcpos)])
  rw [inv_mul_le_iff₀ hcpos] at h₁
  rw [neg_mul, ← mul_neg, inv_mul_le_iff₀ hcpos] at h₂
  exact abs_le.2 ⟨by linarith, h₁⟩

/-! ### Locally bounded first variation and stationarity -/

/-- **Local boundedness through the total first variation.** A varifold has locally bounded first
variation if and only if `‖δV‖(K) < ∞` for every compact `K`. -/
theorem hasLocallyBoundedFirstVariation_iff_forall_isCompact :
    HasLocallyBoundedFirstVariation I V ↔
      ∀ K : Set M, IsCompact K → firstVariationMass I V K ≠ ∞ := by
  rw [hasLocallyBoundedFirstVariation_def]
  refine forall₂_congr fun K hK ↦ ⟨fun ⟨C, hC⟩ ↦ ?_, fun h ↦
    ⟨(firstVariationMass I V K).toReal, fun X hX hXK hX1 ↦ ?_⟩⟩
  · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (firstVariationMass_le_iff.2
      fun X hX _ hXK hX1 ↦ ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC X hX hXK hX1)))
  · simpa using abs_firstVariation_le_mul_firstVariationMass (c := 1) h hX
      (hK.of_isClosed_subset (isClosed_tsupport _) hXK) hXK (by simpa using hX1)

/-- A varifold with locally bounded first variation has finite total first variation on every
subset of a compact set. -/
theorem HasLocallyBoundedFirstVariation.firstVariationMass_ne_top
    (hV : HasLocallyBoundedFirstVariation I V) {K : Set M} (hK : IsCompact K) (hUK : U ⊆ K) :
    firstVariationMass I V U ≠ ∞ :=
  ne_top_of_le_ne_top (hasLocallyBoundedFirstVariation_iff_forall_isCompact.1 hV K hK)
    (firstVariationMass_mono hUK)

/-- On a Hausdorff manifold, a varifold has locally bounded first variation if and only if
`‖δV‖(U) < ∞` for every open `U` with compact closure. -/
theorem hasLocallyBoundedFirstVariation_iff_forall_isOpen [T2Space M] :
    HasLocallyBoundedFirstVariation I V ↔
      ∀ U : Set M, IsOpen U → IsCompact (closure U) → firstVariationMass I V U ≠ ∞ := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  refine ⟨fun h U _ hU ↦ h.firstVariationMass_ne_top hU subset_closure, fun h ↦
    hasLocallyBoundedFirstVariation_iff_forall_isCompact.2 fun K hK ↦ ?_⟩
  obtain ⟨U, hUo, hKU, hU⟩ := exists_isOpen_superset_and_isCompact_closure hK
  exact ne_top_of_le_ne_top (h U hUo hU) (firstVariationMass_mono hKU)

/-- A stationary varifold has total first variation `0` on every set. -/
theorem IsStationary.firstVariationMass_eq_zero (h : IsStationary I V) (U : Set M) :
    firstVariationMass I V U = 0 :=
  nonpos_iff_eq_zero.1 (firstVariationMass_le_iff.2 fun X hX hXc _ _ ↦ by
    simp [(isStationary_iff I V).1 h X hX hXc])

/-- A stationary varifold has locally bounded first variation. -/
theorem IsStationary.hasLocallyBoundedFirstVariation (h : IsStationary I V) :
    HasLocallyBoundedFirstVariation I V :=
  hasLocallyBoundedFirstVariation_iff_forall_isCompact.2 fun K _ ↦ by
    simp [h.firstVariationMass_eq_zero K]

/-- **Stationarity is the vanishing of the total first variation.** -/
theorem isStationary_iff_firstVariationMass_univ_eq_zero :
    IsStationary I V ↔ firstVariationMass I V univ = 0 := by
  refine ⟨fun h ↦ h.firstVariationMass_eq_zero univ, fun h ↦
    (isStationary_iff I V).2 fun X hX hXc ↦ ?_⟩
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
      (F := E) (V := (TangentSpace I : M → Type _))
  have hsupp : HasCompactSupport fun x ↦ ‖X x‖ := hXc.mono' fun x hx ↦
    subset_tsupport (α := E) X fun hX0 ↦ hx (norm_eq_zero.2 hX0)
  obtain ⟨c, hc⟩ :=
    hX.continuous.norm_bundle_of_continuousFiberNorm.bounded_above_of_compact_support hsupp
  have := abs_firstVariation_le_mul_firstVariationMass (c := c.toNNReal)
    (h ▸ ENNReal.zero_ne_top) hX hXc (subset_univ _)
    fun x ↦ (by simpa using hc x : ‖X x‖ ≤ c).trans (Real.le_coe_toNNReal c)
  rw [h, ENNReal.toReal_zero, mul_zero] at this
  exact abs_nonpos_iff.1 this

/-- The zero varifold has total first variation `0` on every set. -/
@[simp]
theorem firstVariationMass_zero (U : Set M) : firstVariationMass I (0 : Measure (G k)) U = 0 :=
  (isStationary_zero I).firstVariationMass_eq_zero U

/-- A varifold of `0`-planes has total first variation `0` on every set. -/
@[simp]
theorem firstVariationMass_zero_dim (V : Measure (G 0)) (U : Set M) :
    firstVariationMass I V U = 0 :=
  (isStationary_zero_dim I V).firstVariationMass_eq_zero U

/-! ### Domination by a measure on the base -/

section Domination

variable [MeasurableSpace M] {μ : Measure M}

/-- **Domination of the total first variation.** If `|δV(X)| ≤ ∫ |X| dμ` for every compactly
supported `C¹` field `X` with support in `U`, then `‖δV‖(U) ≤ μ(U)`. -/
theorem firstVariationMass_le_measure
    (h : ∀ X : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) →
        HasCompactSupport (β := E) X → tsupport (α := E) X ⊆ U →
          ‖firstVariation I V X‖ₑ ≤ ∫⁻ x, ‖X x‖ₑ ∂μ) :
    firstVariationMass I V U ≤ μ U := by
  refine firstVariationMass_le_iff.2 fun X hX hXc hXU hX1 ↦ ?_
  refine (Real.ofReal_le_eNorm _).trans ((h X hX hXc hXU).trans (lintegral_le_meas (fun x ↦ ?_)
    fun x hx ↦ ?_))
  · rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 (hX1 x)
  · have hX0 : X x = 0 := image_eq_zero_of_notMem_tsupport (α := E) fun h ↦ hx (hXU h)
    simp [hX0]

/-- If `|δV(X)| ≤ ∫ |X| dμ` for every compactly supported `C¹` field `X`, for a measure `μ` finite
on compact sets, then `V` has locally bounded first variation. -/
theorem hasLocallyBoundedFirstVariation_of_eNorm_firstVariation_le [IsFiniteMeasureOnCompacts μ]
    (h : ∀ X : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) →
        HasCompactSupport (β := E) X → ‖firstVariation I V X‖ₑ ≤ ∫⁻ x, ‖X x‖ₑ ∂μ) :
    HasLocallyBoundedFirstVariation I V :=
  hasLocallyBoundedFirstVariation_iff_forall_isCompact.2 fun _ hK ↦
    ne_top_of_le_ne_top hK.measure_lt_top.ne
      (firstVariationMass_le_measure fun X hX hXc _ ↦ h X hX hXc)

/-- **Locally bounded first variation from an integral representation.** If
`δV(X) = ∫ ⟪η, X⟫ dμ` for every compactly supported `C¹` vector field `X`, for a measure `μ` finite
on compact sets and a field `η` of norm at most one `μ`-almost everywhere, then `V` has locally
bounded first variation. -/
theorem hasLocallyBoundedFirstVariation_of_eq_integral_inner [IsFiniteMeasureOnCompacts μ]
    {η : (x : M) → TangentSpace I x} (hη : ∀ᵐ x ∂μ, ‖η x‖ ≤ 1)
    (h : ∀ X : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) →
        HasCompactSupport (β := E) X → firstVariation I V X = ∫ x, ⟪η x, X x⟫ ∂μ) :
    HasLocallyBoundedFirstVariation I V :=
  hasLocallyBoundedFirstVariation_of_eNorm_firstVariation_le fun X hX hXc ↦
    (h X hX hXc) ▸ eNorm_integral_inner_le_lintegral_eNorm hη X

end Domination

/-! ### Dependence on the varifold -/

/-- **Subadditivity in the varifold.** `‖δ(V₁ + V₂)‖(U) ≤ ‖δV₁‖(U) + ‖δV₂‖(U)`. -/
theorem firstVariationMass_add_le (U : Set M) :
    firstVariationMass I (V₁ + V₂) U ≤ firstVariationMass I V₁ U + firstVariationMass I V₂ U := by
  refine firstVariationMass_le_iff.2 fun X hX hXc hXU hX1 ↦ ?_
  by_cases h : Integrable (tangentialDivergence I X) (V₁ + V₂)
  · rw [firstVariation_def, integral_add_measure h.left_of_add_measure h.right_of_add_measure,
      ← firstVariation_def, ← firstVariation_def]
    exact ENNReal.ofReal_add_le.trans (add_le_add
      (ofReal_firstVariation_le_firstVariationMass hX hXc hXU hX1)
      (ofReal_firstVariation_le_firstVariationMass hX hXc hXU hX1))
  · simp [firstVariation_def, integral_undef h]

/-- Sums of varifolds with locally bounded first variation have locally bounded first
variation. -/
theorem HasLocallyBoundedFirstVariation.add (h₁ : HasLocallyBoundedFirstVariation I V₁)
    (h₂ : HasLocallyBoundedFirstVariation I V₂) : HasLocallyBoundedFirstVariation I (V₁ + V₂) :=
  hasLocallyBoundedFirstVariation_iff_forall_isCompact.2 fun K hK ↦
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2
      ⟨h₁.firstVariationMass_ne_top hK subset_rfl, h₂.firstVariationMass_ne_top hK subset_rfl⟩)
      (firstVariationMass_add_le K)

/-- If `V₁` has locally bounded first variation, then `V₁ + V₂` has locally bounded first variation
if and only if `V₂` does. -/
theorem HasLocallyBoundedFirstVariation.hasLocallyBoundedFirstVariation_add_iff
    [IsFiniteMeasureOnCompacts V₁] (h₁ : HasLocallyBoundedFirstVariation I V₁) :
    HasLocallyBoundedFirstVariation I (V₁ + V₂) ↔ HasLocallyBoundedFirstVariation I V₂ := by
  refine ⟨fun h ↦ (hasLocallyBoundedFirstVariation_def I V₂).2 fun K hK ↦ ?_, h₁.add⟩
  obtain ⟨C, hC⟩ := (hasLocallyBoundedFirstVariation_def I _).1 h K hK
  obtain ⟨C₁, hC₁⟩ := (hasLocallyBoundedFirstVariation_def I V₁).1 h₁ K hK
  refine ⟨C + C₁, fun X hX hXK hX1 ↦ ?_⟩
  have h₀ := hC X hX hXK hX1
  have h₀₁ := hC₁ X hX hXK hX1
  by_cases hi : Integrable (tangentialDivergence I X) V₂
  · have hadd : firstVariation I (V₁ + V₂) X = firstVariation I V₁ X + firstVariation I V₂ X := by
      simpa only [firstVariation_def] using integral_add_measure (integrable_tangentialDivergence I
        V₁ hX (hK.of_isClosed_subset (isClosed_tsupport _) hXK)) hi
    rw [eq_sub_of_add_eq' hadd.symm]
    exact (abs_sub _ _).trans (add_le_add h₀ h₀₁)
  · rw [firstVariation_def, integral_undef hi, abs_zero]
    exact add_nonneg ((abs_nonneg _).trans h₀) ((abs_nonneg _).trans h₀₁)

/-- **Homogeneity in the varifold.** `‖δ(cV)‖(U) = c ‖δV‖(U)` for `c ≥ 0`. -/
@[simp]
theorem firstVariationMass_smul (c : ℝ≥0) (V : Measure (G k)) (U : Set M) :
    firstVariationMass I (c • V) U = c * firstVariationMass I V U := by
  simp only [firstVariationMass_def, firstVariation_smul_measure, NNReal.smul_def, smul_eq_mul,
    ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.mul_iSup]

/-- For `c ≠ 0`, `cV` has locally bounded first variation if and only if `V` does. -/
theorem hasLocallyBoundedFirstVariation_smul_iff {c : ℝ≥0} (hc : c ≠ 0) :
    HasLocallyBoundedFirstVariation I (c • V) ↔ HasLocallyBoundedFirstVariation I V := by
  simp [hasLocallyBoundedFirstVariation_iff_forall_isCompact, ENNReal.mul_eq_top, hc]

/-- Nonnegative multiples of a varifold with locally bounded first variation have locally bounded
first variation. -/
theorem HasLocallyBoundedFirstVariation.smul (hV : HasLocallyBoundedFirstVariation I V) (c : ℝ≥0) :
    HasLocallyBoundedFirstVariation I (c • V) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using (isStationary_zero I).hasLocallyBoundedFirstVariation
  · exact (hasLocallyBoundedFirstVariation_smul_iff hc).2 hV

/-! ### Locality -/

/-- **Total first variation of a restriction.** The part `V⌞W` of `V` over `W` has the total first
variation of `V` on every `U ⊆ W`. -/
theorem firstVariationMass_restrict (V : Measure (G k)) (hUW : U ⊆ W) :
    firstVariationMass I (V.restrict (proj ⁻¹' W)) U = firstVariationMass I V U := by
  simp only [firstVariationMass_def]
  refine iSup_congr fun X ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ iSup_congr fun hXU ↦ ?_
  rw [firstVariation_restrict I V (hXU.trans hUW)]

section Weight

variable [MeasurableSpace M] [BorelSpace M]

/-- **Locality of the total first variation.** If `U` has zero weight, then the supremum `‖δV‖(U)`
over the fields supported in `U` is `0`. For `U` not open this says nothing about the total
variation measure of `δV`, which need not be absolutely continuous with respect to `‖V‖`: for a line
segment in the plane it has atoms at the two endpoints, which have zero weight. -/
theorem firstVariationMass_eq_zero_of_weight_eq_zero (h : weight V U = 0) :
    firstVariationMass I V U = 0 :=
  nonpos_iff_eq_zero.1 (firstVariationMass_le_iff.2 fun X _ _ hXU _ ↦ by
    simp [firstVariation_eq_zero_of_weight_eq_zero I h hXU])

/-- The total first variation vanishes off the support `spt ‖V‖` of the weight. -/
@[simp]
theorem firstVariationMass_compl_support_weight (V : Measure (G k)) :
    firstVariationMass I V (weight V).supportᶜ = 0 :=
  nonpos_iff_eq_zero.1 (firstVariationMass_le_iff.2 fun X _ hXc hXU _ ↦ by
    simp [firstVariation_eq_zero_of_weight_eq_zero I
      (Measure.measure_eq_zero_of_isCompact_subset_compl_support hXc hXU) subset_rfl])

end Weight

/-! ### Varifold convergence -/

/-- **Lower semicontinuity of the total first variation** (Simon, *Lectures on Geometric Measure
Theory*, 40.7(1)). If `V_j → V` as varifolds, then `‖δV‖(U) ≤ lim inf_j ‖δV_j‖(U)` for every
set `U`. -/
theorem firstVariationMass_le_liminf {V : ℕ → Measure (G k)} {V₀ : Measure (G k)}
    (h : VarifoldTendsto V V₀) (U : Set M) :
    firstVariationMass I V₀ U ≤ liminf (fun j ↦ firstVariationMass I (V j) U) atTop := by
  refine firstVariationMass_le_iff.2 fun X hX hXc hXU hX1 ↦ ?_
  rw [← ((ENNReal.continuous_ofReal.tendsto _).comp
    (tendsto_firstVariation I h hX hXc)).liminf_eq]
  exact liminf_le_liminf (.of_forall fun j ↦
    ofReal_firstVariation_le_firstVariationMass hX hXc hXU hX1)

/-- **Local bounds pass to varifold limits.** On a Hausdorff manifold, if `V_j → V` and
`lim inf_j ‖δV_j‖(U) < ∞` for every open `U` with compact closure, then `V` has locally bounded
first variation. -/
theorem hasLocallyBoundedFirstVariation_of_varifoldTendsto [T2Space M] {V : ℕ → Measure (G k)}
    {V₀ : Measure (G k)} (h : VarifoldTendsto V V₀)
    (hV : ∀ U : Set M, IsOpen U → IsCompact (closure U) →
      liminf (fun j ↦ firstVariationMass I (V j) U) atTop ≠ ∞) :
    HasLocallyBoundedFirstVariation I V₀ :=
  hasLocallyBoundedFirstVariation_iff_forall_isOpen.2 fun U hU hUc ↦
    ne_top_of_le_ne_top (hV U hU hUc) (firstVariationMass_le_liminf h U)

end TauCeti.grassmannBundle
