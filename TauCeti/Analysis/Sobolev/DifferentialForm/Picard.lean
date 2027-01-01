/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.HilbertComplex.Basic
public import TauCeti.Analysis.Sobolev.DifferentialForm.Adjoint
import Mathlib.Algebra.Module.Submodule.EqLocus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.DifferentialForm.Localization

/-!
# Localization of Picard compactness

The joint graph domain for the relative boundary condition consists of a form `u` with
zero tangential boundary values and its Hodge star `⋆u`, both with square-integrable
exterior derivatives. The maximum of the two graph norms controls `u`, `du` and `δu`.
This description includes degree zero and top degree. In positive degree
`Orientation.isCompactOperator_relativeHodgeInclusion_iff_compactProperty` identifies
compactness of this inclusion with `LinearPMap.CompactProperty` for the minimal complex.

Following the localization in R. Picard, *An elementary proof for a compact imbedding
result in generalized electromagnetic theory*, Math. Z. 187 (1984), Chapter 3, compactness
of the inclusion into `L²` on a bounded open set follows from compactness on its
intersections with members of an open cover of its closure. Scalar cutoffs commute with
the pointwise star. Only the first component needs a boundary condition on each patch.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace TauCeti WpForm
open scoped ContDiff

namespace Orientation

variable {n k l : ℕ} (o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n))
  {Ω U : Opens (EuclideanSpace ℝ (Fin n))}

variable (Ω) in
/-- The relative graph domain `HΛᵏ₀(Ω) ∩ H*Λᵏ(Ω)`, represented by the pair `(u, ⋆u)` with
the maximum of the two Sobolev norms. -/
def relativeHodgeSubmodule (hkl : k + l = n) :
    ClosedSubmodule ℝ (HForm0 volume Ω k × HForm volume Ω l) :=
  let star := (o.lpFormHodgeStar (Ω := Ω) (p := 2) hkl).toContinuousLinearEquiv
  let A := value ∘L ContinuousLinearMap.snd ℝ (HForm0 volume Ω k) (HForm volume Ω l)
  let B := star.toContinuousLinearMap ∘L value ∘L (WpForm0 volume Ω 2 k).subtypeL ∘L
    ContinuousLinearMap.fst ℝ (HForm0 volume Ω k) (HForm volume Ω l)
  { toSubmodule := A.toLinearMap.eqLocus B.toLinearMap
    isClosed' := isClosed_eq A.continuous B.continuous }

/-- The second form must represent the Hodge star of the first. -/
@[simp]
theorem mem_relativeHodgeSubmodule_iff (hkl : k + l = n)
    {z : HForm0 volume Ω k × HForm volume Ω l} :
    z ∈ o.relativeHodgeSubmodule Ω hkl ↔
      value z.2 = o.lpFormHodgeStar hkl (value z.1) :=
  Iff.rfl

variable (Ω) in
/-- Inclusion of the relative graph domain in the space of square-integrable forms. -/
def relativeHodgeInclusion (hkl : k + l = n) :
    (o.relativeHodgeSubmodule Ω hkl).toSubmodule →L[ℝ] LpForm Ω 2 k :=
  value ∘L (WpForm0 volume Ω 2 k).subtypeL ∘L
    ContinuousLinearMap.fst ℝ (HForm0 volume Ω k) (HForm volume Ω l) ∘L
    (o.relativeHodgeSubmodule Ω hkl).toSubmodule.subtypeL

@[simp]
theorem relativeHodgeInclusion_apply (hkl : k + l = n)
    (z : (o.relativeHodgeSubmodule Ω hkl).toSubmodule) :
    o.relativeHodgeInclusion Ω hkl z = value z.val.1 := (rfl)

/-- The underlying `L²` form determines the entire pair, including both weak derivatives. -/
theorem relativeHodgeInclusion_injective (hkl : k + l = n) :
    Function.Injective (o.relativeHodgeInclusion Ω hkl) := by
  intro x y h
  rw [relativeHodgeInclusion_apply, relativeHodgeInclusion_apply] at h
  refine Subtype.ext (Prod.ext (Subtype.ext (WpForm.ext h)) (WpForm.ext ?_))
  rw [(o.mem_relativeHodgeSubmodule_iff hkl).mp x.property,
    (o.mem_relativeHodgeSubmodule_iff hkl).mp y.property, h]

/-- A smooth cutoff whose closed support in `Ω` lies in the patch gives a bounded localization
of the relative graph domain. No regularity of either boundary is required. -/
theorem exists_relativeHodgeInclusion_restrict_smul (hkl : k + l = n)
    {ζ : EuclideanSpace ℝ (Fin n) → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ)
    (hs : tsupport ζ ∩ Ω ⊆ U) :
    ∃ T : (o.relativeHodgeSubmodule Ω hkl).toSubmodule →L[ℝ]
        (o.relativeHodgeSubmodule (Ω ⊓ U) hkl).toSubmodule,
      ∀ z, o.relativeHodgeInclusion (Ω ⊓ U) hkl (T z) =ᵐ[volume.restrict (↑(Ω ⊓ U) : Set _)]
        fun x ↦ ζ x • o.relativeHodgeInclusion Ω hkl z x := by
  have hU : Ω ⊓ U ≤ Ω := inf_le_left
  have hb := hζ.continuous.memLp_of_hasCompactSupport
    (μ := volume.restrict (↑(Ω ⊓ U) : Set _)) (p := ⊤) hc
  have hd := (hζ.continuous_fderiv (by simp)).memLp_of_hasCompactSupport
    (μ := volume.restrict (↑(Ω ⊓ U) : Set _)) (p := ⊤) (hc.fderiv ℝ)
  obtain ⟨A, hA⟩ := WpForm0.exists_restrict_smul (p := 2) (k := k) hU hζ.contDiffOn hb hd
    (fun _ hx ↦ ⟨hx.2, hs hx⟩)
  obtain ⟨B, hB⟩ := WpForm.exists_restrict_smul (p := 2) (k := l) hU hζ.contDiffOn hb hd
  have hmem (z : (o.relativeHodgeSubmodule Ω hkl).toSubmodule) :
      (A z.val.1, B z.val.2) ∈ o.relativeHodgeSubmodule (Ω ⊓ U) hkl := by
    apply (o.mem_relativeHodgeSubmodule_iff hkl).mpr
    apply Lp.ext
    have hz := (o.mem_relativeHodgeSubmodule_iff hkl).mp z.property
    refine (hB z.val.2).trans ?_
    rw [hz]
    filter_upwards [hA z.val.1, o.coeFn_lpFormHodgeStar (p := 2) hkl (value (A z.val.1).val),
      ae_restrict_of_ae_restrict_of_subset hU
        (o.coeFn_lpFormHodgeStar (p := 2) hkl (value z.val.1.val))] with x hx hy hz'
    rw [hy, hx, hz', map_smul]
  let i := (o.relativeHodgeSubmodule Ω hkl).toSubmodule.subtypeL
  exact ⟨((A.prodMap B) ∘L i).codRestrict _ hmem, fun z ↦ hA z.val.1⟩

/-- If the relative inclusion on a patch is compact, multiplication by a smooth cutoff
supported there relative to `Ω` is compact from the global graph domain to the global `L²` space. -/
theorem exists_isCompactOperator_relativeHodgeInclusion_smul (hkl : k + l = n)
    {ζ : EuclideanSpace ℝ (Fin n) → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ)
    (hs : tsupport ζ ∩ Ω ⊆ U) (h : IsCompactOperator (o.relativeHodgeInclusion (Ω ⊓ U) hkl)) :
    ∃ T : (o.relativeHodgeSubmodule Ω hkl).toSubmodule →L[ℝ] LpForm Ω 2 k,
      IsCompactOperator T ∧ ∀ z, T z =ᵐ[volume.restrict Ω]
        fun x ↦ ζ x • o.relativeHodgeInclusion Ω hkl z x := by
  obtain ⟨A, hA⟩ := o.exists_relativeHodgeInclusion_restrict_smul (Ω := Ω) hkl hζ hc hs
  have hU : Ω ⊓ U ≤ Ω := inf_le_left
  let E : LpForm (Ω ⊓ U) 2 k →L[ℝ] LpForm Ω 2 k :=
    (extendByZeroLpₗᵢ ℝ volume (Ω ⊓ U).isOpen.nullMeasurableSet hU).toContinuousLinearMap
  refine ⟨E ∘L o.relativeHodgeInclusion (Ω ⊓ U) hkl ∘L A, (h.comp_clm A).clm_comp E, ?_⟩
  intro z
  refine coeFn_extendByZeroLpₗᵢ_of_ae_eq ℝ (Ω ⊓ U).isOpen.nullMeasurableSet hU ?_ (hA z)
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx hnot
  have hxU : x ∉ U := fun h ↦ hnot ⟨hx, h⟩
  rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hxU (hs ⟨h, hx⟩)), zero_smul]

/-- **Localization of Picard compactness.** Let open patches cover the closure of a bounded
open set. If the relative graph domain embeds compactly in `L²` on each intersection with
a patch, then it embeds compactly on the original open set. This includes the end degrees. -/
theorem isCompactOperator_relativeHodgeInclusion_of_cover (hkl : k + l = n)
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ι : Type*} (U : ι → Opens (EuclideanSpace ℝ (Fin n)))
    (hcover : closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ ⋃ i, (U i : Set _))
    (h : ∀ i, IsCompactOperator (o.relativeHodgeInclusion (Ω ⊓ U i) hkl)) :
    IsCompactOperator (o.relativeHodgeInclusion Ω hkl) := by
  obtain ⟨s, ζ, hζ, -, -, hsum⟩ :=
    hb.isCompact_closure.exists_contDiff_tsupport_subset_finset_sum_eq_one
      (fun i ↦ (U i).isOpen) hcover
  choose T hT hval using fun i ↦ o.exists_isCompactOperator_relativeHodgeInclusion_smul
    hkl (hζ i).1 (hζ i).2.1 (Set.inter_subset_left.trans (hζ i).2.2) (h i)
  have heq : o.relativeHodgeInclusion Ω hkl = ∑ i ∈ s, T i := by
    refine ContinuousLinearMap.ext fun z ↦ Lp.ext ?_
    rw [sum_apply]
    symm
    refine (Lp.coeFn_fun_finsetSum s _).trans ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
      (ae_ball_iff s.countable_toSet).mpr (fun i _ ↦ hval i z)] with x hx he
    rw [Finset.sum_congr rfl (fun i hi ↦ he i hi), ← Finset.sum_smul,
      hsum x (subset_closure hx), one_smul]
  rw [heq]
  let : ContinuousConstSMul ℝ (LpForm Ω 2 k) := ContinuousSMul.continuousConstSMul
  exact (compactOperator (RingHom.id ℝ) _ _).sum_mem fun i _ ↦ hT i

/-! ### Relation with the Hilbert complex -/

open scoped LinearPMap

/-- The relative domain consists of minimal-domain forms with star in the maximal domain. -/
theorem mem_range_relativeHodgeInclusion_iff (hkl : k + l = n) {u : LpForm Ω 2 k} :
    u ∈ (o.relativeHodgeInclusion Ω hkl).range ↔
      u ∈ (weakExtDerivPMap₀ volume Ω 2 k).domain ∧
      o.lpFormHodgeStar hkl u ∈ (weakExtDerivPMap volume Ω 2 l).domain := by
  rw [mem_domain_weakExtDerivPMap₀_iff, mem_domain_weakExtDerivPMap_iff]
  constructor
  · rintro ⟨z, rfl⟩
    rw [ContinuousLinearMap.coe_coe, relativeHodgeInclusion_apply]
    exact ⟨⟨z.val.1, rfl⟩, z.val.2, (o.mem_relativeHodgeSubmodule_iff hkl).mp z.property⟩
  · rintro ⟨⟨a, rfl⟩, b, hb⟩
    exact ⟨⟨(a, b), (o.mem_relativeHodgeSubmodule_iff hkl).mpr hb⟩, rfl⟩

-- Separate the norm comparison for pairs of jets from the identification of the
-- codifferential. This avoids expanding the Euclidean space instances in the comparison.
private theorem isCompactOperator_iff_isCompact_jet_bounds
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure] {W : Opens V}
    {P : Submodule ℝ (HForm0 μ W k × HForm μ W l)}
    (J : P →L[ℝ] Lp (Covector V k) 2 (μ.restrict W)) :
    IsCompactOperator J ↔ IsCompact (closure {u | ∃ z : P, J z = u ∧
      ‖value z.val.1.val‖ ≤ 1 ∧ ‖extDeriv z.val.1.val‖ ≤ 1 ∧
      ‖value z.val.2‖ ≤ 1 ∧ ‖extDeriv z.val.2‖ ≤ 1}) := by
  -- Cache the normed space instances for the nested submodules of the jet spaces.
  let : NormedSpace ℝ (HForm0 μ W k) := inferInstance
  let : NormedSpace ℝ (HForm μ W l) := inferInstance
  let : SeminormedAddCommGroup (HForm0 μ W k × HForm μ W l) := inferInstance
  let : NormedSpace ℝ (HForm0 μ W k × HForm μ W l) := Prod.normedSpace
  let : NormedSpace ℝ P := Submodule.normedSpace P
  have hball (r : ℝ) (hr : 0 < r) :
      IsCompactOperator J ↔ IsCompact (closure (J '' Metric.closedBall 0 r)) :=
    isCompactOperator_iff_isCompact_closure_image_closedBall J.toLinearMap hr
  constructor
  · intro h
    refine ((hball 2 zero_lt_two).mp h).of_isClosed_subset isClosed_closure (closure_mono ?_)
    rintro _ ⟨z, rfl, ha, hda, hb, hdb⟩
    refine ⟨z, ?_, rfl⟩
    rw [mem_closedBall_zero_iff, ← Submodule.norm_coe, Prod.norm_def]
    refine max_le ((norm_le_norm_value_add_norm_extDeriv z.val.1.val).trans ?_)
      ((norm_le_norm_value_add_norm_extDeriv z.val.2).trans ?_)
    · exact (add_le_add ha hda).trans (by norm_num)
    · exact (add_le_add hb hdb).trans (by norm_num)
  · intro h
    refine (hball 1 one_pos).mpr (h.of_isClosed_subset isClosed_closure (closure_mono ?_))
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_iff, ← Submodule.norm_coe, Prod.norm_def, max_le_iff] at hz
    exact ⟨z, rfl, (norm_value_le z.val.1.val).trans hz.1,
      (norm_extDeriv_le z.val.1.val).trans hz.1, (norm_value_le z.val.2).trans hz.2,
      (norm_extDeriv_le z.val.2).trans hz.2⟩

/-- **Picard compactness in Hilbert-complex form.** In positive degree compactness of the
relative inclusion is exactly the unweighted compactness property of the minimal de Rham
complex. -/
theorem isCompactOperator_relativeHodgeInclusion_iff_compactProperty (hkl : k + 1 + l = n) :
    IsCompactOperator (o.relativeHodgeInclusion Ω hkl) ↔
      LinearPMap.CompactProperty (weakExtDerivPMap₀ volume Ω 2 k)
        (weakExtDerivPMap₀ volume Ω 2 (k + 1)) (ContinuousLinearMap.id ℝ _) := by
  rw [isCompactOperator_iff_isCompact_jet_bounds, LinearPMap.compactProperty_id_iff]
  apply iff_of_eq
  congr 2
  ext u
  constructor
  · rintro ⟨z, rfl, hu, hd, -, hδ⟩
    have hz := (o.mem_relativeHodgeSubmodule_iff hkl).mp z.property
    have ha := (o.mem_domain_adjoint_weakExtDerivPMap₀_iff hkl).mpr
      (hz ▸ value_mem_domain_weakExtDerivPMap z.val.2)
    rw [relativeHodgeInclusion_apply]
    refine ⟨value_mem_domain_weakExtDerivPMap₀ z.val.1, ha, hu, ?_, ?_⟩
    · rwa [weakExtDerivPMap₀_apply_value]
    · rwa [o.norm_adjoint_weakExtDerivPMap₀_eq hkl ha hz]
  · rintro ⟨hd, hδ, hu, hd', hδ'⟩
    obtain ⟨z, hzval⟩ := (o.mem_range_relativeHodgeInclusion_iff hkl).mpr
      ⟨hd, (o.mem_domain_adjoint_weakExtDerivPMap₀_iff hkl).mp hδ⟩
    rw [ContinuousLinearMap.coe_coe, relativeHodgeInclusion_apply] at hzval
    subst u
    have hz := (o.mem_relativeHodgeSubmodule_iff hkl).mp z.property
    rw [weakExtDerivPMap₀_apply_value] at hd'
    rw [o.norm_adjoint_weakExtDerivPMap₀_eq hkl hδ hz] at hδ'
    exact ⟨z, o.relativeHodgeInclusion_apply hkl z, hu, hd',
      by rwa [hz, LinearIsometryEquiv.norm_map], hδ'⟩

end Orientation
