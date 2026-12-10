/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.BoxIntegral.Basic

/-!
# Box integrals along linear maps

Box integrals against the volume (or any scalar box-additive map) can be moved along a linear
isometry, so that results can pass to the completion of the codomain.

The file also defines `BoxIntegral.Prepartition.withTags` and evaluates the integral sum over a
tagged prepartition with a single box.
-/

public section

noncomputable section

open BoxIntegral MeasureTheory

namespace BoxIntegral.Prepartition

open scoped Classical in
/-- Equip a prepartition with tags in the ambient closed box, using its upper corner for boxes
outside the prepartition. -/
def withTags {ι : Type*} {J : Box ι}
    (p : Prepartition J) (t : ∀ K ∈ p, Box.Icc J) : TaggedPrepartition J :=
  let tag (K : Box ι) : Box.Icc J := if hK : K ∈ p then t K hK else ⟨J.upper, J.upper_mem_Icc⟩
  { toPrepartition := p
    tag K := tag K
    tag_mem_Icc K := (tag K).property }

/-- Adding tags leaves the underlying prepartition unchanged. -/
@[simp] theorem withTags_toPrepartition
    {ι : Type*} {J : Box ι} (p : Prepartition J) (t : ∀ K ∈ p, Box.Icc J) :
    (p.withTags t).toPrepartition = p := by
  rw [withTags]

/-- On member boxes, adding tags uses the supplied tag. -/
@[simp] theorem withTags_tag_of_mem
    {ι : Type*} {J : Box ι} (p : Prepartition J) (t : ∀ K ∈ p, Box.Icc J)
    {K : Box ι} (hK : K ∈ p) :
    (p.withTags t).tag K = t K hK := by
  rw [withTags]
  simp only [dite_eq_left hK]

/-- Adding tags preserves membership in the prepartition. -/
@[simp] theorem mem_withTags_iff
    {ι : Type*} {J : Box ι} (p : Prepartition J) (t : ∀ K ∈ p, Box.Icc J) {K : Box ι} :
    K ∈ p.withTags t ↔ K ∈ p :=
  Iff.rfl

end BoxIntegral.Prepartition

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The tagged prepartition consisting of one box `J` has the untagged prepartition `{J}`. -/
@[simp]
theorem BoxIntegral.TaggedPrepartition.single_toPrepartition {I J : Box ι} (hJ : J ≤ I)
    {x : ι → ℝ} (h : x ∈ Box.Icc I) :
    (TaggedPrepartition.single I J hJ x h).toPrepartition = Prepartition.single I J hJ :=
  rfl

/-- The integral sum over the tagged prepartition consisting of one box `J` tagged at `x` is the
single Riemann term `vol J (f x)`. -/
@[simp]
theorem BoxIntegral.integralSum_single {I J : Box ι} (f : (ι → ℝ) → E) (vol : ι →ᵇᵃ E →L[ℝ] F)
    (hJ : J ≤ I) {x : ι → ℝ} (h : x ∈ Box.Icc I) :
    integralSum f vol (TaggedPrepartition.single I J hJ x h) = vol J (f x) := by
  simp [integralSum, Prepartition.single_boxes]

/-- A linear map commutes with the integral sum of a function against the scalar box-additive map
`vol.toSMul` over a tagged prepartition: the sums of `e ∘ g` are the images under `e` of those of
`g`. -/
protected theorem LinearMap.integralSum_toSMul_comp (e : E →ₗ[ℝ] F) {I : Box ι}
    (g : (ι → ℝ) → E) (vol : ι →ᵇᵃ ℝ) (π : TaggedPrepartition I) :
    integralSum (fun x ↦ e (g x)) vol.toSMul π = e (integralSum g vol.toSMul π) := by
  simp only [integralSum, BoxAdditiveMap.toSMul_apply, map_sum, map_smul]

/-- A linear isometry `e : E →ₗᵢ[ℝ] F` preserves and reflects the box integral against `vol.toSMul`
with a prescribed value: `e ∘ g` has integral `e z` if and only if `g` has integral `z`. This does
not assert that every integral of `e ∘ g` is of this form, since an integral in `F` need not lie in
the range of `e`. -/
protected theorem LinearIsometry.hasIntegral_toSMul_comp_iff [Fintype ι] (e : E →ₗᵢ[ℝ] F)
    {I : Box ι} {l : IntegrationParams} {g : (ι → ℝ) → E} {vol : ι →ᵇᵃ ℝ} {z : E} :
    HasIntegral I l (fun x ↦ e (g x)) vol.toSMul (e z) ↔ HasIntegral I l g vol.toSMul z := by
  have h (π : TaggedPrepartition I) : integralSum (fun x ↦ e (g x)) vol.toSMul π =
      e (integralSum g vol.toSMul π) := LinearMap.integralSum_toSMul_comp e.toLinearMap g vol π
  simp only [hasIntegral_iff, h, LinearIsometry.dist_map]

/-- The volume specialization of `LinearIsometry.hasIntegral_toSMul_comp_iff`. -/
protected theorem LinearIsometry.hasIntegral_volume_comp_iff [Fintype ι] (e : E →ₗᵢ[ℝ] F)
    {I : Box ι} {l : IntegrationParams} {g : (ι → ℝ) → E} {z : E} :
    HasIntegral I l (fun x ↦ e (g x)) BoxAdditiveMap.volume (e z) ↔
      HasIntegral I l g BoxAdditiveMap.volume z :=
  e.hasIntegral_toSMul_comp_iff (vol := (volume : Measure (ι → ℝ)).toBoxAdditive)
