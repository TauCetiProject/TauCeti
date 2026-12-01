/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Integral
public import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.Deriv
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Family
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
import TauCeti.Geometry.Manifold.Algebra.SMul
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity
import TauCeti.Geometry.Manifold.DifferentialForm.ParametricIntegral
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.ExtChartAt

/-!
# Averaging differential forms over a compact group action

Let a group `G`, which is a compact smooth manifold, act smoothly on a smooth manifold `M`, and
let `μ` be a finite measure on `G`. For a smooth differential form `α` on `M`
with values in a Banach space, `TauCeti.SmoothForm.measureAverage J μ α` is the form

`(avg α)_x (v₁, …, vₖ) = ∫ α_{a • x}(d(a •)_x v₁, …, d(a •)_x vₖ) dμ(a)`,

the parametric integral `TauCeti.RoughForm.parametricIntegral` over `G` of the pullbacks
`(a •)^* α`. It is smooth because the pullbacks depend smoothly on the group element and the point
(`ContMDiffAt.mpullback_form_family`), so their integral over the compact parameter manifold `G` is
smooth (`TauCeti.RoughForm.isSmoothForm_parametricIntegral`).

Averaging is the basic tool for producing invariant forms. When `μ` is right-invariant, for
instance the normalized Haar measure `TauCeti.haarProb`, every element of `G` preserves the
averaged form (`TauCeti.SmoothForm.mpullback_smul_measureAverage`), and when `μ` is moreover a
right-invariant probability measure, averaging fixes exactly the invariant forms
(`TauCeti.SmoothForm.measureAverage_eq_self_iff`). When `M` is boundaryless, averaging commutes
with the exterior derivative (`TauCeti.SmoothForm.mextDerivₗ_measureAverage`), as for every
parametric integral of a jointly smooth family (`TauCeti.RoughForm.mextDeriv_parametricIntegral`).
Hence the average of a closed form is closed
(`TauCeti.SmoothForm.IsClosed.measureAverage`), and the average of an exact form `d β` is the
exact form `d (avg β)`. A form vanishing at every point of an orbit has average
vanishing there (`TauCeti.SmoothForm.measureAverage_eq_zero_of_forall_smul`), so averaging
preserves vanishing on an invariant subset. Since the derivative of the coordinate expression of the
average is likewise the integral of the derivatives of the coordinate expressions of the pullbacks,
for boundaryless `M` a form whose first jet vanishes along an orbit has average whose coordinate
expression has zero derivative there
(`TauCeti.SmoothForm.hasFDerivAt_inChartAt_measureAverage_of_forall_smul`); together with value
vanishing, the first jet of the average vanishes there. These are the
properties used to make the forms and primitives of an equivariant Moser argument invariant under a
compact group.

The construction follows `TauCeti.measureAverageRiemannianMetric` in
`TauCeti/Geometry/Manifold/Riemannian/Invariant.lean`, which averages Riemannian metrics in the
same way.

## Main definitions

* `TauCeti.SmoothForm.measureAverage J μ`: the average over a compact group action against a
  finite measure `μ` on the group, as a linear map on smooth forms.

## Main results

* `TauCeti.SmoothForm.measureAverage_apply`: the averaged form is the integral of the pulled-back
  forms.
* `TauCeti.SmoothForm.mpullback_smul_measureAverage`: for right-invariant `μ`, the averaged form is
  invariant.
* `TauCeti.SmoothForm.measureAverage_eq_self_iff`: for a right-invariant probability measure,
  averaging fixes exactly the invariant forms.
* `TauCeti.SmoothForm.mextDerivₗ_measureAverage`: for boundaryless `M`, averaging commutes with the
  exterior derivative.
* `TauCeti.SmoothForm.IsClosed.measureAverage`: for boundaryless `M`, the average of a closed form
  is closed.
* `TauCeti.SmoothForm.measureAverage_eq_zero_of_forall_smul`: a form vanishing along an orbit has
  average vanishing there.
* `TauCeti.SmoothForm.hasFDerivAt_inChartAt_measureAverage_of_forall_smul`: for boundaryless `M`, a
  form whose first jet vanishes along an orbit has average whose coordinate expression has zero
  derivative there (with `TauCeti.SmoothForm.measureAverage_eq_zero_of_forall_smul`, its first jet
  vanishes).

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press (1972),
  Chapter VI, for averaging over smooth compact transformation groups.
-/

public noncomputable section

open Bundle MeasureTheory Function Filter Set
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {G : Type*} [Group G] [MulAction G M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- The pullback of `α` by the action of `a`, at `x`, read as an alternating map on the model
vector space. -/
private def pullbackSMulForm (α : SmoothForm I M F k) (a : G) (x : M) : E [⋀^Fin k]→L[ℝ] F :=
  -- `TangentSpace I x` is definitionally `E` and `Trivial M F x` is `F`. The `@id` ascription reads
  -- the value as an alternating map on `E`, so that it can be integrated in the fixed normed space
  -- `E [⋀^Fin k]→L[ℝ] F`, which carries the norm that the fibre `T_x M [⋀^Fin k]→L[ℝ] F` lacks.
  @id (E [⋀^Fin k]→L[ℝ] F) (mpullback I I (a • ·) α.val x)

section Rough

variable [MeasurableSpace G] (μ : Measure G)

/-- The average of the pullbacks of a form, as a rough form: the parametric integral of the family
of pullbacks. -/
private def averageForm (α : SmoothForm I M F k) : RoughForm I M F k :=
  RoughForm.parametricIntegral μ fun a ↦ mpullback I I (a • ·) α.val

/-- Averaging the pullbacks is homogeneous. -/
private theorem averageForm_smul (c : ℝ) (α : SmoothForm I M F k) (x : M) :
    @id (E [⋀^Fin k]→L[ℝ] F) (averageForm μ (c • α) x) =
      c • @id (E [⋀^Fin k]→L[ℝ] F) (averageForm μ α x) := by
  have h (a : G) : pullbackSMulForm (c • α) a x = c • pullbackSMulForm α a x := by
    unfold pullbackSMulForm
    rw [Submodule.coe_smul, mpullback_smul, Pi.smul_apply]
    -- The sides differ only by the `@id` ascription in `pullbackSMulForm`, which reads the
    -- fibre `T_x M [⋀^Fin k]→L[ℝ] F` as `E [⋀^Fin k]→L[ℝ] F` definitionally.
    exact id_eq _
  rw [averageForm, averageForm, RoughForm.parametricIntegral_def,
    RoughForm.parametricIntegral_def]
  -- The integrands are the `pullbackSMulForm`s, definitionally.
  exact (integral_congr_ae (Eventually.of_forall h)).trans (integral_smul c _)

end Rough

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
  [TopologicalSpace G] [ChartedSpace H' G] [IsManifold J ∞ G] [ContMDiffSMul J I ∞ G M]

include J

omit [IsManifold I ∞ M] [IsManifold J ∞ G] in
/-- Each element of the group acts by a smooth map. -/
private theorem contMDiff_smul_left (a : G) : ContMDiff I I ∞ (a • · : M → M) :=
  ContMDiffSMul.contMDiff_const_smul (I := J) (I' := I) a

/-- The pullbacks of a smooth form by the action are jointly smooth in the group element and the
point, as a section of the bundle of alternating maps along `(a, x) ↦ x`. -/
private theorem contMDiff_mpullback_smul (α : SmoothForm I M F k) :
    ContMDiff (J.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) ∞
      (fun q : G × M ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) q.2
        (mpullback I I (q.1 • ·) α.val q.2)) := fun q₀ ↦ by
  have hsmul : ContMDiff ((J.prod I).prod I) I ∞
      (uncurry fun (q : G × M) (y : M) ↦ q.1 • y) :=
    (contMDiff_smul (I := J) (I' := I)).comp
      ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd)
  exact ContMDiffAt.mpullback_form_family (α.contMDiff _) hsmul.contMDiffAt contMDiffAt_snd
    (by simp)

variable [MeasurableSpace G] [CompactSpace G] [T2Space G] [OpensMeasurableSpace G]
  (μ : Measure G) [IsFiniteMeasure μ]

/-- Averaging the pullbacks is additive. -/
private theorem averageForm_add (α β : SmoothForm I M F k) (x : M) :
    @id (E [⋀^Fin k]→L[ℝ] F) (averageForm μ (α + β) x) =
      @id (E [⋀^Fin k]→L[ℝ] F) (averageForm μ α x) +
        @id (E [⋀^Fin k]→L[ℝ] F) (averageForm μ β x) := by
  have h (a : G) :
      pullbackSMulForm (α + β) a x = pullbackSMulForm α a x + pullbackSMulForm β a x := by
    unfold pullbackSMulForm
    rw [Submodule.coe_add, mpullback_add, Pi.add_apply]
    -- The sides differ only by the `@id` ascription in `pullbackSMulForm`, which reads the
    -- fibre `T_x M [⋀^Fin k]→L[ℝ] F` as `E [⋀^Fin k]→L[ℝ] F` definitionally.
    exact id_eq _
  have hint (γ : SmoothForm I M F k) : Integrable (fun a : G ↦ pullbackSMulForm γ a x) μ :=
    integrableOn_univ.1 <| isCompact_univ.integrableOn_apply_family (measure_ne_top μ univ)
      (θ := fun a ↦ mpullback I I (a • ·) γ.val) fun a _ ↦
        (contMDiff_mpullback_smul J γ (a, x)).of_le (by simp)
  rw [averageForm, averageForm, averageForm, RoughForm.parametricIntegral_def,
    RoughForm.parametricIntegral_def, RoughForm.parametricIntegral_def]
  -- The integrands are the `pullbackSMulForm`s, definitionally.
  exact (integral_congr_ae (Eventually.of_forall h)).trans (integral_add (hint α) (hint β))

/-- The averaged form is a smooth form. -/
private theorem isSmoothForm_averageForm (α : SmoothForm I M F k) :
    IsSmoothForm I ∞ (averageForm μ α) := by
  have h := RoughForm.isSmoothForm_parametricIntegral (μ := μ) (J := J) isCompact_univ
    (measure_ne_top μ univ) (θ := fun a ↦ mpullback I I (a • ·) α.val) fun x a _ ↦
      contMDiff_mpullback_smul J α (a, x)
  rwa [Measure.restrict_univ] at h

namespace SmoothForm

/-- **The average of a differential form over a compact group action.** For a group `G` that is
a compact smooth manifold acting smoothly on a smooth manifold `M`, and a finite measure `μ` on
`G`, this sends a smooth form `α` to the smooth form

`(avg α)_x (v₁, …, vₖ) = ∫ α_{a • x}(d(a •)_x v₁, …, d(a •)_x vₖ) dμ(a)`.

When `μ` is right-invariant, for instance the normalized Haar measure `TauCeti.haarProb`, every
element of `G` preserves the averaged form (`TauCeti.SmoothForm.mpullback_smul_measureAverage`). -/
def measureAverage : SmoothForm I M F k →ₗ[ℝ] SmoothForm I M F k where
  toFun α := ⟨averageForm μ α, (isSmoothForm_averageForm J μ α).mem_smoothBundleForms⟩
  map_add' α β := Subtype.ext <| funext fun x ↦ averageForm_add J μ α β x
  map_smul' c α := Subtype.ext <| funext fun x ↦ averageForm_smul μ c α x

/-- The underlying rough form of the averaged form is `averageForm`. -/
private theorem val_measureAverage (α : SmoothForm I M F k) :
    (measureAverage J μ α).val = averageForm μ α :=
  rfl

variable [CompleteSpace F]

/-- The averaged form is the integral of the pulled-back forms. -/
@[simp]
theorem measureAverage_apply (α : SmoothForm I M F k) (x : M) (v : Fin k → TangentSpace I x) :
    (measureAverage J μ α).val x v =
      ∫ a, α.val (a • x) (fun i ↦ mfderiv I I (a • ·) x (v i)) ∂μ := by
  have h := RoughForm.parametricIntegral_restrict_apply (μ := μ) (J := J) isCompact_univ
    (measure_ne_top μ univ) (θ := fun a ↦ TauCeti.mpullback I I (a • ·) α.val)
    (fun a _ ↦ (contMDiff_mpullback_smul J α (a, x)).of_le (by simp)) v
  rw [Measure.restrict_univ] at h
  refine h.trans ?_
  -- The integrands agree by unfolding `mpullback`.
  exact integral_congr_ae (Eventually.of_forall fun a ↦ TauCeti.mpullback_apply _ _ _ _)

/-- **Averaged forms are invariant.** For a right-invariant measure on the group, for instance the
normalized Haar measure, every element of the group preserves the averaged form. -/
@[simp]
theorem mpullback_smul_measureAverage [MeasurableMul G] [μ.IsMulRightInvariant]
    (α : SmoothForm I M F k) (b : G) :
    TauCeti.mpullback (F := F) I I (b • ·) (measureAverage J μ α).val = (measureAverage J μ α).val
        := by
  funext x
  ext v
  rw [TauCeti.mpullback_apply, measureAverage_apply, measureAverage_apply]
  refine Eq.trans ?_ (integral_mul_right_eq_self (μ := μ) (fun a : G ↦
    α.val (a • x) (fun i ↦ mfderiv I I (a • ·) x (v i))) b)
  refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
  have h := mpullback_comp_at (F := F)
    (ContMDiffSMul.mdifferentiable_const_smul (I := J) (n := ∞) (by simp) b x)
    (ContMDiffSMul.mdifferentiable_const_smul (I := J) (n := ∞) (by simp) a (b • x)) α.val
  rw [show (fun y : M ↦ a • y) ∘ (b • ·) = ((a * b) • ·) from
    funext fun y ↦ (mul_smul a b y).symm] at h
  simpa only [TauCeti.mpullback_apply] using (DFunLike.congr_fun h v).symm

/-- **Averaging fixes exactly the invariant forms.** For a right-invariant probability measure on
the group, a form is unchanged by averaging exactly when every element of the group preserves
it. -/
theorem measureAverage_eq_self_iff [IsProbabilityMeasure μ] [MeasurableMul G]
    [μ.IsMulRightInvariant] (α : SmoothForm I M F k) :
    measureAverage J μ α = α ↔ ∀ a : G, TauCeti.mpullback (F := F) I I (a • ·) α.val = α.val := by
  refine ⟨fun h a ↦ ?_, fun h ↦ ?_⟩
  · rw [← h]
    exact mpullback_smul_measureAverage J μ α a
  · refine Subtype.ext <| funext fun x ↦ ?_
    ext v
    have h' (a : G) : α.val (a • x) (fun i ↦ mfderiv I I (a • ·) x (v i)) = α.val x v := by
      rw [← TauCeti.mpullback_apply (F := F) (I := I) (I' := I) (fun y ↦ a • y) α.val x v, h a]
    simp [measureAverage_apply, h']

/-- Averaging twice over a right-invariant probability measure is averaging once. -/
@[simp]
theorem measureAverage_measureAverage [IsProbabilityMeasure μ] [MeasurableMul G]
    [μ.IsMulRightInvariant] (α : SmoothForm I M F k) :
    measureAverage J μ (measureAverage J μ α) = measureAverage J μ α :=
  (measureAverage_eq_self_iff J μ _).mpr (mpullback_smul_measureAverage J μ α)

/-- A form vanishing at every point of the orbit of `x` has average vanishing at `x`. In
particular, averaging preserves vanishing on an invariant subset. -/
theorem measureAverage_eq_zero_of_forall_smul (α : SmoothForm I M F k) {x : M}
    (h : ∀ a : G, α.val (a • x) = 0) : (measureAverage J μ α).val x = 0 := by
  ext v
  rw [measureAverage_apply]
  simp_rw [h]
  simp

end SmoothForm

variable [I.Boundaryless]

variable [CompleteSpace F]

namespace SmoothForm

/-- **Averaging commutes with the exterior derivative.** On a boundaryless manifold, the exterior
derivative of the average of a smooth form is the average of its exterior derivative,
`d (avg α) = avg (d α)`. -/
theorem mextDerivₗ_measureAverage (α : SmoothForm I M F k) :
    mextDerivₗ I k (measureAverage J μ α) = measureAverage J μ (mextDerivₗ I k α) := by
  refine Subtype.ext ?_
  have hpull (a : G) : TauCeti.mpullback (F := F) I I (a • ·) (mextDeriv α.val) =
      mextDeriv (TauCeti.mpullback (F := F) I I (a • ·) α.val) :=
    mpullback_mextDeriv ((contMDiff_smul_left J a).of_le (by simp))
      ((isSmoothBundleForm_def 1 α.val).mpr (α.contMDiff.of_le (by simp)))
  have h := RoughForm.mextDeriv_parametricIntegral (μ := μ) (J := J) isCompact_univ
    (measure_ne_top μ univ) (θ := fun a ↦ TauCeti.mpullback I I (a • ·) α.val)
    fun x a _ ↦ (contMDiff_mpullback_smul J α (a, x)).of_le (by simp)
  rw [Measure.restrict_univ] at h
  rw [mextDerivₗ_apply, val_measureAverage, val_measureAverage, averageForm, averageForm, h,
    mextDerivₗ_apply]
  simp only [hpull]

/-- On a boundaryless manifold, the average of a closed form is closed. -/
theorem IsClosed.measureAverage {α : SmoothForm I M F k} (hα : α.IsClosed) :
    (measureAverage J μ α).IsClosed := by
  have h0 : mextDerivₗ I k α = 0 :=
    Subtype.ext (by rw [mextDerivₗ_apply, (isClosed_def α).mp hα, Submodule.coe_zero])
  have h := congrArg Subtype.val (mextDerivₗ_measureAverage J μ α)
  rw [h0, map_zero, mextDerivₗ_apply] at h
  exact (isClosed_def _).mpr h

omit [CompleteSpace F] in
/-- **Averaging preserves zero first jets along orbits.** On a boundaryless manifold, if a smooth
form vanishes, with zero first derivative in charts, at every point of the orbit of `x`, then the
coordinate expression of its average in the chart at `x` has zero derivative at `x`. The average
also vanishes at `x` by `measureAverage_eq_zero_of_forall_smul`, so together the two give that
averaging preserves vanishing of first jets on an invariant subset. -/
theorem hasFDerivAt_inChartAt_measureAverage_of_forall_smul (α : SmoothForm I M F k) {x : M}
    (h₀ : ∀ a : G, α.val (a • x) = 0)
    (h₁ : ∀ a : G, HasFDerivAt (RoughForm.inChartAt (F := F) α.val (a • x))
      (0 : E →L[ℝ] E [⋀^Fin k]→L[ℝ] F) (extChartAt I (a • x) (a • x))) :
    HasFDerivAt (RoughForm.inChartAt (F := F) (measureAverage J μ α).val x)
      (0 : E →L[ℝ] E [⋀^Fin k]→L[ℝ] F) (extChartAt I x x) := by
  have h := (hasFDerivAt_integral_of_contMDiffAt (μ := μ) fun a ↦
    ((contMDiff_mpullback_smul J α (a, x)).contMDiffAt_inChartAt_family (n := ⊤)).of_le
      (by simp)).congr_of_eventuallyEq
    (RoughForm.inChartAt_parametricIntegral_eventuallyEq μ
      (fun a ↦ TauCeti.mpullback I I (a • ·) α.val) x)
  rw [val_measureAverage, averageForm]
  convert h using 1
  refine (integral_eq_zero_of_ae (G := E →L[ℝ] E [⋀^Fin k]→L[ℝ] F)
    (Eventually.of_forall fun a ↦ ?_)).symm
  have hpull := hasFDerivWithinAt_inChartAt_mpullback_of_apply_eq_zero
    ((contMDiff_smul_left J a).of_le (by simp)).contMDiffAt (h₀ a) (h₁ a).hasFDerivWithinAt
  rw [I.range_eq_univ, hasFDerivWithinAt_univ] at hpull
  exact hpull.fderiv

end SmoothForm

end TauCeti
