/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Transform.OperatorField.OrderedLimits
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import TauCeti.MeasureTheory.Function.ConditionalExpectation.OperatorField
import TauCeti.Probability.Martingale.OnCover.OperatorField
import TauCeti.MeasureTheory.Function.StronglyMeasurable.OperatorField

/-!
# Martingale property of predictable operator transforms

A predictable transform on a finite window, including its initial value, is a martingale
on a cover. Before the window the filtration is held at the starting level so that the
transformed initial value is already known. This places both paths on the same filtration
for differential subordination. For two-sided paths, the same martingale property holds
up to modification when later levels are σ-integrable at earlier times. Measurability
and bounds are tested on individual vectors.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§3.5 and 4.5.
-/

public section

open MeasureTheory Finset Filter
open scoped NNReal

namespace TauCeti

variable {Ω 𝕜 E Y : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace 𝕜 Y]
  [CompleteSpace E] [CompleteSpace Y]
  {ℱ : Filtration ℤ m} {f : ℤ → Ω → E} {a b : ℤ}
  {z : Ω → E →L[𝕜] Y} {v : ℤ → Ω → E →L[𝕜] Y}

/-- Stop the transform at time `b` and start the filtration at time `a`. The initial
operator need only have measurable orbits at `a`. The difference operators need predictable
orbits with a common essential bound only in `(a, b]`. -/
theorem MartingaleOnCover.martingaleTransform_min
    (hf : MartingaleOnCover f ℱ μ) (hz : ∀ x, StronglyMeasurable[ℱ a] fun ω ↦ z ω x)
    (hv : ∀ j ∈ Ioc a b, ∀ x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    {L : ℝ≥0} (hL : ∀ j ∈ Ioc a b, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ L * ‖x‖) :
    MartingaleOnCover (fun j ↦ martingaleTransform z v a f (min j b))
      (ℱ.comp (monotone_const.max monotone_id : Monotone fun j ↦ max a j)) μ := by
  let τ : ℤ → ℤ := fun j ↦ max a j
  have hτ : Monotone τ := monotone_const.max monotone_id
  let R (A : E →L[𝕜] Y) := (A : E →+ Y).toRealLinearMap A.continuous
  have hR (A : E →L[𝕜] Y) : ⇑(R A) = A := by simp [R]
  let w (j : ℤ) (ω : Ω) : E →L[ℝ] Y :=
    if j ≤ b then R (v j ω) else 0
  have hw (j : ℤ) (hj : a < j) (x : E) :
      StronglyMeasurable[ℱ.comp hτ (j - 1)] fun ω ↦ w j ω x := by
    by_cases hjb : j ≤ b
    · simpa only [w, ite_eq_left hjb, hR] using
        (hv j (mem_Ioc.mpr ⟨hj, hjb⟩) x).mono (show ℱ (j - 1) ≤ ℱ.comp hτ (j - 1) by
          rw [Filtration.comp_apply]
          exact ℱ.mono (le_max_right _ _))
    · simp [w, hjb, stronglyMeasurable_const]
  have hwL (j : ℤ) (hj : a < j) (x : E) :
      ∀ᵐ ω ∂μ, ‖w j ω x‖ ≤ L * ‖x‖ := by
    by_cases hjb : j ≤ b
    · simpa only [w, ite_eq_left hjb, hR] using
        hL j (mem_Ioc.mpr ⟨hj, hjb⟩) x
    · simp [w, hjb, mul_nonneg L.coe_nonneg (norm_nonneg x)]
  have hsum := ((hf.comp hτ).sum_Ioc_clm_apply_sub a hw hwL).min_const b
  have hza := (hf.stronglyAdapted a).clm_apply_of_forall hz
  have hzi := ((hf.isRelativeCondExp (i := a) le_rfl).clm_apply_of_forall
    (v := fun ω ↦ R (z ω)) (hf.sigmaIntegrable le_rfl) hz).sigmaIntegrable
  have hle (i : ℤ) : ℱ a ≤ ℱ.comp hτ i := by
    rw [Filtration.comp_apply]
    exact ℱ.mono (le_max_left _ _)
  have hstart := martingaleOnCover_const_fun (ℱ := ℱ.comp hτ)
    (fun i ↦ hza.mono (hle i)) fun i ↦ hzi.mono_measurableSpace (hle i)
  convert hstart.add hsum using 1
  ext j ω
  simp only [Pi.add_apply, martingaleTransform_apply]
  congr 1
  refine sum_congr rfl fun k hk ↦ ?_
  simp only [mem_Ioc, le_min_iff] at hk
  simp [w, hR, hk.2.2, τ, max_eq_right hk.1.le, max_eq_right (by omega : a ≤ k - 1)]

variable {g : ℤ → Ω → Y} {t : Ω → Y}

omit [CompleteSpace E] [NormedSpace ℝ E] [NormedSpace ℝ Y] in
/-- At time `j`, the transformed path is a.e. strongly measurable for a single σ-algebra
if the input is a.e. strongly measurable and the coefficient orbits are strongly measurable
through `j` for that σ-algebra. -/
theorem IsTransformPath.aestronglyMeasurable_of_forall_le {m' : MeasurableSpace Ω}
    (h : IsTransformPath μ z v f g t) (j : ℤ)
    (hf : ∀ i ≤ j, AEStronglyMeasurable[m'] (f i) μ)
    (hz : ∀ x, StronglyMeasurable[m'] fun ω ↦ z ω x)
    (hv : ∀ i ≤ j, ∀ x, StronglyMeasurable[m'] fun ω ↦ v i ω x) :
    AEStronglyMeasurable[m'] (g j) μ := by
  let F (i : ℤ) := if hi : i ≤ j then (hf i hi).mk (f i) else f i
  have he (i : ℤ) : f i =ᵐ[μ] F i := by
    unfold F
    split
    · exact (hf i ‹i ≤ j›).ae_eq_mk
    · exact .rfl
  have hF (i : ℤ) (hi : i ≤ j) : StronglyMeasurable[m'] (F i) := by
    simpa only [F, dite_eq_left hi] using (hf i hi).stronglyMeasurable_mk
  let G (a : ℤ) := martingaleTransform z v (min a j) F j
  have hm (a : ℤ) : StronglyMeasurable[m'] (G a) :=
    stronglyMeasurable_martingaleTransform (ℱ := Filtration.const ℤ m' le_rfl)
      (fun k hk ↦ hF k (mem_Icc.mp hk).2) (min_le_right a j) hz
      (fun k hk ↦ hv k (mem_Ioc.mp hk).2)
  refine ⟨fun ω ↦ limUnder atBot (G · ω), ?_, ?_⟩
  · let := m'
    exact StronglyMeasurable.limUnder hm
  · have h' := h.congr he (fun _ ↦ .rfl) .rfl
    filter_upwards [h'.ae_tendsto_martingaleTransform j] with ω hω
    exact (hω.congr' ((eventually_le_atBot j).mono fun a ha ↦ by
      simp only [G, min_eq_left ha])).limUnder_eq.symm

/-- A predictable transformed path has a version that is a martingale on a cover if
later levels are σ-integrable at earlier times. No uniform operator bound is needed. -/
theorem IsTransformPath.exists_martingaleOnCover
    (h : IsTransformPath μ z v f g t) (hf : MartingaleOnCover f ℱ μ)
    (hz : ∀ i x, StronglyMeasurable[ℱ i] fun ω ↦ z ω x)
    (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    (hg : ∀ i j, i ≤ j → SigmaIntegrable (ℱ i) (g j) μ) :
    ∃ G : ℤ → Ω → Y, MartingaleOnCover G ℱ μ ∧ ∀ j, g j =ᵐ[μ] G j := by
  have hm (j : ℤ) := h.aestronglyMeasurable_of_forall_le j
    (fun i hi ↦ ((hf.stronglyAdapted i).mono (ℱ.mono hi)).aestronglyMeasurable) (hz j)
    (fun i hi x ↦ (hv i x).mono (ℱ.mono ((sub_le_self i zero_le_one).trans hi)))
  let G (j : ℤ) := (hm j).mk (g j)
  have he (j : ℤ) : g j =ᵐ[μ] G j := (hm j).ae_eq_mk
  refine ⟨G, MartingaleOnCover.of_succ_sub (fun j ↦ (hm j).stronglyMeasurable_mk)
    (fun i j hij ↦ (hg i j hij).congr (he j)) ?_, he⟩
  intro i
  rw [Order.succ_eq_add_one]
  have hi : i ≤ i + 1 := by omega
  let w (ω : Ω) := (v (i + 1) ω : E →+ Y).toRealLinearMap (v (i + 1) ω).continuous
  have hv' (x : E) : StronglyMeasurable[ℱ i] fun ω ↦ w ω x :=
    (hv (i + 1) x).mono (ℱ.mono (by omega))
  have hc := (hf.isRelativeCondExp_sub hi).clm_apply_of_forall
    ((hf.sigmaIntegrable hi).sub (hf.sigmaIntegrable le_rfl)) hv'
  simp only [Pi.zero_apply, map_zero, w, AddMonoidHom.coe_toRealLinearMap,
    AddMonoidHom.coe_ofClass] at hc
  refine hc.congr_left ?_
  refine EventuallyEq.trans ?_ ((he (i + 1)).sub (he i))
  simpa only [add_sub_cancel_right, Pi.sub_apply] using (h.ae_sub_eq_clm_apply (i + 1)).symm

end TauCeti
