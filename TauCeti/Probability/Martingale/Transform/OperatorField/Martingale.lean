/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Transform.OperatorField.Path
import TauCeti.Probability.Martingale.OnCover.OperatorField
import TauCeti.MeasureTheory.Function.StronglyMeasurable.FiniteLimit
import TauCeti.MeasureTheory.Function.StronglyMeasurable.OperatorField

/-!
# Predictable transforms as martingales on a cover

A transform started at time `a` repeats its initial value before `a`. Accordingly its
filtration must also start at `a`. Stopping at `b` allows us to assume predictability
and boundedness only for the coefficients used in the window. This puts the transform
and the input on the same filtration for differential subordination.

The difference part uses `TauCeti.MartingaleOnCover.sum_Ioc_clm_apply_sub`. The initial
value can be treated separately even when its coefficient is unbounded. For integer
time, finite strong measurability passes from the stopped transforms to their limit
at each level, giving a martingale version even without σ-finiteness.
-/

public section

open MeasureTheory Filter Finset
open scoped Topology

namespace TauCeti

variable {Ω 𝕜 E Y : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace 𝕜 Y]
  [CompleteSpace Y] {ℱ : Filtration ℤ m} {f : ℤ → Ω → E}
  {z : Ω → E →L[𝕜] Y} {v : ℤ → Ω → E →L[𝕜] Y} {a b : ℤ}

/-- The transform started at `a` and stopped at `b` is a martingale on a cover for
the filtration `n ↦ ℱ (max a n)`. The initial field has measurable orbits at `a`.
The difference fields have predictable orbits with a common essential bound on
`(a, b]`, allowing the null set to depend on the vector. -/
theorem MartingaleOnCover.martingaleTransform_min
    (hf : MartingaleOnCover f ℱ μ) (hz : ∀ x, StronglyMeasurable[ℱ a] fun ω ↦ z ω x)
    (hv : ∀ j ∈ Ioc a b, ∀ x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    {L : ℝ} (hL : ∀ j ∈ Ioc a b, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ L * ‖x‖) :
    MartingaleOnCover (fun n ↦ martingaleTransform z v a f (min n b))
      (ℱ.comp (τ := fun n ↦ max a n) (monotone_const.max monotone_id)) μ := by
  let τ : ℤ → ℤ := fun n ↦ max a n
  have hτ : Monotone τ := monotone_const.max monotone_id
  have hfa := (hf.sigmaIntegrable (i := a) le_rfl).finStronglyMeasurable_trim
    (ℱ.le a) (hf.stronglyAdapted a)
  have hzfa :=
    letI := ℱ a
    hfa.clm_apply_of_forall hz
  have hσ := sigmaIntegrable_of_aefinStronglyMeasurable_trim (ℱ.le a)
    hzfa.aefinStronglyMeasurable
  have hle (n : ℤ) : ℱ a ≤ ℱ.comp hτ n := by
    rw [Filtration.comp_apply]
    exact ℱ.mono (le_max_left a n)
  have hinit := martingaleOnCover_const_fun (ℱ := ℱ.comp hτ)
    (fun n ↦ hzfa.stronglyMeasurable.mono (hle n))
    (fun n ↦ hσ.mono_measurableSpace (hle n))
  -- Continuous additive maps between real normed spaces are real-linear.
  let w (j : ℤ) (ω : Ω) : E →L[ℝ] Y :=
    if j ≤ b then (v j ω : E →+ Y).toRealLinearMap (v j ω).continuous else 0
  have hw := hf.sum_Ioc_clm_apply_sub a (v := w) (L := max L 0) (by
    intro j hj x
    by_cases hjb : j ≤ b
    · simpa only [w, ite_eq_left hjb, AddMonoidHom.coe_toRealLinearMap, AddMonoidHom.coe_ofClass]
        using hv j (mem_Ioc.mpr ⟨hj, hjb⟩) x
    · simp [w, hjb, stronglyMeasurable_const]) (by
    intro j hj x
    by_cases hjb : j ≤ b
    · filter_upwards [hL j (mem_Ioc.mpr ⟨hj, hjb⟩) x] with ω hω
      simp only [w, ite_eq_left hjb, AddMonoidHom.coe_toRealLinearMap, AddMonoidHom.coe_ofClass]
      exact hω.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · simp [w, hjb, mul_nonneg (le_max_right L 0) (norm_nonneg x)])
  have heq : (fun n ↦ martingaleTransform z v a f (min n b)) =
      (fun _ : ℤ ↦ fun ω ↦ z ω (f a ω)) +
        (fun n ω ↦ ∑ j ∈ Ioc a (min (τ n) b), w j ω (f j ω - f (j - 1) ω)) := by
    funext n ω
    have hI : Ioc a (min (τ n) b) = Ioc a (min n b) := by
      ext j
      simp only [mem_Ioc, τ, le_min_iff, le_max_iff]
      omega
    simp only [Pi.add_apply, martingaleTransform_apply, hI]
    refine congrArg (_ + ·) (sum_congr rfl fun j hj ↦ ?_)
    have hjb := (mem_Ioc.mp hj).2.trans (min_le_right _ _)
    simp only [w, ite_eq_left hjb, AddMonoidHom.coe_toRealLinearMap, AddMonoidHom.coe_ofClass]
  rw [heq]
  exact hinit.add ((hw.min_const b).comp hτ)

omit [NormedSpace ℝ E] [CompleteSpace E] [NormedSpace ℝ Y] [CompleteSpace Y] in
private theorem IsTransformPath.sigmaIntegrable_of_truncations
    {g : ℤ → Ω → Y} {t : Ω → Y} (h : IsTransformPath μ z v f g t)
    {i : ℤ} (hg : StronglyMeasurable[ℱ i] (g i))
    (hfin : ∀ a ≤ i, FinStronglyMeasurable (martingaleTransform z v a f i) (μ.trim (ℱ.le i))) :
    SigmaIntegrable (ℱ i) (g i) μ := by
  let u (n : ℕ) := martingaleTransform z v (i - n) f i
  have hu (n : ℕ) : FinStronglyMeasurable (u n) (μ.trim (ℱ.le i)) :=
    hfin _ (sub_le_self _ (Int.natCast_nonneg n))
  have ha : Tendsto (fun n : ℕ ↦ i - (n : ℤ)) atTop atBot := by
    simp only [sub_eq_add_neg]
    exact tendsto_atBot_add_const_left _ _
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ u n ω) atTop (𝓝 (g i ω)) := by
    filter_upwards [h.ae_tendsto] with ω ⟨c, hc, hsum, _⟩
    have hz := ((z ω).continuous.tendsto c).comp hc
    simpa only [u, martingaleTransform_apply, Function.comp_def, add_sub_cancel_left,
      add_sub_cancel] using
      (hz.add ((hsum i).sub_const (z ω c))).comp ha
  apply sigmaIntegrable_of_aefinStronglyMeasurable_trim (ℱ.le i)
  let := ℱ i
  refine aefinStronglyMeasurable_of_tendsto_ae (fun n ↦ (hu n).aefinStronglyMeasurable) ?_
  -- The convergence event is measurable at level i, so trimming preserves its measure.
  rw [ae_iff, trim_measurableSet_eq]
  · exact hlim
  · simp_rw [tendsto_iff_dist_tendsto_zero (f := fun n ↦ u n _)]
    exact (measurableSet_tendsto (l := atTop) (𝓝 0)
      (fun n ↦ ((hu n).stronglyMeasurable.dist hg).measurable)).compl

/-- A transformed path of a martingale on a cover has a martingale version.
The initial field has tail-measurable orbits. The difference fields have predictable
orbits with an essential bound that may vary with time and a null set that may
depend on the vector. -/
theorem IsTransformPath.exists_martingaleOnCover
    {g : ℤ → Ω → Y} {t : Ω → Y} (h : IsTransformPath μ z v f g t)
    (hf : MartingaleOnCover f ℱ μ) (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x)
    (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    (hL : ∀ j, ∃ L : ℝ, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ L * ‖x‖) :
    ∃ g', MartingaleOnCover g' ℱ μ ∧ IsTransformPath μ z v f g' t := by
  choose g' hg' hgg' using h.aestronglyMeasurable_filtration
    (fun j ↦ (hf.stronglyAdapted j).aestronglyMeasurable) hz
    (fun j x ↦ (hv j x).mono (ℱ.mono (Order.sub_one_le j)))
  have ht := h.congr (fun _ ↦ .rfl) hgg' .rfl
  refine ⟨g', ?_, ht⟩
  choose L hbound using hL
  have hwin (a b : ℤ) : MartingaleOnCover (fun n ↦ martingaleTransform z v a f (min n b))
      (ℱ.comp (τ := fun n ↦ max a n) (monotone_const.max monotone_id)) μ := by
    obtain ⟨C, hC⟩ := ((Ioc a b).finite_toSet.image L).bddAbove
    refine hf.martingaleTransform_min (fun x ↦ (hz x).mono (iInf_le _ a))
      (fun j _ ↦ hv j) (L := C) fun j hj x ↦ ?_
    filter_upwards [hbound j x] with ω hω
    exact hω.trans (mul_le_mul_of_nonneg_right (hC (Set.mem_image_of_mem L hj)) (norm_nonneg x))
  have hpair (i j : ℤ) (hij : i ≤ j) :
      SigmaIntegrable (ℱ i) (g' j) μ ∧ IsRelativeCondExp (ℱ.le i) μ (g' j) (g' i) := by
    have hi := ht.sigmaIntegrable_of_truncations (hg' i) fun a hai ↦ by
      have hw := hwin a i
      have hs := hw.sigmaIntegrable (i := i) le_rfl
      have hm := hw.stronglyAdapted i
      rw [Filtration.comp_apply, max_eq_right hai, min_self] at hs hm
      exact hs.finStronglyMeasurable_trim (ℱ.le i) hm
    have hw := hwin i j
    have heq : martingaleTransform z v i f j - martingaleTransform z v i f i =ᵐ[μ] g' j - g' i :=
      ht.ae_sub_eq_sum_Ioc.mono fun ω hω ↦
        (martingaleTransform_sub_eq_sum_Ioc z v le_rfl hij f ω).trans (hω hij).symm
    have hσ : SigmaIntegrable (ℱ i) (g' j - g' i) μ := by
      refine SigmaIntegrable.congr ?_ heq
      simpa only [Filtration.comp_apply, max_self, min_self, min_eq_left hij] using
        (hw.sigmaIntegrable hij).sub (hw.sigmaIntegrable le_rfl)
    have hzero : IsRelativeCondExp (ℱ.le i) μ (g' j - g' i) 0 := by
      refine IsRelativeCondExp.congr_left ?_ heq
      have hsub := hw.isRelativeCondExp_sub hij
      simp only [min_self, min_eq_left hij] at hsub
      convert hsub using 1
      simp only [Filtration.comp_apply, max_self]
    simpa only [sub_add_cancel, zero_add] using
      And.intro (hσ.add hi) (hzero.add (hi.isRelativeCondExp_self
        (hg' i).aestronglyMeasurable) hσ hi)
  exact ⟨hg', fun i j hij ↦ (hpair i j hij).1, fun i j hij ↦ (hpair i j hij).2⟩

end TauCeti
