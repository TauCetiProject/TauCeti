/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift
public import TauCeti.Geometry.Manifold.PiecewisePath.Reparametrization
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Piecewise `C¹` curves with one-sided velocities in a set of tangent vectors

A piecewise `C¹` curve `γ` on `[a, b]` in a manifold has a right velocity at every parameter of
`[a, b)` and a left velocity at every parameter of `(a, b]`; the two differ at a corner. For a set
`C` of tangent vectors, `IsPiecewiseC1CurveIn C γ a b` says that all of them lie in `C`. With
`C` the nonzero vectors these are the regular curves, and with `C` the future-directed timelike or
causal vectors of a time-oriented Lorentzian manifold they are its future-directed timelike or
causal curves.

The condition restricts to subintervals and is preserved by gluing at a corner, whatever `C` is. If
`C` is a cone, that is, closed under multiplication by positive scalars, it is invariant under
increasing piecewise `C¹` changes of parameter with positive one-sided derivatives. Reversing the
curve replaces `C` by `-C`.

## Main definitions

* `TauCeti.Manifold.IsPiecewiseC1CurveIn C γ a b`: `γ` is piecewise `C¹` on `[a, b]` and all its
  one-sided velocities there lie in `C`.

## Main results

* `TauCeti.Manifold.isPiecewiseC1CurveIn_iff_Icc`: the one-sided velocities can be computed within
  the parts of `[a, b]` on either side of the parameter.
* `TauCeti.Manifold.IsPiecewiseC1CurveIn.mono`, `TauCeti.Manifold.IsPiecewiseC1CurveIn.trans` and
  `TauCeti.Manifold.IsPiecewiseC1CurveIn.if_le`: restriction and concatenation.
* `TauCeti.Manifold.IsPiecewiseC1CurveIn.comp_neg`: reversal.
* `TauCeti.Manifold.isPiecewiseC1CurveIn_comp_iff`: invariance under changes of parameter.
* `TauCeti.Manifold.IsPiecewiseC1CurveIn.map`: the image under a `C¹` map whose differential maps
  `C` into `C'`.
-/

public section

open Bundle Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {C C' : Set (TangentBundle I M)} {γ δ : ℝ → M} {φ : ℝ → ℝ} {a b c d t : ℝ}

/-- A curve `γ` is *piecewise `C¹` on `[a, b]` with velocities in* a set `C` of tangent vectors when
it is piecewise `C¹` there, its right velocity at every parameter of `[a, b)` lies in `C`, and its
left velocity at every parameter of `(a, b]` lies in `C`. In particular `a < b`. -/
structure IsPiecewiseC1CurveIn (C : Set (TangentBundle I M)) (γ : ℝ → M) (a b : ℝ) : Prop where
  /-- The curve is piecewise `C¹`. -/
  isPiecewiseContMDiffOn : IsPiecewiseContMDiffOn I 1 γ a b
  /-- The right velocities lie in `C`. -/
  right_mem : ∀ t ∈ Ico a b, curveVelocityLiftWithin I γ (Ici t) t ∈ C
  /-- The left velocities lie in `C`. -/
  left_mem : ∀ t ∈ Ioc a b, curveVelocityLiftWithin I γ (Iic t) t ∈ C

/-- The velocity lift within a set only depends on the germ of the set at the parameter. -/
private theorem curveVelocityLiftWithin_congr_set {s u : Set ℝ} (h : s =ᶠ[𝓝 t] u) :
    curveVelocityLiftWithin I γ s t = curveVelocityLiftWithin I γ u t := by
  rw [curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply, curveVelocityWithin_apply,
    curveVelocityWithin_apply, mfderivWithin_congr_set h]

/-- The right velocity at `t < b` can be computed within `[t, b]`. -/
theorem curveVelocityLiftWithin_Icc_left (γ : ℝ → M) (htb : t < b) :
    curveVelocityLiftWithin I γ (Icc t b) t = curveVelocityLiftWithin I γ (Ici t) t :=
  curveVelocityLiftWithin_congr_set <| by
    filter_upwards [Iio_mem_nhds htb] with s hs using
      ⟨fun h ↦ h.1, fun h ↦ ⟨h, (mem_Iio.1 hs).le⟩⟩

/-- The left velocity at `t > a` can be computed within `[a, t]`. -/
theorem curveVelocityLiftWithin_Icc_right (γ : ℝ → M) (hat : a < t) :
    curveVelocityLiftWithin I γ (Icc a t) t = curveVelocityLiftWithin I γ (Iic t) t :=
  curveVelocityLiftWithin_congr_set <| by
    filter_upwards [Ioi_mem_nhds hat] with s hs using
      ⟨fun h ↦ h.2, fun h ↦ ⟨(mem_Ioi.1 hs).le, h⟩⟩

/-- The one-sided velocities of a curve on `[a, b]` can be computed within the parts `[t, b]` and
`[a, t]` of the parameter interval on either side of the parameter `t`. -/
theorem isPiecewiseC1CurveIn_iff_Icc :
    IsPiecewiseC1CurveIn C γ a b ↔ IsPiecewiseContMDiffOn I 1 γ a b ∧
      (∀ t ∈ Ico a b, curveVelocityLiftWithin I γ (Icc t b) t ∈ C) ∧
        ∀ t ∈ Ioc a b, curveVelocityLiftWithin I γ (Icc a t) t ∈ C := by
  refine ⟨fun h ↦ ⟨h.isPiecewiseContMDiffOn, fun t ht ↦ ?_, fun t ht ↦ ?_⟩,
    fun h ↦ ⟨h.1, fun t ht ↦ ?_, fun t ht ↦ ?_⟩⟩
  · rw [curveVelocityLiftWithin_Icc_left γ ht.2]
    exact h.right_mem t ht
  · rw [curveVelocityLiftWithin_Icc_right γ ht.1]
    exact h.left_mem t ht
  · rw [← curveVelocityLiftWithin_Icc_left γ ht.2]
    exact h.2.1 t ht
  · rw [← curveVelocityLiftWithin_Icc_right γ ht.1]
    exact h.2.2 t ht

namespace IsPiecewiseC1CurveIn

/-- The endpoints of the parameter interval are strictly ordered. -/
theorem lt (h : IsPiecewiseC1CurveIn C γ a b) : a < b :=
  h.isPiecewiseContMDiffOn.lt

/-- A piecewise `C¹` curve is continuous on its parameter interval. -/
theorem continuousOn (h : IsPiecewiseC1CurveIn C γ a b) : ContinuousOn γ (Icc a b) :=
  h.isPiecewiseContMDiffOn.continuousOn

/-- Where the curve is differentiable, its velocity lies in `C`. -/
theorem curveVelocityLift_mem (h : IsPiecewiseC1CurveIn C γ a b) (ht : t ∈ Ico a b)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) : curveVelocityLift I γ t ∈ C := by
  have := h.right_mem t ht
  rwa [curveVelocityLiftWithin_apply, curveVelocityWithin_subset (subset_univ _)
    (uniqueDiffWithinAt_Ici t) hγ.mdifferentiableWithinAt, curveVelocityWithin_univ,
    ← curveVelocityLift_apply] at this

/-- Enlarging the set of allowed velocities. -/
theorem mono_set (h : IsPiecewiseC1CurveIn C γ a b) (hC : C ⊆ C') :
    IsPiecewiseC1CurveIn C' γ a b :=
  ⟨h.isPiecewiseContMDiffOn, fun t ht ↦ hC (h.right_mem t ht), fun t ht ↦ hC (h.left_mem t ht)⟩

/-- **Restriction** to a nondegenerate subinterval. -/
theorem mono (h : IsPiecewiseC1CurveIn C γ a b) (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) :
    IsPiecewiseC1CurveIn C γ c d :=
  ⟨h.isPiecewiseContMDiffOn.mono hac hcd hdb, fun t ht ↦ h.right_mem t (Ico_subset_Ico hac hdb ht),
    fun t ht ↦ h.left_mem t (Ioc_subset_Ioc hac hdb ht)⟩

/-- Gluing adjacent restrictions of one curve. The curve may have a corner at `b`. -/
theorem trans (h : IsPiecewiseC1CurveIn C γ a b) (h' : IsPiecewiseC1CurveIn C γ b c) :
    IsPiecewiseC1CurveIn C γ a c where
  isPiecewiseContMDiffOn := h.isPiecewiseContMDiffOn.trans h'.isPiecewiseContMDiffOn
  right_mem t ht := (lt_or_ge t b).elim (fun htb ↦ h.right_mem t ⟨ht.1, htb⟩)
    fun hbt ↦ h'.right_mem t ⟨hbt, ht.2⟩
  left_mem t ht := (le_or_gt t b).elim (fun htb ↦ h.left_mem t ⟨ht.1, htb⟩)
    fun hbt ↦ h'.left_mem t ⟨hbt, ht.2⟩

/-- The condition only depends on the values of the curve on `[a, b]`. -/
theorem congr (h : IsPiecewiseC1CurveIn C γ a b) (he : EqOn δ γ (Icc a b)) :
    IsPiecewiseC1CurveIn C δ a b where
  isPiecewiseContMDiffOn := h.isPiecewiseContMDiffOn.congr he
  right_mem t ht := by
    have hev : δ =ᶠ[𝓝[≥] t] γ := by
      filter_upwards [Icc_mem_nhdsGE ht.2] with s hs using he ⟨ht.1.trans hs.1, hs.2⟩
    rw [hev.curveVelocityLiftWithin_eq (he (Ico_subset_Icc_self ht))]
    exact h.right_mem t ht
  left_mem t ht := by
    have hev : δ =ᶠ[𝓝[≤] t] γ := by
      filter_upwards [Icc_mem_nhdsLE ht.1] with s hs using he ⟨hs.1, hs.2.trans ht.2⟩
    rw [hev.curveVelocityLiftWithin_eq (he (Ioc_subset_Icc_self ht))]
    exact h.left_mem t ht

/-- **Concatenation** of two curves, the second starting where the first one ends. -/
theorem if_le (hγ : IsPiecewiseC1CurveIn C γ a b) (hδ : IsPiecewiseC1CurveIn C δ b c)
    (hb : γ b = δ b) : IsPiecewiseC1CurveIn C (fun t ↦ if t ≤ b then γ t else δ t) a c :=
  (hγ.congr fun _ ht ↦ ite_eq_left ht.2).trans <| hδ.congr fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | hbt
    · simpa using hb
    · exact ite_eq_right hbt.not_ge

/-- **Reversal.** If `C'` contains the negatives of the vectors of `C`, then reversing a curve with
velocities in `C` gives a curve with velocities in `C'`. -/
theorem comp_neg (h : IsPiecewiseC1CurveIn C γ a b)
    (hC : ∀ (x : M) (v : TangentSpace I x),
      TotalSpace.mk' E x v ∈ C → TotalSpace.mk' E x (-v) ∈ C') :
    IsPiecewiseC1CurveIn C' (fun t ↦ γ (-t)) (-b) (-a) where
  isPiecewiseContMDiffOn := h.isPiecewiseContMDiffOn.comp_neg
  right_mem t ht := by
    have ht' : -t ∈ Ioc a b := ⟨lt_neg.1 ht.2, neg_le.1 ht.1⟩
    have hv := curveVelocityWithin_comp (hasDerivAt_neg t).hasDerivWithinAt
      (s := Iic (-t)) (fun s hs ↦ mem_Iic.2 (neg_le_neg (mem_Ici.1 hs)))
      (h.isPiecewiseContMDiffOn.mdifferentiableWithinAt_Iic one_ne_zero ht')
      (uniqueDiffWithinAt_Ici t)
    rw [neg_one_smul] at hv
    rw [curveVelocityLiftWithin_apply]
    exact hv ▸ hC _ _ (curveVelocityLiftWithin_apply (I := I) γ _ _ ▸ h.left_mem _ ht')
  left_mem t ht := by
    have ht' : -t ∈ Ico a b := ⟨le_neg.1 ht.2, neg_lt.1 ht.1⟩
    have hv := curveVelocityWithin_comp (hasDerivAt_neg t).hasDerivWithinAt
      (s := Ici (-t)) (fun s hs ↦ mem_Ici.2 (neg_le_neg (mem_Iic.1 hs)))
      (h.isPiecewiseContMDiffOn.mdifferentiableWithinAt_Ici one_ne_zero ht')
      (uniqueDiffWithinAt_Iic t)
    rw [neg_one_smul] at hv
    rw [curveVelocityLiftWithin_apply]
    exact hv ▸ hC _ _ (curveVelocityLiftWithin_apply (I := I) γ _ _ ▸ h.right_mem _ ht')

/-- **Changes of parameter.** If `C` is closed under multiplication by positive scalars, then
composing a curve with velocities in `C` with an increasing piecewise `C¹` change of parameter gives
a curve with velocities in `C`. -/
theorem comp (h : IsPiecewiseC1CurveIn C γ (φ c) (φ d)) (hφ : IsPiecewiseC1Reparam φ c d)
    (hC : ∀ (x : M) (v : TangentSpace I x) (r : ℝ), 0 < r →
      TotalSpace.mk' E x v ∈ C → TotalSpace.mk' E x (r • v) ∈ C) :
    IsPiecewiseC1CurveIn C (γ ∘ φ) c d := by
  refine isPiecewiseC1CurveIn_iff_Icc.2 ⟨h.isPiecewiseContMDiffOn.comp_strictMonoOn
      hφ.isPiecewiseContMDiffOn hφ.strictMonoOn,
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have ht₀ := Ico_subset_Icc_self ht
    have ht' : φ t ∈ Ico (φ c) (φ d) :=
      ⟨(hφ.bijOn.mapsTo ht₀).1, hφ.strictMonoOn ht₀ (right_mem_Icc.2 hφ.lt.le) ht.2⟩
    have hmaps : MapsTo φ (Icc t d) (Ici (φ t)) := fun s hs ↦
      hφ.strictMonoOn.monotoneOn ht₀ ⟨ht.1.trans hs.1, hs.2⟩ hs.1
    rw [curveVelocityLiftWithin_apply, curveVelocityWithin_comp
      ((hφ.hasDerivWithinAt_Ici ht).mono Icc_subset_Ici_self) hmaps
      (h.isPiecewiseContMDiffOn.mdifferentiableWithinAt_Ici one_ne_zero ht')
      (uniqueDiffOn_Icc ht.2 t (left_mem_Icc.2 ht.2.le))]
    exact hC _ _ _ (hφ.derivWithin_Ici_pos t ht)
      (curveVelocityLiftWithin_apply (I := I) γ _ _ ▸ h.right_mem _ ht')
  · have ht₀ := Ioc_subset_Icc_self ht
    have ht' : φ t ∈ Ioc (φ c) (φ d) :=
      ⟨hφ.strictMonoOn (left_mem_Icc.2 hφ.lt.le) ht₀ ht.1, (hφ.bijOn.mapsTo ht₀).2⟩
    have hmaps : MapsTo φ (Icc c t) (Iic (φ t)) := fun s hs ↦
      hφ.strictMonoOn.monotoneOn ⟨hs.1, hs.2.trans ht.2⟩ ht₀ hs.2
    rw [curveVelocityLiftWithin_apply, curveVelocityWithin_comp
      ((hφ.hasDerivWithinAt_Iic ht).mono Icc_subset_Iic_self) hmaps
      (h.isPiecewiseContMDiffOn.mdifferentiableWithinAt_Iic one_ne_zero ht')
      (uniqueDiffOn_Icc ht.1 t (right_mem_Icc.2 ht.1.le))]
    exact hC _ _ _ (hφ.derivWithin_Iic_pos t ht)
      (curveVelocityLiftWithin_apply (I := I) γ _ _ ▸ h.left_mem _ ht')

variable
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {f : M → N}

/-- The image of a curve with velocities in `C` under a `C¹` map whose differential maps `C` into
`D` has velocities in `D`. -/
theorem map {D : Set (TangentBundle J N)} (h : IsPiecewiseC1CurveIn C γ a b)
    (hf : ContMDiff I J 1 f) (hD : MapsTo (tangentMap I J f) C D) :
    IsPiecewiseC1CurveIn D (f ∘ γ) a b where
  isPiecewiseContMDiffOn := by
    obtain ⟨k, σ, ha, hb, hσ, hγ⟩ := h.isPiecewiseContMDiffOn.exists_partition
    exact .of_partition σ ha hb hσ fun i ↦ hf.comp_contMDiffOn (hγ i)
  right_mem t ht := by
    rw [← tangentMap_curveVelocityLiftWithin (hf.mdifferentiable one_ne_zero _)
      (h.isPiecewiseContMDiffOn.mdifferentiableWithinAt_Ici one_ne_zero ht)]
    exact hD (h.right_mem t ht)
  left_mem t ht := by
    rw [← tangentMap_curveVelocityLiftWithin (hf.mdifferentiable one_ne_zero _)
      (h.isPiecewiseContMDiffOn.mdifferentiableWithinAt_Iic one_ne_zero ht)]
    exact hD (h.left_mem t ht)

end IsPiecewiseC1CurveIn

/-- A `C¹` curve on `[a, b]`, `a < b`, whose velocities within `[a, b]` lie in `C`. -/
theorem IsPiecewiseC1CurveIn.of_contMDiffOn (hab : a < b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b))
    (hC : ∀ t ∈ Icc a b, curveVelocityLiftWithin I γ (Icc a b) t ∈ C) :
    IsPiecewiseC1CurveIn C γ a b := by
  have key : ∀ t ∈ Icc a b, ∀ s ⊆ Icc a b, UniqueDiffWithinAt ℝ s t →
      curveVelocityLiftWithin I γ s t ∈ C := fun t ht s hs hu ↦ by
    rw [curveVelocityLiftWithin_apply, curveVelocityWithin_subset hs hu
      ((hγ t ht).mdifferentiableWithinAt one_ne_zero), ← curveVelocityLiftWithin_apply]
    exact hC t ht
  refine isPiecewiseC1CurveIn_iff_Icc.2 ⟨.of_contMDiffOn hab hγ, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact key t (Ico_subset_Icc_self ht) _ (Icc_subset_Icc_left ht.1)
      (uniqueDiffOn_Icc ht.2 t (left_mem_Icc.2 ht.2.le))
  · exact key t (Ioc_subset_Icc_self ht) _ (Icc_subset_Icc_right ht.2)
      (uniqueDiffOn_Icc ht.1 t (right_mem_Icc.2 ht.1.le))

/-- **Invariance under changes of parameter.** For `C` closed under multiplication by positive
scalars and an increasing piecewise `C¹` change of parameter `φ` on `[c, d]`, the curve `γ ∘ φ` has
velocities in `C` on `[c, d]` exactly when `γ` has velocities in `C` on `[φ c, φ d]`. -/
theorem isPiecewiseC1CurveIn_comp_iff (hφ : IsPiecewiseC1Reparam φ c d)
    (hC : ∀ (x : M) (v : TangentSpace I x) (r : ℝ), 0 < r →
      TotalSpace.mk' E x v ∈ C → TotalSpace.mk' E x (r • v) ∈ C) :
    IsPiecewiseC1CurveIn C (γ ∘ φ) c d ↔ IsPiecewiseC1CurveIn C γ (φ c) (φ d) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp hφ hC⟩
  have hψ : LeftInvOn (Function.invFunOn φ (Icc c d)) φ (Icc c d) :=
    hφ.strictMonoOn.injOn.leftInvOn_invFunOn
  have hc := hψ (left_mem_Icc.2 hφ.lt.le)
  have hd := hψ (right_mem_Icc.2 hφ.lt.le)
  refine ((hc.symm ▸ hd.symm ▸ h : IsPiecewiseC1CurveIn C (γ ∘ φ) _ _).comp
    (hφ.of_leftInvOn hψ) hC).congr ?_
  rw [← hφ.bijOn.image_eq]
  rintro _ ⟨t, ht, rfl⟩
  simp only [Function.comp_apply, hψ ht]

end TauCeti.Manifold
