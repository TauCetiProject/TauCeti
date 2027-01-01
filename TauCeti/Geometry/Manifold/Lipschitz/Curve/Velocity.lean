/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Deriv.LipschitzReparametrization
public import TauCeti.Geometry.Manifold.Lipschitz.Curve
public import TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift
public import TauCeti.Geometry.Manifold.PiecewisePath.Velocity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Geometry.Manifold.Curve.IntervalReparametrization
import TauCeti.Order.Interval.Set.Piecewise
import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# Locally Lipschitz curves with velocities in a set of tangent vectors

A locally Lipschitz curve `γ` on `[a, b]` in a finite-dimensional manifold has a velocity at almost
every parameter. For a set `C` of tangent vectors, `IsLipschitzCurveWithVelocityIn C γ a b` says
that `a < b`, that `γ` is locally Lipschitz on `[a, b]`, and that at almost every parameter it is
differentiable with velocity in `C`. The future-directed causal curves of a time-oriented Lorentzian
manifold are the case where `C` is the set of future-directed causal vectors.

The condition restricts to subintervals and is preserved by concatenation. When `C` is closed under
multiplication by positive scalars, it is invariant under increasing bi-Lipschitz changes of
parameter (`TauCeti.IsIncreasingBiLipschitzOn`): these preserve null sets and have a positive
derivative at almost every parameter, so the chain rule scales velocities by positive factors.
Translations of the parameter preserve it for every `C`.

## Main definitions

* `TauCeti.Manifold.IsLipschitzCurveWithVelocityIn C γ a b`: locally Lipschitz curves on `[a, b]`
  with almost all velocities in `C`.

## Main results

* `TauCeti.Manifold.isLipschitzCurveWithVelocityIn_iff_of_ne_zero`: if the vectors of `C` are
  nonzero, the differentiability at almost every parameter follows from the condition on the
  velocity.
* `TauCeti.Manifold.forall_isLipschitzCurveWithVelocityIn_iff`: the condition on all closed
  subintervals of an arbitrary interval.
* `TauCeti.Manifold.IsPiecewiseC1CurveWithVelocityIn.isLipschitzCurveWithVelocityIn`: piecewise `C¹`
  curves with one-sided velocities in `C` are locally Lipschitz curves with velocities in `C`.
* `TauCeti.Manifold.IsLipschitzCurveWithVelocityIn.mono`,
  `TauCeti.Manifold.IsLipschitzCurveWithVelocityIn.trans` and
  `TauCeti.Manifold.IsLipschitzCurveWithVelocityIn.if_le`: restriction and concatenation.
* `TauCeti.Manifold.isLipschitzCurveWithVelocityIn_comp_neg_iff`: reversal.
* `TauCeti.Manifold.IsLipschitzCurveWithVelocityIn.comp_of_ae_deriv_smul_mem`: changes of parameter
  whose derivatives scale `C` into `C'`, for arbitrary sets `C` and `C'`.
* `TauCeti.Manifold.isLipschitzCurveWithVelocityIn_comp_iff`: invariance under changes of parameter.
* `TauCeti.Manifold.isLipschitzCurveWithVelocityIn_comp_add_right_iff`: invariance under
  translations of the parameter, for any `C`.
* `TauCeti.Manifold.IsLipschitzCurveWithVelocityIn.map`: images under `C¹` maps.
-/

public section

open Bundle Filter MeasureTheory Set
open scoped ContDiff Manifold NNReal Topology

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {C C' : Set (TangentBundle I M)} {γ δ : ℝ → M} {φ : ℝ → ℝ}
  {a b c d : ℝ}

/-- A curve `γ` is *locally Lipschitz on `[a, b]` with velocities in* a set `C` of tangent vectors
when `a < b`, it is locally Lipschitz on `[a, b]`, and at almost every parameter of `[a, b]` it is
differentiable with velocity in `C`. -/
structure IsLipschitzCurveWithVelocityIn (C : Set (TangentBundle I M)) (γ : ℝ → M) (a b : ℝ) :
    Prop where
  /-- The endpoints of the parameter interval are strictly ordered. -/
  lt : a < b
  /-- The curve is locally Lipschitz. -/
  isLocallyLipschitzCurveOn : IsLocallyLipschitzCurveOn I γ (Icc a b)
  /-- Almost every velocity exists and lies in `C`. -/
  ae_mem : ∀ᵐ t ∂volume.restrict (Icc a b),
    MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧ curveVelocityLift I γ t ∈ C

namespace IsLipschitzCurveWithVelocityIn

/-- Enlarging the set of allowed velocities. -/
theorem mono_set (h : IsLipschitzCurveWithVelocityIn C γ a b) (hC : C ⊆ C') :
    IsLipschitzCurveWithVelocityIn C' γ a b :=
  ⟨h.lt, h.isLocallyLipschitzCurveOn, h.ae_mem.mono fun _ ht ↦ ⟨ht.1, hC ht.2⟩⟩

/-- **Restriction** to a nondegenerate subinterval. -/
theorem mono (h : IsLipschitzCurveWithVelocityIn C γ a b) (hac : a ≤ c) (hcd : c < d)
    (hdb : d ≤ b) :
    IsLipschitzCurveWithVelocityIn C γ c d :=
  ⟨hcd, h.isLocallyLipschitzCurveOn.mono (Icc_subset_Icc hac hdb),
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hac hdb) h.ae_mem⟩

/-- Gluing adjacent restrictions of one curve. -/
theorem trans (h : IsLipschitzCurveWithVelocityIn C γ a b)
    (h' : IsLipschitzCurveWithVelocityIn C γ b c) :
    IsLipschitzCurveWithVelocityIn C γ a c :=
  ⟨h.lt.trans h'.lt, h.isLocallyLipschitzCurveOn.trans h'.isLocallyLipschitzCurveOn, by
    rw [← Icc_union_Icc_eq_Icc h.lt.le h'.lt.le, ae_restrict_union_iff]
    exact ⟨h.ae_mem, h'.ae_mem⟩⟩

/-- The condition only depends on the values of the curve on `[a, b]`. -/
theorem congr (h : IsLipschitzCurveWithVelocityIn C γ a b) (he : EqOn δ γ (Icc a b)) :
    IsLipschitzCurveWithVelocityIn C δ a b := by
  refine ⟨h.lt, h.isLocallyLipschitzCurveOn.congr he, ?_⟩
  have hae := h.ae_mem
  rw [← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo] at hae ⊢
  filter_upwards [hae] with t ht hmem
  have hev : δ =ᶠ[𝓝 t] γ := by
    filter_upwards [Icc_mem_nhds hmem.1 hmem.2] with r hr using he hr
  obtain ⟨hd, hv⟩ := ht hmem
  refine ⟨hd.congr_of_eventuallyEq hev, ?_⟩
  rw [← curveVelocityLiftWithin_univ] at hv ⊢
  rwa [(hev.filter_mono nhdsWithin_le_nhds).curveVelocityLiftWithin_eq hev.eq_of_nhds]

/-- **Concatenation** of two curves, the second starting where the first one ends. -/
theorem if_le (hγ : IsLipschitzCurveWithVelocityIn C γ a b)
    (hδ : IsLipschitzCurveWithVelocityIn C δ b c) (hb : γ b = δ b) :
    IsLipschitzCurveWithVelocityIn C (fun t ↦ if t ≤ b then γ t else δ t) a c :=
  (hγ.congr fun _ ht ↦ ite_eq_left ht.2).trans
    (hδ.congr ((eqOn_ite_le_Ici hb).mono Icc_subset_Ici_self))

/-- **Changes of parameter, for arbitrary velocity sets.** Let `φ` be an increasing bi-Lipschitz
change of parameter. If multiplication by almost every derivative of `φ` maps `C` into `C'`, then
composing a curve with velocities in `C` with `φ` gives a curve with velocities in `C'`. -/
theorem comp_of_ae_deriv_smul_mem (h : IsLipschitzCurveWithVelocityIn C γ (φ c) (φ d))
    (hφ : IsIncreasingBiLipschitzOn φ c d)
    (hC : ∀ᵐ t ∂volume.restrict (Icc c d), ∀ (x : M) (v : TangentSpace I x),
      TotalSpace.mk' E x v ∈ C → TotalSpace.mk' E x (deriv φ t • v) ∈ C') :
    IsLipschitzCurveWithVelocityIn C' (γ ∘ φ) c d := by
  obtain ⟨K, hK⟩ := hφ.exists_lipschitzOnWith
  refine ⟨hφ.lt, h.isLocallyLipschitzCurveOn.comp hK.locallyLipschitzOn
    hφ.bijOn.mapsTo, ?_⟩
  filter_upwards [hφ.ae_comp h.ae_mem, hφ.ae_hasDerivAt, hC] with t ⟨hd, hv⟩ ⟨hφt, _⟩ hCt
  refine ⟨hd.comp t hφt.differentiableAt.mdifferentiableAt, ?_⟩
  rw [curveVelocityLift_apply] at hv ⊢
  rw [curveVelocity_comp hφt hd]
  exact hCt _ _ hv

/-- **Changes of parameter.** If `C` is closed under multiplication by positive scalars, then
composing a curve with velocities in `C` with an increasing bi-Lipschitz change of parameter gives a
curve with velocities in `C`. -/
theorem comp (h : IsLipschitzCurveWithVelocityIn C γ (φ c) (φ d))
    (hφ : IsIncreasingBiLipschitzOn φ c d)
    (hC : ∀ (x : M) (v : TangentSpace I x) (r : ℝ), 0 < r →
      TotalSpace.mk' E x v ∈ C → TotalSpace.mk' E x (r • v) ∈ C) :
    IsLipschitzCurveWithVelocityIn C (γ ∘ φ) c d :=
  h.comp_of_ae_deriv_smul_mem hφ <| hφ.ae_hasDerivAt.mono fun _ ht x v ↦ hC x v _ ht.2

/-- **Reversal.** If `C'` contains the negatives of the vectors of `C`, then reversing a curve with
velocities in `C` gives a curve with velocities in `C'`. -/
theorem comp_neg (h : IsLipschitzCurveWithVelocityIn C γ a b)
    (hC : ∀ (x : M) (v : TangentSpace I x),
      TotalSpace.mk' E x v ∈ C → TotalSpace.mk' E x (-v) ∈ C') :
    IsLipschitzCurveWithVelocityIn C' (fun t ↦ γ (-t)) (-b) (-a) := by
  have hmaps : MapsTo (fun t : ℝ ↦ -t) (Icc (-b) (-a)) (Icc a b) := fun t ht ↦
    ⟨le_neg.1 ht.2, neg_le.1 ht.1⟩
  refine ⟨neg_lt_neg h.lt, h.isLocallyLipschitzCurveOn.comp
    (LipschitzWith.id.neg.locallyLipschitz.locallyLipschitzOn) hmaps, ?_⟩
  have hae := h.ae_mem
  rw [ae_restrict_iff' measurableSet_Icc] at hae ⊢
  have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  filter_upwards [hneg.ae hae] with t ht hmem
  obtain ⟨hd, hv⟩ := ht (hmaps hmem)
  refine ⟨hd.comp t (hasDerivAt_neg t).differentiableAt.mdifferentiableAt, ?_⟩
  have hvel : curveVelocity I (fun t ↦ γ (-t)) t = -curveVelocity I γ (-t) := by
    -- `simp` cannot rewrite `0 - r` here: the type of the velocity depends on the curve.
    have h := curveVelocity_comp_const_sub (I := I) γ 0 t
    rwa [funext fun r ↦ congrArg γ (zero_sub r), zero_sub] at h
  rw [curveVelocityLift_apply] at hv ⊢
  rw [hvel]
  exact hC _ _ hv

/-- **Translation of the parameter.** A translation has derivative `1`, so translating the parameter
of a curve with velocities in `C` gives a curve with velocities in `C`, whatever `C` is. -/
theorem comp_add_right (h : IsLipschitzCurveWithVelocityIn C γ (a + c) (b + c)) :
    IsLipschitzCurveWithVelocityIn C (fun t ↦ γ (t + c)) a b := by
  have hφ : IsPiecewiseC1Reparam (fun t ↦ t + c) a b := by
    simpa only [one_mul] using IsPiecewiseC1Reparam.const_mul_add_const one_pos c
      (lt_of_add_lt_add_right h.lt)
  refine h.comp_of_ae_deriv_smul_mem hφ.isIncreasingBiLipschitzOn (.of_forall fun t x v hv ↦ ?_)
  rwa [((hasDerivAt_id' t).add_const c).deriv, one_smul]

/-- The image of a curve with velocities in `C` under a `C¹` map whose differential maps `C` into
`D` has velocities in `D`. -/
theorem map {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {f : M → N} {D : Set (TangentBundle J N)}
    (h : IsLipschitzCurveWithVelocityIn C γ a b) (hf : ContMDiff I J 1 f)
    (hD : MapsTo (tangentMap I J f) C D) : IsLipschitzCurveWithVelocityIn D (f ∘ γ) a b := by
  refine ⟨h.lt, h.isLocallyLipschitzCurveOn.map hf, h.ae_mem.mono fun t ⟨hd, hv⟩ ↦ ?_⟩
  have hft := hf.mdifferentiable one_ne_zero (γ t)
  refine ⟨hft.comp t hd, ?_⟩
  rw [← curveVelocityLiftWithin_univ] at hv ⊢
  rw [← tangentMap_curveVelocityLiftWithin hft hd.mdifferentiableWithinAt]
  exact hD hv

end IsLipschitzCurveWithVelocityIn

/-- **Piecewise `C¹` curves are Lipschitz curves**: a piecewise `C¹` curve on `[a, b]` whose
one-sided velocities all lie in `C` is a locally Lipschitz curve with velocities in `C`. -/
theorem IsPiecewiseC1CurveWithVelocityIn.isLipschitzCurveWithVelocityIn
    (h : IsPiecewiseC1CurveWithVelocityIn C γ a b) : IsLipschitzCurveWithVelocityIn C γ a b := by
  refine ⟨h.lt, h.isPiecewiseContMDiffOn.isLocallyLipschitzCurveOn, ?_⟩
  filter_upwards [h.isPiecewiseContMDiffOn.ae_mdifferentiableAt one_ne_zero,
    ae_restrict_mem measurableSet_Icc] with t hd ht using ⟨hd, h.curveVelocityLift_mem ht hd⟩

/-- For a set `C` of nonzero tangent vectors, a curve has velocities in `C` on `[a, b]` iff `a < b`,
it is locally Lipschitz on `[a, b]`, and its velocity at almost every parameter lies in `C`.
Differentiability at such a parameter follows, since the velocity is nonzero. -/
theorem isLipschitzCurveWithVelocityIn_iff_of_ne_zero (hC : ∀ p ∈ C, p.snd ≠ 0) :
    IsLipschitzCurveWithVelocityIn C γ a b ↔ a < b ∧ IsLocallyLipschitzCurveOn I γ (Icc a b) ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), curveVelocityLift I γ t ∈ C :=
  ⟨fun h ↦ ⟨h.lt, h.isLocallyLipschitzCurveOn, h.ae_mem.mono fun _ ht ↦ ht.2⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.mono fun t ht ↦ ⟨mdifferentiableAt_of_curveVelocity_ne_zero <| by
      have h0 := hC _ ht
      rwa [curveVelocityLift_snd] at h0, ht⟩⟩⟩

/-- **Arbitrary parameter intervals.** On an interval `s`, a curve is locally Lipschitz with
velocities in `C` on every `[a, b]` with `a < b` in `s` iff it is locally Lipschitz on `s` and at
almost every parameter of `s` it is differentiable with velocity in `C`. -/
theorem forall_isLipschitzCurveWithVelocityIn_iff {s : Set ℝ} (hs : s.OrdConnected) :
    (∀ a ∈ s, ∀ b ∈ s, a < b → IsLipschitzCurveWithVelocityIn C γ a b) ↔
      IsLocallyLipschitzCurveOn I γ s ∧ ∀ᵐ t ∂volume.restrict s,
        MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧ curveVelocityLift I γ t ∈ C := by
  refine ⟨fun h ↦ ⟨isLocallyLipschitzCurveOn_of_forall_Icc fun a ha b hb hab ↦
      (h a ha b hb hab).isLocallyLipschitzCurveOn, ?_⟩, fun h a ha b hb hab ↦
    ⟨hab, h.1.mono (hs.out ha hb), ae_restrict_of_ae_restrict_of_subset (hs.out ha hb) h.2⟩⟩
  rw [ae_restrict_iff' hs.measurableSet]
  exact ae_of_mem_of_ae_of_mem_inter_Ioo fun a b ha hb hab ↦
    ((ae_restrict_iff' measurableSet_Icc).1 (h a ha b hb hab).ae_mem).mono
      fun _ ht hmem ↦ ht (Ioo_subset_Icc_self hmem.2)

/-- **Reversal.** If `C'` is the set of negatives of the vectors of `C`, then the reversed curve
`t ↦ γ (-t)` has velocities in `C'` on `[-b, -a]` iff `γ` has velocities in `C` on `[a, b]`. -/
theorem isLipschitzCurveWithVelocityIn_comp_neg_iff
    (hC : ∀ (x : M) (v : TangentSpace I x),
      TotalSpace.mk' E x (-v) ∈ C' ↔ TotalSpace.mk' E x v ∈ C) :
    IsLipschitzCurveWithVelocityIn C' (fun t ↦ γ (-t)) (-b) (-a) ↔
      IsLipschitzCurveWithVelocityIn C γ a b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_neg fun x v ↦ (hC x v).2⟩
  have h' := h.comp_neg (C' := C) fun x v hv ↦ (hC x (-v)).1 (by rwa [neg_neg])
  simpa only [neg_neg] using h'

/-- **Invariance under changes of parameter.** For `C` closed under multiplication by positive
scalars and an increasing bi-Lipschitz change of parameter `φ` on `[c, d]`, the curve `γ ∘ φ` has
velocities in `C` on `[c, d]` exactly when `γ` has velocities in `C` on `[φ c, φ d]`. -/
theorem isLipschitzCurveWithVelocityIn_comp_iff (hφ : IsIncreasingBiLipschitzOn φ c d)
    (hC : ∀ (x : M) (v : TangentSpace I x) (r : ℝ), 0 < r →
      TotalSpace.mk' E x v ∈ C → TotalSpace.mk' E x (r • v) ∈ C) :
    IsLipschitzCurveWithVelocityIn C (γ ∘ φ) c d ↔
      IsLipschitzCurveWithVelocityIn C γ (φ c) (φ d) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp hφ hC⟩
  obtain ⟨ψ, hψ, hleft, hright⟩ := hφ.exists_inverse
  have h' : IsLipschitzCurveWithVelocityIn C (γ ∘ φ) (ψ (φ c)) (ψ (φ d)) := by
    rwa [hleft (left_mem_Icc.2 hφ.lt.le), hleft (right_mem_Icc.2 hφ.lt.le)]
  exact (h'.comp hψ hC).congr fun r hr ↦ by simp only [Function.comp_apply, hright hr]

/-- **Invariance under translations of the parameter.** For any set `C` of tangent vectors, the
curve `t ↦ γ (t + c)` has velocities in `C` on `[a, b]` exactly when `γ` has velocities in `C` on
`[a + c, b + c]`. -/
theorem isLipschitzCurveWithVelocityIn_comp_add_right_iff (c : ℝ) :
    IsLipschitzCurveWithVelocityIn C (fun t ↦ γ (t + c)) a b ↔
      IsLipschitzCurveWithVelocityIn C γ (a + c) (b + c) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_add_right⟩
  have h' : IsLipschitzCurveWithVelocityIn C (fun t ↦ γ (t + c)) (a + c + -c) (b + c + -c) := by
    simpa only [add_neg_cancel_right] using h
  simpa only [neg_add_cancel_right] using h'.comp_add_right

end TauCeti.Manifold
