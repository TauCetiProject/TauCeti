/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LipschitzCurve
public import TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Rademacher
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Locally Lipschitz curves with velocities in a set of tangent vectors

A locally Lipschitz curve `γ` on `[a, b]` in a finite-dimensional manifold has a velocity at almost
every parameter. For a set `C` of tangent vectors, `IsLipschitzCurveIn C γ a b` says that `a < b`,
that `γ` is locally Lipschitz on `[a, b]`, and that at almost every parameter it is differentiable
with velocity in `C`. The future-directed causal curves of a time-oriented Lorentzian manifold are
the case where `C` is the set of future-directed causal vectors.

The condition restricts to subintervals and is preserved by concatenation. When `C` is closed under
multiplication by positive scalars, it is invariant under increasing bi-Lipschitz changes of
parameter `φ`, those with `m (y - x) ≤ φ y - φ x ≤ K (y - x)` for `x ≤ y` in the parameter interval
and constants `0 < m` and `K`. Such a `φ` maps null sets to null sets, and so does its inverse,
which is a change of parameter of the same kind; where `φ` is differentiable its derivative is at
least `m`, so the chain rule scales velocities by positive factors.

## Main definitions

* `TauCeti.Manifold.IsIncreasingBiLipschitzOn φ c d`: increasing bi-Lipschitz changes of parameter
  on `[c, d]`.
* `TauCeti.Manifold.IsLipschitzCurveIn C γ a b`: locally Lipschitz curves on `[a, b]` with almost
  all velocities in `C`.

## Main results

* `TauCeti.Manifold.IsIncreasingBiLipschitzOn.of_leftInvOn`: the inverse of a change of parameter.
* `TauCeti.Manifold.IsIncreasingBiLipschitzOn.ae_comp`: a property that holds almost everywhere
  still does after an increasing bi-Lipschitz change of parameter.
* `TauCeti.Manifold.IsLipschitzCurveIn.mono`, `TauCeti.Manifold.IsLipschitzCurveIn.trans` and
  `TauCeti.Manifold.IsLipschitzCurveIn.if_le`: restriction and concatenation.
* `TauCeti.Manifold.IsLipschitzCurveIn.comp_neg`: reversal.
* `TauCeti.Manifold.isLipschitzCurveIn_comp_iff`: invariance under changes of parameter.
* `TauCeti.Manifold.IsLipschitzCurveIn.map`: images under `C¹` maps.
-/

public section

open Bundle Filter MeasureTheory Set
open scoped ContDiff Manifold NNReal Topology

namespace TauCeti.Manifold

/-! ### Increasing bi-Lipschitz changes of parameter -/

variable {φ ψ : ℝ → ℝ} {c d t : ℝ}

/-- An *increasing bi-Lipschitz change of parameter* on `[c, d]`, `c < d`: a function whose
difference quotients on `[c, d]` lie between two positive constants. -/
structure IsIncreasingBiLipschitzOn (φ : ℝ → ℝ) (c d : ℝ) : Prop where
  /-- The endpoints are strictly ordered. -/
  lt : c < d
  /-- The difference quotients are bounded above and bounded below by a positive constant. -/
  exists_bounds : ∃ m K : ℝ, 0 < m ∧ ∀ x ∈ Icc c d, ∀ y ∈ Icc c d, x ≤ y →
    m * (y - x) ≤ φ y - φ x ∧ φ y - φ x ≤ K * (y - x)

namespace IsIncreasingBiLipschitzOn

/-- An increasing bi-Lipschitz change of parameter is strictly increasing. -/
theorem strictMonoOn (h : IsIncreasingBiLipschitzOn φ c d) : StrictMonoOn φ (Icc c d) := by
  obtain ⟨m, K, hm, hb⟩ := h.exists_bounds
  intro x hx y hy hxy
  linarith [(hb x hx y hy hxy.le).1, mul_pos hm (sub_pos.2 hxy)]

/-- An increasing bi-Lipschitz change of parameter is Lipschitz. -/
theorem exists_lipschitzOnWith (h : IsIncreasingBiLipschitzOn φ c d) :
    ∃ K : ℝ≥0, LipschitzOnWith K φ (Icc c d) := by
  obtain ⟨m, K, hm, hb⟩ := h.exists_bounds
  have key : ∀ x ∈ Icc c d, ∀ y ∈ Icc c d, x ≤ y → dist (φ x) (φ y) ≤ K.toNNReal * dist x y := by
    intro x hx y hy hxy
    have h₁ := hb x hx y hy hxy
    rw [dist_comm, dist_comm x, Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hxy),
      abs_of_nonneg ((mul_nonneg hm.le (sub_nonneg.2 hxy)).trans h₁.1)]
    exact h₁.2.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal K) (sub_nonneg.2 hxy))
  refine ⟨K.toNNReal, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rcases le_total x y with hxy | hxy
  · exact key x hx y hy hxy
  · rw [dist_comm, dist_comm x]
    exact key y hy x hx hxy

/-- An increasing bi-Lipschitz change of parameter is continuous. -/
theorem continuousOn (h : IsIncreasingBiLipschitzOn φ c d) : ContinuousOn φ (Icc c d) :=
  h.exists_lipschitzOnWith.elim fun _ hK ↦ hK.continuousOn

/-- An increasing bi-Lipschitz change of parameter is a bijection of the parameter intervals. -/
theorem bijOn (h : IsIncreasingBiLipschitzOn φ c d) : BijOn φ (Icc c d) (Icc (φ c) (φ d)) :=
  ⟨h.strictMonoOn.monotoneOn.mapsTo_Icc, h.strictMonoOn.injOn,
    intermediate_value_Icc h.lt.le h.continuousOn⟩

/-- **The inverse** of an increasing bi-Lipschitz change of parameter is again one. -/
theorem of_leftInvOn (h : IsIncreasingBiLipschitzOn φ c d) (hψ : LeftInvOn ψ φ (Icc c d)) :
    IsIncreasingBiLipschitzOn ψ (φ c) (φ d) := by
  have hc := left_mem_Icc.2 h.lt.le
  have hd := right_mem_Icc.2 h.lt.le
  refine ⟨h.strictMonoOn hc hd h.lt, ?_⟩
  obtain ⟨m, K, hm, hb⟩ := h.exists_bounds
  have hK : 0 < K := by
    have h₁ := hb c hc d hd h.lt.le
    exact pos_of_mul_pos_left ((mul_pos hm (sub_pos.2 h.lt)).trans_le (h₁.1.trans h₁.2))
      (sub_pos.2 h.lt).le
  refine ⟨K⁻¹, m⁻¹, inv_pos.2 hK, ?_⟩
  rw [← h.bijOn.image_eq]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
  have h₁ := hb x hx y hy ((h.strictMonoOn.le_iff_le hx hy).1 hxy)
  rw [hψ hx, hψ hy, inv_mul_le_iff₀ hK, le_inv_mul_iff₀ hm]
  exact ⟨h₁.2, h₁.1⟩

/-- **Null sets.** A property that holds at almost every point of `[φ c, φ d]` holds at `φ t` for
almost every `t ∈ [c, d]`. Applied to the inverse of `φ`, this gives the converse. -/
theorem ae_comp (h : IsIncreasingBiLipschitzOn φ c d) {p : ℝ → Prop}
    (hp : ∀ᵐ r ∂volume.restrict (Icc (φ c) (φ d)), p r) :
    ∀ᵐ t ∂volume.restrict (Icc c d), p (φ t) := by
  rw [ae_restrict_iff' measurableSet_Icc, ae_iff] at hp ⊢
  have hψ : LeftInvOn (Function.invFunOn φ (Icc c d)) φ (Icc c d) :=
    h.strictMonoOn.injOn.leftInvOn_invFunOn
  obtain ⟨K, hK⟩ := (h.of_leftInvOn hψ).exists_lipschitzOnWith
  refine measure_mono_null (fun t ht ↦ ?_) ((hK.mono fun r hr ↦
    (Classical.not_imp.1 hr).1).addHaar_image_eq_zero volume volume le_rfl hp)
  obtain ⟨ht, htp⟩ := Classical.not_imp.1 ht
  exact ⟨φ t, Classical.not_imp.2 ⟨h.bijOn.mapsTo ht, htp⟩, hψ ht⟩

/-- An increasing bi-Lipschitz change of parameter has a positive derivative at almost every
parameter. -/
theorem ae_hasDerivAt (h : IsIncreasingBiLipschitzOn φ c d) :
    ∀ᵐ t ∂volume.restrict (Icc c d), HasDerivAt φ (deriv φ t) t ∧ 0 < deriv φ t := by
  obtain ⟨K, hK⟩ := h.exists_lipschitzOnWith
  obtain ⟨m, _, hm, hb⟩ := h.exists_bounds
  rw [← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hK.ae_differentiableWithinAt_of_mem (μ := volume)] with t ht hmem
  have hnhds := Icc_mem_nhds hmem.1 hmem.2
  have hd := ((ht (Ioo_subset_Icc_self hmem)).differentiableAt hnhds).hasDerivAt
  refine ⟨hd, hm.trans_le ?_⟩
  have hmono : MonotoneOn (fun s ↦ φ s - m * s) (Icc c d) := fun x hx y hy hxy ↦ by
    linarith [(hb x hx y hy hxy).1]
  have hd' : HasDerivAt (fun s ↦ φ s - m * s) (deriv φ t - m) t := by
    simpa only [mul_one] using! hd.sub ((hasDerivAt_id t).const_mul m)
  have hnonneg := hmono.derivWithin_nonneg (x := t)
  rw [derivWithin_of_mem_nhds hnhds, hd'.deriv] at hnonneg
  exact sub_nonneg.1 hnonneg

end IsIncreasingBiLipschitzOn

/-! ### Curves with almost all velocities in a set -/

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {C C' : Set (TangentBundle I M)} {γ δ : ℝ → M} {a b : ℝ}

/-- A curve `γ` is *locally Lipschitz on `[a, b]` with velocities in* a set `C` of tangent vectors
when `a < b`, it is locally Lipschitz on `[a, b]`, and at almost every parameter of `[a, b]` it is
differentiable with velocity in `C`. -/
structure IsLipschitzCurveIn (C : Set (TangentBundle I M)) (γ : ℝ → M) (a b : ℝ) : Prop where
  /-- The endpoints of the parameter interval are strictly ordered. -/
  lt : a < b
  /-- The curve is locally Lipschitz. -/
  isLocallyLipschitzCurveOn : IsLocallyLipschitzCurveOn I γ (Icc a b)
  /-- Almost every velocity exists and lies in `C`. -/
  ae_mem : ∀ᵐ t ∂volume.restrict (Icc a b),
    MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧ curveVelocityLift I γ t ∈ C

namespace IsLipschitzCurveIn

/-- Enlarging the set of allowed velocities. -/
theorem mono_set (h : IsLipschitzCurveIn C γ a b) (hC : C ⊆ C') : IsLipschitzCurveIn C' γ a b :=
  ⟨h.lt, h.isLocallyLipschitzCurveOn, h.ae_mem.mono fun _ ht ↦ ⟨ht.1, hC ht.2⟩⟩

/-- **Restriction** to a nondegenerate subinterval. -/
theorem mono (h : IsLipschitzCurveIn C γ a b) (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) :
    IsLipschitzCurveIn C γ c d :=
  ⟨hcd, h.isLocallyLipschitzCurveOn.mono (Icc_subset_Icc hac hdb),
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hac hdb) h.ae_mem⟩

/-- Gluing adjacent restrictions of one curve. -/
theorem trans (h : IsLipschitzCurveIn C γ a b) (h' : IsLipschitzCurveIn C γ b c) :
    IsLipschitzCurveIn C γ a c :=
  ⟨h.lt.trans h'.lt, h.isLocallyLipschitzCurveOn.trans h'.isLocallyLipschitzCurveOn, by
    rw [← Icc_union_Icc_eq_Icc h.lt.le h'.lt.le, ae_restrict_union_iff]
    exact ⟨h.ae_mem, h'.ae_mem⟩⟩

/-- The condition only depends on the values of the curve on `[a, b]`. -/
theorem congr (h : IsLipschitzCurveIn C γ a b) (he : EqOn δ γ (Icc a b)) :
    IsLipschitzCurveIn C δ a b := by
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
theorem if_le (hγ : IsLipschitzCurveIn C γ a b) (hδ : IsLipschitzCurveIn C δ b c)
    (hb : γ b = δ b) : IsLipschitzCurveIn C (fun t ↦ if t ≤ b then γ t else δ t) a c :=
  (hγ.congr fun _ ht ↦ ite_eq_left ht.2).trans <| hδ.congr fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | hbt
    · simpa using hb
    · exact ite_eq_right hbt.not_ge

/-- **Changes of parameter.** If `C` is closed under multiplication by positive scalars, then
composing a curve with velocities in `C` with an increasing bi-Lipschitz change of parameter gives a
curve with velocities in `C`. -/
theorem comp (h : IsLipschitzCurveIn C γ (φ c) (φ d)) (hφ : IsIncreasingBiLipschitzOn φ c d)
    (hC : ∀ (x : M) (v : TangentSpace I x) (r : ℝ), 0 < r →
      TotalSpace.mk' E x v ∈ C → TotalSpace.mk' E x (r • v) ∈ C) :
    IsLipschitzCurveIn C (γ ∘ φ) c d := by
  obtain ⟨K, hK⟩ := hφ.exists_lipschitzOnWith
  refine ⟨hφ.lt, h.isLocallyLipschitzCurveOn.comp
    (fun _ _ ↦ ⟨K, _, self_mem_nhdsWithin, hK⟩) hφ.bijOn.mapsTo, ?_⟩
  filter_upwards [hφ.ae_comp h.ae_mem, hφ.ae_hasDerivAt] with t ⟨hd, hv⟩ ⟨hφt, hpos⟩
  refine ⟨hd.comp t hφt.differentiableAt.mdifferentiableAt, ?_⟩
  rw [curveVelocityLift_apply] at hv ⊢
  rw [curveVelocity_comp hφt hd]
  exact hC _ _ _ hpos hv

/-- **Reversal.** If `C'` contains the negatives of the vectors of `C`, then reversing a curve with
velocities in `C` gives a curve with velocities in `C'`. -/
theorem comp_neg (h : IsLipschitzCurveIn C γ a b)
    (hC : ∀ (x : M) (v : TangentSpace I x),
      TotalSpace.mk' E x v ∈ C → TotalSpace.mk' E x (-v) ∈ C') :
    IsLipschitzCurveIn C' (fun t ↦ γ (-t)) (-b) (-a) := by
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
  have hvel := curveVelocity_comp (I := I) (hasDerivAt_neg t) hd
  rw [neg_one_smul] at hvel
  rw [curveVelocityLift_apply] at hv ⊢
  exact hvel ▸ hC _ _ hv

/-- The image of a curve with velocities in `C` under a `C¹` map whose differential maps `C` into
`D` has velocities in `D`. -/
theorem map {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {f : M → N} {D : Set (TangentBundle J N)}
    (h : IsLipschitzCurveIn C γ a b) (hf : ContMDiff I J 1 f)
    (hD : MapsTo (tangentMap I J f) C D) : IsLipschitzCurveIn D (f ∘ γ) a b := by
  refine ⟨h.lt, h.isLocallyLipschitzCurveOn.map hf, h.ae_mem.mono fun t ⟨hd, hv⟩ ↦ ?_⟩
  have hft := hf.mdifferentiable one_ne_zero (γ t)
  refine ⟨hft.comp t hd, ?_⟩
  rw [← curveVelocityLiftWithin_univ] at hv ⊢
  rw [← tangentMap_curveVelocityLiftWithin hft hd.mdifferentiableWithinAt]
  exact hD hv

end IsLipschitzCurveIn

/-- **Invariance under changes of parameter.** For `C` closed under multiplication by positive
scalars and an increasing bi-Lipschitz change of parameter `φ` on `[c, d]`, the curve `γ ∘ φ` has
velocities in `C` on `[c, d]` exactly when `γ` has velocities in `C` on `[φ c, φ d]`. -/
theorem isLipschitzCurveIn_comp_iff (hφ : IsIncreasingBiLipschitzOn φ c d)
    (hC : ∀ (x : M) (v : TangentSpace I x) (r : ℝ), 0 < r →
      TotalSpace.mk' E x v ∈ C → TotalSpace.mk' E x (r • v) ∈ C) :
    IsLipschitzCurveIn C (γ ∘ φ) c d ↔ IsLipschitzCurveIn C γ (φ c) (φ d) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp hφ hC⟩
  have hψ : LeftInvOn (Function.invFunOn φ (Icc c d)) φ (Icc c d) :=
    hφ.strictMonoOn.injOn.leftInvOn_invFunOn
  have hc := hψ (left_mem_Icc.2 hφ.lt.le)
  have hd := hψ (right_mem_Icc.2 hφ.lt.le)
  refine ((hc.symm ▸ hd.symm ▸ h : IsLipschitzCurveIn C (γ ∘ φ) _ _).comp
    (hφ.of_leftInvOn hψ) hC).congr ?_
  rw [← hφ.bijOn.image_eq]
  rintro _ ⟨t, ht, rfl⟩
  simp only [Function.comp_apply, hψ ht]

end TauCeti.Manifold
