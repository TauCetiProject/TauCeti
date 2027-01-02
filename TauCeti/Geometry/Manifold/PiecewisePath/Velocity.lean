/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift
public import TauCeti.Geometry.Manifold.PiecewisePath.Reparametrization
import Mathlib.Analysis.Calculus.Deriv.Add
import TauCeti.Order.Interval.Set.Image

/-!
# Piecewise `C¹` curves with one-sided velocities in a set of tangent vectors

A piecewise `C¹` curve `γ` on `[a, b]` in a manifold has a right velocity at every parameter of
`[a, b)` and a left velocity at every parameter of `(a, b]`; the two differ at a corner. For a set
`C` of tangent vectors, `IsPiecewiseC1CurveWithVelocityIn C γ a b` says that all of them lie in
`C`. With `C` the nonzero vectors these are the regular curves, and with `C` the future-directed
timelike or causal vectors of a time-oriented Lorentzian manifold they are its future-directed
timelike or causal curves.

The condition restricts to subintervals and is preserved by gluing at a corner, whatever `C` is. If
`C` is a cone, that is, closed under multiplication by positive scalars, it is invariant under
increasing piecewise `C¹` changes of parameter with positive one-sided derivatives; translations of
the parameter, which have derivative `1`, preserve it for every `C`. Reversing the curve replaces
`C` by `-C`.

## Main definitions

* `TauCeti.Manifold.IsPiecewiseC1CurveWithVelocityIn C γ a b`: `γ` is piecewise `C¹` on `[a, b]`
  and all its one-sided velocities there lie in `C`.

## Main results

* `TauCeti.Manifold.isPiecewiseC1CurveWithVelocityIn_iff_Icc`: the one-sided velocities can be
  computed within the parts of `[a, b]` on either side of the parameter.
* `TauCeti.Manifold.IsPiecewiseC1CurveWithVelocityIn.mono`,
  `TauCeti.Manifold.IsPiecewiseC1CurveWithVelocityIn.trans` and
  `TauCeti.Manifold.IsPiecewiseC1CurveWithVelocityIn.if_le`: restriction and concatenation.
* `TauCeti.Manifold.isPiecewiseC1CurveWithVelocityIn_comp_neg_iff`: reversal.
* `TauCeti.Manifold.IsPiecewiseC1CurveWithVelocityIn.comp_of_derivWithin_smul_mem`: changes of
  parameter whose one-sided derivatives scale `C` into `C'`, for arbitrary sets `C` and `C'`.
* `TauCeti.Manifold.IsPiecewiseC1CurveWithVelocityIn.curveVelocityLift_comp_mem`: velocities after
  a differentiable change of time which need not be monotone, for `C` closed under multiplication by
  scalars.
* `TauCeti.Manifold.isPiecewiseC1CurveWithVelocityIn_comp_iff`: invariance under changes of
  parameter.
* `TauCeti.Manifold.isPiecewiseC1CurveWithVelocityIn_comp_add_right_iff`: invariance under
  translations of the parameter, for any `C`.
* `TauCeti.Manifold.IsPiecewiseC1CurveWithVelocityIn.map`: the image under a `C¹` map whose
  differential maps `C` into `D`.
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
structure IsPiecewiseC1CurveWithVelocityIn (C : Set (TangentBundle I M)) (γ : ℝ → M) (a b : ℝ) :
    Prop where
  /-- The curve is piecewise `C¹`. -/
  isPiecewiseContMDiffOn : IsPiecewiseContMDiffOn I 1 γ a b
  /-- The right velocities lie in `C`. -/
  right_mem : ∀ t ∈ Ico a b, curveVelocityLiftWithin I γ (Ici t) t ∈ C
  /-- The left velocities lie in `C`. -/
  left_mem : ∀ t ∈ Ioc a b, curveVelocityLiftWithin I γ (Iic t) t ∈ C

/-- The one-sided velocities of a curve on `[a, b]` can be computed within the parts `[t, b]` and
`[a, t]` of the parameter interval on either side of the parameter `t`. -/
theorem isPiecewiseC1CurveWithVelocityIn_iff_Icc :
    IsPiecewiseC1CurveWithVelocityIn C γ a b ↔ IsPiecewiseContMDiffOn I 1 γ a b ∧
      (∀ t ∈ Ico a b, curveVelocityLiftWithin I γ (Icc t b) t ∈ C) ∧
        ∀ t ∈ Ioc a b, curveVelocityLiftWithin I γ (Icc a t) t ∈ C := by
  refine ⟨fun h ↦ ⟨h.isPiecewiseContMDiffOn, fun t ht ↦ ?_, fun t ht ↦ ?_⟩,
    fun h ↦ ⟨h.1, fun t ht ↦ ?_, fun t ht ↦ ?_⟩⟩
  · rw [curveVelocityLiftWithin_Icc_eq_Ici γ ht.2]
    exact h.right_mem t ht
  · rw [curveVelocityLiftWithin_Icc_eq_Iic γ ht.1]
    exact h.left_mem t ht
  · rw [← curveVelocityLiftWithin_Icc_eq_Ici γ ht.2]
    exact h.2.1 t ht
  · rw [← curveVelocityLiftWithin_Icc_eq_Iic γ ht.1]
    exact h.2.2 t ht

namespace IsPiecewiseC1CurveWithVelocityIn

/-- The endpoints of the parameter interval are strictly ordered. -/
theorem lt (h : IsPiecewiseC1CurveWithVelocityIn C γ a b) : a < b :=
  h.isPiecewiseContMDiffOn.lt

/-- A piecewise `C¹` curve is continuous on its parameter interval. -/
theorem continuousOn (h : IsPiecewiseC1CurveWithVelocityIn C γ a b) : ContinuousOn γ (Icc a b) :=
  h.isPiecewiseContMDiffOn.continuousOn

/-- At a parameter of `[a, b]` where the curve is differentiable, its velocity lies in `C`. -/
theorem curveVelocityLift_mem (h : IsPiecewiseC1CurveWithVelocityIn C γ a b) (ht : t ∈ Icc a b)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) : curveVelocityLift I γ t ∈ C := by
  rcases ht.2.lt_or_eq with htb | rfl
  · have := h.right_mem t ⟨ht.1, htb⟩
    rwa [curveVelocityLiftWithin_apply, curveVelocityWithin_subset (subset_univ _)
      (uniqueDiffWithinAt_Ici t) hγ.mdifferentiableWithinAt, curveVelocityWithin_univ,
      ← curveVelocityLift_apply] at this
  · have := h.left_mem t ⟨h.lt, le_rfl⟩
    rwa [curveVelocityLiftWithin_apply, curveVelocityWithin_subset (subset_univ _)
      (uniqueDiffWithinAt_Iic t) hγ.mdifferentiableWithinAt, curveVelocityWithin_univ,
      ← curveVelocityLift_apply] at this

/-- Enlarging the set of allowed velocities. -/
theorem mono_set (h : IsPiecewiseC1CurveWithVelocityIn C γ a b) (hC : C ⊆ C') :
    IsPiecewiseC1CurveWithVelocityIn C' γ a b :=
  ⟨h.isPiecewiseContMDiffOn, fun t ht ↦ hC (h.right_mem t ht), fun t ht ↦ hC (h.left_mem t ht)⟩

/-- **Restriction** to a nondegenerate subinterval. -/
theorem mono (h : IsPiecewiseC1CurveWithVelocityIn C γ a b) (hac : a ≤ c) (hcd : c < d)
    (hdb : d ≤ b) : IsPiecewiseC1CurveWithVelocityIn C γ c d :=
  ⟨h.isPiecewiseContMDiffOn.mono hac hcd hdb, fun t ht ↦ h.right_mem t (Ico_subset_Ico hac hdb ht),
    fun t ht ↦ h.left_mem t (Ioc_subset_Ioc hac hdb ht)⟩

/-- Gluing adjacent restrictions of one curve. The curve may have a corner at `b`. -/
theorem trans (h : IsPiecewiseC1CurveWithVelocityIn C γ a b)
    (h' : IsPiecewiseC1CurveWithVelocityIn C γ b c) :
    IsPiecewiseC1CurveWithVelocityIn C γ a c where
  isPiecewiseContMDiffOn := h.isPiecewiseContMDiffOn.trans h'.isPiecewiseContMDiffOn
  right_mem t ht := (lt_or_ge t b).elim (fun htb ↦ h.right_mem t ⟨ht.1, htb⟩)
    fun hbt ↦ h'.right_mem t ⟨hbt, ht.2⟩
  left_mem t ht := (le_or_gt t b).elim (fun htb ↦ h.left_mem t ⟨ht.1, htb⟩)
    fun hbt ↦ h'.left_mem t ⟨hbt, ht.2⟩

/-- The condition only depends on the values of the curve on `[a, b]`. -/
theorem congr (h : IsPiecewiseC1CurveWithVelocityIn C γ a b) (he : EqOn δ γ (Icc a b)) :
    IsPiecewiseC1CurveWithVelocityIn C δ a b where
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
theorem if_le (hγ : IsPiecewiseC1CurveWithVelocityIn C γ a b)
    (hδ : IsPiecewiseC1CurveWithVelocityIn C δ b c) (hb : γ b = δ b) :
    IsPiecewiseC1CurveWithVelocityIn C (fun t ↦ if t ≤ b then γ t else δ t) a c :=
  (hγ.congr fun _ ht ↦ ite_eq_left ht.2).trans <| hδ.congr fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | hbt
    · simpa using hb
    · exact ite_eq_right hbt.not_ge

/-- **Reversal.** If `C'` contains the negatives of the vectors of `C`, then reversing a curve with
velocities in `C` gives a curve with velocities in `C'`. -/
theorem comp_neg (h : IsPiecewiseC1CurveWithVelocityIn C γ a b)
    (hC : ∀ (x : M) (v : TangentSpace I x),
      TotalSpace.mk' E x v ∈ C → TotalSpace.mk' E x (-v) ∈ C') :
    IsPiecewiseC1CurveWithVelocityIn C' (fun t ↦ γ (-t)) (-b) (-a) where
  isPiecewiseContMDiffOn := h.isPiecewiseContMDiffOn.comp_neg
  right_mem t ht := by
    have ht' : -t ∈ Ioc a b := ⟨lt_neg.1 ht.2, neg_le.1 ht.1⟩
    have hv : curveVelocityWithin I (fun s ↦ γ (-s)) (Ici t) t =
        -curveVelocityWithin I γ (Iic (-t)) (-t) := by
      simpa only [neg_one_smul, Function.comp_def] using curveVelocityWithin_comp
        (hasDerivAt_neg t).hasDerivWithinAt
        (s := Iic (-t)) (fun s hs ↦ mem_Iic.2 (neg_le_neg (mem_Ici.1 hs)))
        (h.isPiecewiseContMDiffOn.mdifferentiableWithinAt_Iic one_ne_zero ht')
        (uniqueDiffWithinAt_Ici t)
    have hmem := h.left_mem _ ht'
    rw [curveVelocityLiftWithin_apply] at hmem
    rw [curveVelocityLiftWithin_apply, hv]
    exact hC _ _ hmem
  left_mem t ht := by
    have ht' : -t ∈ Ico a b := ⟨le_neg.1 ht.2, neg_lt.1 ht.1⟩
    have hv : curveVelocityWithin I (fun s ↦ γ (-s)) (Iic t) t =
        -curveVelocityWithin I γ (Ici (-t)) (-t) := by
      simpa only [neg_one_smul, Function.comp_def] using curveVelocityWithin_comp
        (hasDerivAt_neg t).hasDerivWithinAt
        (s := Ici (-t)) (fun s hs ↦ mem_Ici.2 (neg_le_neg (mem_Iic.1 hs)))
        (h.isPiecewiseContMDiffOn.mdifferentiableWithinAt_Ici one_ne_zero ht')
        (uniqueDiffWithinAt_Iic t)
    have hmem := h.right_mem _ ht'
    rw [curveVelocityLiftWithin_apply] at hmem
    rw [curveVelocityLiftWithin_apply, hv]
    exact hC _ _ hmem

/-- **Changes of parameter, for arbitrary velocity sets.** Let `φ` be an increasing piecewise `C¹`
change of parameter. If multiplication by each one-sided derivative of `φ` maps `C` into `C'`, then
composing a curve with velocities in `C` with `φ` gives a curve with velocities in `C'`. -/
theorem comp_of_derivWithin_smul_mem (h : IsPiecewiseC1CurveWithVelocityIn C γ (φ c) (φ d))
    (hφ : IsPiecewiseC1Reparam φ c d)
    (hright : ∀ t ∈ Ico c d, ∀ (x : M) (v : TangentSpace I x),
      TotalSpace.mk' E x v ∈ C → TotalSpace.mk' E x (derivWithin φ (Ici t) t • v) ∈ C')
    (hleft : ∀ t ∈ Ioc c d, ∀ (x : M) (v : TangentSpace I x),
      TotalSpace.mk' E x v ∈ C → TotalSpace.mk' E x (derivWithin φ (Iic t) t • v) ∈ C') :
    IsPiecewiseC1CurveWithVelocityIn C' (γ ∘ φ) c d := by
  refine isPiecewiseC1CurveWithVelocityIn_iff_Icc.2 ⟨h.isPiecewiseContMDiffOn.comp_strictMonoOn
      hφ.isPiecewiseContMDiffOn hφ.strictMonoOn,
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have ht' := hφ.strictMonoOn.mapsTo_Ico ht
    have hmem := h.right_mem _ ht'
    rw [curveVelocityLiftWithin_apply] at hmem
    rw [curveVelocityLiftWithin_apply, curveVelocityWithin_comp
      ((hφ.hasDerivWithinAt_Ici ht).mono Icc_subset_Ici_self)
      (hφ.strictMonoOn.monotoneOn.mapsTo_Icc_Ici (Ico_subset_Icc_self ht))
      (h.isPiecewiseContMDiffOn.mdifferentiableWithinAt_Ici one_ne_zero ht')
      (uniqueDiffOn_Icc ht.2 t (left_mem_Icc.2 ht.2.le))]
    exact hright t ht _ _ hmem
  · have ht' := hφ.strictMonoOn.mapsTo_Ioc ht
    have hmem := h.left_mem _ ht'
    rw [curveVelocityLiftWithin_apply] at hmem
    rw [curveVelocityLiftWithin_apply, curveVelocityWithin_comp
      ((hφ.hasDerivWithinAt_Iic ht).mono Icc_subset_Iic_self)
      (hφ.strictMonoOn.monotoneOn.mapsTo_Icc_Iic (Ioc_subset_Icc_self ht))
      (h.isPiecewiseContMDiffOn.mdifferentiableWithinAt_Iic one_ne_zero ht')
      (uniqueDiffOn_Icc ht.1 t (right_mem_Icc.2 ht.1.le))]
    exact hleft t ht _ _ hmem

/-- **Changes of parameter.** If `C` is closed under multiplication by positive scalars, then
composing a curve with velocities in `C` with an increasing piecewise `C¹` change of parameter gives
a curve with velocities in `C`. -/
theorem comp (h : IsPiecewiseC1CurveWithVelocityIn C γ (φ c) (φ d))
    (hφ : IsPiecewiseC1Reparam φ c d)
    (hC : ∀ (x : M) (v : TangentSpace I x) (r : ℝ), 0 < r →
      TotalSpace.mk' E x v ∈ C → TotalSpace.mk' E x (r • v) ∈ C) :
    IsPiecewiseC1CurveWithVelocityIn C (γ ∘ φ) c d :=
  h.comp_of_derivWithin_smul_mem hφ
    (fun t ht x v ↦ hC x v _ (hφ.derivWithin_Ici_pos t ht))
    fun t ht x v ↦ hC x v _ (hφ.derivWithin_Iic_pos t ht)

/-- **Translation of the parameter.** A translation has derivative `1`, so translating the parameter
of a curve with velocities in `C` gives a curve with velocities in `C`, whatever `C` is. -/
theorem comp_add_right (h : IsPiecewiseC1CurveWithVelocityIn C γ (a + c) (b + c)) :
    IsPiecewiseC1CurveWithVelocityIn C (fun t ↦ γ (t + c)) a b := by
  have hφ : IsPiecewiseC1Reparam (fun t ↦ t + c) a b := by
    simpa only [one_mul] using IsPiecewiseC1Reparam.const_mul_add_const one_pos c
      (lt_of_add_lt_add_right h.lt)
  have hd (t : ℝ) : HasDerivAt (fun t ↦ t + c) 1 t := (hasDerivAt_id' t).add_const c
  refine h.comp_of_derivWithin_smul_mem hφ (fun t _ x v hv ↦ ?_) fun t _ x v hv ↦ ?_
  · rwa [(hd t).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici t), one_smul]
  · rwa [(hd t).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic t), one_smul]

/-- **Velocities after a change of time.** Let `γ` be a piecewise `C¹` curve on `[a, b]` whose
one-sided velocities lie in a set `C` which is closed under multiplication by scalars, and let `θ`
be a change of time, differentiable at `τ`, which takes values in `[a, b]` near `τ`. Then the
velocity of `γ ∘ θ` at `τ` lies in `C`, also when `θ τ` is a corner of `γ`. Where `γ ∘ θ` is not
differentiable, its velocity is `0` by convention. -/
theorem curveVelocityLift_comp_mem
    (h : IsPiecewiseC1CurveWithVelocityIn C γ a b)
    (hC : ∀ (x : M) (v : TangentSpace I x) (r : ℝ),
      TotalSpace.mk' E x v ∈ C → TotalSpace.mk' E x (r • v) ∈ C)
    {θ : ℝ → ℝ} {τ : ℝ} (hθ : DifferentiableAt ℝ θ τ) (hτ : ∀ᶠ σ in 𝓝 τ, θ σ ∈ Icc a b) :
    curveVelocityLift I (γ ∘ θ) τ ∈ C := by
  -- Suppose that `θ` takes values in `T` at times arbitrarily close to `τ`. If `γ ∘ θ` is
  -- differentiable at `τ`, its velocity is `θ' τ` times the velocity of `γ` within `T`. Otherwise
  -- its velocity is `0` by convention, which is `0` times the velocity of `γ` within `T`.
  have key {T : Set ℝ} (hT : ∃ᶠ σ in 𝓝[≠] τ, θ σ ∈ T)
      (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ T (θ τ))
      (hmem : curveVelocityLiftWithin I γ T (θ τ) ∈ C) : curveVelocityLift I (γ ∘ θ) τ ∈ C := by
    rw [curveVelocityLiftWithin_apply] at hmem
    rw [curveVelocityLift_apply]
    by_cases hd : MDifferentiableAt 𝓘(ℝ, ℝ) I (γ ∘ θ) τ
    · have hu : UniqueDiffWithinAt ℝ (θ ⁻¹' T) τ :=
        uniqueDiffWithinAt_iff_accPt.2 (accPt_iff_frequently_nhdsNE.2 hT)
      rw [← curveVelocityWithin_univ, ← curveVelocityWithin_subset (subset_univ _) hu
        hd.mdifferentiableWithinAt, curveVelocityWithin_comp hθ.hasDerivAt.hasDerivWithinAt
          (fun _ hσ ↦ hσ) hγ hu]
      exact hC _ _ _ hmem
    · have h0 := hC _ _ 0 hmem
      rw [zero_smul] at h0
      rw [curveVelocity_eq_zero_of_not_mdifferentiableAt hd]
      exact h0
  have hab := hτ.self_of_nhds
  have hev : ∀ᶠ σ in 𝓝[≠] τ, θ σ ∈ Icc a b := hτ.filter_mono nhdsWithin_le_nhds
  have right (hr : ∃ᶠ σ in 𝓝[≠] τ, θ σ ∈ Ici (θ τ)) (hb : θ τ < b) :
      curveVelocityLift I (γ ∘ θ) τ ∈ C :=
    key hr (h.isPiecewiseContMDiffOn.mdifferentiableWithinAt_Ici one_ne_zero ⟨hab.1, hb⟩)
      (h.right_mem _ ⟨hab.1, hb⟩)
  have left (hl : ∃ᶠ σ in 𝓝[≠] τ, θ σ ∈ Iic (θ τ)) (ha : a < θ τ) :
      curveVelocityLift I (γ ∘ θ) τ ∈ C :=
    key hl (h.isPiecewiseContMDiffOn.mdifferentiableWithinAt_Iic one_ne_zero ⟨ha, hab.2⟩)
      (h.left_mem _ ⟨ha, hab.2⟩)
  -- One of the two sides of `θ τ` is met arbitrarily close to `τ`. At an end of `[a, b]`, being on
  -- the outer side means being at the end itself, so the inner side is met as well.
  rcases frequently_or_distrib.1 (Eventually.of_forall (f := 𝓝[≠] τ) fun σ ↦
    le_total (θ τ) (θ σ)).frequently with hr | hl
  · rcases hab.2.lt_or_eq with hb | hb
    · exact right hr hb
    · exact left ((hr.and_eventually hev).mono fun σ hσ ↦ hσ.2.2.trans hb.ge)
        (h.lt.trans_eq hb.symm)
  · rcases hab.1.lt_or_eq with ha | ha
    · exact left hl ha
    · exact right ((hl.and_eventually hev).mono fun σ hσ ↦ ha.ge.trans hσ.2.1)
        (ha.symm.trans_lt h.lt)

variable
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {f : M → N}

/-- The image of a curve with velocities in `C` under a `C¹` map whose differential maps `C` into
`D` has velocities in `D`. -/
theorem map {D : Set (TangentBundle J N)} (h : IsPiecewiseC1CurveWithVelocityIn C γ a b)
    (hf : ContMDiff I J 1 f) (hD : MapsTo (tangentMap I J f) C D) :
    IsPiecewiseC1CurveWithVelocityIn D (f ∘ γ) a b where
  isPiecewiseContMDiffOn := hf.comp_isPiecewiseContMDiffOn h.isPiecewiseContMDiffOn
  right_mem t ht := by
    rw [← tangentMap_curveVelocityLiftWithin (hf.mdifferentiable one_ne_zero _)
      (h.isPiecewiseContMDiffOn.mdifferentiableWithinAt_Ici one_ne_zero ht)]
    exact hD (h.right_mem t ht)
  left_mem t ht := by
    rw [← tangentMap_curveVelocityLiftWithin (hf.mdifferentiable one_ne_zero _)
      (h.isPiecewiseContMDiffOn.mdifferentiableWithinAt_Iic one_ne_zero ht)]
    exact hD (h.left_mem t ht)

end IsPiecewiseC1CurveWithVelocityIn

/-- A `C¹` curve on `[a, b]`, `a < b`, whose velocities within `[a, b]` lie in `C`. -/
theorem IsPiecewiseC1CurveWithVelocityIn.of_contMDiffOn (hab : a < b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b))
    (hC : ∀ t ∈ Icc a b, curveVelocityLiftWithin I γ (Icc a b) t ∈ C) :
    IsPiecewiseC1CurveWithVelocityIn C γ a b := by
  have key : ∀ t ∈ Icc a b, ∀ s ⊆ Icc a b, UniqueDiffWithinAt ℝ s t →
      curveVelocityLiftWithin I γ s t ∈ C := fun t ht s hs hu ↦ by
    rw [curveVelocityLiftWithin_apply, curveVelocityWithin_subset hs hu
      ((hγ t ht).mdifferentiableWithinAt one_ne_zero), ← curveVelocityLiftWithin_apply]
    exact hC t ht
  refine isPiecewiseC1CurveWithVelocityIn_iff_Icc.2
    ⟨.of_contMDiffOn hab hγ, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact key t (Ico_subset_Icc_self ht) _ (Icc_subset_Icc_left ht.1)
      (uniqueDiffOn_Icc ht.2 t (left_mem_Icc.2 ht.2.le))
  · exact key t (Ioc_subset_Icc_self ht) _ (Icc_subset_Icc_right ht.2)
      (uniqueDiffOn_Icc ht.1 t (right_mem_Icc.2 ht.1.le))

/-- **Reversal.** If `C` and `C'` are exchanged by negation of tangent vectors, then reversing a
curve exchanges having velocities in `C` and having velocities in `C'`. -/
theorem isPiecewiseC1CurveWithVelocityIn_comp_neg_iff
    (hC : ∀ (x : M) (v : TangentSpace I x),
      TotalSpace.mk' E x v ∈ C → TotalSpace.mk' E x (-v) ∈ C')
    (hC' : ∀ (x : M) (v : TangentSpace I x),
      TotalSpace.mk' E x v ∈ C' → TotalSpace.mk' E x (-v) ∈ C) :
    IsPiecewiseC1CurveWithVelocityIn C' (fun t ↦ γ (-t)) (-b) (-a) ↔
      IsPiecewiseC1CurveWithVelocityIn C γ a b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_neg hC⟩
  simpa only [neg_neg] using h.comp_neg hC'

/-- **Invariance under changes of parameter.** For `C` closed under multiplication by positive
scalars and an increasing piecewise `C¹` change of parameter `φ` on `[c, d]`, the curve `γ ∘ φ` has
velocities in `C` on `[c, d]` exactly when `γ` has velocities in `C` on `[φ c, φ d]`. -/
theorem isPiecewiseC1CurveWithVelocityIn_comp_iff (hφ : IsPiecewiseC1Reparam φ c d)
    (hC : ∀ (x : M) (v : TangentSpace I x) (r : ℝ), 0 < r →
      TotalSpace.mk' E x v ∈ C → TotalSpace.mk' E x (r • v) ∈ C) :
    IsPiecewiseC1CurveWithVelocityIn C (γ ∘ φ) c d ↔
      IsPiecewiseC1CurveWithVelocityIn C γ (φ c) (φ d) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp hφ hC⟩
  set ψ := Function.invFunOn φ (Icc c d)
  have hψ : LeftInvOn ψ φ (Icc c d) := hφ.strictMonoOn.injOn.leftInvOn_invFunOn
  have h' : IsPiecewiseC1CurveWithVelocityIn C (γ ∘ φ) (ψ (φ c)) (ψ (φ d)) := by
    rwa [hψ (left_mem_Icc.2 hφ.lt.le), hψ (right_mem_Icc.2 hφ.lt.le)]
  refine (h'.comp (hφ.of_leftInvOn hψ) hC).congr ?_
  rw [← hφ.bijOn.image_eq]
  rintro _ ⟨t, ht, rfl⟩
  simp only [Function.comp_apply, hψ ht]

/-- **Invariance under translations of the parameter.** For any set `C` of tangent vectors, the
curve `t ↦ γ (t + c)` has velocities in `C` on `[a, b]` exactly when `γ` has velocities in `C` on
`[a + c, b + c]`. -/
theorem isPiecewiseC1CurveWithVelocityIn_comp_add_right_iff (c : ℝ) :
    IsPiecewiseC1CurveWithVelocityIn C (fun t ↦ γ (t + c)) a b ↔
      IsPiecewiseC1CurveWithVelocityIn C γ (a + c) (b + c) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_add_right⟩
  have h' : IsPiecewiseC1CurveWithVelocityIn C (fun t ↦ γ (t + c)) (a + c + -c) (b + c + -c) := by
    simpa only [add_neg_cancel_right] using h
  simpa only [neg_add_cancel_right] using h'.comp_add_right

end TauCeti.Manifold
