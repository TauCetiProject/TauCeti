/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Geometry.Manifold.ImmersionDiff
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.OfCompLeft
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Integral curves in coordinates

This file records the correspondence between an integral curve and the solution of the
coordinate equation it becomes when read in one fixed extended chart, in both directions, and the
uniqueness statement that comes with it: two integral curves on an open interval which agree once
agree throughout, as soon as one of them stays in a fixed chart over which the coordinate field is
continuously differentiable. It also identifies the constant integral curves with the zeros of
the field.

## Main results

* `IsMIntegralCurveOn.map_of_mfderiv_eq`: a map differentiable along an integral curve whose
  derivative intertwines the vector fields there sends it to an integral curve of the second field.
* `IsMIntegralCurveOn.of_comp`: a continuous lift through an immersion along which the fields
  are related is an integral curve.
* `IsMIntegralCurveAt.map_of_mfderiv_eq`: the corresponding result for local integral curves.
* `IsMIntegralCurveAt.of_comp_of_injective_mfderiv`: a differentiable curve whose image under a
  map with injective differential is a local integral curve of a related field is itself a local
  integral curve; `IsMIntegralCurve.of_comp_of_injective_mfderiv` is its global form.
* `IsMIntegralCurve.map_comp_neg_of_mfderiv_eq_neg`: a map whose differential carries `V` to `-W`
  sends reversed integral curves of `V` to integral curves of `W`.
* `IsMIntegralCurveOn.congr`: being an integral curve on a set only depends on the values of the
  curve on that set, and `IsMIntegralCurveOn.of_forall_mem_nhdsWithin`: it is a local property of
  the set.
* `IsMIntegralCurveOn.union_of_isClosed`: integral curves on two closed sets of times glue to an
  integral curve on their union.
* `IsMIntegralCurveOn.comp_add_Ioi_sub` translates a solution on an open forward ray by
  shifting the endpoint of the ray.
* `IsMIntegralCurveOn.comp_neg`: running an integral curve of `v` on `s` backwards gives an
  integral curve of `-v` on `-s`.
* `isMIntegralCurve_const_iff`: a constant curve is an integral curve exactly at a zero of the
  field.
* `IsMIntegralCurve.comp_neg`: running an integral curve of `v` backwards gives an integral curve
  of `-v`.
* `TauCeti.isMIntegralCurve_congr_vectorField`: being an integral curve only depends on the values
  of the vector field along the curve.
* `TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn`: in a vector space, integral curves of a
  vector field are the solutions of the autonomous differential equation it defines;
  `TauCeti.isMIntegralCurve_iff_isIntegralCurve` is its global form.
* `IsIntegralCurve.isMIntegralCurve_symm_comp`: a solution of `c' = V(c)` in the target of a
  chart, differentiable in both directions, whose derivative sends the vector field `X` to `V`, is
  carried by the inverse chart to an integral curve of `X`.
* `IsIntegralCurve.eq_of_contDiff`: two solutions of the autonomous differential equation of a
  continuously differentiable vector field on a vector space which agree at one time are equal.
* `IsIntegralCurve.exists_ne_zero`: a solution of the autonomous differential equation of a vector
  field which tends to distinct limits at `-∞` and `+∞` passes through a point where the field
  does not vanish.
* `IsMIntegralCurveOn.of_extChartAt_symm_of_hasDerivWithinAt`: a coordinate solution on an
  arbitrary set of times, which may meet the boundary of the model, gives a manifold integral
  curve. `IsMIntegralCurveAt.of_extChartAt_symm` is its form on a neighbourhood of a time.
  Conversely, `HasMFDerivAt.hasDerivAt_extChartAt_comp` shows that a curve read in a fixed
  extended chart has the coordinate expression of its velocity as velocity, so an integral curve
  solves the coordinate equation there.
* `TauCeti.exists_mem_nhds_continuousOn_tangentCoordChange`: a vector field continuous near a
  point has a coordinate expression in the extended chart there which is continuous near the image
  of the point.
* `IsMIntegralCurveOn.eqOn_of_contDiffOn_extChartAt`: uniqueness of integral curves on an open
  interval, with the field regular in one fixed chart only.

## References

* Mathlib's proof of `exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless`, whose extended-chart
  calculation is adapted by `IsMIntegralCurveOn.of_extChartAt_symm_of_hasDerivWithinAt` in the
  reverse direction.
* Mathlib's `isMIntegralCurveOn_Ioo_eqOn_of_contMDiff`, whose connectedness argument is followed by
  `IsMIntegralCurveOn.eqOn_of_contDiffOn_extChartAt`.
-/

public section

open Bundle Function Manifold Set
open scoped ContDiff Manifold Pointwise Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

namespace IsMIntegralCurveOn

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- A map differentiable along an integral curve whose derivative intertwines the vector fields
there sends it to an integral curve of the second field. -/
theorem map_of_mfderiv_eq {f : M → M'} {V : (x : M) → TangentSpace I x}
    {W : (x : M') → TangentSpace I' x} {γ : ℝ → M} {s : Set ℝ}
    (hf : ∀ t ∈ s, MDifferentiableAt I I' f (γ t))
    (hVW : ∀ t ∈ s, mfderiv I I' f (γ t) (V (γ t)) = W (f (γ t)))
    (hγ : IsMIntegralCurveOn γ V s) : IsMIntegralCurveOn (f ∘ γ) W s := by
  intro t ht
  have hder :
      (mfderiv I I' f (γ t)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (V (γ t))) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (W (f (γ t))) := by
    rw [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton,
      ContinuousLinearMap.smulRight_one_eq_toSpanSingleton,
      ContinuousLinearMap.comp_toSpanSingleton, hVW t ht]
  -- Unfold composition at the base point so the dependent target tangent spaces are definitionally
  -- identical; no rewrite lemma expresses this type-level conversion.
  change HasMFDerivAt[s] (f ∘ γ) t
    ((1 : ℝ →L[ℝ] ℝ).smulRight (W (f (γ t))))
  rw [← hder]
  exact (hf t ht).hasMFDerivAt.comp_hasMFDerivWithinAt t (hγ t ht)

/-- A continuous lift of an integral curve is an integral curve of the related field if the
differential of the projection has a continuous linear left inverse along the lift. -/
theorem of_comp {f : M → M'} {V : (x : M) → TangentSpace I x} {W : (x : M') → TangentSpace I' x}
    {γ : ℝ → M} {s : Set ℝ} (hγ : IsMIntegralCurveOn (f ∘ γ) W s)
    (hf : ∀ t ∈ s, IsDiffImmersionAt I I' f (γ t))
    (hVW : ∀ t ∈ s, mfderiv I I' f (γ t) (V (γ t)) = W (f (γ t)))
    (hc : ContinuousOn γ s) : IsMIntegralCurveOn γ V s := by
  intro t ht
  obtain ⟨L, hL⟩ := isDiffImmersionAt_iff.mp (hf t ht)
  refine (HasMFDerivWithinAt.of_comp_of_leftInverse
    (hf t ht).mdifferentiableAt.hasMFDerivAt (hc t ht) (hγ t ht) hL).congr_mfderiv ?_
  rw [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton,
    ContinuousLinearMap.smulRight_one_eq_toSpanSingleton]
  -- Applying the composition law identifies the parameter tangent space with ℝ.
  refine (ContinuousLinearMap.comp_toSpanSingleton L (W (f (γ t)))).trans ?_
  rw [← hVW t ht, hL _]

/-- **Being an integral curve on a set is a property of the values on that set.** The values of a
curve outside its parameter set are junk, so a curve agreeing with an integral curve on the set is
again an integral curve there. -/
theorem congr {V : (x : M) → TangentSpace I x} {γ γ' : ℝ → M} {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ V s) (h : Set.EqOn γ' γ s) : IsMIntegralCurveOn γ' V s := by
  intro t ht
  apply ((hγ t ht).congr_mono h (h ht) Set.Subset.rfl).congr_mfderiv
  -- Normalize the common base point so the dependent tangent spaces and their cast coincide.
  rw [h ht]
  rfl

/-- **Gluing along closed sets of times.** A curve which is an integral curve of `v` on two
closed sets of times is an integral curve on their union. -/
theorem union_of_isClosed {V : (x : M) → TangentSpace I x} {γ : ℝ → M} {s t : Set ℝ}
    (hs : IsMIntegralCurveOn γ V s) (ht : IsMIntegralCurveOn γ V t) (hsc : IsClosed s)
    (htc : IsClosed t) : IsMIntegralCurveOn γ V (s ∪ t) := by
  intro r hr
  by_cases hrs : r ∈ s <;> by_cases hrt : r ∈ t
  · exact (hs r hrs).union (ht r hrt)
  -- Away from the other closed set, each set is a neighbourhood of `r` within the union.
  · exact (hs r hrs).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.2 ⟨tᶜ, htc.isOpen_compl, hrt, fun x hx ↦ hx.2.resolve_right hx.1⟩)
  · exact (ht r hrt).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.2 ⟨sᶜ, hsc.isOpen_compl, hrs, fun x hx ↦ hx.2.resolve_left hx.1⟩)
  · exact absurd hr (by simp [hrs, hrt])

/-- **Being an integral curve is local in the set of times.** If every time `t` of `s` has a
neighbourhood within `s` on which `γ` is an integral curve of `v`, then `γ` is an integral curve
of `v` on `s`. -/
theorem of_forall_mem_nhdsWithin {V : (x : M) → TangentSpace I x} {γ : ℝ → M} {s : Set ℝ}
    (h : ∀ t ∈ s, ∃ u ∈ 𝓝[s] t, t ∈ u ∧ IsMIntegralCurveOn γ V u) :
    IsMIntegralCurveOn γ V s := fun t ht ↦ by
  obtain ⟨u, hu, htu, hγ⟩ := h t ht
  exact (hγ t htu).mono_of_mem_nhdsWithin hu

/-- Translating time by `b` moves the endpoint of an open forward ray from `a` to `a - b`. -/
theorem comp_add_Ioi_sub {v : (x : M) → TangentSpace I x} {γ : ℝ → M} {a : ℝ}
    (hγ : IsMIntegralCurveOn γ v (Ioi a)) (b : ℝ) :
    IsMIntegralCurveOn (γ ∘ (· + b)) v (Ioi (a - b)) := by
  rw [← preimage_add_const_Ioi]
  exact hγ.comp_add b

/-- **Time reversal on a set of times.** Running an integral curve of `v` on `s` backwards gives
an integral curve of `-v` on `-s`. -/
theorem comp_neg {V : (x : M) → TangentSpace I x} {γ : ℝ → M} {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ V s) : IsMIntegralCurveOn (fun t ↦ γ (-t)) (-V) (-s) := by
  convert hγ.comp_mul (-1) using 1
  · ext t
    rw [comp_apply, mul_neg_one]
  · ext y
    rw [Pi.neg_apply, Pi.smul_apply, neg_smul, one_smul]
  · ext t
    simp only [Set.mem_neg, mem_ofPred_eq, mul_neg_one]

end IsMIntegralCurveOn

/-- **Constant integral curves are the zeros of the field.** The constant curve at `x` is an
integral curve of `v` exactly when `v x = 0`. -/
@[simp]
theorem isMIntegralCurve_const_iff {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {v : (x : M) → TangentSpace I x} {x : M} :
    IsMIntegralCurve (fun _ ↦ x) v ↔ v x = 0 := by
  refine ⟨fun h ↦ ?_, isMIntegralCurve_const⟩
  -- The derivative of the constant curve is `0`, and evaluating `1 ↦ v x` at `1` gives `v x`.
  have h₀ := (h 0).mfderiv
  rw [mfderiv_const] at h₀
  have h₁ : v x = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (v x) 1 := by simp
  exact h₁.trans (ContinuousLinearMap.ext_iff.1 h₀ (1 : ℝ)).symm

/-- **Time reversal.** Running an integral curve of `v` backwards gives an integral curve of
`-v`. -/
theorem IsMIntegralCurve.comp_neg {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {v : (x : M) → TangentSpace I x} {γ : ℝ → M} (hγ : IsMIntegralCurve γ v) :
    IsMIntegralCurve (fun t ↦ γ (-t)) (-v) := by
  rw [isMIntegralCurve_iff_isMIntegralCurveOn] at hγ ⊢
  simpa using hγ.comp_neg

namespace IsMIntegralCurveAt

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- A map eventually differentiable along a local integral curve whose derivative eventually
intertwines the vector fields sends it to a local integral curve of the second field. -/
theorem map_of_mfderiv_eq {f : M → M'} {V : (x : M) → TangentSpace I x}
    {W : (x : M') → TangentSpace I' x} {γ : ℝ → M} {t₀ : ℝ}
    (hf : ∀ᶠ t in 𝓝 t₀, MDifferentiableAt I I' f (γ t))
    (hVW : ∀ᶠ t in 𝓝 t₀, mfderiv I I' f (γ t) (V (γ t)) = W (f (γ t)))
    (hγ : IsMIntegralCurveAt γ V t₀) : IsMIntegralCurveAt (f ∘ γ) W t₀ := by
  rw [isMIntegralCurveAt_iff] at hγ ⊢
  obtain ⟨s, hs, hγs⟩ := hγ
  rw [Filter.eventually_iff_exists_mem] at hf hVW
  obtain ⟨sf, hsf, hf⟩ := hf
  obtain ⟨sVW, hsVW, hVW⟩ := hVW
  refine ⟨s ∩ sf ∩ sVW, Filter.inter_mem (Filter.inter_mem hs hsf) hsVW, ?_⟩
  exact (hγs.mono (Set.inter_subset_left.trans Set.inter_subset_left)).map_of_mfderiv_eq
    (fun t ht ↦ hf t ht.1.2) (fun t ht ↦ hVW t ht.2)

/-- **Local integral curves lift through maps with injective differential.** Let `γ` be
differentiable near `t₀`, and let `f` have injective differential at the points of `γ` near `t₀`
and carry the vector field `V` to `W` there. If `f ∘ γ` is a local integral curve of `W` at `t₀`,
then `γ` is a local integral curve of `V` at `t₀`. This is the converse of `map_of_mfderiv_eq`, for
instance for the inclusion of an immersed submanifold to which `W` is tangent. -/
theorem of_comp_of_injective_mfderiv {f : M → M'} {V : (x : M) → TangentSpace I x}
    {W : (x : M') → TangentSpace I' x} {γ : ℝ → M} {t₀ : ℝ}
    (hγ : ∀ᶠ t in 𝓝 t₀, MDifferentiableAt 𝓘(ℝ) I γ t)
    (hf : ∀ᶠ t in 𝓝 t₀, Injective (mfderiv I I' f (γ t)))
    (hVW : ∀ᶠ t in 𝓝 t₀, mfderiv I I' f (γ t) (V (γ t)) = W (f (γ t)))
    (h : IsMIntegralCurveAt (f ∘ γ) W t₀) : IsMIntegralCurveAt γ V t₀ := by
  filter_upwards [hγ, hf, hVW, h] with t hγd hft hVWt ht
  have hγt := hγd.hasMFDerivAt
  have hder : (mfderiv I I' f (γ t)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (V (γ t))) =
      (1 : ℝ →L[ℝ] ℝ).smulRight (W (f (γ t))) := by
    rw [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton,
      ContinuousLinearMap.smulRight_one_eq_toSpanSingleton,
      ContinuousLinearMap.comp_toSpanSingleton, hVWt]
  -- The chain rule and the integral curve equation give two derivatives of `f ∘ γ` at `t`, so
  -- the differential of `f` identifies the velocity of `γ` with `V`.
  have heq := ((mdifferentiableAt_of_mfderiv_injective hft).hasMFDerivAt.comp t
    hγt).mfderiv.symm.trans (ht.mfderiv.trans hder.symm)
  exact hγt.congr_mfderiv
    (ContinuousLinearMap.ext_ring (hft (ContinuousLinearMap.ext_iff.1 heq (1 : ℝ))))

end IsMIntegralCurveAt

/-- **Integral curves lift through maps with injective differential.** Let `γ` be a
differentiable curve, and let `f` have injective differential at every point of `γ` and carry the
vector field `V` to `W` there. If `f ∘ γ` is an integral curve of `W`, then `γ` is an integral
curve of `V`. This is the global form of `IsMIntegralCurveAt.of_comp_of_injective_mfderiv`. -/
theorem IsMIntegralCurve.of_comp_of_injective_mfderiv {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] {f : M → M'}
    {V : (x : M) → TangentSpace I x} {W : (x : M') → TangentSpace I' x} {γ : ℝ → M}
    (hγ : MDifferentiable 𝓘(ℝ) I γ) (hf : ∀ t, Injective (mfderiv I I' f (γ t)))
    (hVW : ∀ t, mfderiv I I' f (γ t) (V (γ t)) = W (f (γ t)))
    (h : IsMIntegralCurve (f ∘ γ) W) : IsMIntegralCurve γ V :=
  isMIntegralCurve_iff_isMIntegralCurveAt.2 fun t₀ ↦
    IsMIntegralCurveAt.of_comp_of_injective_mfderiv (.of_forall hγ) (.of_forall hf)
      (.of_forall hVW) (h.isMIntegralCurveAt t₀)

/-- **Reversed integral curves through a map carrying `V` to `-W`.** Let `γ` be an integral curve
of `V`. If `f` is differentiable along `γ` and its differential sends `V` to `-W` there, then the
curve `t ↦ f (γ (-t))` is an integral curve of `W`. -/
theorem IsMIntegralCurve.map_comp_neg_of_mfderiv_eq_neg {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] {f : M → M'}
    {V : (x : M) → TangentSpace I x} {W : (x : M') → TangentSpace I' x} {γ : ℝ → M}
    (hf : ∀ t, MDifferentiableAt I I' f (γ t))
    (hVW : ∀ t, mfderiv I I' f (γ t) (V (γ t)) = -W (f (γ t)))
    (hγ : IsMIntegralCurve γ V) : IsMIntegralCurve (fun t ↦ f (γ (-t))) W := by
  have hγ' := hγ.comp_neg
  rw [isMIntegralCurve_iff_isMIntegralCurveOn] at hγ' ⊢
  exact hγ'.map_of_mfderiv_eq (fun t _ ↦ hf (-t))
    (fun t _ ↦ by rw [Pi.neg_apply, map_neg, hVW, neg_neg])

namespace TauCeti

/-- **Being an integral curve only depends on the vector field along the curve.** If two vector
fields agree at every point of a curve, it is an integral curve of one exactly when it is an
integral curve of the other. -/
theorem isMIntegralCurve_congr_vectorField {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {γ : ℝ → M} {v w : (x : M) → TangentSpace I x} (hvw : ∀ t, v (γ t) = w (γ t)) :
    IsMIntegralCurve γ v ↔ IsMIntegralCurve γ w :=
  ⟨fun hγ t ↦ hvw t ▸ hγ t, fun hγ t ↦ (hvw t).symm ▸ hγ t⟩

/-- **Integral curves in a vector space.** For the model `𝓘(ℝ, E)` of `E` on itself, a curve is an
integral curve of a vector field on a set exactly when it solves, on that set, the autonomous
differential equation `γ' = v ∘ γ` in the sense of Mathlib's `IsIntegralCurveOn`. -/
theorem isMIntegralCurveOn_iff_isIntegralCurveOn {γ : ℝ → E}
    {v : (x : E) → TangentSpace 𝓘(ℝ, E) x} {s : Set ℝ} :
    IsMIntegralCurveOn γ v s ↔ IsIntegralCurveOn γ (fun _ x ↦ v x) s := by
  -- `smulRight 1 w` is `toSpanSingleton ℝ w` by definition (`ContinuousLinearMap.smulRight_id`).
  exact forall₂_congr fun t _ ↦ hasMFDerivWithinAt_iff_hasFDerivWithinAt.trans
    (hasDerivWithinAt_iff_hasFDerivWithinAt (f := γ) (f' := (v (γ t) : E))).symm

/-- **Global integral curves in a vector space.** For the model `𝓘(ℝ, E)` of `E` on itself, a
curve is an integral curve of a vector field exactly when it solves the autonomous differential
equation `γ' = v ∘ γ` in the sense of Mathlib's `IsIntegralCurve`. -/
theorem isMIntegralCurve_iff_isIntegralCurve {γ : ℝ → E}
    {v : (x : E) → TangentSpace 𝓘(ℝ, E) x} :
    IsMIntegralCurve γ v ↔ IsIntegralCurve γ (fun _ x ↦ v x) :=
  isMIntegralCurve_iff_isMIntegralCurveOn.trans <|
    isMIntegralCurveOn_iff_isIntegralCurveOn.trans isIntegralCurveOn_univ

end TauCeti

/-- **An integral curve in the target of a chart is an integral curve on the manifold.** Let `ψ`
be a chart of `M`, differentiable in both directions, whose derivative sends a vector field `X` on
`M` to the field `V` on its target along a curve `c` in the target. If `c` solves `c' = V(c)`, then
`ψ⁻¹ ∘ c` is an integral curve of `X`. -/
theorem IsIntegralCurve.isMIntegralCurve_symm_comp {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ψ : OpenPartialHomeomorph M W} (hψ : ψ.MDifferentiable I 𝓘(ℝ, W))
    {X : (w : M) → TangentSpace I w} {V : W → W} {c : ℝ → W}
    (hc : IsIntegralCurve c fun _ w ↦ V w) (hct : ∀ σ, c σ ∈ ψ.target)
    (hX : ∀ σ, mvfderiv I ψ (ψ.symm (c σ)) (X (ψ.symm (c σ))) = V (c σ)) :
    IsMIntegralCurve (ψ.symm ∘ c) X := by
  refine IsMIntegralCurve.of_comp_of_injective_mfderiv (I' := 𝓘(ℝ, W)) (f := ψ)
    (W := fun w ↦ V w) (fun σ ↦ ?_) (fun σ ↦ ?_) (fun σ ↦ ?_) ?_
  · exact (hψ.mdifferentiableAt_symm (hct σ)).comp σ (hc σ).differentiableAt.mdifferentiableAt
  · -- The derivative of the inverse chart is a left inverse of the derivative of the chart.
    exact Function.LeftInverse.injective fun v ↦
      congrArg (fun L ↦ L v) (hψ.symm_comp_deriv (ψ.map_target (hct σ)))
  · rw [mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply, comp_apply, hX,
      NormedSpace.fromTangentSpace_symm_apply, ψ.right_inv (hct σ)]
  · have hψc : ψ ∘ ψ.symm ∘ c = c := funext fun σ ↦ ψ.right_inv (hct σ)
    rw [hψc]
    exact TauCeti.isMIntegralCurve_iff_isIntegralCurve.2 hc

/-- **Uniqueness of integral curves of a `C¹` autonomous field.** Two solutions of the autonomous
differential equation `γ' = v ∘ γ` of a continuously differentiable vector field `v` on a vector
space which agree at one time agree at all times. -/
theorem IsIntegralCurve.eq_of_contDiff {v : E → E} (hv : ContDiff ℝ 1 v) {γ γ' : ℝ → E}
    (hγ : IsIntegralCurve γ (fun _ ↦ v)) (hγ' : IsIntegralCurve γ' (fun _ ↦ v)) {t₀ : ℝ}
    (h : γ t₀ = γ' t₀) : γ = γ' := by
  -- Read the vector space as a manifold modelled on itself, where integral curves of a smooth
  -- field are unique.
  have hM : ∀ c : ℝ → E, IsIntegralCurve c (fun _ ↦ v) →
      IsMIntegralCurve c (fun x ↦ (v x : TangentSpace 𝓘(ℝ, E) x)) := fun c hc ↦
    isMIntegralCurve_iff_isMIntegralCurveOn.2
      (TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn.2 (hc.isIntegralCurveOn _))
  exact isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (contMDiff_vectorSpace_iff_contDiff.2 hv)
    (hM γ hγ) (hM γ' hγ') h

/-- **An integral curve between distinct limits is not stationary.** If a solution of the
autonomous differential equation `γ' = v ∘ γ` on a vector space tends to different limits at
`-∞` and `+∞`, then the field `v` does not vanish identically along it. -/
theorem IsIntegralCurve.exists_ne_zero {v : E → E} {γ : ℝ → E}
    (hγ : IsIntegralCurve γ (fun _ ↦ v)) {p q : E} (hbot : Filter.Tendsto γ Filter.atBot (𝓝 p))
    (htop : Filter.Tendsto γ Filter.atTop (𝓝 q)) (hpq : p ≠ q) :
    ∃ t, v (γ t) ≠ 0 := by
  by_contra! h
  have hconst : γ = fun _ ↦ γ 0 :=
    funext fun t ↦ is_const_of_deriv_eq_zero (fun t ↦ (hγ t).differentiableAt)
      (fun t ↦ by simp only [(hγ t).deriv, h t]) t 0
  rw [hconst] at hbot htop
  exact hpq ((tendsto_nhds_unique tendsto_const_nhds hbot).symm.trans
    (tendsto_nhds_unique tendsto_const_nhds htop))

/-- A curve in the extended chart at `x₀` that stays in the chart target on a set `s` of times and
whose derivative within `s` is the coordinate expression of a vector field is an integral curve of
the field on `s` once pulled back through the inverse chart. The curve may meet the boundary of the
model and `s` is an arbitrary set of times, such as a half-open interval starting at an initial
time. -/
theorem IsMIntegralCurveOn.of_extChartAt_symm_of_hasDerivWithinAt
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {x₀ : M} {f : ℝ → E} {s : Set ℝ} {v : (x : M) → TangentSpace I x}
    (hderiv : ∀ t ∈ s, HasDerivWithinAt f ((tangentCoordChange I ((extChartAt I x₀).symm (f t)) x₀
      ((extChartAt I x₀).symm (f t))) (v ((extChartAt I x₀).symm (f t)))) s t)
    (htarget : ∀ t ∈ s, f t ∈ (extChartAt I x₀).target) :
    IsMIntegralCurveOn ((extChartAt I x₀).symm ∘ f) v s := by
  intro t ht
  have hft := htarget t ht
  have hft1 : (extChartAt I x₀).symm (f t) ∈ (extChartAt I x₀).source :=
    (extChartAt I x₀).map_target hft
  have hft2 := mem_extChartAt_source (I := I) ((extChartAt I x₀).symm (f t))
  refine ⟨(continuousOn_extChartAt_symm x₀ _ hft).comp (hderiv t ht).continuousWithinAt
    fun r hr ↦ htarget r hr, ?_⟩
  -- The chart change from `x₀` to the chart at the current point is differentiable within the
  -- range of the model, which contains the whole curve.
  have hchange := hasFDerivWithinAt_tangentCoordChange (I := I) ⟨hft1, hft2⟩
  rw [(extChartAt I x₀).right_inv hft] at hchange
  have hcomp := (hchange.comp_hasDerivWithinAt t (hderiv t ht) fun r hr ↦
    extChartAt_target_subset_range x₀ (htarget r hr)).congr_deriv
    ((tangentCoordChange_comp ⟨⟨hft2, hft1⟩, hft2⟩).trans (tangentCoordChange_self hft2))
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    PartialEquiv.refl_symm, modelWithCornersSelf_coe, Function.comp_def, id_eq, range_id,
    preimage_id, inter_univ]
  -- The manifold derivative is read between the model spaces through `tangentSpaceCastModel` on
  -- both sides, which identifies `TangentSpace 𝓘(ℝ, ℝ) t` with `ℝ` and `TangentSpace I _` with `E`
  -- by the identity map; Mathlib has no rewrite lemma for this cast, so it is unfolded
  -- definitionally here, leaving the Fréchet form `smulRight 1 _` of the coordinate derivative.
  change HasFDerivWithinAt _ ((1 : ℝ →L[ℝ] ℝ).smulRight (v ((extChartAt I x₀).symm (f t)))) s t
  exact hcomp.hasFDerivWithinAt

/-- A coordinate curve whose values stay in an extended-chart target and whose derivative is the
coordinate expression of a vector field gives a manifold integral curve after applying the inverse
chart. -/
theorem IsMIntegralCurveAt.of_extChartAt_symm
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {x₀ : M} {f : ℝ → E} {t₀ : ℝ} {v : (x : M) → TangentSpace I x}
    (htarget : ∀ᶠ t in nhds t₀, f t ∈ interior (extChartAt I x₀).target)
    (hderiv : ∀ᶠ t in nhds t₀,
      HasDerivAt f
        (tangentCoordChange I ((extChartAt I x₀).symm (f t)) x₀
          ((extChartAt I x₀).symm (f t)) (v ((extChartAt I x₀).symm (f t)))) t) :
    IsMIntegralCurveAt ((extChartAt I x₀).symm ∘ f) v t₀ := by
  obtain ⟨s, hs, haux⟩ := (hderiv.and htarget).exists_mem
  exact isMIntegralCurveAt_iff.mpr ⟨s, hs,
    IsMIntegralCurveOn.of_extChartAt_symm_of_hasDerivWithinAt
      (fun t ht ↦ (haux t ht).1.hasDerivWithinAt) fun t ht ↦ interior_subset (haux t ht).2⟩

/-- A vector field continuous on a neighbourhood of `x₀` reads, in the extended chart at `x₀`, as a
map of the model space continuous on a neighbourhood of the image of `x₀`. The point `x₀` may lie
on the boundary: off the range of the model, the inverse chart factors through `I.symm`. -/
theorem TauCeti.exists_mem_nhds_continuousOn_tangentCoordChange
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {v : (x : M) → TangentSpace I x} {x₀ : M} {U : Set M}
    (hv : ContinuousOn (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) U) (hU : U ∈ 𝓝 x₀) :
    ∃ S ∈ 𝓝 (extChartAt I x₀ x₀), ContinuousOn (fun y ↦
      tangentCoordChange I ((extChartAt I x₀).symm y) x₀ ((extChartAt I x₀).symm y)
        (v ((extChartAt I x₀).symm y))) S := by
  set e : E → E := fun y ↦
    tangentCoordChange I ((extChartAt I x₀).symm y) x₀ ((extChartAt I x₀).symm y)
      (v ((extChartAt I x₀).symm y))
  -- The inverse extended chart factors through `I.symm`, which is continuous on all of `E`.
  set S := I.symm ⁻¹' ((chartAt H x₀).target ∩ (chartAt H x₀).symm ⁻¹' interior U)
  have hS : IsOpen S := I.continuous_symm.isOpen_preimage _ <|
    (chartAt H x₀).continuousOn_symm.isOpen_inter_preimage (chartAt H x₀).open_target
      isOpen_interior
  refine ⟨S, hS.mem_nhds ?_, fun y hy ↦ ?_⟩
  · simp only [S, mem_preimage, mem_inter_iff, extChartAt_coe, Function.comp_apply,
      I.left_inv, (chartAt H x₀).map_source (mem_chart_source H x₀), true_and,
      (chartAt H x₀).left_inv (mem_chart_source H x₀)]
    exact mem_interior_iff_mem_nhds.2 hU
  set z := I.symm y
  have hz : z ∈ (chartAt H x₀).target := hy.1
  have hyt : I z ∈ (extChartAt I x₀).target := by
    rw [extChartAt_target, mem_inter_iff, mem_preimage, I.left_inv]
    exact ⟨hz, mem_range_self _⟩
  have hsymm : (extChartAt I x₀).symm (I z) = (extChartAt I x₀).symm y := by
    simp only [extChartAt_coe_symm, Function.comp_apply, I.left_inv, z]
  have hsrc : (extChartAt I x₀).symm (I z) ∈ (chartAt H x₀).source := by
    rw [← extChartAt_source I]
    exact (extChartAt I x₀).map_target hyt
  -- Continuity of the section near `(extChartAt I x₀).symm y` is read in the chart at `x₀`.
  have h := (contMDiffAt_iff_of_mem_source (I := I) (I' := I.tangent) (n := 0)
    (f := fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) (x := x₀)
    (y := (⟨x₀, v x₀⟩ : TangentBundle I M)) hsrc
    ((TangentBundle.mem_chart_source_iff _ _).2 hsrc)).1
    ((contMDiffOn_zero_iff.2 hv).contMDiffAt (mem_interior_iff_mem_nhds.1 (hsymm ▸ hy.2)))
  rw [(extChartAt I x₀).right_inv hyt] at h
  -- The fibre coordinate of the chart of `TM` at `(x₀, v x₀)` is the tangent coordinate change.
  have he : ContinuousWithinAt e (range I) (I z) :=
    continuous_snd.continuousAt.comp_continuousWithinAt h.2.continuousWithinAt
  have hee : e ∘ (I ∘ I.symm) = e := funext fun y' ↦
    congrArg (fun x : M ↦ (tangentCoordChange I x x₀ x (v x) : E)) <| by
      simp only [Function.comp_apply, extChartAt_coe_symm, I.left_inv]
  rw [← hee]
  exact he.comp (f := I ∘ I.symm) (x := y)
    (I.continuous.comp I.continuous_symm).continuousWithinAt fun _ _ ↦ mem_range_self _

/-- **Local step of fixed-chart uniqueness.** Near a time of `Ioo a b` where two integral curves
agree, they agree, provided one of them stays in a fixed extended chart, over an open set on which
the coordinate expression of the field is continuously differentiable: both are then solutions of
the same locally Lipschitz coordinate equation with the same initial value. -/
private theorem IsMIntegralCurveOn.eventuallyEq_of_contDiffOn_extChartAt
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {v : (x : M) → TangentSpace I x} {x₀ : M} {a b t : ℝ} {γ δ : ℝ → M} {u : Set E}
    (hu : IsOpen u)
    (hv : ContDiffOn ℝ 1 (fun z ↦ tangentCoordChange I ((extChartAt I x₀).symm z) x₀
      ((extChartAt I x₀).symm z) (v ((extChartAt I x₀).symm z))) u)
    (hγ : IsMIntegralCurveOn γ v (Ioo a b)) (hδ : IsMIntegralCurveOn δ v (Ioo a b))
    (hγsrc : ∀ t ∈ Ioo a b, γ t ∈ (extChartAt I x₀).source)
    (hγu : ∀ t ∈ Ioo a b, extChartAt I x₀ (γ t) ∈ u)
    (htmem : t ∈ Ioo a b) (hteq : γ t = δ t) : ∀ᶠ r in 𝓝 t, γ r = δ r := by
  let φ := extChartAt I x₀
  let w : E → E := fun z ↦
    tangentCoordChange I (φ.symm z) x₀ (φ.symm z) (v (φ.symm z))
  have hJ : Ioo a b ∈ 𝓝 t := Ioo_mem_nhds htmem.1 htmem.2
  have hγat := hγ.isMIntegralCurveAt hJ
  have hδat := hδ.isMIntegralCurveAt hJ
  have hγst := hγsrc t htmem
  have hδst : δ t ∈ φ.source := hteq ▸ hγst
  have hγut := hγu t htmem
  have hvat : ContDiffAt ℝ 1 w (φ (γ t)) :=
    (hv (φ (γ t)) hγut).contDiffAt (hu.mem_nhds hγut)
  obtain ⟨K, z, hz, hlip⟩ : ∃ K, ∃ z ∈ 𝓝 (φ (γ t)), LipschitzOnWith K w z :=
    hvat.exists_lipschitzOnWith
  have hγz : ∀ᶠ r in 𝓝 t, φ (γ r) ∈ z :=
    ((continuousAt_extChartAt' hγst).comp hγat.continuousAt).eventually hz
  have hδz : ∀ᶠ r in 𝓝 t, φ (δ r) ∈ z :=
    ((continuousAt_extChartAt' hδst).comp hδat.continuousAt).eventually (by
      rw [Function.comp_apply]
      rw [← hteq]
      exact hz)
  have hδsrc : ∀ᶠ r in 𝓝 t, δ r ∈ φ.source :=
    hδat.continuousAt.eventually_mem ((isOpen_extChartAt_source x₀).mem_nhds hδst)
  have hγderiv : ∀ᶠ r in 𝓝 t, HasDerivAt (φ ∘ γ) (w ((φ ∘ γ) r)) r := by
    filter_upwards [hJ] with r hr
    have hd := ((hγ r hr).hasMFDerivAt (Ioo_mem_nhds hr.1 hr.2)).hasDerivAt_extChartAt_comp
      (hγsrc r hr)
    convert hd using 1
    simp only [w, Function.comp_apply]
    rw [φ.left_inv (hγsrc r hr)]
  have hδderiv : ∀ᶠ r in 𝓝 t, HasDerivAt (φ ∘ δ) (w ((φ ∘ δ) r)) r := by
    filter_upwards [hJ, hδsrc] with r hr hrsrc
    have hd := ((hδ r hr).hasMFDerivAt (Ioo_mem_nhds hr.1 hr.2)).hasDerivAt_extChartAt_comp hrsrc
    convert hd using 1
    simp only [w, Function.comp_apply]
    rw [φ.left_inv hrsrc]
  have hcoord : (φ ∘ γ) =ᶠ[𝓝 t] (φ ∘ δ) :=
    ODE_solution_unique_of_eventually (.of_forall fun _ ↦ hlip)
      (hγderiv.and hγz) (hδderiv.and hδz) (congrArg φ hteq)
  filter_upwards [hcoord, hJ, hδsrc] with r hr hrJ hrδsrc
  exact φ.injOn (hγsrc r hrJ) hrδsrc hr

/-- **Fixed-chart uniqueness of integral curves.** Two integral curves on an open interval which
take the same value at one time of that interval agree on it, as soon as one of them stays in a
fixed extended chart, over an open set on which the coordinate expression of the field is
continuously differentiable. Unlike `isMIntegralCurveOn_Ioo_eqOn_of_contMDiff`, the field has to
be regular only in that one chart, not in the chart at each point of the curve. -/
theorem IsMIntegralCurveOn.eqOn_of_contDiffOn_extChartAt
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
    {v : (x : M) → TangentSpace I x} {x₀ : M} {a b t₀ : ℝ} {γ δ : ℝ → M} {u : Set E}
    (hu : IsOpen u)
    (hv : ContDiffOn ℝ 1 (fun z ↦ tangentCoordChange I ((extChartAt I x₀).symm z) x₀
      ((extChartAt I x₀).symm z) (v ((extChartAt I x₀).symm z))) u)
    (hγ : IsMIntegralCurveOn γ v (Ioo a b)) (hδ : IsMIntegralCurveOn δ v (Ioo a b))
    (hγsrc : ∀ t ∈ Ioo a b, γ t ∈ (extChartAt I x₀).source)
    (hγu : ∀ t ∈ Ioo a b, extChartAt I x₀ (γ t) ∈ u)
    (ht₀ : t₀ ∈ Ioo a b) (heq : γ t₀ = δ t₀) : EqOn γ δ (Ioo a b) := by
  -- The times of `Ioo a b` where the curves agree form a nonempty subset which is both open and
  -- relatively closed there, so connectedness of the interval makes it everything.
  set q := {t | γ t = δ t} ∩ Ioo a b
  suffices hsub : Ioo a b ⊆ q from fun t ht ↦ mem_ofPred.mp ((subset_def ▸ hsub) t ht).1
  apply isPreconnected_Ioo.subset_of_closure_inter_subset (s := Ioo a b) (u := q) _
    ⟨t₀, ⟨ht₀, ⟨heq, ht₀⟩⟩⟩
  · -- Relative closedness: both curves are continuous at a time of the interval, and one of them
    -- tends to the value of the other along the times where they agree.
    rintro t ⟨htc, htJ⟩
    have hJ : Ioo a b ∈ 𝓝 t := Ioo_mem_nhds htJ.1 htJ.2
    have hγt : Filter.Tendsto γ (𝓝[q] t) (𝓝 (γ t)) :=
      ((hγ.continuousWithinAt htJ).continuousAt hJ).continuousWithinAt
    have hδt : Filter.Tendsto δ (𝓝[q] t) (𝓝 (δ t)) :=
      ((hδ.continuousWithinAt htJ).continuousAt hJ).continuousWithinAt
    have hδγ : δ =ᶠ[𝓝[q] t] γ := by
      filter_upwards [self_mem_nhdsWithin] with r hr using (mem_ofPred.mp hr.1).symm
    exact ⟨tendsto_nhds_unique' (mem_closure_iff_nhdsWithin_neBot.mp htc) hγt (hδt.congr' hδγ),
      htJ⟩
  · -- Openness: near a time where the curves agree, both are solutions of the same locally
    -- Lipschitz coordinate equation with the same value, so they agree there too.
    rw [isOpen_iff_mem_nhds]
    intro t ht
    exact ((eventuallyEq_of_contDiffOn_extChartAt hu hv hγ hδ hγsrc hγu ht.2 ht.1).and
      (Ioo_mem_nhds ht.2.1 ht.2.2)).mono fun _ hr ↦ ⟨hr.1, hr.2⟩
