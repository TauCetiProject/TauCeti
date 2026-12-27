/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Complete
public import TauCeti.Geometry.Manifold.Flow.TimeDependent
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Translation

/-!
# Escape criterion and complete time-dependent flows

This file establishes the escape criterion and completeness criteria for time-dependent vector
fields on manifolds, together with the global properties of a time-dependent flow whose suspension
is complete.

Suppose that the manifold is Hausdorff and boundaryless with complete model space, and the
field is jointly `C¹`. The **escape criterion** says a solution can fail to reach a finite time
only by leaving every compact subset. It follows by applying the autonomous escape criteria to
the suspension `TauCeti.timeDependentSuspensionField` on `[s, b] × K`. A field vanishing outside a
fixed compact subset of `M` at all times has a complete suspension (providing the ambient
diffeomorphisms used in isotopy extension), and on a compact manifold every jointly `C¹`
time-dependent field has a complete suspension.

When the suspension of a jointly `C^n` time-dependent field (`1 ≤ n`) on a boundaryless manifold
modelled on a complete normed space is complete, the time-dependent flow is defined everywhere,
jointly `C^n`, satisfies the global two-time composition law, and each time map from `s` to `t` is
a `C^n` diffeomorphism (`TauCeti.timeDependentFlowDiffeomorph`) whose differential is a continuous
linear equivalence of tangent spaces (`TauCeti.timeDependentFlowMFDerivEquiv`).

## Main definitions

* `TauCeti.timeDependentFlowDiffeomorph`: for a complete suspension, the time map from `s` to `t`
  as a `C^n` diffeomorphism.
* `TauCeti.timeDependentFlowMFDerivEquiv`: for a complete suspension, the differential of the
  time map as a continuous linear equivalence of tangent spaces.

## Main results

The escape criterion and the compactness consequences below assume a Hausdorff boundaryless
manifold modelled on a complete normed space.

* `TauCeti.timeDependentFlowOf_const_smul`: the time-dependent flow of a constant multiple `c • v`
  of a complete autonomous field `v` is a time map of the flow of `v`.
* `TauCeti.mem_timeDependentFlowDomain_of_isCompact_of_mapsTo_Ico`,
  `TauCeti.mem_timeDependentFlowDomain_of_isCompact_of_mapsTo_Ioc`, and
  `TauCeti.mem_timeDependentFlowDomain_of_isCompact_of_mapsTo`: the escape criterion, a solution
  confined to a compact set at every time between `s` and `t` at which it is defined is defined at
  time `t`.
* `TauCeti.exists_gt_Icc_subset_setOf_mem_timeDependentFlowDomain` and
  `TauCeti.exists_lt_Icc_subset_setOf_mem_timeDependentFlowDomain`: such a solution extends across
  the endpoint.
* `TauCeti.isCompleteVectorField_timeDependentSuspensionField`: a time-dependent field vanishing
  outside a fixed compact set has a complete suspension.
* `TauCeti.isCompleteVectorField_timeDependentSuspensionField_of_compactSpace`: on a compact
  manifold every `C¹` time-dependent field has a complete suspension.
* `TauCeti.hasMFDerivAt_timeDependentFlowOf_of_compactSpace`: on a compact manifold the curves of
  the flow solve `γ' u = X u (γ u)` at all times.
* `TauCeti.timeDependentFlowDomain_eq_univ` and `TauCeti.timeDependentFlowOf_trans`: for a complete
  suspension, the flow is defined everywhere and satisfies the two-time composition law.
* `TauCeti.timeDependentFlowOf_eq_timeDependentFlowOf_sub`: for a complete suspension, the flow of
  the field run backwards from `θ`, `u ↦ -X (θ - u)`, from `s` to `t` is the flow of `X` from
  `θ - s` to `θ - t`.
* `TauCeti.isMIntegralCurveOn_timeDependentFlowOf`: for a complete suspension, on the times where
  `X` is an autonomous field `v`, the curves of the flow are integral curves of `v`.
* `TauCeti.contMDiff_timeDependentFlowOf`: for a complete suspension, the flow is jointly `C^n`
  everywhere.
* `TauCeti.hasMFDerivAt_timeDependentFlowOf_comp`: a map moved by the flow at a varying time,
  `y ↦ timeDependentFlowOf X s (τ y) (v y)`, has derivative `dφ ∘ dv + dτ ⊗ X`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Lemma 9.19
  (the escape lemma) and Theorem 9.48 (the fundamental theorem on time-dependent flows).
* M. W. Hirsch, *Differential Topology*, Springer GTM 33 (1976), Chapter 8, §1 (isotopy extension
  by compactly supported time-dependent vector fields).
-/

public section

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {X : ℝ → (x : M) → TangentSpace I x} {s t : ℝ} {x : M}

/-- **The time-dependent flow of a constant multiple of a complete autonomous field.** For a
complete `C¹` vector field `v` and `c : ℝ`, flowing the time-independent field `c • v` from time `s`
to time `t` is the time-`(t - s) * c` map of the flow of `v`. -/
theorem timeDependentFlowOf_const_smul [T2Space M] [IsManifold I 1 M]
    {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hcomplete : IsCompleteVectorField v) (c s t : ℝ) :
    timeDependentFlowOf (fun _ ↦ c • v) s t = flowOf v ((t - s) * c) := by
  have hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, (c • v) p.2⟩ : TangentBundle I M)) :=
    (ContMDiff.const_smul_section (a := c) hv).comp contMDiff_snd
  funext x
  -- The trajectory of `v` through `x`, run at speed `c` from time `s`, solves the equation of
  -- `c • v`.
  have hγ := ((hcomplete.isMIntegralCurve_flowOf hv x).comp_mul c).comp_add (-s)
  have h := timeDependentFlowOf_eq_of_forall_hasMFDerivAt
    (fun _ ↦ hX.contMDiffAt) (X := fun _ ↦ c • v)
    (γ := fun u ↦ flowOf v ((u + -s) * c) x) hγ s t
  simpa [flowOf_zero, sub_eq_add_neg] using h

/-! ### The escape criterion and completeness criteria -/

section Escape

variable [CompleteSpace E] [IsManifold I 1 M] [BoundarylessManifold I M]
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
    (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
include hX

variable [T2Space M]

omit [CompleteSpace E] [BoundarylessManifold I M] in
/-- If `X` vanishes outside `K` at all times, its flow from `x` stays in `insert x K`.
Outside the flow domain the value is `x` by definition. -/
theorem timeDependentFlowOf_mem_insert {K : Set M} (hXK : ∀ u, ∀ y ∉ K, X u y = 0) :
    timeDependentFlowOf X s t x ∈ insert x K := by
  by_cases h : ((s, t), x) ∈ timeDependentFlowDomain X
  · by_contra hy
    rw [mem_insert_iff, not_or] at hy
    have hfix := fun u ↦ hXK u _ hy.2
    have hback := (timeDependentFlowOf_symm_of_mem hX h).2
    rw [timeDependentFlowOf_eq_self_of_forall_eq_zero (fun _ ↦ hX.contMDiffAt) hfix] at hback
    exact hy.1 hback
  simp [timeDependentFlowOf_of_notMem h]

/-- **The escape criterion, forwards in time.** If the solution of the time-dependent equation
through `x` at time `s` lies in a fixed compact set `K` at every time of `[s, b)` at which it is
defined, then it is defined at time `b`. -/
theorem mem_timeDependentFlowDomain_of_isCompact_of_mapsTo_Ico {K : Set M} (hK : IsCompact K)
    {b : ℝ} (hsb : s ≤ b)
    (hmaps : MapsTo (fun u ↦ timeDependentFlowOf X s u x)
      ({u | ((s, u), x) ∈ timeDependentFlowDomain X} ∩ Ico s b) K) :
    ((s, b), x) ∈ timeDependentFlowDomain X := by
  -- Apply the autonomous escape criterion to the suspension, confined to `[s, b] × K`.
  rw [mem_timeDependentFlowDomain, mem_flowDomain]
  refine mem_maximalIntegralCurveInterval_of_isCompact_of_mapsTo_Ico
    (contMDiff_timeDependentSuspensionField hX) ((isCompact_Icc (a := s) (b := b)).prod hK)
    (sub_nonneg.2 hsb) fun τ hτ ↦ ?_
  rw [maximalIntegralCurve_timeDependentSuspensionField hτ.1]
  exact ⟨⟨by linarith [hτ.2.1], by linarith [hτ.2.2]⟩,
    hmaps ⟨mem_timeDependentFlowDomain_of_mem_maximalIntegralCurveInterval hτ.1,
      by linarith [hτ.2.1], by linarith [hτ.2.2]⟩⟩

/-- **The escape criterion, backwards in time.** If the solution of the time-dependent equation
through `x` at time `s` lies in a fixed compact set `K` at every time of `(a, s]` at which it is
defined, then it is defined at time `a`. -/
theorem mem_timeDependentFlowDomain_of_isCompact_of_mapsTo_Ioc {K : Set M} (hK : IsCompact K)
    {a : ℝ} (has : a ≤ s)
    (hmaps : MapsTo (fun u ↦ timeDependentFlowOf X s u x)
      ({u | ((s, u), x) ∈ timeDependentFlowDomain X} ∩ Ioc a s) K) :
    ((s, a), x) ∈ timeDependentFlowDomain X := by
  -- Apply the autonomous escape criterion to the suspension, confined to `[a, s] × K`.
  rw [mem_timeDependentFlowDomain, mem_flowDomain]
  refine mem_maximalIntegralCurveInterval_of_isCompact_of_mapsTo_Ioc
    (contMDiff_timeDependentSuspensionField hX) ((isCompact_Icc (a := a) (b := s)).prod hK)
    (sub_nonpos.2 has) fun τ hτ ↦ ?_
  rw [maximalIntegralCurve_timeDependentSuspensionField hτ.1]
  exact ⟨⟨by linarith [hτ.2.1], by linarith [hτ.2.2]⟩,
    hmaps ⟨mem_timeDependentFlowDomain_of_mem_maximalIntegralCurveInterval hτ.1,
      by linarith [hτ.2.1], by linarith [hτ.2.2]⟩⟩

/-- **Existence through a time interval by compact containment.** If the solution of the
time-dependent equation through `x` at time `s` lies in a fixed compact set at every time between
`s` and `t` at which it is defined, then it is defined at time `t`, and so at every time between
`s` and `t`. -/
theorem mem_timeDependentFlowDomain_of_isCompact_of_mapsTo {K : Set M} (hK : IsCompact K)
    (hmaps : MapsTo (fun u ↦ timeDependentFlowOf X s u x)
      ({u | ((s, u), x) ∈ timeDependentFlowDomain X} ∩ uIcc s t) K) :
    ((s, t), x) ∈ timeDependentFlowDomain X := by
  rcases le_total s t with hst | hts
  · exact mem_timeDependentFlowDomain_of_isCompact_of_mapsTo_Ico hX hK hst
      (hmaps.mono_left (inter_subset_inter_right _ (Ico_subset_Icc_self.trans Icc_subset_uIcc)))
  · exact mem_timeDependentFlowDomain_of_isCompact_of_mapsTo_Ioc hX hK hts
      (hmaps.mono_left (inter_subset_inter_right _ (Ioc_subset_Icc_self.trans Icc_subset_uIcc')))

/-- **Extension across the right endpoint.** A solution of the time-dependent equation through `x`
at time `s` which lies in a fixed compact set at every time of `[s, b)` at which it is defined
extends beyond `b`: it is defined on `[s, c]` for some `c > b`. -/
theorem exists_gt_Icc_subset_setOf_mem_timeDependentFlowDomain {K : Set M} (hK : IsCompact K)
    {b : ℝ} (hmaps : MapsTo (fun u ↦ timeDependentFlowOf X s u x)
      ({u | ((s, u), x) ∈ timeDependentFlowDomain X} ∩ Ico s b) K) :
    ∃ c, b < c ∧ Icc s c ⊆ {u | ((s, u), x) ∈ timeDependentFlowDomain X} := by
  rcases lt_or_ge b s with hbs | hsb
  · -- Before the initial time there is nothing to extend: `[s, s]` already works.
    exact ⟨s, hbs, by simpa using mem_timeDependentFlowDomain_self hX s x⟩
  have hb := mem_timeDependentFlowDomain_of_isCompact_of_mapsTo_Ico hX hK hsb hmaps
  obtain ⟨a, c, -, hbc, hsub⟩ := exists_Ioo_of_mem_timeDependentFlowDomain hb
  obtain ⟨d, hbd, hdc⟩ := exists_between hbc.2
  exact ⟨d, hbd, (ordConnected_setOf_mem_timeDependentFlowDomain s x).out
    (mem_timeDependentFlowDomain_self_of_mem hb) (hsub d ⟨hbc.1.trans hbd, hdc⟩)⟩

/-- **Extension across the left endpoint.** A solution of the time-dependent equation through `x`
at time `s` which lies in a fixed compact set at every time of `(a, s]` at which it is defined
extends beyond `a`: it is defined on `[c, s]` for some `c < a`. -/
theorem exists_lt_Icc_subset_setOf_mem_timeDependentFlowDomain {K : Set M} (hK : IsCompact K)
    {a : ℝ} (hmaps : MapsTo (fun u ↦ timeDependentFlowOf X s u x)
      ({u | ((s, u), x) ∈ timeDependentFlowDomain X} ∩ Ioc a s) K) :
    ∃ c, c < a ∧ Icc c s ⊆ {u | ((s, u), x) ∈ timeDependentFlowDomain X} := by
  rcases lt_or_ge s a with hsa | has
  · -- After the initial time there is nothing to extend: `[s, s]` already works.
    exact ⟨s, hsa, by simpa using mem_timeDependentFlowDomain_self hX s x⟩
  have ha := mem_timeDependentFlowDomain_of_isCompact_of_mapsTo_Ioc hX hK has hmaps
  obtain ⟨c, b, -, hac, hsub⟩ := exists_Ioo_of_mem_timeDependentFlowDomain ha
  obtain ⟨d, hcd, hda⟩ := exists_between hac.1
  exact ⟨d, hda, (ordConnected_setOf_mem_timeDependentFlowDomain s x).out
    (hsub d ⟨hcd, hda.trans hac.2⟩) (mem_timeDependentFlowDomain_self_of_mem ha)⟩

/-- **A time-dependent field vanishing outside a fixed compact set has a complete suspension.**
The field may depend arbitrarily on time, and its suspension need not have compact support
in the time direction. -/
theorem isCompleteVectorField_timeDependentSuspensionField {K : Set M} (hK : IsCompact K)
    (hXK : ∀ u, ∀ y ∉ K, X u y = 0) :
    IsCompleteVectorField (timeDependentSuspensionField X) := by
  rw [isCompleteVectorField_iff_maximalIntegralCurveInterval]
  rintro ⟨s, x⟩
  refine eq_univ_of_forall fun τ ↦ ?_
  -- Every solution stays in the compact set `insert x K`, so the escape criterion applies.
  have h := mem_timeDependentFlowDomain_of_isCompact_of_mapsTo hX (s := s) (t := s + τ)
    (hK.insert x) fun _ _ ↦ timeDependentFlowOf_mem_insert hX hXK
  rwa [mem_timeDependentFlowDomain, add_sub_cancel_left, mem_flowDomain] at h

/-- **On a compact manifold every `C¹` time-dependent field has a complete suspension.** -/
theorem isCompleteVectorField_timeDependentSuspensionField_of_compactSpace [CompactSpace M] :
    IsCompleteVectorField (timeDependentSuspensionField X) :=
  isCompleteVectorField_timeDependentSuspensionField hX isCompact_univ fun _ _ hy ↦
    absurd (mem_univ _) hy

/-- **On a compact manifold the curves of the time-dependent flow solve the equation at all
times.** For every `s` and `x`, the curve `u ↦ timeDependentFlowOf X s u x` has velocity
`X t (timeDependentFlowOf X s t x)` at every time `t`. -/
theorem hasMFDerivAt_timeDependentFlowOf_of_compactSpace [CompactSpace M] :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun u ↦ timeDependentFlowOf X s u x) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (timeDependentFlowOf X s t x))) :=
  hasMFDerivAt_timeDependentFlowOf hX
    (mem_timeDependentFlowDomain.2
      ((isCompleteVectorField_timeDependentSuspensionField_of_compactSpace hX).mem_flowDomain _ _))

end Escape

/-! ### Complete suspensions -/

section Global

variable (hcomplete : IsCompleteVectorField (timeDependentSuspensionField X))
include hcomplete

/-- If the suspension is complete, the time-dependent flow is defined everywhere. -/
theorem timeDependentFlowDomain_eq_univ : timeDependentFlowDomain X = univ :=
  eq_univ_of_forall fun _ ↦ mem_timeDependentFlowDomain.2 (hcomplete.mem_flowDomain _ _)

/-- If the suspension is complete, flowing from time `r` to time `s` and then from `s` to `t` is
flowing from `r` to `t`. -/
theorem timeDependentFlowOf_trans [T2Space M] [IsManifold I 1 M]
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (r s t : ℝ) (x : M) :
    timeDependentFlowOf X s t (timeDependentFlowOf X r s x) = timeDependentFlowOf X r t x :=
  (timeDependentFlowOf_trans_of_mem hX
    (mem_timeDependentFlowDomain.2 (hcomplete.mem_flowDomain _ _))
    (mem_timeDependentFlowDomain.2 (hcomplete.mem_flowDomain _ _))).2

/-- **Reversing time.** If the suspension of `X` is complete and `X'` is `X` run backwards from the
time `θ`, `X' u = -X (θ - u)`, then flowing `X'` from time `s` to time `t` is flowing `X` from time
`θ - s` to time `θ - t`. -/
theorem timeDependentFlowOf_eq_timeDependentFlowOf_sub [T2Space M] [IsManifold I 1 M]
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    {X' : ℝ → (x : M) → TangentSpace I x}
    (hX' : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X' p.1 p.2⟩ : TangentBundle I M)))
    {θ : ℝ} (hX'X : ∀ u y, X' u y = -X (θ - u) y) (s t : ℝ) :
    timeDependentFlowOf X' s t = timeDependentFlowOf X (θ - s) (θ - t) := by
  funext y
  -- The curve of the flow of `X` through `y` at time `θ - s`, run backwards, solves the equation
  -- of `X'`.
  have hγ (u : ℝ) : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun u ↦ timeDependentFlowOf X (θ - s) (θ - u) y) u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X' u (timeDependentFlowOf X (θ - s) (θ - u) y))) :=
    (hasMFDerivAt_timeDependentFlowOf hX (mem_timeDependentFlowDomain.2
      (hcomplete.mem_flowDomain _ _))).comp_const_sub.congr_mfderiv (by
      -- Both derivatives send `1` to `-X (θ - u)` at the current point.
      ext
      exact (smul_neg (1 : ℝ) _).symm.trans (congrArg ((1 : ℝ) • ·) (hX'X _ _).symm))
  simpa only [timeDependentFlowOf_self] using
    timeDependentFlowOf_eq_of_forall_hasMFDerivAt (fun _ ↦ hX'.contMDiffAt) hγ s t

/-- If the suspension is complete, then on the times where the time-dependent field `X` is an
autonomous field `v`, the curves of its time-dependent flow are integral curves of `v`. -/
theorem isMIntegralCurveOn_timeDependentFlowOf [T2Space M] [IsManifold I 1 M]
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    {v : (x : M) → TangentSpace I x} {T : Set ℝ} (hT : ∀ u ∈ T, X u = v) :
    IsMIntegralCurveOn (fun u ↦ timeDependentFlowOf X s u x) v T := fun u hu ↦ by
  have h := hasMFDerivAt_timeDependentFlowOf hX (s := s) (t := u) (x := x)
    (mem_timeDependentFlowDomain.2 (hcomplete.mem_flowDomain _ _))
  rw [hT u hu] at h
  exact h.hasMFDerivWithinAt

variable [CompleteSpace E] [T2Space M] [BoundarylessManifold I M] [IsManifold I 1 M]
  {n : ℕ∞} (hn : 1 ≤ n) [IsManifold I n M]
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent n
    (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
include hn hX

/-- If the suspension of a `C^n` time-dependent field, `1 ≤ n`, on a manifold modelled on a complete
normed space is complete, its time-dependent flow is jointly `C^n` in both times and the initial
point. -/
theorem contMDiff_timeDependentFlowOf :
    ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) I n
      (fun p : (ℝ × ℝ) × M ↦ timeDependentFlowOf X p.1.1 p.1.2 p.2) := by
  rw [← contMDiffOn_univ, ← timeDependentFlowDomain_eq_univ hcomplete]
  exact contMDiffOn_timeDependentFlowOf hn hX

/-- If the suspension of a `C^n` time-dependent field, `1 ≤ n`, on a manifold modelled on a complete
normed space is complete, the time-dependent flow from time `s` to time `t` is continuous. -/
theorem continuous_timeDependentFlowOf (s t : ℝ) : Continuous (timeDependentFlowOf X s t) :=
  (contMDiff_timeDependentFlowOf hcomplete hn hX).continuous.comp
    (by fun_prop : Continuous fun x : M ↦ ((s, t), x))

/-- If the suspension of a `C^n` time-dependent field, `1 ≤ n`, on a manifold modelled on a complete
normed space is complete, the time-dependent flow from time `s` to time `t` is a `C^n`
diffeomorphism, with inverse the time-dependent flow from `t` to `s`. -/
def timeDependentFlowDiffeomorph (s t : ℝ) : M ≃ₘ^n⟮I, I⟯ M :=
  have hX₁ := hX.of_le (m := 1) (by exact_mod_cast hn)
  { toFun := timeDependentFlowOf X s t
    invFun := timeDependentFlowOf X t s
    left_inv x := by
      rw [timeDependentFlowOf_trans hcomplete hX₁, timeDependentFlowOf_self]
    right_inv x := by
      rw [timeDependentFlowOf_trans hcomplete hX₁, timeDependentFlowOf_self]
    contMDiff_toFun := (contMDiff_timeDependentFlowOf hcomplete hn hX).comp
      ((contMDiff_const (c := (s, t))).prodMk contMDiff_id)
    contMDiff_invFun := (contMDiff_timeDependentFlowOf hcomplete hn hX).comp
      ((contMDiff_const (c := (t, s))).prodMk contMDiff_id) }

/-- The diffeomorphism `timeDependentFlowDiffeomorph` is the time-dependent flow. -/
@[simp]
theorem timeDependentFlowDiffeomorph_apply (s t : ℝ) (x : M) :
    timeDependentFlowDiffeomorph hcomplete hn hX s t x = timeDependentFlowOf X s t x :=
  (rfl)

/-- The inverse of `timeDependentFlowDiffeomorph` from `s` to `t` is the time-dependent flow from
`t` to `s`. -/
@[simp]
theorem timeDependentFlowDiffeomorph_symm_apply (s t : ℝ) (x : M) :
    (timeDependentFlowDiffeomorph hcomplete hn hX s t).symm x = timeDependentFlowOf X t s x :=
  (rfl)

/-- The **linearized time-dependent flow**: if the suspension of a `C^n` time-dependent field,
`1 ≤ n`, is complete, the differential of the flow from `s` to `t` at `x` is a continuous linear
equivalence `T_x M ≃ T_{φ_{s,t} x} M`, with inverse the differential of the flow from `t` to `s`. -/
def timeDependentFlowMFDerivEquiv (s t : ℝ) (x : M) :
    TangentSpace I x ≃L[ℝ] TangentSpace I (timeDependentFlowOf X s t x) :=
  (timeDependentFlowDiffeomorph hcomplete hn hX s t).mfderivToContinuousLinearEquiv
    (by exact_mod_cast (zero_lt_one.trans_le hn).ne') x

/-- The linearized time-dependent flow is the differential of the time map. -/
@[simp]
theorem coe_timeDependentFlowMFDerivEquiv (s t : ℝ) (x : M) :
    (timeDependentFlowMFDerivEquiv hcomplete hn hX s t x :
        TangentSpace I x →L[ℝ] TangentSpace I (timeDependentFlowOf X s t x)) =
      mfderiv I I (timeDependentFlowOf X s t) x :=
  Diffeomorph.mfderivToContinuousLinearEquiv_coe _ _

/-- The linearized time-dependent flow applies the differential of the time map. -/
@[simp]
theorem timeDependentFlowMFDerivEquiv_apply (s t : ℝ) (x : M) (v : TangentSpace I x) :
    timeDependentFlowMFDerivEquiv hcomplete hn hX s t x v =
      mfderiv I I (timeDependentFlowOf X s t) x v := by
  rw [← coe_timeDependentFlowMFDerivEquiv hcomplete hn hX]
  -- A continuous linear equivalence and its underlying continuous linear map agree pointwise.
  rfl

/-- The inverse of the linearized time-dependent flow from `s` to `t` at `x` is the differential
of the flow from `t` to `s` at the flowed point `φ_{s,t} x`. -/
@[simp]
theorem coe_timeDependentFlowMFDerivEquiv_symm (s t : ℝ) (x : M) :
    ((timeDependentFlowMFDerivEquiv hcomplete hn hX s t x).symm :
        TangentSpace I (timeDependentFlowOf X s t x) →L[ℝ] TangentSpace I x) =
      mfderiv I I (timeDependentFlowOf X t s) (timeDependentFlowOf X s t x) := by
  set e := timeDependentFlowMFDerivEquiv hcomplete hn hX s t x
  refine ContinuousLinearMap.ext fun v ↦ ?_
  -- The differential of the inverse diffeomorphism undoes that of the flow, at `e.symm v`; the
  -- diffeomorphism and its inverse unfold to the time maps.
  have h : mfderiv I I (timeDependentFlowOf X t s) (timeDependentFlowOf X s t x)
      (mfderiv I I (timeDependentFlowOf X s t) x (e.symm v)) = e.symm v :=
    (timeDependentFlowDiffeomorph hcomplete hn hX s t).mfderiv_symm_apply_mfderiv_apply
      (by exact_mod_cast (zero_lt_one.trans_le hn).ne') x (e.symm v)
  rw [← timeDependentFlowMFDerivEquiv_apply hcomplete hn hX s t,
    ContinuousLinearEquiv.apply_symm_apply] at h
  exact h.symm

/-- The inverse of the linearized time-dependent flow applies the differential of the reverse time
map at the flowed point. -/
@[simp]
theorem timeDependentFlowMFDerivEquiv_symm_apply (s t : ℝ) (x : M)
    (v : TangentSpace I (timeDependentFlowOf X s t x)) :
    (timeDependentFlowMFDerivEquiv hcomplete hn hX s t x).symm v =
      mfderiv I I (timeDependentFlowOf X t s) (timeDependentFlowOf X s t x) v := by
  rw [← coe_timeDependentFlowMFDerivEquiv_symm hcomplete hn hX]
  -- A continuous linear equivalence and its underlying continuous linear map agree pointwise.
  rfl

omit hn hX [IsManifold I n M] in
/-- **Derivative of a map moved by the time-dependent flow.** Let `τ : N → ℝ` and `v : N → M` have
derivatives `τ'` and `v'` at `z`, and let `X` be jointly `C¹` with complete suspension.
The map `y ↦ φ_{s, τ y} (v y)`, with `φ_{s, t} = timeDependentFlowOf X s t`, has derivative
`dφ_{s, τ z} ∘ v' + τ' ⊗ X_{τ z}` at `z`: the flow carries the derivative of `v`, and the varying
time adds the velocity of the flow at the moved point. -/
theorem hasMFDerivAt_timeDependentFlowOf_comp {F G N : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [TopologicalSpace N]
    [ChartedSpace G N]
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    {τ : N → ℝ} {v : N → M} {z : N} {τ' : TangentSpace J z →L[ℝ] ℝ}
    {v' : TangentSpace J z →L[ℝ] TangentSpace I (v z)}
    (hτ : HasMFDerivAt J 𝓘(ℝ, ℝ) τ z τ') (hv : HasMFDerivAt J I v z v') (s : ℝ) :
    HasMFDerivAt J I (fun y ↦ timeDependentFlowOf X s (τ y) (v y)) z
      (mfderiv I I (timeDependentFlowOf X s (τ z)) (v z) ∘L v' +
        τ'.smulRight (X (τ z) (timeDependentFlowOf X s (τ z) (v z)))) := by
  set Φ : ℝ × M → M := fun p ↦ timeDependentFlowOf X s p.1 p.2
  have hΦ : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) I Φ (τ z, v z) :=
    (((contMDiff_timeDependentFlowOf hcomplete le_rfl hX).comp
      (((contMDiff_const (c := s)).prodMk contMDiff_fst).prodMk contMDiff_snd)).mdifferentiable
        one_ne_zero) _
  refine (hΦ.hasMFDerivAt.comp z (hτ.prodMk hv)).congr_mfderiv (ContinuousLinearMap.ext fun a ↦ ?_)
  -- The composite sends `a` to the derivative of `Φ` on `(τ' a, v' a)`, which splits into the
  -- partial derivatives in the time and in the point; the first is the velocity of the flow.
  have hpart := mfderiv_prod_eq_add_apply (v := ((τ' a, v' a) : ℝ × E)) hΦ
  have htime : mfderiv 𝓘(ℝ, ℝ) I (fun t ↦ Φ (t, v z)) (τ z) =
      (1 : ℝ →L[ℝ] ℝ).smulRight (X (τ z) (timeDependentFlowOf X s (τ z) (v z))) :=
    (hasMFDerivAt_timeDependentFlowOf hX
      (mem_timeDependentFlowDomain.2 (hcomplete.mem_flowDomain _ _))).mfderiv
  dsimp only at hpart
  rw [htime] at hpart
  -- Tangent spaces of `ℝ` are `ℝ` only up to unfolding, so the sides are matched up to defeq:
  -- `(τ'.prod v') a` is `(τ' a, v' a)`, and the point derivative of `Φ` is that of the time map.
  refine hpart.trans ?_
  exact add_comm _ _

end Global

end TauCeti
