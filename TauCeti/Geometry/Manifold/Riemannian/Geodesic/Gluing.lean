/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.IntegralCurve.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Reparametrization
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Smoothness

/-!
# Gluing geodesics

A curve which is a geodesic on each of two closed parameter sets, with the same velocity on
their intersection, is a geodesic on their union. For two closed intervals `[a, c]` and `[c, b]`
this says that a geodesic may be continued past `c` by any geodesic leaving `γ c` with the
velocity at which the first one arrives; no `C²` matching at `c` is required, because the
geodesic equation determines the second derivative from the position and the velocity.

The velocity lifts of the two pieces are integral curves of the geodesic spray, which glue
along closed sets of times, and the base curve of an integral curve of the spray is a geodesic.
Nothing here assumes the manifold boundaryless or Hausdorff, so the gluing applies to geodesics
of a manifold with boundary which touch the boundary, and to one-sided velocities at the
endpoints of closed intervals.

## Main results

* `TauCeti.Manifold.IsGeodesicCurveOn.union_of_isClosed`: geodesics on two closed parameter sets
  with matching velocities on the intersection glue to a geodesic on the union.
* `TauCeti.Manifold.IsGeodesicCurveOn.union_Icc`: the case of two adjacent closed intervals.
* `TauCeti.Manifold.IsGeodesicCurveOnFrom.concat`: following a geodesic from `(p, v)` up to time
  `t`, and then any geodesic leaving its position and velocity at time `t`, gives a geodesic with
  initial data `(p, v)`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Chapter 4.
-/

public section

open Bundle CovariantDerivative Set
open scoped Manifold

noncomputable section

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
  {γ : ℝ → M} {s t : Set ℝ}

/-- **Gluing geodesics along closed sets of times.** A curve which is a geodesic on each of two
closed parameter sets `s` and `t`, with the same velocity within `s` and within `t` at every
parameter of `s ∩ t`, is a geodesic on `s ∪ t`. -/
theorem IsGeodesicCurveOn.union_of_isClosed (hs : IsGeodesicCurveOn I γ s)
    (ht : IsGeodesicCurveOn I γ t) (hsc : IsClosed s) (htc : IsClosed t)
    (heq : ∀ r ∈ s ∩ t, curveVelocityWithin I γ s r = curveVelocityWithin I γ t r) :
    IsGeodesicCurveOn I γ (s ∪ t) := by
  classical
  -- The velocity lifts of the two pieces agree on `s ∩ t`, so together they form one curve in
  -- the tangent bundle, an integral curve of the spray on `s` and on `t`.
  let z : ℝ → TangentBundle I M := fun r ↦
    if r ∈ s then curveVelocityLiftWithin I γ s r else curveVelocityLiftWithin I γ t r
  have hzs : IsMIntegralCurveOn z (leviCivitaConnection I M).geodesicSpray s :=
    ((isMIntegralCurveOn_curveVelocityLiftWithin_iff hs.uniqueDiffOn hs.contMDiffOn).2 hs).congr
      fun r hr ↦ by simp [z, hr]
  have hzt : IsMIntegralCurveOn z (leviCivitaConnection I M).geodesicSpray t :=
    ((isMIntegralCurveOn_curveVelocityLiftWithin_iff ht.uniqueDiffOn ht.contMDiffOn).2 ht).congr
      fun r hr ↦ by
        by_cases hrs : r ∈ s
        · simp only [z, hrs, ite_true, curveVelocityLiftWithin_apply, heq r ⟨hrs, hr⟩]
        · simp [z, hrs]
  have hu : UniqueDiffOn ℝ (s ∪ t) := fun r hr ↦ hr.elim
    (fun hr ↦ (hs.uniqueDiffOn r hr).mono subset_union_left)
    (fun hr ↦ (ht.uniqueDiffOn r hr).mono subset_union_right)
  have hproj : (fun r ↦ (z r).proj) = γ := funext fun r ↦ by
    by_cases hrs : r ∈ s <;> simp [z, hrs, curveVelocityLiftWithin_proj]
  simpa only [hproj] using
    isGeodesicCurveOn_proj_of_isMIntegralCurveOn hu (hzs.union_of_isClosed hzt hsc htc)

/-- **Continuing a geodesic.** A curve which is a geodesic on `[a, c]` and on `[c, b]`, with the
same velocity at `c` within both intervals, is a geodesic on `[a, b]`. -/
theorem IsGeodesicCurveOn.union_Icc {a b c : ℝ} (h₁ : IsGeodesicCurveOn I γ (Icc a c))
    (h₂ : IsGeodesicCurveOn I γ (Icc c b)) (hac : a ≤ c) (hcb : c ≤ b)
    (hc : curveVelocityWithin I γ (Icc a c) c = curveVelocityWithin I γ (Icc c b) c) :
    IsGeodesicCurveOn I γ (Icc a b) := by
  rw [← Icc_union_Icc_eq_Icc hac hcb]
  refine h₁.union_of_isClosed h₂ isClosed_Icc isClosed_Icc fun r hr ↦ ?_
  obtain rfl : r = c := le_antisymm hr.1.2 hr.2.1
  exact hc

/-- **Concatenating geodesics.** Following a geodesic `γ` with initial data `(p, v)` on `[0, T]`
up to a time `t ∈ [0, T]`, and then a geodesic `β` on `[0, S]` leaving `w = (γ t, γ'(t))`, gives a
geodesic on `[0, t + S]` with initial data `(p, v)`. The velocity at `t` is taken within `[0, T]`,
so it is one-sided when `t = T`. -/
theorem IsGeodesicCurveOnFrom.concat {β : ℝ → M} {p : M} {v : TangentSpace I p} {T t S : ℝ}
    {w : TangentBundle I M} (hγ : IsGeodesicCurveOnFrom I γ (Icc 0 T) p v) (ht : t ∈ Icc 0 T)
    (hw : curveVelocityLiftWithin I γ (Icc 0 T) t = w)
    (hβ : IsGeodesicCurveOnFrom I β (Icc 0 S) w.proj w.snd) :
    IsGeodesicCurveOnFrom I (fun r ↦ if r ≤ t then γ r else β (r - t)) (Icc 0 (t + S)) p v := by
  set η : ℝ → M := fun r ↦ if r ≤ t then γ r else β (r - t)
  have hS : 0 < S := hβ.pos_of_Icc
  have hβ0 : β 0 = γ t := hβ.base_eq.trans (by rw [← hw, curveVelocityLiftWithin_proj])
  rcases ht.1.eq_or_lt with rfl | ht0
  · -- For `t = 0` the curve is `β`, which leaves `(γ 0, γ'(0)) = (p, v)`.
    have hw0 : w = TotalSpace.mk' E p v := by
      rw [← hw, curveVelocityLiftWithin_apply, hγ.initial_eq]
    subst hw0
    rw [zero_add]
    refine hβ.congr fun r hr ↦ ?_
    rcases hr.1.eq_or_lt with rfl | hr'
    · simp [η, hβ0]
    · simp [η, not_le.2 hr']
  -- On `[0, t]` the curve is `γ`.
  have hηγ : EqOn η γ (Icc 0 t) := fun r hr ↦ by simp [η, hr.2]
  have h₁ : IsGeodesicCurveOnFrom I η (Icc 0 t) p v :=
    (hγ.mono (uniqueDiffOn_Icc ht0) (Icc_subset_Icc_right ht.2) ⟨le_rfl, ht0.le⟩).congr hηγ
  -- On `[t, t + S]` the curve is `β` delayed by `t`.
  have hηβ : EqOn η (β ∘ fun r ↦ 1 * r + -t) (Icc t (t + S)) := fun r hr ↦ by
    rcases hr.1.eq_or_lt with rfl | hr'
    · simp [η, hβ0]
    · simp [η, not_le.2 hr', sub_eq_add_neg]
  have hmaps : MapsTo (fun r : ℝ ↦ 1 * r + -t) (Icc t (t + S)) (Icc 0 S) :=
    fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have h₂ : IsGeodesicCurveOn I η (Icc t (t + S)) :=
    (hβ.isGeodesicCurveOn.comp_affine 1 (-t) (uniqueDiffOn_Icc (by linarith)) hmaps).congr hηβ
  -- Both pieces arrive at `t` with the velocity lift `w`.
  have hL : curveVelocityLiftWithin I η (Icc 0 t) t = w := by
    rw [(Filter.eventuallyEq_of_mem self_mem_nhdsWithin hηγ).curveVelocityLiftWithin_eq
      (hηγ ⟨ht0.le, le_rfl⟩), ← hw, curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply,
      curveVelocityWithin_subset (Icc_subset_Icc_right ht.2)
        (uniqueDiffOn_Icc ht0 t ⟨ht0.le, le_rfl⟩) (hγ.isGeodesicCurveOn.mdifferentiableOn t ht)]
  have hR : curveVelocityLiftWithin I η (Icc t (t + S)) t = w := by
    rw [(Filter.eventuallyEq_of_mem self_mem_nhdsWithin hηβ).curveVelocityLiftWithin_eq
      (hηβ ⟨le_rfl, by linarith⟩), curveVelocityLiftWithin_apply,
      curveVelocityWithin_comp ((hasDerivAt_const_mul 1).add_const (-t)).hasDerivWithinAt hmaps
        (hβ.isGeodesicCurveOn.mdifferentiableOn _ (hmaps ⟨le_rfl, by linarith⟩))
        (uniqueDiffOn_Icc (by linarith) t ⟨le_rfl, by linarith⟩),
      one_smul, Function.comp_apply, show (1 : ℝ) * t + -t = 0 by ring]
    exact hβ.initial_eq
  have hc : curveVelocityWithin I η (Icc 0 t) t = curveVelocityWithin I η (Icc t (t + S)) t := by
    have h := hL.trans hR.symm
    rwa [curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply, TotalSpace.mk_inj] at h
  have h := h₁.isGeodesicCurveOn.union_Icc h₂ ht0.le (by linarith) hc
  -- The initial data on `[0, t + S]` are those on `[0, t]`.
  refine ⟨h, ⟨le_rfl, by linarith⟩, ?_⟩
  rw [← curveVelocityWithin_subset (Icc_subset_Icc_right (by linarith : t ≤ t + S))
    (uniqueDiffOn_Icc ht0 0 ⟨le_rfl, ht0.le⟩) (h.mdifferentiableOn 0 ⟨le_rfl, by linarith⟩)]
  exact h₁.initial_eq

end TauCeti.Manifold
