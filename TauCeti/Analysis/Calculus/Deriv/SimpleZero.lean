/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Calculus.Deriv.LevelCrossing

/-!
# Simple zeros and the continuity of the zero count

A zero `x` of a function `f` is simple when `f` has a nonzero derivative at `x`. Simple zeros are
isolated, so a function whose zeros in a set `I` are all simple and lie in a compact subset of `I`
has only finitely many zeros in `I` (`TauCeti.finite_setOf_eq_zero_of_hasDerivAt_ne_zero`).

For real functions, simple zeros also persist under perturbation. Let `t ↦ y t` be a family of real
functions on an open set `I ⊆ ℝ`, indexed by a topological space, with `(t, x) ↦ y t x` and
`(t, x) ↦ (y t)' x` continuous, and suppose that the zeros of `y t₀` in `I` are simple. Near each of
them the derivative of `y t` keeps a fixed sign for `t` near `t₀`, so `y t` has exactly one zero
there; away from them `y t₀` is bounded away from zero on compact sets, and so is `y t`. Hence, if
in addition no `y t` with `t` near `t₀` vanishes outside a fixed compact subset of `I` (the
behaviour at the ends of `I` is uniform in `t`), then `y t` and `y t₀` have the same number of zeros
in `I` for all `t` near `t₀` (`TauCeti.eventually_ncard_setOf_eq_zero_eq`). Under these hypotheses
at every parameter the number of zeros is a continuous, that is locally constant, function of the
parameter (`TauCeti.continuousOn_ncard_setOf_eq_zero`), and so it is constant on every preconnected
set of parameters (`IsPreconnected.constant`).

This is the deformation argument by which the zeros of the solutions of a Sturm–Liouville
equation are counted: the zeros of a nontrivial solution are simple, and the number of zeros of a
solution depending continuously on parameters can only change when a zero enters or leaves
through an end of the interval.

## Main results

* `TauCeti.finite_setOf_eq_zero_of_hasDerivAt_ne_zero`: a function whose zeros in `I` are simple
  and lie in a compact subset of `I` has finitely many zeros in `I`.
* `TauCeti.eventually_ncard_setOf_eq_zero_eq`: the zero count of a family is locally constant at
  a parameter where all zeros are simple.
* `TauCeti.continuousOn_ncard_setOf_eq_zero`: the zero count of a family with simple zeros is a
  continuous function of the parameter.

## References

* R. Beals and R. Wong, *Special Functions: A Graduate Text*, Cambridge University Press, 2010,
  §3.3.
* NIST *Digital Library of Mathematical Functions*, §14.16, <https://dlmf.nist.gov/14.16>.
-/

public section

open Filter Function Set Topology

namespace TauCeti

section Finite

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {f f' : 𝕜 → F} {I C : Set 𝕜}

/-- **Simple zeros in a compact set are finitely many.** If `f` is differentiable at every point
of `I`, with nonzero derivative at each zero in `I`, and the zeros of `f` in `I` lie in a compact
set `C ⊆ I`, then `f` has only finitely many zeros in `I`. -/
theorem finite_setOf_eq_zero_of_hasDerivAt_ne_zero (hf : ∀ x ∈ I, HasDerivAt f (f' x) x)
    (hsimple : ∀ x ∈ I, f x = 0 → f' x ≠ 0) (hC : IsCompact C) (hCI : C ⊆ I)
    (hzero : ∀ x ∈ I \ C, f x ≠ 0) : {x ∈ I | f x = 0}.Finite := by
  set Z := {x ∈ I | f x = 0}
  have hZC : Z ⊆ C := fun x hx ↦ by_contra fun h ↦ hzero x ⟨hx.1, h⟩ hx.2
  -- `Z` is closed: a limit of zeros lies in `C ⊆ I`, where `f` is continuous.
  have hZ : IsClosed Z := by
    refine isClosed_of_closure_subset fun x hx ↦ ?_
    have hxI : x ∈ I := hCI (closure_minimal hZC hC.isClosed hx)
    have h := (hf x hxI).continuousAt.continuousWithinAt.mem_closure_image hx
    have himage : f '' Z ⊆ {0} := by
      rintro _ ⟨z, hz, rfl⟩
      exact hz.2
    exact ⟨hxI, closure_minimal himage isClosed_singleton h⟩
  -- `Z` is discrete: a simple zero is isolated.
  refine (hC.of_isClosed_subset hZ hZC).finite (isDiscrete_iff_nhdsNE.2 fun x hx ↦ ?_)
  rw [inf_principal_eq_bot]
  filter_upwards [(hf x hx.1).eventually_ne (c := 0) (hsimple x hx.1 hx.2)] with z hz hzZ
  exact hz hzZ.2

end Finite

variable {τ : Type*} [TopologicalSpace τ] {T : Set τ} {t₀ : τ} {I C : Set ℝ} {y y' : τ → ℝ → ℝ}

/-- Near a simple zero `z` of `y t₀`, for every small `δ > 0` and every `t` near `t₀`, the
function `y t` has a zero within `δ` of `z` and at most one zero within `2 δ` of `z`. -/
private theorem eventually_exists_zero_and_injOn (hI : IsOpen I)
    (hy : ∀ᶠ t in 𝓝[T] t₀, ∀ x ∈ I, HasDerivAt (y t) (y' t x) x)
    (hyc : ∀ x ∈ I, ContinuousWithinAt (uncurry y) (T ×ˢ I) (t₀, x))
    (hy'c : ∀ x ∈ I, ContinuousWithinAt (uncurry y') (T ×ˢ I) (t₀, x))
    {z : ℝ} (hz : z ∈ I) (hz₀ : y t₀ z = 0) (hz₁ : y' t₀ z ≠ 0) :
    ∀ᶠ δ in 𝓝[>] 0, Ioo (z - 2 * δ) (z + 2 * δ) ⊆ I ∧ ∀ᶠ t in 𝓝[T] t₀,
      (∃ x ∈ Ioo (z - δ) (z + δ), y t x = 0) ∧
      ∀ x₁ ∈ Ioo (z - 2 * δ) (z + 2 * δ), ∀ x₂ ∈ Ioo (z - 2 * δ) (z + 2 * δ),
        y t x₁ = 0 → y t x₂ = 0 → x₁ = x₂ := by
  set m := |y' t₀ z| / 2
  have hm : 0 < m := half_pos (abs_pos.2 hz₁)
  -- The derivative stays above `m` in absolute value on a box around `(t₀, z)`.
  have hbox : ∀ᶠ p in 𝓝[T] t₀ ×ˢ 𝓝 z, m < |uncurry y' p| := by
    rw [← nhdsWithin_eq_nhds.2 (hI.mem_nhds hz), ← nhdsWithin_prod_eq]
    exact (hy'c z hz).tendsto.abs.eventually (lt_mem_nhds (half_lt_self (abs_pos.2 hz₁)))
  obtain ⟨pa, hpa, pb, hpb, hpab⟩ := eventually_prod_iff.1 hbox
  obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff.1 (hpb.and (hI.mem_nhds hz))
  -- The value at `z` tends to `0`.
  have hval : Tendsto (fun t ↦ |y t z|) (𝓝[T] t₀) (𝓝 0) := by
    have h := ContinuousWithinAt.comp (f := fun t ↦ (t, z)) (x := t₀) (hyc z hz)
      (continuousWithinAt_id.prodMk continuousWithinAt_const) fun t ht ↦ ⟨ht, hz⟩
    simpa [Function.comp_def, hz₀] using h.tendsto.abs
  filter_upwards [Ioo_mem_nhdsGT (half_pos hε)] with δ hδ
  have hball {x : ℝ} (hx : x ∈ Ioo (z - 2 * δ) (z + 2 * δ)) : pb x ∧ x ∈ I :=
    hεb (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2, hδ.2])
  refine ⟨fun x hx ↦ (hball hx).2, ?_⟩
  filter_upwards [hpa, hy, hval.eventually (gt_mem_nhds (mul_pos hm hδ.1))] with t hta hyt hvt
  have hderiv {r : ℝ} (hr : r ≤ 2 * δ) (x : ℝ) (hx : x ∈ Ioo (z - r) (z + r)) :
      m ≤ |deriv (y t) x| := by
    have hx' : x ∈ Ioo (z - 2 * δ) (z + 2 * δ) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [(hyt x (hball hx').2).deriv]
    exact (hpab hta (hball hx').1).le
  have hcenter {r : ℝ} (hr : δ ≤ r) : |y t z - 0| < m * min (z - (z - r)) (z + r - z) := by
    simpa using hvt.trans_le (mul_le_mul_of_nonneg_left hr hm.le)
  refine ⟨?_, fun x₁ hx₁ x₂ hx₂ h₁ h₂ ↦ ?_⟩
  · obtain ⟨x, ⟨hx, hx0⟩, -⟩ :=
      existsUnique_level_of_le_abs_deriv hm (hderiv (by linarith [hδ.1])) (hcenter le_rfl)
    exact ⟨x, hx, hx0⟩
  · obtain ⟨x, -, hu⟩ :=
      existsUnique_level_of_le_abs_deriv hm (hderiv le_rfl) (hcenter (by linarith [hδ.1]))
    exact (hu x₁ ⟨hx₁, h₁⟩).trans (hu x₂ ⟨hx₂, h₂⟩).symm

/-- **The zero count is locally constant at a parameter with simple zeros.** Let `y t` be a family
of real functions on an open set `I`, differentiable on `I` with derivative `y' t` for `t` near
`t₀`, such that `(t, x) ↦ y t x` and `(t, x) ↦ y' t x` are continuous at each `(t₀, x)` with
`x ∈ I`. Suppose that the zeros of `y t₀` in `I` are simple, and that for `t` near `t₀` the zeros
of `y t` in `I` lie in a fixed compact set `C ⊆ I`. Then for `t` near `t₀` the functions `y t`
and `y t₀` have the same number of zeros in `I`, as counted by `Set.ncard`. The zero set of `y t₀`
in `I` is finite (`TauCeti.finite_setOf_eq_zero_of_hasDerivAt_ne_zero`). -/
theorem eventually_ncard_setOf_eq_zero_eq (hI : IsOpen I) (ht₀ : t₀ ∈ T)
    (hy : ∀ᶠ t in 𝓝[T] t₀, ∀ x ∈ I, HasDerivAt (y t) (y' t x) x)
    (hyc : ∀ x ∈ I, ContinuousWithinAt (uncurry y) (T ×ˢ I) (t₀, x))
    (hy'c : ∀ x ∈ I, ContinuousWithinAt (uncurry y') (T ×ˢ I) (t₀, x))
    (hsimple : ∀ x ∈ I, y t₀ x = 0 → y' t₀ x ≠ 0) (hC : IsCompact C) (hCI : C ⊆ I)
    (hend : ∀ᶠ t in 𝓝[T] t₀, ∀ x ∈ I \ C, y t x ≠ 0) :
    ∀ᶠ t in 𝓝[T] t₀, {x ∈ I | y t x = 0}.ncard = {x ∈ I | y t₀ x = 0}.ncard := by
  set Z₀ := {x ∈ I | y t₀ x = 0}
  have hfin : Z₀.Finite := finite_setOf_eq_zero_of_hasDerivAt_ne_zero
    (hy.self_of_nhdsWithin ht₀) hsimple hC hCI (hend.self_of_nhdsWithin ht₀)
  -- One radius `δ` that works for every zero of `y t₀`.
  obtain ⟨δ, hδ, hδZ⟩ := (eventually_mem_nhdsWithin.and (hfin.eventually_all.2 fun z hz ↦
    eventually_exists_zero_and_injOn hI hy hyc hy'c hz.1 hz.2 (hsimple z hz.1 hz.2))).exists
  replace hδ : 0 < δ := Set.mem_Ioi.1 hδ
  -- Two distinct zeros of `y t₀` are at least `2 δ` apart.
  have hsep {z z' : ℝ} (hz : z ∈ Z₀) (hz' : z' ∈ Z₀) (h : z' ∈ Ioo (z - 2 * δ) (z + 2 * δ)) :
      z' = z :=
    ((hδZ z hz).2.self_of_nhdsWithin ht₀).2 z' h z ⟨by linarith, by linarith⟩ hz'.2 hz.2
  -- Away from the zeros of `y t₀`, the compact part of `I` carries no zero of `y t`.
  set K := C \ ⋃ z ∈ Z₀, Ioo (z - δ) (z + δ)
  have hK : ∀ᶠ t in 𝓝[T] t₀, ∀ x ∈ K, y t x ≠ 0 := by
    have h : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ K, t ∈ T → x ∈ I → y t x ≠ 0 := by
      refine (hC.diff (isOpen_biUnion fun _ _ ↦ isOpen_Ioo)).eventually_forall_of_forall_eventually
        fun x hx ↦ ?_
      have hx₀ : y t₀ x ≠ 0 := fun h ↦
        hx.2 (mem_iUnion₂.2 ⟨x, ⟨hCI hx.1, h⟩, by constructor <;> linarith⟩)
      have h := (hyc x (hCI hx.1)).tendsto.eventually_ne hx₀
      rw [nhdsWithin, eventually_inf_principal] at h
      filter_upwards [h] with p hp hpT hpI using hp ⟨hpT, hpI⟩
    filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with t ht htT x hx
    exact ht x hx htT (hCI hx.1)
  filter_upwards [hK, hend, (hfin.eventually_all.2 fun z hz ↦ (hδZ z hz).2)] with t hKt hendt hδt
  -- Every zero of `y t` in `I` lies within `δ` of a zero of `y t₀`.
  have hloc {x : ℝ} (hx : x ∈ I) (hx0 : y t x = 0) : ∃ z ∈ Z₀, x ∈ Ioo (z - δ) (z + δ) := by
    by_contra h
    by_cases hxC : x ∈ C
    · refine hKt x ⟨hxC, fun hxU ↦ h ?_⟩ hx0
      obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 hxU
      exact ⟨z, hz, hxz⟩
    · exact hendt x ⟨hx, hxC⟩ hx0
  -- The zero of `y t` near each zero of `y t₀` gives a bijection of the zero sets.
  refine (ncard_congr (fun z hz ↦ (hδt z hz).1.choose) (fun z hz ↦ ?_) (fun z z' hz hz' h ↦ ?_)
    (fun x hx ↦ ?_)).symm
  · obtain ⟨hx, hx0⟩ := (hδt z hz).1.choose_spec
    exact ⟨(hδZ z hz).1 ⟨by linarith [hx.1], by linarith [hx.2]⟩, hx0⟩
  · have hx : (hδt z' hz').1.choose ∈ Ioo (z - δ) (z + δ) := h ▸ (hδt z hz).1.choose_spec.1
    have hx' := (hδt z' hz').1.choose_spec.1
    exact hsep hz' hz ⟨by linarith [hx.2, hx'.1], by linarith [hx.1, hx'.2]⟩
  · obtain ⟨z, hz, hxz⟩ := hloc hx.1 hx.2
    obtain ⟨hx', hx'0⟩ := (hδt z hz).1.choose_spec
    exact ⟨z, hz, (hδt z hz).2 _ ⟨by linarith [hx'.1], by linarith [hx'.2]⟩ x
      ⟨by linarith [hxz.1], by linarith [hxz.2]⟩ hx'0 hx.2⟩

/-- **Continuity of the zero count.** Let `y t` be a family of real functions on an open set `I`,
indexed by a set `T` of parameters, such that `(t, x) ↦ y t x` and `(t, x) ↦ y' t x` are
continuous on `T × I`, where `y' t` is the derivative of `y t` on `I`. Suppose that all zeros of
each `y t` in `I` are simple, and that the zeros stay away from the ends of `I` locally uniformly
in `t`: near each parameter the zeros of `y t` lie in a fixed compact subset of `I`. Then the
number of zeros of `y t` in `I`, which is finite
(`TauCeti.finite_setOf_eq_zero_of_hasDerivAt_ne_zero`), is a continuous, that is locally
constant, function of `t ∈ T`. -/
theorem continuousOn_ncard_setOf_eq_zero (hI : IsOpen I)
    (hy : ∀ t ∈ T, ∀ x ∈ I, HasDerivAt (y t) (y' t x) x)
    (hyc : ContinuousOn (uncurry y) (T ×ˢ I)) (hy'c : ContinuousOn (uncurry y') (T ×ˢ I))
    (hsimple : ∀ t ∈ T, ∀ x ∈ I, y t x = 0 → y' t x ≠ 0)
    (hend : ∀ t ∈ T, ∃ C ⊆ I, IsCompact C ∧ ∀ᶠ s in 𝓝[T] t, ∀ x ∈ I \ C, y s x ≠ 0) :
    ContinuousOn (fun t ↦ {x ∈ I | y t x = 0}.ncard) T := by
  intro t ht
  obtain ⟨C, hCI, hC, hendt⟩ := hend t ht
  rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
  exact eventually_ncard_setOf_eq_zero_eq hI ht (eventually_mem_nhdsWithin.mono hy)
    (fun x hx ↦ hyc _ ⟨ht, hx⟩) (fun x hx ↦ hy'c _ ⟨ht, hx⟩) (hsimple t ht) hC hCI hendt

end TauCeti
