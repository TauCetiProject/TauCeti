/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.IntegralCurve.Maximal
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Solutions on a half-line from an a priori bound

Let `v` be a continuously differentiable vector field on a real Banach space `E`. A solution of
`x' = v x` may escape to infinity in finite time, as `1 / (1 - t)` does for `v x = x ^ 2`. The
standard way to rule this out is an *a priori bound*: if every solution starting at `x₀` and defined
on a bounded interval `[0, T)` stays in a fixed compact set `K`, then a solution starting at `x₀`
exists on all of `[0, ∞)`. The same holds backwards in time, and with bounds in both directions
the solution is global.

Solutions are stated with Mathlib's `IsIntegralCurveOn` for the autonomous field `fun _ ↦ v`: on
`[0, ∞)` the derivative at `0` is the right derivative. The proofs read `E` as a manifold modelled
on itself and apply the escape lemma to the maximal integral curve `maximalIntegralCurve`, whose
restriction to any `[0, T)` inside its interval of existence is a solution starting at `x₀` and
hence stays in `K`. Uniqueness of these solutions is `IsIntegralCurveOn.eqOn_of_contDiffAt`.

## Main results

* `ContDiff.isIntegralCurveOn_maximalIntegralCurve`: in a Banach space, the maximal integral curve
  of a `C¹` field solves `x' = v x` on its interval of existence.
* `ContDiff.exists_isIntegralCurveOn_Ici_of_isCompact`: an a priori compact bound on the solutions
  on bounded intervals `[0, T)` gives a solution on `[0, ∞)`.
* `ContDiff.exists_isIntegralCurveOn_Iic_of_isCompact`: the same backwards in time, on `(-∞, 0]`.
* `ContDiff.exists_isIntegralCurve_of_isCompact`: bounds in both directions give a global
  solution.

## References

* G. Teschl, *Ordinary differential equations and dynamical systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society, 2012, Corollary 2.15.
* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Springer, 2012, Lemma 9.19 (the
  escape lemma).
-/

public section

open Set
open scoped Manifold

namespace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {v : E → E} {K : Set E} {x₀ : E}

omit [CompleteSpace E] in
/-- **The maximal integral curve solves the differential equation.** For a continuously
differentiable vector field `v` on a Banach space, read as a vector field on `E` modelled on itself,
the maximal integral curve through `x` is a solution of `x' = v x` on its whole interval of
existence `maximalIntegralCurveInterval`, which is an open interval containing `0`. -/
theorem isIntegralCurveOn_maximalIntegralCurve (hv : ContDiff ℝ 1 v) (x : E) :
    IsIntegralCurveOn (maximalIntegralCurve (I := 𝓘(ℝ, E)) (fun y ↦ v y) x) (fun _ ↦ v)
      (maximalIntegralCurveInterval (I := 𝓘(ℝ, E)) (fun y ↦ v y) x) :=
  TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn.1
    (isMIntegralCurveOn_maximalIntegralCurve (contMDiff_vectorSpace_iff_contDiff.2 hv))

/-- Under a forward a priori bound, the maximal interval of existence contains `[0, ∞)`. -/
private theorem Ici_subset_maximalIntegralCurveInterval (hv : ContDiff ℝ 1 v) (hK : IsCompact K)
    (hbound : ∀ T, 0 < T → ∀ γ : ℝ → E, IsIntegralCurveOn γ (fun _ ↦ v) (Ico 0 T) → γ 0 = x₀ →
      MapsTo γ (Ico 0 T) K) :
    Ici 0 ⊆ maximalIntegralCurveInterval (I := 𝓘(ℝ, E)) (fun y ↦ v y) x₀ := by
  have hvM := contMDiff_vectorSpace_iff_contDiff (V := fun y ↦ v y) |>.2 hv
  have h0 := zero_mem_maximalIntegralCurveInterval (x := x₀) hvM.contMDiffAt
  refine Ici_subset_maximalIntegralCurveInterval_of_isCompact_of_mapsTo hvM hK
    fun t ⟨htJ, ht⟩ ↦ ?_
  -- The open interval of existence contains some `[t, T)`, hence `[0, T)`, on which the maximal
  -- curve is a solution starting at `x₀`.
  obtain ⟨T, htT, hsub⟩ := exists_Ico_subset_of_mem_nhds
    (isOpen_maximalIntegralCurveInterval.mem_nhds htJ) ⟨t + 1, lt_add_one t⟩
  have hsub' : Ico 0 T ⊆ maximalIntegralCurveInterval (I := 𝓘(ℝ, E)) (fun y ↦ v y) x₀ :=
    fun s hs ↦ (le_or_gt t s).elim (fun h ↦ hsub ⟨h, hs.2⟩)
      fun h ↦ ordConnected_maximalIntegralCurveInterval.out h0 htJ ⟨hs.1, h.le⟩
  exact hbound T (ht.trans_lt htT) _ ((hv.isIntegralCurveOn_maximalIntegralCurve x₀).mono hsub')
    maximalIntegralCurve_zero ⟨ht, htT⟩

/-- Under a backward a priori bound, the maximal interval of existence contains `(-∞, 0]`. -/
private theorem Iic_subset_maximalIntegralCurveInterval (hv : ContDiff ℝ 1 v) (hK : IsCompact K)
    (hbound : ∀ T, T < 0 → ∀ γ : ℝ → E, IsIntegralCurveOn γ (fun _ ↦ v) (Ioc T 0) → γ 0 = x₀ →
      MapsTo γ (Ioc T 0) K) :
    Iic 0 ⊆ maximalIntegralCurveInterval (I := 𝓘(ℝ, E)) (fun y ↦ v y) x₀ := by
  have hvM := contMDiff_vectorSpace_iff_contDiff (V := fun y ↦ v y) |>.2 hv
  have h0 := zero_mem_maximalIntegralCurveInterval (x := x₀) hvM.contMDiffAt
  refine Iic_subset_maximalIntegralCurveInterval_of_isCompact_of_mapsTo hvM hK
    fun t ⟨htJ, ht⟩ ↦ ?_
  -- The open interval of existence contains some `(T, t]`, hence `(T, 0]`, on which the maximal
  -- curve is a solution ending at `x₀`.
  obtain ⟨T, hTt, hsub⟩ := exists_Ioc_subset_of_mem_nhds
    (isOpen_maximalIntegralCurveInterval.mem_nhds htJ) ⟨t - 1, sub_one_lt t⟩
  have hsub' : Ioc T 0 ⊆ maximalIntegralCurveInterval (I := 𝓘(ℝ, E)) (fun y ↦ v y) x₀ :=
    fun s hs ↦ (le_or_gt s t).elim (fun h ↦ hsub ⟨hs.1, h⟩)
      fun h ↦ ordConnected_maximalIntegralCurveInterval.out htJ h0 ⟨h.le, hs.2⟩
  exact hbound T (hTt.trans_le ht) _ ((hv.isIntegralCurveOn_maximalIntegralCurve x₀).mono hsub')
    maximalIntegralCurve_zero ⟨hTt, ht⟩

/-- **Existence on `[0, ∞)` from an a priori bound.** Let `v` be a continuously differentiable
vector field on a Banach space and `K` a compact set such that every solution of `x' = v x` on a
bounded interval `[0, T)` that starts at `x₀` stays in `K`. Then there is a solution on `[0, ∞)`
starting at `x₀`. -/
theorem exists_isIntegralCurveOn_Ici_of_isCompact (hv : ContDiff ℝ 1 v) (hK : IsCompact K)
    (hbound : ∀ T, 0 < T → ∀ γ : ℝ → E, IsIntegralCurveOn γ (fun _ ↦ v) (Ico 0 T) → γ 0 = x₀ →
      MapsTo γ (Ico 0 T) K) :
    ∃ γ : ℝ → E, γ 0 = x₀ ∧ IsIntegralCurveOn γ (fun _ ↦ v) (Ici 0) :=
  ⟨_, maximalIntegralCurve_zero, (hv.isIntegralCurveOn_maximalIntegralCurve x₀).mono
    (hv.Ici_subset_maximalIntegralCurveInterval hK hbound)⟩

/-- **Existence on `(-∞, 0]` from an a priori bound.** Let `v` be a continuously differentiable
vector field on a Banach space and `K` a compact set such that every solution of `x' = v x` on a
bounded interval `(T, 0]` that ends at `x₀` stays in `K`. Then there is a solution on `(-∞, 0]`
ending at `x₀`. -/
theorem exists_isIntegralCurveOn_Iic_of_isCompact (hv : ContDiff ℝ 1 v) (hK : IsCompact K)
    (hbound : ∀ T, T < 0 → ∀ γ : ℝ → E, IsIntegralCurveOn γ (fun _ ↦ v) (Ioc T 0) → γ 0 = x₀ →
      MapsTo γ (Ioc T 0) K) :
    ∃ γ : ℝ → E, γ 0 = x₀ ∧ IsIntegralCurveOn γ (fun _ ↦ v) (Iic 0) :=
  ⟨_, maximalIntegralCurve_zero, (hv.isIntegralCurveOn_maximalIntegralCurve x₀).mono
    (hv.Iic_subset_maximalIntegralCurveInterval hK hbound)⟩

/-- **Global existence from a priori bounds in both directions.** Let `v` be a continuously
differentiable vector field on a Banach space and `K` a compact set such that every solution of
`x' = v x` on a bounded interval `[0, T)` or `(T, 0]` that takes the value `x₀` at `0` stays in
`K`. Then there is a solution defined for all times taking the value `x₀` at `0`. -/
theorem exists_isIntegralCurve_of_isCompact (hv : ContDiff ℝ 1 v) (hK : IsCompact K)
    (hfwd : ∀ T, 0 < T → ∀ γ : ℝ → E, IsIntegralCurveOn γ (fun _ ↦ v) (Ico 0 T) → γ 0 = x₀ →
      MapsTo γ (Ico 0 T) K)
    (hbwd : ∀ T, T < 0 → ∀ γ : ℝ → E, IsIntegralCurveOn γ (fun _ ↦ v) (Ioc T 0) → γ 0 = x₀ →
      MapsTo γ (Ioc T 0) K) :
    ∃ γ : ℝ → E, γ 0 = x₀ ∧ IsIntegralCurve γ (fun _ ↦ v) := by
  have huniv : maximalIntegralCurveInterval (I := 𝓘(ℝ, E)) (fun y ↦ v y) x₀ = univ :=
    eq_univ_of_forall fun t ↦ (le_total 0 t).elim
      (fun ht ↦ hv.Ici_subset_maximalIntegralCurveInterval hK hfwd ht)
      (fun ht ↦ hv.Iic_subset_maximalIntegralCurveInterval hK hbwd ht)
  refine ⟨maximalIntegralCurve (I := 𝓘(ℝ, E)) (fun y ↦ v y) x₀, maximalIntegralCurve_zero,
    isIntegralCurveOn_univ.1 ?_⟩
  simpa only [huniv] using hv.isIntegralCurveOn_maximalIntegralCurve x₀

end ContDiff
