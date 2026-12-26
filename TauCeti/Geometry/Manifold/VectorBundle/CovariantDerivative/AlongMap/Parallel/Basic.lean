/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Analysis.ODE.DysonSeries
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Regularity

/-!
# Parallel sections along curves

Let `∇` be a covariant derivative on a real vector bundle `V → M` and `γ` a curve in `M`. A section
`W` of `V` along `γ` is parallel if its covariant derivative along `γ` vanishes. In a preferred
trivialization of `V` and the preferred chart of `M` at a point, this is the linear differential
equation `w' = -Γ(w, φ')` for the coordinates `w` of `W`, where `φ` is the reading of `γ` and `Γ`
the bundle Christoffel map. For a continuous connection and a `C¹` curve its coefficients are
continuous, so every vector over a point of a curve that stays in the chart extends to a parallel
section along the curve.

## Main definitions

* `CovariantDerivative.IsParallelAlong cov γ W a b`: the section `W` along `γ` is `C¹` on `[a, b]`
  and parallel.

## Main results

* `CovariantDerivative.alongMap_eq_zero_iff_deriv_sectionCoord`: the parallel transport equation in
  coordinates.
* `CovariantDerivative.IsParallelAlong.add`, `CovariantDerivative.IsParallelAlong.sub`,
  `CovariantDerivative.IsParallelAlong.neg`, `CovariantDerivative.IsParallelAlong.const_smul` and
  `CovariantDerivative.isParallelAlong_zero`: the parallel sections along a curve form a vector
  space.
* `CovariantDerivative.IsParallelAlong.congr`: being parallel on `[a, b]` depends only on the values
  of the section on `[a, b]`.
* `CovariantDerivative.exists_contMDiff_alongMap_eq_zero`: existence of parallel sections along a
  curve inside a chart.
* `CovariantDerivative.exists_isParallelAlong`: the same existence result, stated with
  `CovariantDerivative.IsParallelAlong`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Springer GTM 176 (2018),
  Chapter 4, for connections and parallel transport.
-/

public section

open Bundle FiberBundle Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace CovariantDerivative

open TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I]

/-- A section `W` of `V` along a curve `γ` is **parallel** on `[a, b]` for the covariant derivative
`∇` if it is `C¹` on `[a, b]`, as a map into the total space, and its covariant derivative along `γ`
vanishes on `(a, b)`. In particular `γ` is `C¹` on `[a, b]`
(`CovariantDerivative.IsParallelAlong.contMDiffOn_curve`). No condition is imposed off `[a, b]`,
which is why the equation is only required at interior times: at the endpoints the two-sided
derivative depends on the values off the interval. -/
structure IsParallelAlong (cov : CovariantDerivative I F V) (γ : ℝ → M) (W : ∀ t, V (γ t))
    (a b : ℝ) : Prop where
  /-- The section is `C¹` on `[a, b]` as a map into the total space. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F)) 1
    (fun t ↦ TotalSpace.mk' F (γ t) (W t)) (Icc a b)
  /-- The covariant derivative along the curve vanishes at interior times. -/
  alongMap_eq_zero : ∀ t ∈ Ioo a b, cov.alongMap 𝓘(ℝ, ℝ) γ W t = 0

variable {cov : CovariantDerivative I F V} {γ : ℝ → M} {W : ∀ t, V (γ t)} {a b : ℝ} {p : M}

/-- The curve underlying a parallel section on `[a, b]` is `C¹` on `[a, b]`. -/
theorem IsParallelAlong.contMDiffOn_curve (h : cov.IsParallelAlong γ W a b) :
    ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b) :=
  (Bundle.contMDiff_proj (IB := I) (F := F) V).comp_contMDiffOn h.contMDiffOn

/-- A parallel section on `[a, b]` is parallel on every smaller interval. -/
theorem IsParallelAlong.mono (h : cov.IsParallelAlong γ W a b) {a' b' : ℝ} (ha : a ≤ a')
    (hb : b' ≤ b) : cov.IsParallelAlong γ W a' b' :=
  ⟨h.contMDiffOn.mono (Icc_subset_Icc ha hb),
    fun t ht ↦ h.alongMap_eq_zero t (Ioo_subset_Ioo ha hb ht)⟩

/-- The coordinate reading of a parallel section on `[a, b]` is `C¹` on `[a, b]`, in any preferred
trivialization whose base set contains the curve. -/
theorem IsParallelAlong.contDiffOn_sectionCoord (h : cov.IsParallelAlong γ W a b)
    (hγ : ∀ t ∈ Icc a b, γ t ∈ (trivializationAt F V p).baseSet) :
    ContDiffOn ℝ 1 (sectionCoord ℝ (F := F) γ W p) (Icc a b) :=
  contMDiffOn_iff_contDiffOn.1 fun t ht ↦ (contMDiffWithinAt_sectionCoord_iff γ W
    (h.contMDiffOn_curve t ht) (hγ t ht)).2 (h.contMDiffOn t ht)

section Algebra

variable {W' : ∀ t, V (γ t)}

/-- The reading of a parallel section in the preferred trivialization at a point of the curve is
`C¹` there within `[a, b]`. -/
private theorem IsParallelAlong.contMDiffWithinAt_sectionCoord_self
    (h : cov.IsParallelAlong γ W a b) {t : ℝ} (ht : t ∈ Icc a b) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) 1 (sectionCoord ℝ (F := F) γ W (γ t)) (Icc a b) t :=
  (contMDiffWithinAt_sectionCoord_iff γ W (h.contMDiffOn_curve t ht)
    (mem_baseSet_trivializationAt F V (γ t))).2 (h.contMDiffOn t ht)

/-- The reading of a parallel section in the preferred trivialization at an interior point of the
curve is differentiable there. -/
private theorem IsParallelAlong.mdifferentiableAt_sectionCoord_self
    (h : cov.IsParallelAlong γ W a b) {t : ℝ} (ht : t ∈ Ioo a b) :
    MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (sectionCoord ℝ (F := F) γ W (γ t)) t :=
  ((h.contMDiffWithinAt_sectionCoord_self (Ioo_subset_Icc_self ht)).contMDiffAt
    (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero

omit [FiniteDimensional ℝ F] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] in
/-- A section along a `C¹` curve is `C¹` on `[a, b]` if its readings in the preferred
trivializations at the points of the curve are. -/
private theorem contMDiffOn_of_sectionCoord_self (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b))
    (hW : ∀ t ∈ Icc a b,
      ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) 1 (sectionCoord ℝ (F := F) γ W (γ t)) (Icc a b) t) :
    ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F)) 1 (fun t ↦ TotalSpace.mk' F (γ t) (W t)) (Icc a b) :=
  fun t ht ↦ (contMDiffWithinAt_sectionCoord_iff γ W (hγ t ht)
    (mem_baseSet_trivializationAt F V (γ t))).1 (hW t ht)

/-- The sum of two parallel sections along a curve is parallel. -/
theorem IsParallelAlong.add (h : cov.IsParallelAlong γ W a b)
    (h' : cov.IsParallelAlong γ W' a b) : cov.IsParallelAlong γ (W + W') a b where
  contMDiffOn := contMDiffOn_of_sectionCoord_self h.contMDiffOn_curve fun t ht ↦ by
    rw [map_add, Pi.add_apply]
    exact (h.contMDiffWithinAt_sectionCoord_self ht).add (h'.contMDiffWithinAt_sectionCoord_self ht)
  alongMap_eq_zero t ht := by
    rw [cov.alongMap_add γ W W' (h.mdifferentiableAt_sectionCoord_self ht)
      (h'.mdifferentiableAt_sectionCoord_self ht), h.alongMap_eq_zero t ht,
      h'.alongMap_eq_zero t ht, add_zero]

/-- A constant multiple of a parallel section along a curve is parallel. -/
theorem IsParallelAlong.const_smul (h : cov.IsParallelAlong γ W a b) (c : ℝ) :
    cov.IsParallelAlong γ (c • W) a b where
  contMDiffOn := contMDiffOn_of_sectionCoord_self h.contMDiffOn_curve fun t ht ↦ by
    rw [map_smul, Pi.smul_apply]
    exact (contMDiffWithinAt_iff_contDiffWithinAt.1
      (h.contMDiffWithinAt_sectionCoord_self ht)).const_smul c |>.contMDiffWithinAt
  alongMap_eq_zero t ht := by
    rw [cov.alongMap_const_smul, h.alongMap_eq_zero t ht, smul_zero]

/-- The negative of a parallel section along a curve is parallel. -/
theorem IsParallelAlong.neg (h : cov.IsParallelAlong γ W a b) :
    cov.IsParallelAlong γ (-W) a b := by
  simpa using h.const_smul (-1)

/-- The difference of two parallel sections along a curve is parallel. -/
theorem IsParallelAlong.sub (h : cov.IsParallelAlong γ W a b)
    (h' : cov.IsParallelAlong γ W' a b) : cov.IsParallelAlong γ (W - W') a b := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

variable (cov) in
/-- The zero section along a curve that is `C¹` on `[a, b]` is parallel on `[a, b]`. -/
theorem isParallelAlong_zero (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b)) :
    cov.IsParallelAlong γ 0 a b :=
  ⟨(contMDiff_zeroSection ℝ V).comp_contMDiffOn hγ, fun t _ ↦ cov.alongMap_zero γ t⟩

/-- Being parallel on `[a, b]` depends only on the values of the section on `[a, b]`. -/
theorem IsParallelAlong.congr (h : cov.IsParallelAlong γ W a b)
    (hW : ∀ t ∈ Icc a b, W' t = W t) : cov.IsParallelAlong γ W' a b where
  contMDiffOn := h.contMDiffOn.congr fun t ht ↦ by rw [hW t ht]
  alongMap_eq_zero t ht := by
    rw [cov.alongMap_congr γ W' (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) hW),
      h.alongMap_eq_zero t ht]

end Algebra

section Chart

variable [IsManifold I 1 M]

/-- **The parallel transport equation in coordinates.** A section `W` along a curve `γ`,
differentiable at `t`, has vanishing covariant derivative at `t` exactly when its reading `w` in a
preferred trivialization satisfies `w' = -Γ(w, φ')` at `t`, where `φ` is the reading of `γ` in the
preferred chart and `Γ` the bundle Christoffel map. -/
theorem alongMap_eq_zero_iff_deriv_sectionCoord {t : ℝ}
    (hW : MDifferentiableAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F)) (fun t ↦ TotalSpace.mk' F (γ t) (W t)) t)
    (hp : γ t ∈ (trivializationAt F V p).baseSet)
    (hpT : γ t ∈ (trivializationAt E (TangentSpace I) p).baseSet) :
    cov.alongMap 𝓘(ℝ, ℝ) γ W t = 0 ↔
      deriv (sectionCoord ℝ (F := F) γ W p) t =
        -bundleChristoffelMap (e := trivializationAt F V p) (Module.finBasis ℝ F)
          (trivializationAt E (TangentSpace I) p)
          (cov.isCovariantDerivativeOn (s := (trivializationAt F V p).baseSet)) (γ t)
          (sectionCoord ℝ (F := F) γ W p t) (deriv (extChartAt I p ∘ γ) t) := by
  set e := trivializationAt F V p
  -- `TangentSpace 𝓘(ℝ, ℝ) t` is `ℝ` by definition; `o` is its unit tangent vector.
  let o : TangentSpace 𝓘(ℝ, ℝ) t := (1 : ℝ)
  have key := cov.alongMap_apply_of_mem_baseSet hW hp hpT o
  dsimp only at key
  rw [TauCeti.mvfderiv_apply_one_eq_deriv, TauCeti.mvfderiv_apply_one_eq_deriv] at key
  have hinj : Function.Injective (e.symmL ℝ (γ t)) := fun u v huv ↦ by
    rw [← e.continuousLinearMapAt_symmL (R := ℝ) hp u, huv, e.continuousLinearMapAt_symmL hp]
  rw [← add_eq_zero_iff_eq_neg, ← map_eq_zero_iff _ hinj, ← key]
  -- A linear map on this tangent space, which is `ℝ`, vanishes if it vanishes at `o`.
  exact ⟨fun h ↦ by rw [h, zero_apply], fun h ↦ ContinuousLinearMap.ext_ring h⟩

/-- The coordinate reading of a parallel section solves the parallel transport equation
`w' = -Γ(w, φ')` at interior times. -/
theorem IsParallelAlong.hasDerivAt_sectionCoord (h : cov.IsParallelAlong γ W a b) {t : ℝ}
    (ht : t ∈ Ioo a b) (hp : γ t ∈ (trivializationAt F V p).baseSet)
    (hpT : γ t ∈ (trivializationAt E (TangentSpace I) p).baseSet) :
    HasDerivAt (sectionCoord ℝ (F := F) γ W p)
      (-bundleChristoffelMap (e := trivializationAt F V p) (Module.finBasis ℝ F)
          (trivializationAt E (TangentSpace I) p)
          (cov.isCovariantDerivativeOn (s := (trivializationAt F V p).baseSet)) (γ t)
          (sectionCoord ℝ (F := F) γ W p t) (deriv (extChartAt I p ∘ γ) t)) t := by
  have hW := ((h.contMDiffOn t (Ioo_subset_Icc_self ht)).contMDiffAt
    (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero
  rw [← (alongMap_eq_zero_iff_deriv_sectionCoord hW hp hpT).1 (h.alongMap_eq_zero t ht)]
  exact (mdifferentiableAt_iff_differentiableAt.1
    (mdifferentiableAt_sectionCoord γ W hW hp)).hasDerivAt

end Chart

section Existence

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]

/-- **Existence of parallel sections along a curve in a chart.** Let `∇` be a continuous connection
and `γ : ℝ → M` a `C¹` curve that stays in the base sets of the preferred trivializations of `V`
and of the tangent bundle at a point `p`. Every vector of the fibre over `γ t₀` is the value at `t₀`
of a `C¹` section along `γ` whose covariant derivative vanishes at all times. -/
theorem exists_contMDiff_alongMap_eq_zero [ContMDiffCovariantDerivative cov 0]
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) (hp : ∀ t, γ t ∈ (trivializationAt F V p).baseSet)
    (hpT : ∀ t, γ t ∈ (trivializationAt E (TangentSpace I) p).baseSet) (t₀ : ℝ) (v : V (γ t₀)) :
    ∃ W : ∀ t, V (γ t), W t₀ = v ∧
      ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F)) 1 (fun t ↦ TotalSpace.mk' F (γ t) (W t)) ∧
      ∀ t, cov.alongMap 𝓘(ℝ, ℝ) γ W t = 0 := by
  set e := trivializationAt F V p
  set Γ := bundleChristoffelMap (e := e) (Module.finBasis ℝ F)
    (trivializationAt E (TangentSpace I) p) (cov.isCovariantDerivativeOn (s := e.baseSet))
  have hφ : ContDiff ℝ 1 (extChartAt I p ∘ γ) := contMDiff_iff_contDiff.1 fun t ↦
    (contMDiffAt_extChartAt' (by simpa using hpT t)).comp t (hγ t)
  -- The coefficient of the transport equation.
  let A : ℝ → F →L[ℝ] F := fun t ↦ -(Γ (γ t)).flip (deriv (extChartAt I p ∘ γ) t)
  have hΓ : Continuous fun t ↦ Γ (γ t) :=
    (cov.continuousOn_bundleChristoffelMap (Module.finBasis ℝ F) e _).comp_continuous
      hγ.continuous fun t ↦ ⟨hp t, hpT t⟩
  have hA : Continuous A := (((ContinuousLinearMap.flipₗᵢ ℝ F E F).continuous.comp hΓ).clm_apply
    (hφ.continuous_deriv le_rfl)).neg
  -- Its solution through the coordinates of `v`.
  let w : ℝ → F := fun t ↦ TauCeti.dysonSeriesLeft (fun s ↦ A (s + t₀)) (t - t₀)
    (e.continuousLinearMapAt ℝ (γ t₀) v)
  have hw (t : ℝ) : HasDerivAt w (A t (w t)) t := by
    have h := (TauCeti.hasDerivAt_dysonSeriesLeft_apply (hA.comp (continuous_id.add
      (continuous_const (y := t₀)))) (e.continuousLinearMapAt ℝ (γ t₀) v) (t - t₀)).scomp t
        ((hasDerivAt_id t).sub_const t₀)
    simpa [w, Function.comp_def] using h
  have hwC : ContDiff ℝ 1 w := contDiff_one_iff_deriv.2 ⟨fun t ↦ (hw t).differentiableAt, by
    rw [show deriv w = fun t ↦ A t (w t) from funext fun t ↦ (hw t).deriv]
    exact hA.clm_apply (continuous_iff_continuousAt.2 fun t ↦ (hw t).continuousAt)⟩
  let W : ∀ t, V (γ t) := fun t ↦ e.symmL ℝ (γ t) (w t)
  have hWw : sectionCoord ℝ (F := F) γ W p = w := funext fun t ↦ by
    rw [sectionCoord_apply]
    exact e.continuousLinearMapAt_symmL (hp t) (w t)
  have hWC : ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F)) 1 (fun t ↦ TotalSpace.mk' F (γ t) (W t)) :=
    fun t ↦ contMDiffWithinAt_univ.1 <| (contMDiffWithinAt_sectionCoord_iff γ W
      (hγ t).contMDiffWithinAt (hp t)).1 (hWw ▸ hwC.contMDiff t).contMDiffWithinAt
  refine ⟨W, ?_, hWC, fun t ↦ ?_⟩
  · simp only [W, w, sub_self, TauCeti.dysonSeriesLeft_zero, one_apply_eq_self]
    exact e.symmL_continuousLinearMapAt (hp t₀) v
  · rw [alongMap_eq_zero_iff_deriv_sectionCoord ((hWC t).mdifferentiableAt one_ne_zero) (hp t)
      (hpT t), hWw, (hw t).deriv]
    simp [A, Γ, e]

/-- **Existence of parallel sections along a curve in a chart**, as `IsParallelAlong`. Let `∇` be a
continuous connection and `γ : ℝ → M` a `C¹` curve that stays in the base sets of the preferred
trivializations of `V` and of the tangent bundle at a point `p`. Every vector of the fibre over
`γ t₀` is the value at `t₀` of a section along `γ` that is parallel on every interval `[a, b]`. -/
theorem exists_isParallelAlong [ContMDiffCovariantDerivative cov 0]
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) (hp : ∀ t, γ t ∈ (trivializationAt F V p).baseSet)
    (hpT : ∀ t, γ t ∈ (trivializationAt E (TangentSpace I) p).baseSet) (t₀ : ℝ) (v : V (γ t₀)) :
    ∃ W : ∀ t, V (γ t), W t₀ = v ∧ ∀ a b, cov.IsParallelAlong γ W a b := by
  obtain ⟨W, hW0, hWC, hWp⟩ := exists_contMDiff_alongMap_eq_zero (cov := cov) hγ hp hpT t₀ v
  exact ⟨W, hW0, fun _ _ ↦ ⟨hWC.contMDiffOn, fun t _ ↦ hWp t⟩⟩

end Existence

end CovariantDerivative
