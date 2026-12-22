/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Mixed derivatives of parametrized maps on manifolds

Let `F : G → M → F'` be a family of functions on a manifold `M`, parametrized by a normed space
`G` and jointly `C²` at `(a, x)`. The differential of `F r` at `x`, applied to a tangent vector
`v`, is a function of the parameter `r`, and the parameter derivative `y ↦ ∂_b F (a, y)` in a
direction `b` is a function on `M`. This file proves that the two mixed derivatives agree:

`∂_b (d (F r) x v) |_(r = a) = d (∂_b F (a, ·)) x v`

(`TauCeti.Manifold.fderiv_mvfderiv_apply`). It is the symmetry of the mixed second derivative of
a function on the product `G × M`, read with the manifold differential in the `M` variable. The
proof restricts the family to the line `t ↦ a + t • b` through `a` and applies the one-parameter
statement `TauCeti.Manifold.hasDerivAt_mvfderiv_apply`. By induction on the order, parameter
derivatives of every order `n` commute with the differential in the `M` variable for a jointly
`C^(n + 2)` family:

`∂_b^n (d (F r) x v) |_(r = a) = d (∂_b^n F (a, ·)) x v`

(`TauCeti.Manifold.iteratedFDeriv_mvfderiv_apply`).

For a manifold parameter, `TauCeti.Manifold.mdifferentiableAt_mvfderiv_param_apply` gives spatial
differentiability of the parameter derivative in any tangent direction.
`TauCeti.Manifold.hasDerivAt_mvfderiv_apply_comp` commutes spatial differentiation with the
derivative along a differentiable parameter path.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open ContinuousLinearMap Filter Function Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {F : G → M → F'} {a : G} {x : M}

/-- **Mixed derivatives in a vector-space parameter.** If a family `F : G → M → F'` is jointly
`C²` at `(a, x)` (analytic, over a field other than `ℝ` or `ℂ`), then the derivative at `a` in
the direction `b` of the differential of `F r` at `x`, applied to `v`, is the differential at `x`
of the parameter derivative `y ↦ ∂_b F (a, y)`, applied to `v`. -/
theorem fderiv_mvfderiv_apply
    (hF : ContMDiffAt (𝓘(𝕜, G).prod I) 𝓘(𝕜, F') (minSmoothness 𝕜 2) (uncurry F) (a, x))
    (v : TangentSpace I x) (b : G) :
    fderiv 𝕜 (fun r ↦ mvfderiv I (F r) x v) a b =
      mvfderiv I (fun y ↦ fderiv 𝕜 (fun r ↦ F r y) a b) x v := by
  have h1 : (1 : WithTop ℕ∞) ≤ minSmoothness 𝕜 2 := le_trans (by norm_num) le_minSmoothness
  have h2 : (1 : WithTop ℕ∞) + 1 ≤ minSmoothness 𝕜 2 := le_trans (by norm_num) le_minSmoothness
  -- The line `t ↦ a + t • b` through `a` in the direction `b`.
  have hline (t : 𝕜) : HasDerivAt (fun s : 𝕜 ↦ a + s • b) b t := by
    simpa using ((hasDerivAt_id t).smul_const b).const_add a
  have hFline : ContMDiffAt (𝓘(𝕜).prod I) 𝓘(𝕜, F') (minSmoothness 𝕜 2)
      (uncurry fun t ↦ F (a + t • b)) ((0 : 𝕜), x) := by
    have hL : ContMDiff (𝓘(𝕜).prod I) (𝓘(𝕜, G).prod I) (minSmoothness 𝕜 2)
        (fun p : 𝕜 × M ↦ (a + p.1 • b, p.2)) :=
      ((contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd
    exact hF.comp_of_eq (hL ((0 : 𝕜), x)) (by simp)
  -- The parameter derivative of the differential, along the line.
  have hmv : DifferentiableAt 𝕜 (fun r ↦ (mvfderiv I (F r) x : E →L[𝕜] F')) a :=
    ((contMDiffAt_mvfderiv_of_contMDiffAt_uncurry (m := 1) hF h2).mdifferentiableAt
      one_ne_zero).differentiableAt
  -- `TangentSpace I x` is `E` by definition but carries no normed-space instances, so `v` is
  -- read in `E` to evaluate at it.
  have hdiff : DifferentiableAt 𝕜 (fun r ↦ mvfderiv I (F r) x v) a :=
    (ContinuousLinearMap.apply 𝕜 F' (show E from v)).differentiableAt.comp a hmv
  have hlhs : HasDerivAt (fun t : 𝕜 ↦ mvfderiv I (F (a + t • b)) x v)
      (fderiv 𝕜 (fun r ↦ mvfderiv I (F r) x v) a b) 0 :=
    hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hline 0) (by simp)
  rw [hlhs.unique (hasDerivAt_mvfderiv_apply hFline v)]
  -- Near `x`, each `F · y` is differentiable at `a`, so its derivative along the line at `0` is
  -- its derivative at `a` in the direction `b`.
  have hnear := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp (hF.of_le h1)
  have hgerm : (fun y ↦ deriv (fun t : 𝕜 ↦ F (a + t • b) y) 0) =ᶠ[𝓝 x]
      fun y ↦ fderiv 𝕜 (fun r ↦ F r y) a b := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually hnear]
      with y hy
    have hy' : DifferentiableAt 𝕜 (fun r ↦ F r y) a :=
      ((hy.comp a (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt
        one_ne_zero).differentiableAt
    exact (hy'.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hline 0) (by simp)).deriv
  rw [hgerm.mvfderiv_eq]

/-- **Iterated mixed derivatives in a vector-space parameter.** If a family `F : G → M → F'` is
jointly `C^(n + 2)` (analytic, over a field other than `ℝ` or `ℂ`), then the `n`-th derivative at
`a` in the directions `b` of the differential of `F r` at `x`, applied to `v`, is the differential
at `x` of the `n`-th parameter derivative `y ↦ ∂_b^n F (a, y)`, applied to `v`. -/
theorem iteratedFDeriv_mvfderiv_apply {n : ℕ}
    (hF : ContMDiff (𝓘(𝕜, G).prod I) 𝓘(𝕜, F') (minSmoothness 𝕜 (n + 2)) (uncurry F))
    (v : TangentSpace I x) (b : Fin n → G) :
    iteratedFDeriv 𝕜 n (fun r ↦ mvfderiv I (F r) x v) a b =
      mvfderiv I (fun y ↦ iteratedFDeriv 𝕜 n (fun r ↦ F r y) a b) x v := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have hle : minSmoothness 𝕜 (n + 2) ≤ minSmoothness 𝕜 ((n + 1 : ℕ) + 2) :=
      minSmoothness_monotone (by norm_cast; omega)
    have hsucc : ((n + 1 : ℕ) : WithTop ℕ∞) ≤ minSmoothness 𝕜 ((n + 1 : ℕ) + 2) :=
      le_trans (by norm_cast; omega) le_minSmoothness
    -- The parameter derivatives of order `n` in the directions `tail b` form a jointly `C²`
    -- family.
    let Fn : G → M → F' := fun r y ↦ iteratedFDeriv 𝕜 n (fun s ↦ F s y) r (Fin.tail b)
    have hFn : ContMDiff (𝓘(𝕜, G).prod I) 𝓘(𝕜, F') (minSmoothness 𝕜 2) (uncurry Fn) :=
      fun q ↦ (hF q).iteratedFDeriv_left_apply (by
        rw [← minSmoothness_add]
        exact minSmoothness_monotone (by norm_cast; omega)) (Fin.tail b)
    -- The differential at `x`, applied to `v`, is `C^(n + 1)` in the parameter, and so is every
    -- slice of `F`.
    have hA : ContDiff 𝕜 (n + 1) fun r ↦ mvfderiv I (F r) x v := by
      refine contMDiff_iff_contDiff.1 fun r ↦ ?_
      -- As in `fderiv_mvfderiv_apply`, `v` is read in `E` to evaluate at it.
      exact (ContinuousLinearMap.apply 𝕜 F' (show E from v)).contDiff.contMDiff.contMDiffAt.comp r
        (contMDiffAt_mvfderiv_of_contMDiffAt_uncurry (hF (r, x))
          (le_trans (by norm_cast; omega) le_minSmoothness))
    have hFy (y : M) : ContDiff 𝕜 (n + 1) fun r ↦ F r y :=
      contMDiff_iff_contDiff.1 ((hF.comp (contMDiff_id.prodMk contMDiff_const)).of_le
        (le_trans (by norm_cast) hsucc))
    rw [((hA.differentiable_iteratedFDeriv (by norm_cast; omega))
      a).iteratedFDeriv_succ_apply_left']
    have hih : (fun r ↦ iteratedFDeriv 𝕜 n (fun r ↦ mvfderiv I (F r) x v) r (Fin.tail b)) =
        fun r ↦ mvfderiv I (Fn r) x v :=
      funext fun r ↦ ih (hF.of_le hle) (Fin.tail b)
    rw [hih, fderiv_mvfderiv_apply (hFn (a, x)) v (b 0)]
    refine congrArg (fun f : M → F' ↦ mvfderiv I f x v) (funext fun y ↦ ?_)
    exact (((hFy y).differentiable_iteratedFDeriv (by norm_cast; omega))
      a).iteratedFDeriv_succ_apply_left'.symm

section ManifoldParameter

variable {HP : Type*} [TopologicalSpace HP] {J : ModelWithCorners 𝕜 G HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] {A : P → M → F'} {p : P}

omit [IsManifold I 1 M] in
private theorem hasFDerivWithinAt_parameterDerivative_chart
    (hA : ∀ᶠ q in 𝓝 (p, x), ContMDiffAt (J.prod I) 𝓘(𝕜, F') (minSmoothness 𝕜 2)
      (uncurry A) q) (b : TangentSpace J p) :
    let D := fun z : E ↦ fderivWithin 𝕜
      (fun a : G ↦ A ((extChartAt J p).symm a) ((extChartAt I x).symm z))
      (range J) (extChartAt J p p)
    HasFDerivWithinAt
      ((fun y ↦ mvfderiv J (fun a ↦ A a y) p b) ∘ (extChartAt I x).symm)
      ((ContinuousLinearMap.apply 𝕜 F' (tangentSpaceCastModel J p b)).comp
        (fderivWithin 𝕜 D (range I) (extChartAt I x x)))
      (range I) (extChartAt I x x) := by
  let a := extChartAt J p p
  let z := extChartAt I x x
  let B : G × E → F' := fun q ↦ A ((extChartAt J p).symm q.1) ((extChartAt I x).symm q.2)
  have ha : a ∈ range J := mem_range_self _
  have hz : z ∈ range I := mem_range_self _
  have hB : ContDiffWithinAt 𝕜 (minSmoothness 𝕜 2) B (range J ×ˢ range I) (a, z) :=
    contDiffWithinAt_extChartAt_symm_prod_of_contMDiffAt_uncurry hA.self_of_nhds
  have hswap : ContDiffWithinAt 𝕜 (minSmoothness 𝕜 2)
      (uncurry fun y a ↦ B (a, y)) (range I ×ˢ range J) (z, a) :=
    hB.comp (z, a) (contDiffWithinAt_snd.prodMk contDiffWithinAt_fst)
      (fun _ h ↦ Set.mk_mem_prod h.2 h.1)
  have h1 : (1 : WithTop ℕ∞) ≤ minSmoothness 𝕜 2 := le_trans (by norm_num) le_minSmoothness
  have h2 : (1 : WithTop ℕ∞) + 1 ≤ minSmoothness 𝕜 2 := le_trans (by norm_num) le_minSmoothness
  have hreg := hswap.fderivWithin (g := fun _ ↦ a) contDiffWithinAt_const J.uniqueDiffOn h2 hz
    (fun _ _ ↦ ha)
  have ht : ∀ᶠ y in 𝓝 x, MDifferentiableAt J 𝓘(𝕜, F') (fun a ↦ A a y) p :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually hA |>.mono fun _ hy ↦
      ((hy.of_le h1).comp p (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt one_ne_zero
  have hx := (contMDiffWithinAt_extChartAt_symm_range_self (I := I) (n := 1) x).continuousWithinAt
  have hcont : Tendsto (extChartAt I x).symm (𝓝[range I] z) (𝓝 x) := by
    simpa only [z, ContinuousWithinAt, extChartAt_to_inv] using hx
  have heq : (fun y ↦ mvfderiv J (fun a ↦ A a y) p b) ∘ (extChartAt I x).symm
      =ᶠ[𝓝[range I] z] fun y ↦ fderivWithin 𝕜 (fun a ↦ B (a, y)) (range J) a b :=
    (hcont.eventually ht).mono fun _ hy ↦
      congrArg (fun L : G →L[𝕜] F' ↦ L b) (mvfderiv_eq_fderivWithin_range hy)
  have hdiff := (ContinuousLinearMap.apply 𝕜 F' (tangentSpaceCastModel J p b)).hasFDerivAt
    |>.comp_hasFDerivWithinAt z (hreg.differentiableWithinAt one_ne_zero).hasFDerivWithinAt
  exact hdiff.congr_of_eventuallyEq heq (mem_of_mem_nhdsWithin hz heq)

/-- The directional parameter derivative of a jointly smooth family is spatially differentiable
at the evaluation point for every parameter tangent direction. -/
theorem mdifferentiableAt_mvfderiv_param_apply
    (hA : ∀ᶠ q in 𝓝 (p, x), ContMDiffAt (J.prod I) 𝓘(𝕜, F') (minSmoothness 𝕜 2)
      (uncurry A) q) (b : TangentSpace J p) :
    MDifferentiableAt I 𝓘(𝕜, F')
      (fun y ↦ mvfderiv J (fun a ↦ A a y) p b) x := by
  rw [mdifferentiableAt_iff_source_of_mem_source (mem_chart_source _ x),
    mdifferentiableWithinAt_iff_differentiableWithinAt]
  exact (hasFDerivWithinAt_parameterDerivative_chart hA b).differentiableWithinAt

/-- For a family jointly smooth near the evaluation pair, the derivative along a differentiable
parameter path commutes with the spatial differential. -/
theorem hasDerivAt_mvfderiv_apply_comp {c : 𝕜 → P} {t : 𝕜}
    (hA : ∀ᶠ q in 𝓝 (c t, x), ContMDiffAt (J.prod I) 𝓘(𝕜, F') (minSmoothness 𝕜 2)
      (uncurry A) q)
    (hc : MDifferentiableAt 𝓘(𝕜) J c t) (v : TangentSpace I x) :
    HasDerivAt (fun s ↦ mvfderiv I (A (c s)) x v)
      (mvfderiv I (fun y ↦ mvfderiv J (fun a ↦ A a y) (c t)
        (mfderiv 𝓘(𝕜) J c t (1 : 𝕜))) x v) t := by
  let a := extChartAt J (c t) (c t)
  let z := extChartAt I x x
  let B : G × E → F' := fun q ↦ A ((extChartAt J (c t)).symm q.1) ((extChartAt I x).symm q.2)
  let b : TangentSpace J (c t) := mfderiv 𝓘(𝕜) J c t (1 : 𝕜)
  let C : M → F' := fun y ↦ mvfderiv J (fun a ↦ A a y) (c t) b
  have ha : a ∈ range J := mem_range_self _
  have hz : z ∈ range I := mem_range_self _
  have hB : ContDiffWithinAt 𝕜 (minSmoothness 𝕜 2) B (range J ×ˢ range I) (a, z) :=
    contDiffWithinAt_extChartAt_symm_prod_of_contMDiffAt_uncurry hA.self_of_nhds
  have hchart : HasDerivAt (extChartAt J (c t) ∘ c) b t := by
    simpa only [curveVelocity_apply] using
      hasDerivAt_extChartAt_comp_curve (hasMFDerivAt_curveVelocity hc)
  have hmix := hasFDerivWithinAt_fderivWithin_slice hB J.uniqueDiffOn
    (J.range_subset_closure_interior ha) ha I.uniqueDiffOn
    (I.range_subset_closure_interior hz) hz
  have hcRange : ∀ᶠ s in 𝓝 t, (extChartAt J (c t) ∘ c) s ∈ range J :=
    Eventually.of_forall fun _ ↦ mem_range_self _
  have hm := hmix.comp_hasDerivAt t hchart hcRange
  have hval := (ContinuousLinearMap.apply 𝕜 F' (tangentSpaceCastModel I x v)).hasFDerivAt
    |>.comp_hasDerivAt t hm
  have hC : MDifferentiableAt I 𝓘(𝕜, F') C x := mdifferentiableAt_mvfderiv_param_apply hA b
  have hderiv := congrArg (fun L : E →L[𝕜] F' ↦ L v)
    (mvfderiv_eq_fderivWithin_range hC |>.trans
      ((hasFDerivWithinAt_parameterDerivative_chart hA b).fderivWithin
        (I.uniqueDiffOn z hz)))
  have h1 : (1 : WithTop ℕ∞) ≤ minSmoothness 𝕜 2 := le_trans (by norm_num) le_minSmoothness
  have hs : ∀ᶠ s in 𝓝 t, MDifferentiableAt I 𝓘(𝕜, F') (A (c s)) x := by
    filter_upwards [(hc.continuousAt.prodMk continuousAt_const).eventually hA] with s h
    exact ((h.of_le h1).comp x
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt one_ne_zero
  -- With `a` and `z` unfolded, the inner derivative of `B` is the chart derivative
  -- `D` in `hasFDerivWithinAt_parameterDerivative_chart`. The flipped map in `hval`
  -- and the composition with evaluation in `hderiv` both apply its derivative first
  -- to the model vector of `v` and then to that of `b`. The tangent-space casts reduce
  -- to the identity on these model spaces.
  have hvalue := hval.congr_deriv hderiv.symm
  refine hvalue.congr_of_eventuallyEq ?_
  filter_upwards [hc.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := J) (c t)), hs]
    with s hsrc hs'
  simp only [ContinuousLinearMap.apply_apply, B, Function.comp_apply,
    (extChartAt J (c t)).left_inv hsrc]
  exact congrArg (fun L : E →L[𝕜] F' ↦ L v)
    (mvfderiv_eq_fderivWithin_range hs')

end ManifoldParameter

end TauCeti.Manifold
