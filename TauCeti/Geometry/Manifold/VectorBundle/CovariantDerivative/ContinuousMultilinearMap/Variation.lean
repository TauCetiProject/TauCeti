/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ContinuousMultilinearMap
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Parametric
import TauCeti.Geometry.Manifold.VectorBundle.Parametric
import TauCeti.Analysis.Calculus.Deriv.ContinuousMultilinearMap

/-!
# Variation of covariant tensor derivatives

Differentiate the induced connection on a covariant tensor of any finite rank,
with values in a fixed coefficient space. The derivative is the covariant
derivative of the tensor velocity minus a term from the connection velocity in
each covariant slot. Only joint `C²` regularity of the tensor family is needed.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle FiberBundle Filter Function CovariantDerivative
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {cov : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {A : ℝ → Π y : M, ContinuousMultilinearMap ℝ (fun _ : ι ↦ TangentSpace I y) G}
  {t : ℝ} {x : M}

/-- The derivative of a moving tensor's covariant derivative is the covariant
derivative of its actual fibrewise derivative, with a negative connection
velocity correction for every input slot. The coefficient bundle is trivial. -/
theorem hasDerivAt_covariantDerivative_continuousMultilinearMap_of_hasDerivAt_difference
    (hA : ContMDiffAt (𝓘(ℝ).prod I)
      (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : ι ↦ E) G)) 2
      (fun q : ℝ × M ↦ TotalSpace.mk' (ContinuousMultilinearMap ℝ (fun _ : ι ↦ E) G)
        (E := fun y : M ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ TangentSpace I y)
          (Bundle.Trivial M G y)) q.2 (A q.1 q.2)) (t, x))
    {C : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y}
    (hC : HasDerivAt (fun s ↦ (cov s).difference (cov t) x) (C x) t)
    (v : TangentSpace I x) (u : ι → TangentSpace I x) :
    HasDerivAt (fun s ↦ (cov s).continuousMultilinearMap ι (CovariantDerivative.trivial G)
        (A s) x v u)
      ((cov t).continuousMultilinearMap ι (CovariantDerivative.trivial G)
        (fun y ↦ deriv (fun s ↦ A s y) t) x v u -
        ∑ i, A t x (update u i (C x (u i) v))) t := by
  let S : Π y : M, ContinuousMultilinearMap ℝ (fun _ : ι ↦ TangentSpace I y) G :=
    fun y ↦ deriv (fun s ↦ A s y) t
  let V (i : ι) := extend E (u i)
  have hV (i : ι) : CMDiffAt 2 (T% (V i)) x := contMDiffAt_extend I E (u i)
  let (y : M) : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : ι ↦ TangentSpace I y) (Bundle.Trivial M G y)) :=
    inferInstanceAs (NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : ι ↦ E) G))
  let (y : M) : NormedSpace ℝ
      (ContinuousMultilinearMap ℝ (fun _ : ι ↦ TangentSpace I y) (Bundle.Trivial M G y)) :=
    inferInstanceAs (NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : ι ↦ E) G))
  have hS := (contMDiffAt_deriv_section_of_contMDiffAt (I := I) (W := A)
    (F := ContinuousMultilinearMap ℝ (fun _ : ι ↦ E) G)
    (V := fun y : M ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ TangentSpace I y)
      (Bundle.Trivial M G y)) (m := 1) (n := 2) (t := t) (x := x) hA
      (by norm_num)).mdifferentiableAt one_ne_zero
  have hnear := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
    (hA.of_le (by norm_num))
  have hslice : ∀ᶠ s in 𝓝 t, MDifferentiableAt I
      (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : ι ↦ E) G))
      (fun y ↦ TotalSpace.mk' (ContinuousMultilinearMap ℝ (fun _ : ι ↦ E) G)
        (E := fun z : M ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ TangentSpace I z)
          (Bundle.Trivial M G z)) y (A s y)) x :=
    ((continuous_id.prodMk continuous_const).continuousAt.eventually hnear).mono fun s hs ↦
      (hs.comp x (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt one_ne_zero
  have hv : ∀ i, ContMDiffAt (𝓘(ℝ).prod I) I.tangent 2
      (fun q : ℝ × M ↦ TotalSpace.mk' E q.2 (V i q.2)) (t, x) := fun i ↦
    (hV i).comp (t, x) contMDiffAt_snd
  have hEval := hA.continuousMultilinearMap_bundle_apply (F₂ := G)
    (E₂ := Bundle.Trivial M G) (b := Prod.snd) hv
  have hEval' : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ, G) 2
      (uncurry fun s y ↦ A s y (fun i ↦ V i y)) (t, x) := by
    simpa only [Function.uncurry_def, Trivial.fiberBundle_trivializationAt',
      Trivial.trivialization_apply] using (contMDiffAt_totalSpace_iff.mp hEval).2
  have hLeading := hasDerivAt_mvfderiv_apply (F := fun s y ↦ A s y (fun i ↦ V i y))
    (by rwa [minSmoothness_of_isRCLikeNormedField]) v
  have hEvalDeriv : (fun y ↦ deriv (fun s ↦ A s y (fun i ↦ V i y)) t) =ᶠ[𝓝 x]
      fun y ↦ S y (fun i ↦ V i y) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually hnear]
      with y hy
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : ι ↦ TangentSpace I y) G
      (fun i ↦ V i y)).hasFDerivAt.comp_hasDerivAt t
      (differentiableAt_section_parameter (I := I) (W := A) (t := t) (x := y) hy).hasDerivAt).deriv
  rw [hEvalDeriv.mvfderiv_eq] at hLeading
  have hTime : HasDerivAt (fun s ↦ A s x) (S x) t :=
    (differentiableAt_section_parameter (I := I) (W := A) (t := t) (x := x)
      (hA.of_le (by norm_num))).hasDerivAt
  have hCorrection (i : ι) : HasDerivAt
      (fun s ↦ A s x (update u i (cov s (V i) x v)))
      (S x (update u i (cov t (V i) x v)) + A t x (update u i (C x (u i) v))) t := by
    have hConn := hasDerivAt_covariantDerivative_apply_of_hasDerivAt_difference hC
      ((hV i).mdifferentiableAt (by norm_num)) v
    simp only [V, extend_apply_self] at hConn
    have hTime' : HasDerivAt (F := ContinuousMultilinearMap ℝ (fun _ : ι ↦ E) G)
        (fun s ↦ A s x) (S x) t := hTime
    exact hTime'.continuousMultilinearMap_update (E := E) hConn u i
  have hd := hLeading.sub (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hCorrection i)
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hslice] with s hs
    rw [(cov s).continuousMultilinearMap_apply_eq_extend (CovariantDerivative.trivial G) hs v u]
    simp only [CovariantDerivative.trivial_apply, Pi.sub_apply, V]
  · rw [(cov t).continuousMultilinearMap_apply_eq_extend (CovariantDerivative.trivial G) hS v u]
    simp only [CovariantDerivative.trivial_apply, Finset.sum_add_distrib]
    abel

end TauCeti.Manifold
