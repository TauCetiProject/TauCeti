/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Parametric
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap

/-!
# Variation of scalar Hessians

The time derivative of the Hessian is the Hessian of the time derivative of the
function, corrected by the differential paired with the connection variation.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Lemma 9.33.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {f : ℝ → M → ℝ} {t : ℝ} {x : M}

variable [FiniteDimensional ℝ E]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {cov : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {C : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y}

/-- The derivative of the scalar Hessian evaluated on fixed tangent vectors is
`Hess(∂ₜ f)(u,v) - df(Γ'(u,v))`, where `Γ'` is the variation of the Levi-Civita
connection. In the difference tensor the section argument precedes the direction. -/
theorem hasDerivAt_hessian_apply_of_hasDerivAt_difference
    (hcov : ∀ᶠ s in 𝓝 t, (g s).toNondegenerateMetric.IsLeviCivitaConnection (cov s))
    (hC : HasDerivAt (F := E →L[ℝ] E →L[ℝ] E)
      (fun s ↦ (cov s).difference (cov t) x) (C x) t)
    (hf : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry f) (t, x))
    (u v : TangentSpace I x) :
    HasDerivAt
      (fun s ↦
        let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g s).toRiemannianMetric⟩
        hessian I (f s) x u v)
      (let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
       hessian I (fun y ↦ deriv (fun s ↦ f s y) t) x u v -
         mvfderiv I (f t) x (C x v u)) t := by
  let W := FiberBundle.extend E v
  have hW : ContMDiffAt I I.tangent 2 (T% W) x := FiberBundle.contMDiffAt_extend I E v
  have hWv : W x = v := FiberBundle.extend_apply_self E v
  have hW' : MDiffAt (T% W) x := hW.mdifferentiableAt (by simp)
  have hfirst := hasDerivAt_mvfderiv_mvfderiv_family_apply hf hW u
  let V (s : ℝ) : E := cov s W x u
  let D (s : ℝ) : E →L[ℝ] ℝ := mvfderiv I (f s) x
  let D' : E →L[ℝ] ℝ := mvfderiv I (fun y ↦ deriv (fun s ↦ f s y) t) x
  have hconn : HasDerivAt V (C x v u : E) t := by
    simpa only [hWv] using hasDerivAt_covariantDerivative_apply_of_hasDerivAt_difference hC hW' u
  have hD : HasDerivAt D D' t :=
    (TauCeti.hasDerivAt_clm_apply (F := E)).mpr fun w ↦ hasDerivAt_mvfderiv_apply
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact hf.of_le (by norm_num)) w
  have hexpand (s : ℝ) (hs : (g s).toNondegenerateMetric.IsLeviCivitaConnection (cov s))
      {a : M → ℝ} (ha : ContMDiffAt I 𝓘(ℝ) 2 a x) :
      let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g s).toRiemannianMetric⟩
      hessian I a x u v =
        mvfderiv I (fun y ↦ mvfderiv I a y (W y)) x u - mvfderiv I a x (cov s W x u) := by
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g s).toRiemannianMetric⟩
    have hLC := ((g s).toNondegenerateMetric.isLeviCivitaConnection_iff_of_apply_eq_inner
      (fun y a b ↦ (g s).toNondegenerateMetric_apply y a b)).mpr
      (isLeviCivitaConnection_leviCivitaConnection I)
    rw [hs.uniqueness hLC hW' u, ← hWv]
    exact hessian_apply_eq_mvfderiv_sub x ha (fun _ ↦ u) W hW'
  refine ((hfirst.sub (hD.clm_apply hconn)).congr_deriv ?_).congr_of_eventuallyEq ?_
  · dsimp only
    rw [hexpand t hcov.self_of_nhds (contMDiffAt_deriv_of_contMDiffAt_uncurry hf (by norm_num))]
    simp only [sub_add_eq_sub_sub, D, D', V]
    -- Both terms evaluate the same differential on the tangent fibre, whose carrier is `E`.
    rfl
  · have hnear := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp
      (hf.of_le (show (2 : ℕ∞ω) ≤ 3 by norm_num))
    filter_upwards [hcov, (continuous_id.prodMk continuous_const).continuousAt.eventually hnear]
      with s hs hfs
    exact hexpand s hs (hfs.comp x (contMDiffAt_const.prodMk contMDiffAt_id))

end TauCeti.Manifold
