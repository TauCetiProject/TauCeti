/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Variation
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical

/-!
# Variation of gradient energy

Raising the differential by the inverse metric gives the gradient. Its squared
norm has a time derivative with a differential term and an inverse-metric term.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Lemma 9.33.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Function
open scoped ContDiff Manifold RealInnerProductSpace

namespace Bundle.ContMDiffRiemannianMetric

open TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The gradient for the Riemannian bundle installed by a metric is the inverse metric
applied to the differential. -/
theorem inverse_mvfderiv_eq_mgradient
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) (f : M → ℝ) (x : M) :
    (g.toNondegenerateMetric x).inverse (mvfderiv I f x) =
      let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
      mgradient I f x := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hi := g.toNondegenerateMetric.isStrong.isInvertible x
  apply hi.injective
  rw [hi.self_apply_inverse]
  ext v
  rw [g.toNondegenerateMetric_apply]
  exact (inner_mgradient (I := I) (f := f) (x := x) v).symm

/-- Squared gradient norm with the inner product supplied by the displayed metric. -/
def gradientNormSq
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) (f : M → ℝ) (x : M) :
    ℝ :=
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  ‖mgradient I f x‖ ^ 2

/-- The gradient energy is the squared norm in the metric's tangent inner product. -/
theorem gradientNormSq_def
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) (f : M → ℝ) (x : M) :
    g.gradientNormSq f x =
      (let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
       ‖mgradient I f x‖ ^ 2) :=
  (rfl)

/-- A `C^(n+1)` potential has `C^n` squared gradient norm in the installed metric. -/
theorem contMDiff_gradientNormSq {n : ℕ∞}
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ((n : ℕ∞ω) + 1) f) :
    ContMDiff I 𝓘(ℝ) n (g.gradientNormSq f) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsManifold I ((n : ℕ∞ω) + 1) M :=
    IsManifold.of_le (n := ∞) (by exact_mod_cast (le_top : n + 1 ≤ ⊤))
  let : IsContMDiffRiemannianBundle I n E (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast (le_top : n ≤ ⊤))
  have heq : g.gradientNormSq f = fun x ↦ ‖mgradient I f x‖ ^ 2 :=
    funext (g.gradientNormSq_def f)
  rw [heq]
  exact contMDiff_norm_sq_mgradient (n := n) hf

/-- Adding a constant to the potential preserves its squared gradient norm. -/
@[simp]
theorem gradientNormSq_add_const
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (f : M → ℝ) (c : ℝ) (x : M) :
    g.gradientNormSq (fun y ↦ f y + c) x = g.gradientNormSq f x := by
  simp only [gradientNormSq, mgradient_add_const]

/-- The squared gradient norm is the differential paired with its metric dual. -/
theorem gradientNormSq_eq_mvfderiv_inverse
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) (f : M → ℝ) (x : M) :
    g.gradientNormSq f x =
      mvfderiv I f x ((g.toNondegenerateMetric x).inverse (mvfderiv I f x)) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  rw [g.inverse_mvfderiv_eq_mgradient, gradientNormSq, ← real_inner_self_eq_norm_sq,
    inner_mgradient]

end Bundle.ContMDiffRiemannianMetric

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {f : ℝ → M → ℝ} {t : ℝ} {x : M}
  {h : E →L[ℝ] E →L[ℝ] ℝ}

/-- For a moving metric and scalar function, the squared gradient norm has derivative
`2 d(∂ₜ f)(∇f) - h(∇f, ∇f)`, where `h` is the metric velocity at the point. -/
theorem hasDerivAt_gradientNormSq
    (hg : ∀ u v, HasDerivAt (fun s ↦ (g s).inner x u v) (h u v) t)
    (hf : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 2 (uncurry f) (t, x)) :
    HasDerivAt (fun s ↦ (g s).gradientNormSq (f s) x)
      (let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
       2 * mvfderiv I (fun y ↦ deriv (fun s ↦ f s y) t) x (mgradient I (f t) x) -
         h (mgradient I (f t) x) (mgradient I (f t) x)) t := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
  let A (s : ℝ) : (E →L[ℝ] ℝ) →L[ℝ] E := ((g s).toNondegenerateMetric x).inverse
  let D (s : ℝ) : E →L[ℝ] ℝ := mvfderiv I (f s) x
  let D' : E →L[ℝ] ℝ := mvfderiv I (fun y ↦ deriv (fun s ↦ f s y) t) x
  let v : E := A t (D t)
  have hD : HasDerivAt D D' t :=
    TauCeti.hasDerivAt_clm_apply.mpr fun u ↦ by
      refine hasDerivAt_mvfderiv_apply ?_ u
      rwa [minSmoothness_of_isRCLikeNormedField]
  have hA : HasDerivAt A (-(A t ∘L (h ∘L A t))) t :=
    ContMDiffNondegenerateMetric.hasDerivAt_inverse
      (g := fun s ↦ (g s).toNondegenerateMetric) (fun u v ↦ by
        rw [show (fun s ↦ (g s).toNondegenerateMetric x u v) =
            (fun s ↦ (g s).inner x u v) from
          funext fun s ↦ (g s).toNondegenerateMetric_apply x u v]
        exact hg u v)
  have hpair (d e : E →L[ℝ] ℝ) : d (A t e) = e (A t d) :=
    (g t).toNondegenerateMetric.isStrong.apply_inverse_apply_comm x d e
  have hv : v = mgradient I (f t) x := (g t).inverse_mvfderiv_eq_mgradient _ _
  simp only [ContMDiffRiemannianMetric.gradientNormSq_eq_mvfderiv_inverse]
  refine (hD.clm_apply (hA.clm_apply hD)).congr_deriv ?_
  rw [← hv]
  -- Read the product rule on the model-space covectors before simplifying compositions.
  change D' v + (D t) ((-(A t ∘L (h ∘L A t))) (D t) + A t D') = 2 * D' v - h v v
  simp only [map_add, ContinuousLinearMap.comp_apply, map_neg, neg_apply]
  rw [hpair (D t) (h v), hpair (D t) D']
  ring

end TauCeti.Manifold
