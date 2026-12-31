/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Jacobian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Relative.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Orientation
import TauCeti.Geometry.Manifold.MFDeriv.Norm.WithMetric
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Relative.VolumeForm

/-!
# Differentials under a change of metrics

Let `f : M → N` be a map between oriented manifolds of dimension `n`, let `Df` be a family of linear
maps `T_xM → T_{f x}N`, and let `g`, `g'` be metrics on `M` and `h`, `h'` metrics on `N`. The map
`f` read between the copies of `M` and `N` carrying `g` and `h` has the family

    x ↦ d(toWithMetric h) ∘ Df x ∘ d(ofWithMetric),

whose differentials of `ofWithMetric` and `toWithMetric h` are the identities of the model spaces.
Let `J` and `J'` be its Jacobians for `(g, h)` and for `(g', h')`. Then

    J' = (ρ_N / ρ_M) J,

where `ρ_M` at `x` and `ρ_N` at `f x` are the relative volume densities, `vol_{g'} = ρ_M vol_g` and
`vol_{h'} = ρ_N vol_h` (`TauCeti.orientedJacobianAlong_withMetric`).

The Jacobian of the identity from the copy of `M` carrying `g` to the copy carrying `g'` is `ρ_M`
(`TauCeti.orientedJacobianAlong_diffeomorphWithMetric`).

If `g' = a² g` on `T_xM` and `h' = b² h` on `T_{f x}N` for `a, b > 0`, then the operator norm is
multiplied by `b / a` (`TauCeti.norm_toWithMetric_comp_ofWithMetric_eq_div_mul`) and the Jacobian by
`(b / a)ⁿ` (`TauCeti.orientedJacobianAlong_withMetric_of_inner_eq_sq_smul`). With `a = e^{u x}` and
`b = e^{w (f x)}` these are the factors `e^{w (f x) - u x}` and `e^{n (w (f x) - u x)}` of a
conformal change `g' = e^{2u} g`, `h' = e^{2w} h`.
-/

public section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

open WithMetric Bundle.ContMDiffRiemannianMetric

variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  {n : ℕ} {k k' l l' : ℕ∞ω}
  (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
  (g' : ContMDiffRiemannianMetric I k' E (fun x : M ↦ TangentSpace I x))
  (h : ContMDiffRiemannianMetric J l F (fun y : N ↦ TangentSpace J y))
  (h' : ContMDiffRiemannianMetric J l' F (fun y : N ↦ TangentSpace J y))
  (oM : Manifold.Orientation I M (Fin n)) (oN : Manifold.Orientation J N (Fin n))
  {f : M → N} {Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)}

/-- The volume form of the copy of `M` carrying `g` is the volume form of `g` on `M`, evaluated on
the corresponding tangent vectors. -/
theorem riemannianVolumeForm_withMetric_apply (x : WithMetric g) (v : Fin n → TangentSpace I x) :
    riemannianVolumeForm (oM.withMetric g) x v =
      letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      riemannianVolumeForm oM x.ofWithMetric fun i ↦ mfderiv I I ofWithMetric x (v i) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  rw [← mpullback_riemannianVolumeForm_apply_of_isOrientationPreservingAt
    (oM.isOrientationPreservingAt_ofWithMetric g x) fun v w ↦ ?_, mpullback_apply]
  rw [g.inner_eq]
  exact (inner_def x v w).symm

/-- The volume form of the copy of `M` carrying `g'` is the relative volume density times that of
the copy carrying `g`, evaluated on the vectors corresponding to the same tangent vectors of `M`. -/
theorem riemannianVolumeForm_withMetric_mfderiv_toWithMetric (x : M)
    (v : Fin n → TangentSpace I x) :
    riemannianVolumeForm (oM.withMetric g') (toWithMetric g' x)
        (fun i ↦ mfderiv I I (toWithMetric g') x (v i)) =
      relativeVolumeDensity g g' x * riemannianVolumeForm (oM.withMetric g) (toWithMetric g x)
        fun i ↦ mfderiv I I (toWithMetric g) x (v i) := by
  have hv {k₀ : ℕ∞ω} (g₀ : ContMDiffRiemannianMetric I k₀ E (fun x : M ↦ TangentSpace I x)) :
      (fun i ↦ mfderiv I I ofWithMetric (toWithMetric g₀ x)
        (mfderiv I I (toWithMetric g₀) x (v i))) = v :=
    funext fun i ↦ mfderiv_ofWithMetric_mfderiv_toWithMetric x (v i)
  rw [riemannianVolumeForm_withMetric_apply, riemannianVolumeForm_withMetric_apply, hv, hv]
  exact riemannianVolumeForm_apply_eq_relativeVolumeDensity_mul g g' oM x v

/-- The Jacobian of the identity from the copy of `M` carrying `g` to the copy carrying `g'` is the
volume density of `g'` relative to `g`. -/
theorem orientedJacobianAlong_diffeomorphWithMetric (x : WithMetric g) :
    orientedJacobianAlong (oM.withMetric g) (oM.withMetric g') (diffeomorphWithMetric g g' 1)
        (fun x ↦ mfderiv I I (diffeomorphWithMetric g g' 1) x) x =
      relativeVolumeDensity g g' x.ofWithMetric := by
  let b : Module.Basis (Fin n) ℝ (TangentSpace I x) :=
    Module.finBasisOfFinrankEq ℝ _ ((oM.withMetric g).fact_finrank_tangentSpace x).out
  refine (eq_orientedJacobianAlong_of_riemannianVolumeForm_comp_eq b.linearIndependent ?_).symm
  have hv : (fun i ↦ mfderiv I I (toWithMetric g') x.ofWithMetric (mfderiv I I ofWithMetric x
      (b i))) = mfderiv I I (diffeomorphWithMetric g g' 1) x ∘ b := by
    rw [mfderiv_diffeomorphWithMetric]
    exact funext fun i ↦ (mfderiv_toWithMetric_apply _ _).trans (mfderiv_ofWithMetric_apply _ _)
  have h := riemannianVolumeForm_withMetric_mfderiv_toWithMetric g g' oM x.ofWithMetric
    fun i ↦ mfderiv I I ofWithMetric x (b i)
  rw [hv] at h
  refine (congrArg (fun y ↦ riemannianVolumeForm (oM.withMetric g') y _)
    (diffeomorphWithMetric_apply g' 1 x)).trans (h.trans (congrArg _ (congrArg _ ?_)))
  exact funext fun i ↦ mfderiv_toWithMetric_mfderiv_ofWithMetric x (b i)

/-- **Change of metrics for the Jacobian.** The Jacobian of `Df` for the metrics `g'` and `h'` is
`ρ_N / ρ_M` times its Jacobian for `g` and `h`, where `ρ_M` is the volume density of `g'` relative
to `g` at `x` and `ρ_N` that of `h'` relative to `h` at `f x`. -/
theorem orientedJacobianAlong_withMetric (x : M) :
    orientedJacobianAlong (oM.withMetric g') (oN.withMetric h')
        (toWithMetric h' ∘ f ∘ (ofWithMetric : WithMetric g' → M))
        (fun x ↦ (mfderiv J J (toWithMetric h') (f x.ofWithMetric)).comp
          ((Df x.ofWithMetric).comp (mfderiv I I ofWithMetric x))) (toWithMetric g' x) =
      relativeVolumeDensity h h' (f x) / relativeVolumeDensity g g' x *
        orientedJacobianAlong (oM.withMetric g) (oN.withMetric h)
          (toWithMetric h ∘ f ∘ (ofWithMetric : WithMetric g → M))
          (fun x ↦ (mfderiv J J (toWithMetric h) (f x.ofWithMetric)).comp
            ((Df x.ofWithMetric).comp (mfderiv I I ofWithMetric x))) (toWithMetric g x) := by
  let b : Module.Basis (Fin n) ℝ (TangentSpace I x) :=
    Module.finBasisOfFinrankEq ℝ _ (oM.fact_finrank_tangentSpace x).out
  -- The basis `b` read in the copy of `M` carrying a metric is still linearly independent.
  have hli : LinearIndependent ℝ fun i ↦ mfderiv I I (toWithMetric g') x (b i) :=
    .of_comp (mfderiv I I ofWithMetric (toWithMetric g' x)).toLinearMap (by
      convert b.linearIndependent using 1
      exact funext fun i ↦ mfderiv_ofWithMetric_mfderiv_toWithMetric x (b i))
  have hcomp {k₀ l₀ : ℕ∞ω} (g₀ : ContMDiffRiemannianMetric I k₀ E (fun x : M ↦ TangentSpace I x))
      (h₀ : ContMDiffRiemannianMetric J l₀ F (fun y : N ↦ TangentSpace J y)) :
      ((mfderiv J J (toWithMetric h₀) (f x)).comp
        ((Df x).comp (mfderiv I I ofWithMetric (toWithMetric g₀ x)))) ∘
          (fun i ↦ mfderiv I I (toWithMetric g₀) x (b i)) =
        fun i ↦ mfderiv J J (toWithMetric h₀) (f x) (Df x (b i)) :=
    funext fun i ↦ congrArg (fun v ↦ mfderiv J J (toWithMetric h₀) (f x) (Df x v))
      (mfderiv_ofWithMetric_mfderiv_toWithMetric x (b i))
  refine (eq_orientedJacobianAlong_of_riemannianVolumeForm_comp_eq hli ?_).symm
  have hJ := riemannianVolumeForm_comp_eq_orientedJacobianAlong_mul (oM := oM.withMetric g)
    (oN := oN.withMetric h) (f := toWithMetric h ∘ f ∘ (ofWithMetric : WithMetric g → M))
    (Df := fun x ↦ (mfderiv J J (toWithMetric h) (f x.ofWithMetric)).comp
      ((Df x.ofWithMetric).comp (mfderiv I I ofWithMetric x))) (toWithMetric g x)
    fun i ↦ mfderiv I I (toWithMetric g) x (b i)
  have hN := riemannianVolumeForm_withMetric_mfderiv_toWithMetric h h' oN (f x) fun i ↦ Df x (b i)
  have hM := riemannianVolumeForm_withMetric_mfderiv_toWithMetric g g' oM x b
  have hρ := (relativeVolumeDensity_pos g g' x).ne'
  refine (congrArg _ (hcomp g' h')).trans (hN.trans ?_)
  rw [hM, ← hcomp g h]
  refine (congrArg _ hJ).trans ?_
  field_simp

/-- If `g' = a² g` on `T_xM` and `h' = b² h` on `T_{f x}N`, then the Jacobian of `Df` for the
metrics `g'` and `h'` is `(b / a)ⁿ` times its Jacobian for `g` and `h`. -/
theorem orientedJacobianAlong_withMetric_of_inner_eq_sq_smul {x : M} {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hg : g'.inner x = a ^ 2 • g.inner x)
    (hh : h'.inner (f x) = b ^ 2 • h.inner (f x)) :
    orientedJacobianAlong (oM.withMetric g') (oN.withMetric h')
        (toWithMetric h' ∘ f ∘ (ofWithMetric : WithMetric g' → M))
        (fun x ↦ (mfderiv J J (toWithMetric h') (f x.ofWithMetric)).comp
          ((Df x.ofWithMetric).comp (mfderiv I I ofWithMetric x))) (toWithMetric g' x) =
      (b / a) ^ n * orientedJacobianAlong (oM.withMetric g) (oN.withMetric h)
          (toWithMetric h ∘ f ∘ (ofWithMetric : WithMetric g → M))
          (fun x ↦ (mfderiv J J (toWithMetric h) (f x.ofWithMetric)).comp
            ((Df x.ofWithMetric).comp (mfderiv I I ofWithMetric x))) (toWithMetric g x) := by
  have hE : Module.finrank ℝ E = n := (oM.fact_finrank_tangentSpace x).out
  have hF : Module.finrank ℝ F = n := (oN.fact_finrank_tangentSpace (f x)).out
  rw [orientedJacobianAlong_withMetric g g' h h',
    relativeVolumeDensity_eq_pow_of_inner_eq_sq_smul g g' ha hg,
    relativeVolumeDensity_eq_pow_of_inner_eq_sq_smul h h' hb hh, hE, hF, div_pow]

/-- If `g' = a² g` on `T_xM` and `h' = b² h` on `T_{f x}N`, then the operator norm of `Df` for the
metrics `g'` and `h'` is `b / a` times its operator norm for `g` and `h`. -/
theorem norm_toWithMetric_comp_ofWithMetric_eq_div_mul {x : M} {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hg : g'.inner x = a ^ 2 • g.inner x)
    (hh : h'.inner (f x) = b ^ 2 • h.inner (f x)) :
    ‖(mfderiv J J (toWithMetric h') (f x)).comp
        ((Df x).comp (mfderiv I I ofWithMetric (toWithMetric g' x)))‖ =
      b / a * ‖(mfderiv J J (toWithMetric h) (f x)).comp
        ((Df x).comp (mfderiv I I ofWithMetric (toWithMetric g x)))‖ := by
  lift a to NNReal using ha.le
  lift b to NNReal using hb.le
  have hg₁ (v : TangentSpace I x) : g'.inner x v v = (a : ℝ) ^ 2 * g.inner x v v := by simp [hg]
  have hh₁ (w : TangentSpace J (f x)) : h'.inner (f x) w w = (b : ℝ) ^ 2 * h.inner (f x) w w := by
    simp [hh]
  have h₁ := norm_toWithMetric_comp_ofWithMetric_le (Df := Df) g g' h h' (a := a⁻¹) (b := b)
    (fun v ↦ by rw [hg₁]; push_cast; field_simp; rfl) fun w ↦ (hh₁ w).le
  have h₂ := norm_toWithMetric_comp_ofWithMetric_le (Df := Df) g' g h' h (a := a) (b := b⁻¹)
    (fun v ↦ (hg₁ v).le) fun w ↦ by rw [hh₁]; push_cast; field_simp; rfl
  refine le_antisymm (h₁.trans_eq (by push_cast; ring)) ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ ha, ← le_div_iff₀' hb]
  refine h₂.trans_eq ?_
  push_cast
  ring

end TauCeti
