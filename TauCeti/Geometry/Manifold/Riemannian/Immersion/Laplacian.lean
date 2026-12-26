/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Giada Franz, The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Euclidean
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# The Laplacian of an isometric immersion into a Euclidean space

Let `f : M → F` be a `C²` map from a Riemannian manifold `M` of dimension `m` into a
finite-dimensional real inner product space `F` with its flat metric, whose differential preserves
inner products, `⟪v, w⟫ = ⟪df v, df w⟫`. For a vector `e ∈ F`, the coordinate function
`⟪f, e⟫ : M → ℝ` has Hessian `⟪B(v, w), e⟫`, with `B` the second fundamental form of `f`
(`TauCeti.hessian_inner_eq_inner_immersionSecondFundamentalFormAt`). Taking traces,

`Δ ⟪f, e⟫ = m ⟪H, e⟫`

for the mean curvature vector `H = (tr B) / m`
(`TauCeti.laplaceBeltrami_inner_eq_finrank_mul_inner_immersionMeanCurvatureVector`), with Tau
Ceti's sign convention `Δ = div grad`. With the positive (geometers') Laplacian
`Δ⁺ = -div grad` this is `Δ⁺ f = -m H`, read componentwise. Hence
`f` is minimal at a point exactly when every coordinate function `⟪f, e⟫` has vanishing Laplacian
there (`TauCeti.immersionMeanCurvatureVector_eq_zero_iff_laplaceBeltrami_inner_eq_zero`), and
`f` is minimal everywhere exactly when all its coordinate functions are harmonic
(`TauCeti.forall_immersionMeanCurvatureVector_eq_zero_iff_forall_laplaceBeltrami_inner_eq_zero`).

The Hessian identity rests on the flat-ambient form of the Gauss formula: the ambient derivative
`D_v (df W)` of the `F`-valued map `df W` splits into its tangential part `df (∇_v W)`, by
`CovariantDerivative.IsLeviCivitaConnection.inner_apply_eq_inner_mvfderiv`, and its normal
part `B(v, w)`, by `TauCeti.immersionSecondFundamentalForm_model_space`
(`TauCeti.immersionSecondFundamentalFormAt_model_space_eq_sub`).

For positive dimension, a prescribed mean curvature vector `V` is characterized by
`Δ ⟪f, e⟫ = m ⟪V, e⟫` for every ambient vector `e`, both pointwise and for a field `V`.
The pointwise criteria require metric preservation only near the evaluation point. In particular,
the mean curvature equation `H = -c f` is equivalent to
`Δ ⟪f, e⟫ = -(m c) ⟪f, e⟫` for every constant ambient vector `e`, both pointwise and globally.
In Takahashi's theorem the round-sphere coefficient is `c = 1 / r²` for a sphere of radius `r`
centered at the origin.

The prescribed mean curvature criteria are adapted from Giada Franz's
[formalization in ColdingMinicozziTheory][source].

[source]: https://github.com/riccardobrasca/ColdingMinicozziTheory/blob/0895ff4e70ad4a59bc671ad8a4c1f46634e395e0/ForTauCeti/Geometry/Manifold/Riemannian/Immersion/Sphere/Takahashi.lean

The squared-norm formula is adapted from [Giada Franz’s formalization][convex-hull].

[convex-hull]: https://github.com/riccardobrasca/ColdingMinicozziTheory/blob/ecd310dd9297efd7c5ee2a7ef06d60d3bbdaeda7/ForTauCeti/Geometry/Manifold/Riemannian/Immersion/ConvexHull/Basic.lean

The squared-norm Laplacian is `Δ ‖f‖² = 2m (1 + ⟪f, H⟫)`, hence `2m` at minimal points,
in `ContMDiffAt.laplaceBeltrami_norm_sq_eq_mul_one_add_inner_immersionMeanCurvatureVector` and
`ContMDiffAt.laplaceBeltrami_norm_sq_eq_of_immersionMeanCurvatureVector_eq_zero`. It is positive
there when `m > 0`, by
`ContMDiffAt.laplaceBeltrami_norm_sq_pos_of_immersionMeanCurvatureVector_eq_zero`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 8
  (the Gauss formula, the second fundamental form and the mean curvature vector).
* T. Takahashi, *Minimal immersions of Riemannian manifolds*, J. Math. Soc. Japan 18 (1966),
  380–385, Theorem 3.
-/

public section

noncomputable section

open Bundle Manifold Module
open scoped InnerProductSpace Manifold ContDiff Topology

namespace TauCeti

open TauCeti.Manifold CovariantDerivative

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {f : M → F}

/-- **The Hessian of a coordinate function of an isometric immersion into a Euclidean space** is
the second fundamental form in that direction: `Hess ⟪f, e⟫ (v, w) = ⟪B(v, w), e⟫`. -/
theorem hessian_inner_eq_inner_immersionSecondFundamentalFormAt {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x)
    (hg : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace I y,
      ⟪v, w⟫_ℝ = ⟪mvfderiv I f y v, mvfderiv I f y w⟫_ℝ)
    (e : F) (v w : TangentSpace I x) :
    hessian I (fun y ↦ ⟪f y, e⟫_ℝ) x v w =
      ⟪immersionSecondFundamentalFormAt (leviCivitaConnection 𝓘(ℝ, F) F) f x v w, e⟫_ℝ := by
  have hφ : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ ⟪f y, e⟫_ℝ) x := by
    have := ContMDiffAt.comp x
      ((contDiff_id.inner ℝ (contDiff_const (c := e))).contMDiff.contMDiffAt) hf
    simpa [Function.comp_def] using this
  set V : Π y : M, TangentSpace I y := FiberBundle.extend E v
  set W : Π y : M, TangentSpace I y := FiberBundle.extend E w
  have hV : MDiffAt (T% V) x := FiberBundle.mdifferentiableAt_extend I E v
  have hW : MDiffAt (T% W) x := FiberBundle.mdifferentiableAt_extend I E w
  have hVx : V x = v := FiberBundle.extend_apply_self _ v
  have hWx : W x = w := FiberBundle.extend_apply_self _ w
  have hH := hessian_apply_eq_mvfderiv_sub x hφ V W hW
  -- `f` is `C²` near `x`, so `d⟪f, e⟫ = ⟪df, e⟫` near `x`.
  have hfun : (fun y ↦ mvfderiv I (fun y ↦ ⟪f y, e⟫_ℝ) y (W y)) =ᶠ[𝓝 x]
      fun y ↦ ⟪mvfderiv I f y (W y), e⟫_ℝ :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hf).mono fun y hy ↦
      mvfderiv_inner_const_apply (hy.mdifferentiableAt two_ne_zero) e (W y)
  rw [hfun.mvfderiv_eq, mvfderiv_inner_const_apply (mdifferentiableAt_mvfderiv_apply hf le_rfl hW),
    mvfderiv_inner_const_apply (hf.mdifferentiableAt two_ne_zero), ← inner_sub_left, hVx,
    hWx] at hH
  have hB := immersionSecondFundamentalFormAt_model_space_eq_sub hf hg hV hW
  rw [hVx, hWx] at hB
  rw [hH]
  exact congrArg (fun z ↦ ⟪z, e⟫_ℝ) hB.symm

/-- **`Δ⁺ f = -m H` for an isometric immersion into a Euclidean space**, componentwise: for every
`e`, the Laplacian `Δ = div grad` of the coordinate function `⟪f, e⟫` is `m ⟪H, e⟫`, with
`m = dim M` and `H` the mean curvature vector. -/
theorem laplaceBeltrami_inner_eq_finrank_mul_inner_immersionMeanCurvatureVector {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x)
    (hg : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace I y,
      ⟪v, w⟫_ℝ = ⟪mvfderiv I f y v, mvfderiv I f y w⟫_ℝ)
    (e : F) :
    laplaceBeltrami I (fun y ↦ ⟪f y, e⟫_ℝ) x =
      finrank ℝ E * ⟪immersionMeanCurvatureVector (I := I)
        (leviCivitaConnection 𝓘(ℝ, F) F) f x, e⟫_ℝ := by
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  set B := immersionSecondFundamentalFormAt (I := I) (leviCivitaConnection 𝓘(ℝ, F) F) f x
  have hsum : laplaceBeltrami I (fun y ↦ ⟪f y, e⟫_ℝ) x = ⟪∑ i, B (b i) (b i), e⟫_ℝ :=
    calc laplaceBeltrami I (fun y ↦ ⟪f y, e⟫_ℝ) x
        = ∑ i, hessian I (fun y ↦ ⟪f y, e⟫_ℝ) x (b i) (b i) :=
          laplaceBeltrami_eq_sum_hessian I _ x b
      _ = ∑ i, ⟪B (b i) (b i), e⟫_ℝ := Finset.sum_congr rfl fun i _ ↦
          hessian_inner_eq_inner_immersionSecondFundamentalFormAt hf hg e _ _
      _ = ⟪∑ i, B (b i) (b i), e⟫_ℝ := (sum_inner _ _ _).symm
  have hH : ⟪immersionMeanCurvatureVector (I := I) (leviCivitaConnection 𝓘(ℝ, F) F) f x, e⟫_ℝ =
      (finrank ℝ E : ℝ)⁻¹ * ⟪∑ i, B (b i) (b i), e⟫_ℝ :=
    (congrArg (fun z ↦ ⟪z, e⟫_ℝ) (immersionMeanCurvatureVector_eq_sum b)).trans
      (real_inner_smul_left _ _ _)
  rw [hsum, hH]
  rcases eq_or_ne (finrank ℝ E) 0 with h0 | h0
  · -- In dimension zero every tangent vector vanishes (`TangentSpace I x` is `E`), and both
    -- sides are `0`.
    have : Subsingleton (TangentSpace I x) := (Module.finrank_zero_iff.1 h0 : Subsingleton E)
    have hB : ∑ i, B (b i) (b i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [Subsingleton.elim (b i) 0]
    -- The zero of `TangentSpace 𝓘(ℝ, F) (f x)` is the zero of `F`.
    rw [hB, h0, Nat.cast_zero, zero_mul]
    exact inner_zero_left _
  · exact (mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 h0) _).symm

/-- An isometric immersion of positive dimension `m` into a Euclidean space has prescribed
mean curvature vector `V` at `x` iff each coordinate Laplacian is `m ⟪V, e⟫` at `x`.
Metric preservation is required only near `x`. -/
theorem immersionMeanCurvatureVector_eq_iff_laplaceBeltrami_inner_eq {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x)
    (hg : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace I y,
      ⟪v, w⟫_ℝ = ⟪mvfderiv I f y v, mvfderiv I f y w⟫_ℝ)
    (hm : finrank ℝ E ≠ 0) (V : F) :
    (immersionMeanCurvatureVector (I := I) (leviCivitaConnection 𝓘(ℝ, F) F) f x : F) = V ↔
      ∀ e : F, laplaceBeltrami I (fun y ↦ ⟪f y, e⟫_ℝ) x = finrank ℝ E * ⟪V, e⟫_ℝ := by
  -- Identify the model tangent space of the Euclidean target with the ambient space `F`.
  set Hf : F := immersionMeanCurvatureVector (I := I) (leviCivitaConnection 𝓘(ℝ, F) F) f x
  have hcoord (e : F) : laplaceBeltrami I (fun y ↦ ⟪f y, e⟫_ℝ) x =
      finrank ℝ E * ⟪Hf, e⟫_ℝ :=
    laplaceBeltrami_inner_eq_finrank_mul_inner_immersionMeanCurvatureVector hf hg e
  simp_rw [hcoord]
  constructor
  · intro h e
    rw [h]
  · intro h
    exact ext_inner_right (E := F) ℝ fun e ↦
      mul_left_cancel₀ (Nat.cast_ne_zero.2 hm : (finrank ℝ E : ℝ) ≠ 0) (h e)

/-- An isometric immersion of positive dimension `m` into a Euclidean space has prescribed
mean curvature field `V` iff each coordinate Laplacian is `m ⟪V, e⟫` everywhere. -/
theorem forall_immersionMeanCurvatureVector_eq_iff_forall_laplaceBeltrami_inner_eq
    (hf : ContMDiff I 𝓘(ℝ, F) 2 f)
    (hg : ∀ y (v w : TangentSpace I y), ⟪v, w⟫_ℝ = ⟪mvfderiv I f y v, mvfderiv I f y w⟫_ℝ)
    (hm : finrank ℝ E ≠ 0) (V : M → F) :
    (∀ x, (immersionMeanCurvatureVector (I := I) (leviCivitaConnection 𝓘(ℝ, F) F) f x : F) = V x) ↔
      ∀ (e : F) (x : M), laplaceBeltrami I (fun y ↦ ⟪f y, e⟫_ℝ) x =
        finrank ℝ E * ⟪V x, e⟫_ℝ := by
  simp_rw [immersionMeanCurvatureVector_eq_iff_laplaceBeltrami_inner_eq
    (hf _) (Filter.Eventually.of_forall hg) hm]
  exact forall_comm

/-- **Minimality in coordinates.** An isometric immersion into a Euclidean space has vanishing
mean curvature vector at `x` iff every coordinate function `⟪f, e⟫` has vanishing Laplacian
at `x`. -/
theorem immersionMeanCurvatureVector_eq_zero_iff_laplaceBeltrami_inner_eq_zero {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x)
    (hg : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace I y,
      ⟪v, w⟫_ℝ = ⟪mvfderiv I f y v, mvfderiv I f y w⟫_ℝ) :
    immersionMeanCurvatureVector (I := I) (leviCivitaConnection 𝓘(ℝ, F) F) f x = 0 ↔
      ∀ e : F, laplaceBeltrami I (fun y ↦ ⟪f y, e⟫_ℝ) x = 0 := by
  rcases eq_or_ne (finrank ℝ E) 0 with h0 | hm
  · -- In dimension zero both sides hold.
    refine iff_of_true ?_ fun e ↦ ?_
    · rw [immersionMeanCurvatureVector_eq_sum (stdOrthonormalBasis ℝ (TangentSpace I x)), h0,
        Nat.cast_zero, inv_zero, zero_smul]
    · rw [laplaceBeltrami_inner_eq_finrank_mul_inner_immersionMeanCurvatureVector hf hg, h0,
        Nat.cast_zero, zero_mul]
  have h := immersionMeanCurvatureVector_eq_iff_laplaceBeltrami_inner_eq hf hg hm (0 : F)
  simp only [inner_zero_left, mul_zero] at h
  -- The zero of `TangentSpace 𝓘(ℝ, F) (f x)` is the zero of `F`.
  exact h

/-- **Minimal immersions are those with harmonic coordinate functions.** An isometric immersion
into a Euclidean space is minimal everywhere iff all its coordinate functions `⟪f, e⟫` are
harmonic. -/
theorem forall_immersionMeanCurvatureVector_eq_zero_iff_forall_laplaceBeltrami_inner_eq_zero
    (hf : ContMDiff I 𝓘(ℝ, F) 2 f)
    (hg : ∀ y (v w : TangentSpace I y), ⟪v, w⟫_ℝ = ⟪mvfderiv I f y v, mvfderiv I f y w⟫_ℝ) :
    (∀ x, immersionMeanCurvatureVector (I := I) (leviCivitaConnection 𝓘(ℝ, F) F) f x = 0) ↔
      ∀ e : F, laplaceBeltrami I (fun y ↦ ⟪f y, e⟫_ℝ) = 0 := by
  simp_rw [immersionMeanCurvatureVector_eq_zero_iff_laplaceBeltrami_inner_eq_zero
    (hf _) (Filter.Eventually.of_forall hg),
    funext_iff, Pi.zero_apply]
  exact forall_comm

/-- An isometric immersion of positive dimension `m` into a Euclidean space satisfies
`H x = -c • f x` iff every linear coordinate of `f` satisfies
`Δ ⟪f, e⟫ x = -(m c) ⟪f x, e⟫` at `x`. -/
theorem immersionMeanCurvatureVector_eq_neg_smul_iff_laplaceBeltrami_inner_eq_neg_mul {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x)
    (hg : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace I y,
      ⟪v, w⟫_ℝ = ⟪mvfderiv I f y v, mvfderiv I f y w⟫_ℝ)
    (hm : finrank ℝ E ≠ 0) (c : ℝ) :
    (immersionMeanCurvatureVector (I := I) (leviCivitaConnection 𝓘(ℝ, F) F) f x : F) =
      -c • f x ↔
      ∀ e : F, laplaceBeltrami I (fun y ↦ ⟪f y, e⟫_ℝ) x =
        -((finrank ℝ E : ℝ) * c) * ⟪f x, e⟫_ℝ := by
  simpa only [real_inner_smul_left, mul_neg, neg_mul, mul_assoc] using
    immersionMeanCurvatureVector_eq_iff_laplaceBeltrami_inner_eq hf hg hm (-c • f x)

/-- An isometric immersion of positive dimension `m` into a Euclidean space satisfies
`H = -c f` everywhere iff every linear coordinate of `f` satisfies
`Δ ⟪f, e⟫ = -(m c) ⟪f, e⟫` everywhere. -/
theorem forall_immersionMeanCurvatureVector_eq_neg_smul_iff_forall_laplaceBeltrami_inner_eq_neg_mul
    (hf : ContMDiff I 𝓘(ℝ, F) 2 f)
    (hg : ∀ y (v w : TangentSpace I y), ⟪v, w⟫_ℝ = ⟪mvfderiv I f y v, mvfderiv I f y w⟫_ℝ)
    (hm : finrank ℝ E ≠ 0) (c : ℝ) :
    (∀ x, (immersionMeanCurvatureVector (I := I) (leviCivitaConnection 𝓘(ℝ, F) F) f x : F) =
      -c • f x) ↔
      ∀ (e : F) (x : M), laplaceBeltrami I (fun y ↦ ⟪f y, e⟫_ℝ) x =
        -((finrank ℝ E : ℝ) * c) * ⟪f x, e⟫_ℝ := by
  simpa only [real_inner_smul_left, mul_neg, neg_mul, mul_assoc] using
    forall_immersionMeanCurvatureVector_eq_iff_forall_laplaceBeltrami_inner_eq
      hf hg hm (fun x ↦ -c • f x)

/-- The Laplacian of the square of a linear coordinate `⟪f, e⟫` of an isometric immersion into a
Euclidean space. -/
private theorem laplaceBeltrami_inner_sq {x : M} (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x)
    (hg : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace I y,
      ⟪v, w⟫_ℝ = ⟪mvfderiv I f y v, mvfderiv I f y w⟫_ℝ) (e : F) :
    laplaceBeltrami I (fun y ↦ ⟪f y, e⟫_ℝ ^ 2) x =
      2 * ∑ i, ⟪mvfderiv I f x (stdOrthonormalBasis ℝ (TangentSpace I x) i), e⟫_ℝ ^ 2 +
        2 * finrank ℝ E * (⟪f x, e⟫_ℝ *
          ⟪e, immersionMeanCurvatureVector (I := I) (leviCivitaConnection 𝓘(ℝ, F) F) f x⟫_ℝ) := by
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hφ : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ ⟪f y, e⟫_ℝ) x := by
    have := ContMDiffAt.comp x
      ((contDiff_id.inner ℝ (contDiff_const (c := e))).contMDiff.contMDiffAt) hf
    simpa [Function.comp_def] using this
  -- The mean curvature vector lies in `TangentSpace 𝓘(ℝ, F) (f x)`, which is `F` by definition; it
  -- is read in `F` here, so that `real_inner_comm` can swap it with `e`.
  have hΔ : laplaceBeltrami I (fun y ↦ ⟪f y, e⟫_ℝ) x = finrank ℝ E *
      ⟪e, immersionMeanCurvatureVector (I := I) (leviCivitaConnection 𝓘(ℝ, F) F) f x⟫_ℝ :=
    (laplaceBeltrami_inner_eq_finrank_mul_inner_immersionMeanCurvatureVector hf hg e).trans
      (congrArg _ (real_inner_comm e _))
  rw [I.laplaceBeltrami_sq_of_contMDiffAt hφ, hΔ, ← b.sum_sq_inner_left (mgradient I _ x)]
  simp only [inner_mgradient, mvfderiv_inner_const_apply (hf.mdifferentiableAt two_ne_zero)]
  ring

/-- **The Laplacian of `|f|²`.** For a `C²` map `f` of an `m`-dimensional Riemannian manifold into
a Euclidean space whose differential preserves inner products near `x`,
`Δ |f|² = 2m (1 + ⟪f, H⟫)` at `x`, where `H` is the mean curvature vector. -/
theorem _root_.ContMDiffAt.laplaceBeltrami_norm_sq_eq_mul_one_add_inner_immersionMeanCurvatureVector
    {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x)
    (hg : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace I y,
      ⟪v, w⟫_ℝ = ⟪mvfderiv I f y v, mvfderiv I f y w⟫_ℝ) :
    laplaceBeltrami I (fun y ↦ ‖f y‖ ^ 2) x =
      2 * finrank ℝ E * (1 +
        ⟪f x, immersionMeanCurvatureVector (I := I) (leviCivitaConnection 𝓘(ℝ, F) F) f x⟫_ℝ) := by
  set c := stdOrthonormalBasis ℝ F
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hfun : (fun y ↦ ‖f y‖ ^ 2) = ∑ k, fun y ↦ ⟪f y, c k⟫_ℝ ^ 2 := by
    funext y
    simp only [Finset.sum_apply, c.sum_sq_inner_left]
  have hsmooth (k) (_ : k ∈ Finset.univ) :
      ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ ⟪f y, c k⟫_ℝ ^ 2) x := by
    have := ContMDiffAt.comp x
      (((contDiff_id.inner ℝ (contDiff_const (c := c k))).pow 2).contMDiff.contMDiffAt) hf
    simpa [Function.comp_def] using this
  have hnorm (i) : ∑ k, ⟪mvfderiv I f x (b i), c k⟫_ℝ ^ 2 = 1 := by
    rw [c.sum_sq_inner_left, ← real_inner_self_eq_norm_sq, ← hg.self_of_nhds (b i) (b i),
      real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
  rw [hfun, I.laplaceBeltrami_sum_of_contMDiffAt _ hsmooth]
  simp only [laplaceBeltrami_inner_sq hf hg, Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Naming the mean-curvature vector in the ambient space fixes the inner-product instance
  -- for the orthonormal-basis identity.
  obtain ⟨V, hV⟩ : ∃ V : F,
      immersionMeanCurvatureVector (I := I) (leviCivitaConnection 𝓘(ℝ, F) F) f x = V :=
    ⟨_, rfl⟩
  rw [hV, Finset.sum_comm, Finset.sum_congr rfl fun i _ ↦ hnorm i]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [c.sum_inner_mul_inner, TauCeti.finrank_tangentSpace x]
  ring

/-- At a minimal point, the squared-norm Laplacian is twice the source dimension. -/
theorem _root_.ContMDiffAt.laplaceBeltrami_norm_sq_eq_of_immersionMeanCurvatureVector_eq_zero
    {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x)
    (hg : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace I y,
      ⟪v, w⟫_ℝ = ⟪mvfderiv I f y v, mvfderiv I f y w⟫_ℝ)
    (hmin : immersionMeanCurvatureVector (I := I) (leviCivitaConnection 𝓘(ℝ, F) F) f x = 0) :
    laplaceBeltrami I (fun y ↦ ‖f y‖ ^ 2) x = 2 * finrank ℝ E := by
  -- The zero of `TangentSpace 𝓘(ℝ, F) (f x)` is the zero of `F`.
  have hV : immersionMeanCurvatureVector (I := I) (leviCivitaConnection 𝓘(ℝ, F) F) f x = (0 : F) :=
    hmin
  rw [hf.laplaceBeltrami_norm_sq_eq_mul_one_add_inner_immersionMeanCurvatureVector hg, hV,
    inner_zero_right, add_zero, mul_one]

/-- At a minimal point of a positive-dimensional manifold, the squared norm is strictly
subharmonic. -/
theorem _root_.ContMDiffAt.laplaceBeltrami_norm_sq_pos_of_immersionMeanCurvatureVector_eq_zero
    {x : M} (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x) (hE : finrank ℝ E ≠ 0)
    (hg : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace I y,
      ⟪v, w⟫_ℝ = ⟪mvfderiv I f y v, mvfderiv I f y w⟫_ℝ)
    (hmin : immersionMeanCurvatureVector (I := I) (leviCivitaConnection 𝓘(ℝ, F) F) f x = 0) :
    0 < laplaceBeltrami I (fun y ↦ ‖f y‖ ^ 2) x := by
  rw [hf.laplaceBeltrami_norm_sq_eq_of_immersionMeanCurvatureVector_eq_zero hg hmin]
  exact mul_pos two_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hE))

end TauCeti
