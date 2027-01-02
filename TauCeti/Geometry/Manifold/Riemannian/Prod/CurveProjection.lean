/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Curve.MetricVariation
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.VectorField.Prod
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.Topology.VectorBundle.UnitSection

/-!
# Projections of curves in Riemannian products

A nonzero signed tangent component along the lifted field makes the first projection regular,
in any dimension. When the first factor is one-dimensional, regularity gives local invertibility.
In a one-dimensional unit frame the squared speed of the second projection is the full squared
speed times one minus the squared component.

## References

* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions),
  [`Projection/Speed.lean`](https://github.com/frenzymath/lean-eval-submissions/blob/4e26ba44d2a12aea8ab6b676307e8ef99c51298e/submissions/poincare_3d_smooth/Submission/PoincareLib/Geometry/CurveShortening/Deformation/Limit/Projection/Speed.lean).
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle Manifold VectorField
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
  {B : ∀ p : M, TangentSpace I p}

variable (g₁ : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
  (g₂ : ℝ → ContMDiffRiemannianMetric J ∞ F (TangentSpace J : N → Type _))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Nonzero signed slope makes the first projection of the curve regular. -/
theorem curveVelocity_fst_ne_zero_of_curveTangentComponent_ne_zero
    {c : ℝ → ℝ → M × N} {t x : ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (I.prod J) (c t) x)
    (hu : curveTangentComponent (fun s ↦ g₁.prodTangentSpace (g₂ s))
      (prodVectorField B (0 : ∀ q : N, TangentSpace J q)) c t x ≠ 0) :
    curveVelocity I (Prod.fst ∘ c t) x ≠ 0 := by
  have hv : curveVelocity I (Prod.fst ∘ c t) x =
      (tangentSpaceProdEquiv (c t x) (curveVelocity (I.prod J) (c t) x)).1 := by
    exact (congrArg Prod.fst (tangentSpaceProdEquiv_curveVelocity hc)).symm
  rw [hv]
  intro hn
  rw [curveTangentComponent_def, g₁.prodTangentSpace_inner_prodVectorField_zero, hn] at hu
  simp at hu

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- For a unit field on a one-dimensional first factor, the squared speed of the second
projection is the squared speed times one minus the squared signed component along the field. -/
theorem movingCurveSpeed_snd_sq_eq
    {c : ℝ → ℝ → M × N} {t x : ℝ} (hE : Module.finrank ℝ E = 1)
    (hunit : letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₁.toRiemannianMetric⟩
      ‖B (c t x).1‖ = 1)
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (I.prod J) (c t) x) :
    movingCurveSpeed g₂ (fun s ↦ Prod.snd ∘ c s) t x ^ 2 =
      (1 - (curveTangentComponent (fun s ↦ g₁.prodTangentSpace (g₂ s))
        (prodVectorField B (0 : ∀ q : N, TangentSpace J q)) c t x) ^ 2) *
      movingCurveSpeed (fun s ↦ g₁.prodTangentSpace (g₂ s)) c t x ^ 2 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₁.toRiemannianMetric⟩
  let : RiemannianBundle (TangentSpace J : N → Type _) := ⟨(g₂ t).toRiemannianMetric⟩
  let g : ℝ → ContMDiffRiemannianMetric (I.prod J) ∞ (E × F)
      (TangentSpace (I.prod J) : M × N → Type _) := fun s ↦ g₁.prodTangentSpace (g₂ s)
  let : RiemannianBundle (TangentSpace (I.prod J) : M × N → Type _) :=
    ⟨(g t).toRiemannianMetric⟩
  let p := c t x
  let v := curveVelocity (I.prod J) (c t) x
  let v₁ := (tangentSpaceProdEquiv p v).1
  let z := g₁.inner p.1 v₁ (B p.1)
  have hz : z • B p.1 = v₁ :=
    TauCeti.VectorBundle.inner_smul_eq_of_finrank_eq_one E hE hunit v₁
  have hv₁ : g₁.inner p.1 v₁ v₁ = z ^ 2 := by
    calc
      _ = g₁.inner p.1 v₁ (z • B p.1) := congrArg _ hz.symm
      _ = z ^ 2 := by rw [map_smul, smul_eq_mul, pow_two]
  have hv₂ : curveVelocity J (Prod.snd ∘ c t) x = (tangentSpaceProdEquiv p v).2 :=
    (congrArg Prod.snd (tangentSpaceProdEquiv_curveVelocity hc)).symm
  -- Use the product inner formula at `p` and the second component of the velocity above.
  have hsplit : movingCurveSpeed g c t x ^ 2 =
      z ^ 2 + movingCurveSpeed g₂ (fun s ↦ Prod.snd ∘ c s) t x ^ 2 := by
    rw [movingCurveSpeed_sq, movingCurveSpeed_sq, hv₂]
    exact (g₁.prodTangentSpace_inner (g₂ t) p v v).trans (congrArg₂ (· + ·) hv₁ rfl)
  have hcomp : curveTangentComponent g (prodVectorField B (0 : ∀ q : N, TangentSpace J q)) c t x =
      z / movingCurveSpeed g c t x := by
    rw [curveTangentComponent_def]
    exact congrArg (· / movingCurveSpeed g c t x)
      (g₁.prodTangentSpace_inner_prodVectorField_zero (g₂ t) B p v)
  -- Fold the local product family `g` before substituting its signed coefficient.
  change _ = (1 - (curveTangentComponent g _ c t x) ^ 2) * movingCurveSpeed g c t x ^ 2
  by_cases hs : movingCurveSpeed g c t x = 0
  · simp only [hs, zero_pow (by decide : 2 ≠ 0), mul_zero] at hsplit ⊢
    nlinarith only [hsplit, sq_nonneg z,
      sq_nonneg (movingCurveSpeed g₂ (fun s ↦ Prod.snd ∘ c s) t x)]
  · rw [hcomp, sub_mul, one_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hs)]
    linarith only [hsplit]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Nonzero signed slope makes the first projection a local diffeomorphism when the first
factor has dimension one. -/
theorem isLocalDiffeomorph_fst_of_curveTangentComponent_ne_zero
    {c : ℝ → ℝ → M × N} {t : ℝ} {n : ℕ∞} (hn : 1 ≤ n)
    (hE : Module.finrank ℝ E = 1) (hc : ContMDiff 𝓘(ℝ, ℝ) (I.prod J) n (c t))
    (hu : ∀ x, curveTangentComponent (fun s ↦ g₁.prodTangentSpace (g₂ s))
      (prodVectorField B (0 : ∀ q : N, TangentSpace J q)) c t x ≠ 0) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ) I n (Prod.fst ∘ c t) := by
  have hf : ContMDiff 𝓘(ℝ, ℝ) I n (Prod.fst ∘ c t) := contMDiff_fst.comp hc
  have hn₀ : (n : ℕ∞ω) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (by exact_mod_cast hn))
  exact isLocalDiffeomorph_of_hasMFDerivAt_smulRight hf (by exact_mod_cast hn) hE
    (fun x ↦ curveVelocity_fst_ne_zero_of_curveTangentComponent_ne_zero g₁ g₂
      (hc.mdifferentiableAt hn₀) (hu x))
    (fun x ↦ hasMFDerivAt_curveVelocity (hf.mdifferentiableAt hn₀))

end TauCeti.Manifold
