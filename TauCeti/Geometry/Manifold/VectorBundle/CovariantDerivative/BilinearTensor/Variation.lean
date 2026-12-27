/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Family
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Parametric
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section

/-!
# Variation of the covariant derivative of a bilinear form

For a family of connections `∇ˢ` with velocity `A`, and a family of bilinear
forms `b_s` with velocity `h`, the variation of `∇ˢ b_s` is
`∇ᵗ_v h - b_t(A_v ·, ·) - b_t(·, A_v ·)`.
Only joint `C²` regularity of the bilinear-form family is needed.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle FiberBundle Filter
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {cov : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {b : ℝ → (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
  {h : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
  {t : ℝ} {x : M}

/-- The variation of the covariant derivative of a moving bilinear form is the
covariant derivative of its variation, minus one connection-velocity term in
each covariant slot. -/
theorem hasDerivAt_derivBilinearTensor_of_hasDerivAt_difference
    (hb : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) q.2 (b q.1 q.2))
      (t, x))
    (hh : ∀ᶠ y in 𝓝 x, ∀ a c, HasDerivAt (fun s ↦ b s y a c) (h y a c) t)
    {A : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y}
    (hA : HasDerivAt (fun s ↦ (cov s).difference (cov t) x) (A x) t)
    (a c v : TangentSpace I x) :
    HasDerivAt (fun s ↦ (cov s).derivBilinearTensor (b s) x a c v)
      ((cov t).derivBilinearTensor h x a c v - b t x (A x a v) c - b t x a (A x c v)) t := by
  have : ∀ y : M, ContinuousAdd (TangentSpace I y →L[ℝ] ℝ) := fun y ↦ inferInstance
  let V := extend E a
  let W := extend E c
  have hV : CMDiffAt 2 (T% V) x := contMDiffAt_extend I E a
  have hW : CMDiffAt 2 (T% W) x := contMDiffAt_extend I E c
  have hs := TauCeti.eventually_mdifferentiableAt_family
    (Φ := fun s y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) y (b s y))
    hb two_ne_zero
  have hpair : ∀ᶠ s in 𝓝 t, ∀ ⦃U Z : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% U) x → MDiffAt (T% Z) x → MDiffAt (fun y ↦ b s y (U y) (Z y)) x :=
    hs.mono fun s hs U Z hU hZ ↦ hs.clm_bundle_apply₂_trivial hU hZ
  -- In the parameter derivative, read the fixed tangent fibre in its model space.
  let B : ℝ → E →L[ℝ] E →L[ℝ] ℝ := fun s ↦ b s x
  let K : E →L[ℝ] E →L[ℝ] ℝ := h x
  have hparam : HasDerivAt B K t :=
    (TauCeti.hasDerivAt_clm_apply₂ (F := E) (F' := E) (G := ℝ)).mpr
    (hh.self_of_nhds : ∀ a c, HasDerivAt (fun s ↦ b s x a c) (h x a c) t)
  have hD := hasDerivAt_mvfderiv_apply_apply_of_hasDerivAt_family hb hh hV hW v
  have hV' := hasDerivAt_covariantDerivative_apply_of_hasDerivAt_difference (cov := cov) (C := A) hA
    (hV.mdifferentiableAt (by norm_num)) v
  have hW' := hasDerivAt_covariantDerivative_apply_of_hasDerivAt_difference (cov := cov) (C := A) hA
    (hW.mdifferentiableAt (by norm_num)) v
  have h₁' : HasDerivAt (fun s ↦ B s (cov s V x v))
      (K (cov t V x v) + B t (A x (V x) v)) t := hparam.clm_apply hV'
  have h₂' : HasDerivAt (fun s ↦ B s a) (K a) t := by
    simpa only [map_zero, add_zero] using hparam.clm_apply (hasDerivAt_const t (show E from a))
  have h₁ := h₁'.clm_apply (hasDerivAt_const t (show E from c))
  have h₂ := h₂'.clm_apply hW'
  have h₁eq : (K (cov t V x v) + B t (A x (V x) v)) c =
      K (cov t V x v) c + B t (A x (V x) v) c := add_apply _ _ _
  simp only [map_zero, add_zero, h₁eq] at h₁
  simp only [V, W, extend_apply_self] at h₁ h₂
  have hder := (hD.sub h₁).sub h₂
  refine (hder.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hpair] with s hs
    exact (cov s).derivBilinearTensor_apply_eq_extend hs a c v
  · rw [(cov t).derivBilinearTensor_apply_eq_extend
      (fun _ _ hU hZ ↦ mdifferentiableAt_apply_apply_of_hasDerivAt_family hb hh hU hZ)]
    have rearrange (p q r s u : ℝ) : p - (q + r) - (s + u) = p - q - s - r - u := by
      ring
    exact rearrange _ _ _ _ _

end TauCeti.Manifold
