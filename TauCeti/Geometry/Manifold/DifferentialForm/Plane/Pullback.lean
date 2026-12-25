/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
public import Mathlib.Algebra.Ring.Periodic
import TauCeti.Analysis.Complex.OperatorNorm
import TauCeti.Geometry.Manifold.MFDeriv.Translation

/-!
# The exterior derivative of a one-form along a map of the plane

Let `u : ℂ → M` be a map from the plane, with `s + i t` the coordinate on `ℂ`, and let `α` be a
one-form on `M`. Along `u` the form `α` gives the two functions

`A = α(∂ₜu)` and `B = α(∂ₛu)`,

the coefficients of the pullback `u^*α = B ds + A dt`. The exterior derivative of `α`, evaluated
on the two coordinate directions of `u`, is the curl of these coefficients
(`TauCeti.mextDeriv_apply_mfderiv_eq_fderiv_sub_fderiv`):

`dα(∂ₛu, ∂ₜu) = ∂ₛA - ∂ₜB`.

This is the naturality of the exterior derivative under pullback
(`TauCeti.mpullback_mextDeriv_at`), read in the coordinates of the plane, and it needs no chart of
`M`. It is how the Laplacian of a function along a map of the plane, whose first derivatives are
expressed through `α`, is computed in terms of `dα`, as for the radial coordinate along Floer
cylinders in a Liouville completion.

If `u` is periodic, so are the coefficients `A` and `B`
(`Function.Periodic.apply_mfderiv`): for `u` periodic of period `i`, a map from the cylinder,
they are the coefficients of a one-form on the cylinder. This holds for forms of any degree and
periodic maps of any normed space (`Function.Periodic.mpullback_apply`).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {α : RoughForm I M ℝ 1} {u : ℂ → M} {z : ℂ}

/-- **The exterior derivative of a one-form on the coordinate directions of a map of the plane.**
Let `u : ℂ → M` be `C²` at `z` and `α` a one-form which is `C¹` at `u z`. If the coefficients
`A = α(∂ₜu)` and `B = α(∂ₛu)` of the pullback `u^*α = B ds + A dt` are differentiable at `z`, then

`dα(∂ₛu, ∂ₜu) = ∂ₛA - ∂ₜB` at `z`. -/
theorem mextDeriv_apply_mfderiv_eq_fderiv_sub_fderiv (hu : ContMDiffAt 𝓘(ℝ, ℂ) I 2 u z)
    (hα : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) (u z))
    (hA : DifferentiableAt ℝ (fun w ↦ α (u w) ![mfderiv 𝓘(ℝ, ℂ) I u w (Complex.I : ℂ)]) z)
    (hB : DifferentiableAt ℝ (fun w ↦ α (u w) ![mfderiv 𝓘(ℝ, ℂ) I u w (1 : ℂ)]) z) :
    mextDeriv α (u z) ![mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I u z (Complex.I : ℂ)] =
      fderiv ℝ (fun w ↦ α (u w) ![mfderiv 𝓘(ℝ, ℂ) I u w (Complex.I : ℂ)]) z 1 -
        fderiv ℝ (fun w ↦ α (u w) ![mfderiv 𝓘(ℝ, ℂ) I u w (1 : ℂ)]) z Complex.I := by
  set A : ℂ → ℝ := fun w ↦ α (u w) ![mfderiv 𝓘(ℝ, ℂ) I u w (Complex.I : ℂ)]
  set B : ℂ → ℝ := fun w ↦ α (u w) ![mfderiv 𝓘(ℝ, ℂ) I u w (1 : ℂ)]
  set β := mpullback 𝓘(ℝ, ℂ) I u α
  -- In the coordinates `s + i t`, the pullback is `u^*α = B ds + A dt`.
  have hβ (w : ℂ) (v : Fin 1 → TangentSpace 𝓘(ℝ, ℂ) w) :
      β w v = B w * (v 0).re + A w * (v 0).im := by
    have hvec : (fun i ↦ mfderiv 𝓘(ℝ, ℂ) I u w (v i)) =
        ![(v 0).re • mfderiv 𝓘(ℝ, ℂ) I u w (1 : ℂ) +
          (v 0).im • mfderiv 𝓘(ℝ, ℂ) I u w Complex.I] := by
      funext i
      fin_cases i
      exact (mfderiv 𝓘(ℝ, ℂ) I u w : ℂ →L[ℝ] E).apply_eq_re_smul_one_add_im_smul_I (v 0)
    rw [mpullback_apply, hvec, ContinuousAlternatingMap.vecCons_add,
      ContinuousAlternatingMap.vecCons_smul, ContinuousAlternatingMap.vecCons_smul]
    simp only [smul_eq_mul, A, B]
    ring
  set L₁ := ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) Complex.reCLM
  set Lᵢ := ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) Complex.imCLM
  set γ : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ := fun w ↦ B w • L₁ + A w • Lᵢ
  have hγ (w : ℂ) (v : Fin 1 → ℂ) : γ w v = B w * (v 0).re + A w * (v 0).im := by
    simp [γ, L₁, Lᵢ, mul_comm]
  -- The pullback is `γ` as a function into the alternating maps on the model space `ℂ`.
  have hβγ : (β : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ) = γ :=
    funext fun w ↦ ContinuousAlternatingMap.ext fun v ↦ (hβ w v).trans (hγ w v).symm
  -- Naturality of the exterior derivative, read on the coordinate frame `(1, I)` of the plane.
  have h₁ := mpullback_apply_pair (I := 𝓘(ℝ, ℂ)) u (mextDeriv α) z (1 : ℂ) Complex.I
  have h₂ : mpullback 𝓘(ℝ, ℂ) I u (mextDeriv α) z ![(1 : ℂ), Complex.I] =
      mextDeriv β z ![(1 : ℂ), Complex.I] := by
    rw [mpullback_mextDeriv_at hu hα]
  have h₃ : mextDeriv β z ![(1 : ℂ), Complex.I] =
      extDeriv (β : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ) z ![(1 : ℂ), Complex.I] :=
    congrArg (· ![(1 : ℂ), Complex.I]) (mextDeriv_eq_extDeriv β z)
  -- `γ` is differentiable at `z`, with coefficients `A = γ(I)` and `B = γ(1)`.
  have hγd : DifferentiableAt ℝ γ z := (hB.smul_const L₁).fun_add (hA.smul_const Lᵢ)
  have hAγ : (fun w ↦ γ w fun _ ↦ Complex.I) = A := funext fun w ↦ by simp [hγ]
  have hBγ : (fun w ↦ γ w fun _ ↦ (1 : ℂ)) = B := funext fun w ↦ by simp [hγ]
  rw [← h₁, h₂, h₃, hβγ, extDeriv_apply_pair_of_differentiableAt hγd, hAγ, hBγ]

section Periodic

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {u : E' → M} {c : E'}

omit [IsManifold I ∞ M] in
/-- The coefficients of the pullback `u^*θ` of a form `θ` along a map `u` of a normed space which is
periodic of period `c`, on fixed vectors `v i`, are periodic of period `c`. -/
theorem _root_.Function.Periodic.mpullback_apply {k : ℕ} (hper : Function.Periodic u c)
    (θ : RoughForm I M ℝ k) (v : Fin k → E') :
    Function.Periodic (fun w ↦ TauCeti.mpullback 𝓘(ℝ, E') I u θ w v) c := fun w ↦ by
  refine (TauCeti.mpullback_apply u θ (w + c) v).trans
    (.trans ?_ (TauCeti.mpullback_apply u θ w v).symm)
  rw [← mfderiv_comp_add_right u w c, show (fun z ↦ u (z + c)) = u from funext hper, hper w]
  -- The two sides now differ only in implicit arguments of the coercion of the derivative to a
  -- function, which name its source as `TangentSpace 𝓘(ℝ, E') (w + c)` on the left and as
  -- `TangentSpace 𝓘(ℝ, E') w` on the right; both tangent spaces are `E'` by definition.
  rfl

omit [IsManifold I ∞ M] in
/-- The coefficients `w ↦ α(du_w(v))` of the pullback `u^*α` of a one-form along a map `u` of a
normed space which is periodic of period `c` are periodic of period `c`. -/
theorem _root_.Function.Periodic.apply_mfderiv (hper : Function.Periodic u c) (v : E') :
    Function.Periodic (fun w ↦ α (u w) ![mfderiv 𝓘(ℝ, E') I u w v]) c := fun w ↦
  (mpullback_apply_one u α (w + c) v).symm.trans
    ((hper.mpullback_apply α ![v] w).trans (mpullback_apply_one u α w v))

end Periodic

end TauCeti
