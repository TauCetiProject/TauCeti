/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.HomotopyOperator
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.HomotopyOperator
import TauCeti.LinearAlgebra.Alternating.Append

/-!
# Fibre integration of a product form along a curve

Let `θ` be an `n`-form on `M`, let `β` be a one-form on `N`, and let `γ : ℝ → N` be a smooth curve.
The map `(x, t) ↦ (x, γ t)` from the cylinder `M × [0, 1]` to `M × N` pulls `pr₁^* θ ∧ pr₂^* β` back
to `θ ∧ γ^* β`, and integrating over the interval, that is, applying the homotopy operator `h`,
gives

`h ((id × γ)^* (pr₁^* θ ∧ pr₂^* β)) = (-1) ^ n (∫_γ β) θ`

(`TauCeti.homotopyOperator_mpullback_wedge_mpullback_fst_snd`). The sign comes from the convention
that `h` contracts the unit time vector into the *first* slot, past the `n` arguments of `θ`.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, GTM 82, §4 and §6
  (integration along the fibre and the projection formula).
-/

public section

noncomputable section

open Set MeasureTheory
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] {n : ℕ} {γ : ℝ → N}

/-- The contraction of `pr₁^* θ ∧ pr₂^* β` along the slice `x ↦ (x, γ t)` and the velocity of the
curves `u ↦ (x, γ u)` is `(-1) ^ n β(γ' t) θ`. -/
private theorem contractionAlongMap_wedge_mpullback_fst_snd (hγ : MDifferentiable 𝓘(ℝ) J γ)
    (θ : SmoothForm I M ℝ n) (β : SmoothForm J N ℝ 1) (t : ℝ) (x : M) :
    contractionAlongMap I (I.prod J) (fun y : M ↦ (y, γ t))
        (fun y ↦ Manifold.curveVelocity (I.prod J) (fun u ↦ (y, γ u)) t)
        (SmoothForm.wedge (SmoothForm.mpullback Prod.fst contMDiff_fst θ)
          (SmoothForm.mpullback Prod.snd contMDiff_snd β)).val x =
      ((-1) ^ n * β.val (γ t) fun _ ↦ Manifold.curveVelocity J γ t) • θ.val x := by
  set φ := (SmoothForm.wedge (SmoothForm.mpullback Prod.fst contMDiff_fst θ)
    (SmoothForm.mpullback Prod.snd contMDiff_snd β)).val
  refine ContinuousAlternatingMap.ext fun v ↦ (contractionAlongMap_apply _ _ _ x v).trans ?_
  -- The velocity is `(0, γ' t)`, and the slice sends `w` to `(w, 0)`. In both cases the `rfl`
  -- evaluates a product of linear maps, on tangent spaces that are by definition `E × E'`.
  have hvel : Manifold.curveVelocity (I.prod J) (fun u ↦ (x, γ u)) t =
      ((0, Manifold.curveVelocity J γ t) : E × E') := by
    rw [Manifold.curveVelocity_apply, ((hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := I) x t).prodMk
      (hγ t).hasMFDerivAt).mfderiv, Manifold.curveVelocity_apply]
    rfl
  have hslice (w : TangentSpace I x) :
      mfderiv I (I.prod J) (fun y : M ↦ (y, γ t)) x w = ((w, 0) : E × E') := by
    rw [mfderiv_prod_left]
    rfl
  -- Moving the velocity behind the `n` vectors of the slice contributes the sign `(-1) ^ n`.
  have hswap := (φ (x, γ t)).toAlternatingMap.map_append_comm (fun i ↦ ((v i, 0) : E × E'))
    fun _ : Fin 1 ↦ ((0, Manifold.curveVelocity J γ t) : E × E')
  have hcons (a : E × E') (w : Fin n → E × E') :
      Matrix.vecCons a w = Fin.append (fun _ : Fin 1 ↦ a) w ∘ Fin.cast (add_comm n 1) := by
    rw [Fin.append_left_eq_cons]
    funext i
    simp [Matrix.vecCons]
  refine (congrArg (φ (x, γ t)) ((congrArg₂ Matrix.vecCons hvel
    (funext fun i ↦ hslice (v i))).trans (hcons _ _))).trans (hswap.trans ?_)
  refine (congrArg ((-1 : ℤˣ) ^ (n * 1) • ·) (SmoothForm.wedge_mpullback_fst_snd_apply_append θ β
    (x, γ t) v fun _ ↦ Manifold.curveVelocity J γ t)).trans ?_
  rw [smul_apply, Units.smul_def, zsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-- **Fibre integration of a product form along a curve.** For an `n`-form `θ` on `M`, a one-form
`β` on `N` and a smooth curve `γ` of `N`, the homotopy operator sends the pullback of
`pr₁^* θ ∧ pr₂^* β` along `(x, t) ↦ (x, γ t)` to `(-1) ^ n (∫_γ β) θ`. -/
theorem homotopyOperator_mpullback_wedge_mpullback_fst_snd (hγ : ContMDiff 𝓘(ℝ) J ∞ γ)
    (θ : SmoothForm I M ℝ n) (β : SmoothForm J N ℝ 1) :
    homotopyOperator (mpullback (I.prod (𝓡∂ 1)) (I.prod J)
        (fun q : M × Icc (0 : ℝ) 1 ↦ (q.1, γ q.2))
        (SmoothForm.wedge (SmoothForm.mpullback Prod.fst contMDiff_fst θ)
          (SmoothForm.mpullback Prod.snd contMDiff_snd β)).val) =
      ((-1) ^ n * pathIntegral β.val γ 0 1) • θ.val := by
  have hΦ : ContMDiff (I.prod (𝓡∂ 1)) (I.prod J) ∞ fun q : M × Icc (0 : ℝ) 1 ↦ (q.1, γ q.2) :=
    contMDiff_fst.prodMk (hγ.comp (contMDiff_subtypeVal_Icc.comp contMDiff_snd))
  refine (homotopyOperator_mpullback_eq_familyHomotopyOperator (p := fun t x ↦ (x, γ t))
    (hΦ.mdifferentiable (by simp)) _).trans (funext fun x ↦ ?_)
  rw [familyHomotopyOperator_apply]
  simp only [contractionAlongMap_wedge_mpullback_fst_snd (hγ.mdifferentiable (by simp))]
  refine (intervalIntegral.integral_smul_const (E := E [⋀^Fin n]→L[ℝ] ℝ) _ _).trans ?_
  have h : ∫ t in (0 : ℝ)..1, (-1) ^ n * β.val (γ t) (fun _ ↦ Manifold.curveVelocity J γ t) =
      (-1) ^ n * pathIntegral β.val γ 0 1 := by
    rw [pathIntegral_def, ← intervalIntegral.integral_const_mul]
  exact congrArg (fun r : ℝ ↦ r • θ.val x) h

end TauCeti
