/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.Poincare
public import TauCeti.Geometry.Manifold.DifferentialForm.HomotopyOperator
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.OpensModelSpace
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth

/-!
# The homotopy operator of a straight-line contraction

Let `U` be an open subset of a real normed space `V`, star-shaped about a point `a`. The
straight-line contraction `H (p, t) = a + t • (p - a)` (`StarConvex.opensContraction`) is a
smooth map `U × [0, 1] → U` from the constant map at `a` to the identity. For a closed `C¹`
`(k + 1)`-form `ω` on `U` with values in a Banach space, the homotopy operator `h` of the cylinder
applied to `H^* ω` is therefore a primitive of `ω`. This file computes `h (H^* ω)` in coordinates
for any `(k + 1)`-form `ω` on `U`: it is the flat Poincaré homotopy operator centred at `a`,
`(h (H^* ω))_p (v₁, …, v_k) = ∫₀¹ t ^ k ω_{a + t (p - a)} (p - a, v₁, …, v_k) dt`,
evaluated on any ambient representative of `ω`. The operator `h` is defined intrinsically, by
contracting with the time vector of the cylinder and integrating; the comparison pins it to the
explicit radial formula.

## Main results

* `TauCeti.homotopyOperator_mpullback_opensContraction_apply_eq_poincareHomotopy`: `h (H^* ω)`
  is the flat Poincaré homotopy operator `TauCeti.poincareHomotopy a` of any ambient
  representative of `ω`.
* `TauCeti.homotopyOperator_mpullback_opensContraction_apply_center_eq_zero`: it vanishes at `a`.
* `TauCeti.mextDeriv_homotopyOperator_mpullback_opensContraction`: for a closed `C¹` form `ω` of
  positive degree, `d (h (H^* ω)) = ω`.

The straight-line contraction itself, with its smoothness and derivative, is in
`TauCeti.Geometry.Manifold.VectorBundle.Tangent.OpensModelSpace`.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Theorem 17.14 (the Poincaré lemma)
  and the homotopy operator of Chapter 17, section Homotopy Invariance.
-/

public section

noncomputable section

open Set TopologicalSpace MeasureTheory
open scoped Manifold

namespace TauCeti

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {U : Opens V} {a : V} (hU : StarConvex ℝ a (U : Set V)) {k : ℕ}

/-- **The homotopy operator of a straight-line contraction is the Poincaré homotopy operator.**
For an open set `U` star-shaped about `a`, a `(k + 1)`-form `ω` on `U` and any ambient
representative `ω₀` of `ω`, the homotopy operator of the pullback of `ω` along the straight-line
contraction `H (p, t) = a + t • (p - a)` is, at every point `p` of `U`,
`∫₀¹ t ^ k ω₀ (a + t (p - a)) (p - a, ·) dt`, the flat Poincaré homotopy operator centred at
`a`. -/
theorem homotopyOperator_mpullback_opensContraction_apply_eq_poincareHomotopy
    {ω : RoughForm 𝓘(ℝ, V) U F (k + 1)} {ω₀ : V → V [⋀^Fin (k + 1)]→L[ℝ] F}
    (hω₀ : ∀ x : U, ω x = ω₀ x) (p : U) :
    homotopyOperator (mpullback (𝓘(ℝ, V).prod (𝓡∂ 1)) 𝓘(ℝ, V) hU.opensContraction ω) p =
      poincareHomotopy a ω₀ p := by
  -- Both sides are alternating maps on the model space `V`, the tangent space of `U` at `p`.
  change @Eq (V [⋀^Fin k]→L[ℝ] F) _ _
  rw [homotopyOperator_apply, poincareHomotopy_apply]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  set s := projIcc (0 : ℝ) 1 zero_le_one t
  have hs : (s : ℝ) = t := congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
  -- The derivative of the contraction sends `∂ₜ` to `p - a` and `(v i, 0)` to `t • v i`.
  have hd (v : Fin k → V) : (fun j ↦ mfderiv (𝓘(ℝ, V).prod (𝓡∂ 1)) 𝓘(ℝ, V) hU.opensContraction
      (p, s) (Matrix.vecCons ((0 : V), (1 : TangentSpace (𝓡∂ 1) s))
        (fun i ↦ ((v i : V), (0 : EuclideanSpace ℝ (Fin 1)))) j)) =
      Matrix.vecCons ((p : V) - a) fun i ↦ t • v i := by
    funext j
    cases j using Fin.cases with
    | zero => exact hU.mfderiv_opensContraction_apply_time (p, s)
    | succ i =>
      -- What is left is `t • v i = t • v i`, between the tangent space of `U` and `V`.
      exact (hU.mfderiv_opensContraction_apply (p, s)
        ((v i : V), (0 : EuclideanSpace ℝ (Fin 1)))).trans (by simp [hs]; rfl)
  ext v
  -- The integrand of the homotopy operator is the pulled-back form evaluated on `∂ₜ` followed by
  -- the included vectors. `curryLeft_apply_apply` does not match it, since the tangent spaces of
  -- the cylinder are the model spaces only by definition, so `change` states it.
  change mpullback (𝓘(ℝ, V).prod (𝓡∂ 1)) 𝓘(ℝ, V) hU.opensContraction ω (p, s)
      (Matrix.vecCons ((0 : V), (1 : TangentSpace (𝓡∂ 1) s))
        fun i ↦ ((v i : V), (0 : EuclideanSpace ℝ (Fin 1)))) = _
  rw [mpullback_apply, hd, smul_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply, hω₀]
  rw [hU.coe_opensContraction_eq_lineMap (p, s), hs]
  -- Scaling the last `k` arguments by `t` scales the value by `t ^ k`.
  have hsmul : (Matrix.vecCons ((p : V) - a) fun i ↦ t • v i) =
      fun j ↦ (Matrix.vecCons (1 : ℝ) fun _ ↦ t) j • Matrix.vecCons ((p : V) - a) v j := by
    funext j
    cases j using Fin.cases <;> simp
  rw [hsmul]
  refine ((ω₀ _).map_smul_univ _ _).trans ?_
  simp [Fin.prod_univ_succ]

/-- The homotopy operator of a straight-line contraction vanishes at the centre, which the
contraction fixes at all times. -/
theorem homotopyOperator_mpullback_opensContraction_apply_center_eq_zero (ha : a ∈ U)
    (ω : RoughForm 𝓘(ℝ, V) U F (k + 1)) :
    homotopyOperator (mpullback (𝓘(ℝ, V).prod (𝓡∂ 1)) 𝓘(ℝ, V) hU.opensContraction ω) ⟨a, ha⟩ =
      0 :=
  homotopyOperator_mpullback_apply_eq_zero (hU.opensContraction_center ha) ω

/-- **The Poincaré lemma on a star-shaped open set, through the homotopy operator.** For a closed
`C¹` form `ω` of positive degree on an open set `U` star-shaped about `a`, with values in a Banach
space, the homotopy operator of its pullback along the straight-line contraction is a primitive:
`d (h (H^* ω)) = ω`. -/
theorem mextDeriv_homotopyOperator_mpullback_opensContraction [CompleteSpace F]
    {ω : RoughForm 𝓘(ℝ, V) U F (k + 1)} (hω : IsSmoothForm 𝓘(ℝ, V) 1 ω)
    (hclosed : mextDeriv ω = 0) :
    mextDeriv (homotopyOperator (mpullback (𝓘(ℝ, V).prod (𝓡∂ 1)) 𝓘(ℝ, V) hU.opensContraction ω)) =
      ω := by
  rw [mextDeriv_homotopyOperator_mpullback hU.contMDiff_opensContraction hω hclosed]
  rcases isEmpty_or_nonempty U with hU₀ | ⟨⟨p₀⟩⟩
  · funext x
    exact isEmptyElim x
  -- At time `1` the contraction is the identity, and at time `0` it is constant.
  have h₁ : (fun x : U ↦ hU.opensContraction (x, 1)) = id :=
    funext hU.opensContraction_one
  have h₀ : (fun x : U ↦ hU.opensContraction (x, 0)) =
      fun _ ↦ ⟨a, hU.mem (Set.nonempty_of_mem p₀.property)⟩ :=
    funext (hU.opensContraction_zero _)
  rw [h₁, h₀, mpullback_id, mpullback_const (Nat.succ_ne_zero k), sub_zero]

end TauCeti
