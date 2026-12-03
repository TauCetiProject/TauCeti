/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.Poincare
public import TauCeti.Geometry.Manifold.DifferentialForm.HomotopyOperator
public import TauCeti.Geometry.Manifold.Instances.Icc
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# The homotopy operator of a straight-line contraction

Let `U` be an open subset of a real normed space `V`, star-shaped about a point `a`. The
straight-line contraction `H (p, t) = a + t • (p - a)` (`StarConvex.opensContraction`) is a
smooth map `U × [0, 1] → U` from the constant map at `a` to the identity. For a form `ω` on `U`
the homotopy operator `h` of the cylinder applied to `H^* ω` is therefore a primitive of `ω`
when `ω` is closed. This file computes it in coordinates: it is the flat Poincaré homotopy
operator centred at `a`,
`(h (H^* ω))_p (v₁, …, v_k) = ∫₀¹ t ^ k ω_{a + t (p - a)} (p - a, v₁, …, v_k) dt`,
evaluated on any ambient representative of `ω`. The operator `h` is defined intrinsically, by
contracting with the time vector of the cylinder and integrating; the comparison pins it to the
explicit radial formula.

## Main results

* `StarConvex.opensContraction`: the straight-line contraction of a star-shaped open set, with
  its smoothness (`StarConvex.contMDiff_opensContraction`) and its derivative
  (`StarConvex.mfderiv_opensContraction_apply`).
* `TauCeti.homotopyOperator_mpullback_opensContraction`: `h (H^* ω)` is the flat Poincaré
  homotopy operator `TauCeti.poincareHomotopy a` of any ambient representative of `ω`.
* `TauCeti.homotopyOperator_mpullback_opensContraction_apply_center`: it vanishes at `a`.
* `TauCeti.mextDeriv_homotopyOperator_mpullback_opensContraction`: for a closed `C¹` form `ω` of
  positive degree, `d (h (H^* ω)) = ω`.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Theorem 17.14 (the Poincaré lemma)
  and the homotopy operator of Chapter 17, section Homotopy Invariance.
-/

public section

noncomputable section

open Set TopologicalSpace MeasureTheory
open scoped Manifold

namespace StarConvex

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Opens V} {a : V}
  (hU : StarConvex ℝ a (U : Set V))

/-- The **straight-line contraction** `(p, t) ↦ a + t • (p - a)` of an open set `U` star-shaped
about `a`, a homotopy `U × [0, 1] → U` from the constant map at `a` to the identity. -/
def opensContraction (q : U × Icc (0 : ℝ) 1) : U :=
  ⟨a + (q.2 : ℝ) • ((q.1 : V) - a),
    hU.add_smul_sub_mem q.1.property q.2.property.1 q.2.property.2⟩

/-- The straight-line contraction, read in `V`. -/
@[simp]
theorem coe_opensContraction (q : U × Icc (0 : ℝ) 1) :
    (hU.opensContraction q : V) = a + (q.2 : ℝ) • ((q.1 : V) - a) :=
  (rfl)

/-- At time `1` the straight-line contraction is the identity. -/
@[simp]
theorem opensContraction_one (p : U) : hU.opensContraction (p, 1) = p :=
  Subtype.ext (by simp)

/-- At time `0` the straight-line contraction is the constant map at the centre. -/
theorem opensContraction_zero (ha : a ∈ U) (p : U) : hU.opensContraction (p, 0) = ⟨a, ha⟩ :=
  Subtype.ext (by simp)

/-- The straight-line contraction fixes the centre at all times. -/
theorem opensContraction_center (ha : a ∈ U) (t : Icc (0 : ℝ) 1) :
    hU.opensContraction (⟨a, ha⟩, t) = ⟨a, ha⟩ :=
  Subtype.ext (by simp)

/-- The straight-line contraction is smooth, including at the two ends of the time interval. -/
theorem contMDiff_opensContraction {n : WithTop ℕ∞} :
    ContMDiff (𝓘(ℝ, V).prod (𝓡∂ 1)) 𝓘(ℝ, V) n hU.opensContraction := by
  refine (TauCeti.ContMDiff.subtypeVal_comp_iff U _).1 ?_
  have h : (Subtype.val ∘ hU.opensContraction) =
      fun q : U × Icc (0 : ℝ) 1 ↦ a + (q.2 : ℝ) • ((q.1 : V) - a) :=
    funext (hU.coe_opensContraction)
  rw [h]
  exact contMDiff_const.add (((contMDiff_subtypeVal_Icc).comp contMDiff_snd).smul
    ((contMDiff_subtypeVal.comp contMDiff_fst).sub contMDiff_const))

/-- **The derivative of the straight-line contraction.** At `(p, t)` it sends a tangent vector
`(u, w)` of `U × [0, 1]` to `t • u + s • (p - a)`, where `s` is the real number that the
derivative of the inclusion `[0, 1] → ℝ` assigns to `w`. -/
theorem mfderiv_opensContraction_apply (q : U × Icc (0 : ℝ) 1)
    (v : TangentSpace (𝓘(ℝ, V).prod (𝓡∂ 1)) q) :
    mfderiv (𝓘(ℝ, V).prod (𝓡∂ 1)) 𝓘(ℝ, V) hU.opensContraction q v =
      (q.2 : ℝ) • v.1 + TauCeti.subtypeValIccTangentEquiv q.2 v.2 • ((q.1 : V) - a) := by
  obtain ⟨p, t⟩ := q
  have hH := (hU.contMDiff_opensContraction (n := 1)).mdifferentiableAt one_ne_zero (x := (p, t))
  rw [mfderiv_prod_eq_add_comp hH]
  -- The space slice is the restriction of the affine map `x ↦ a + t • (x - a)`.
  have hspace (u : V) : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun z : U ↦ hU.opensContraction (z, t)) p u =
      (t : ℝ) • u := by
    rw [TauCeti.Manifold.mfderiv_apply_of_subtype_val_comp_eq
      (A := fun x : V ↦ a + (t : ℝ) • (x - a)) (funext fun z ↦ hU.coe_opensContraction (z, t)) u,
      mfderiv_eq_fderiv]
    have hd : HasFDerivAt (fun x : V ↦ a + (t : ℝ) • (x - a)) ((t : ℝ) • ContinuousLinearMap.id ℝ V)
        (p : V) :=
      (((hasFDerivAt_id (p : V)).sub_const a).const_smul (t : ℝ)).const_add a
    rw [hd.fderiv]
    rfl
  -- The time slice is the restriction to `[0, 1]` of the affine path `s ↦ a + s • (p - a)`.
  have htime (w : TangentSpace (𝓡∂ 1) t) :
      mfderiv (𝓡∂ 1) 𝓘(ℝ, V) (fun s : Icc (0 : ℝ) 1 ↦ hU.opensContraction (p, s)) t w =
        TauCeti.subtypeValIccTangentEquiv t w • ((p : V) - a) := by
    rw [← TauCeti.Manifold.mfderiv_subtype_val_comp_apply]
    have hd : HasFDerivWithinAt (fun s : ℝ ↦ a + s • ((p : V) - a))
        ((1 : ℝ →L[ℝ] ℝ).smulRight ((p : V) - a)) (Icc 0 1) (t : ℝ) :=
      ((hasDerivAt_id (t : ℝ)).smul_const ((p : V) - a) |>.const_add a |>.hasFDerivAt
        |>.hasFDerivWithinAt).congr_fderiv (by ext; simp)
    exact hd.mfderiv_comp_subtypeVal_Icc_apply w
  rw [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  -- The two projections act on `v` through the identification of the tangent space of the
  -- product with `V × EuclideanSpace ℝ (Fin 1)`.
  exact congrArg₂ (· + ·) (hspace v.1) (htime v.2)

/-- The derivative of the straight-line contraction sends the unit time vector `∂ₜ = (0, 1)` to
`p - a`, at every time, including both ends. -/
theorem mfderiv_opensContraction_apply_time (q : U × Icc (0 : ℝ) 1) :
    mfderiv (𝓘(ℝ, V).prod (𝓡∂ 1)) 𝓘(ℝ, V) hU.opensContraction q
      ((0 : V), (1 : TangentSpace (𝓡∂ 1) q.2)) = (q.1 : V) - a := by
  refine (hU.mfderiv_opensContraction_apply q _).trans ?_
  rw [smul_zero, zero_add, TauCeti.subtypeValIccTangentEquiv_apply, PiLp.proj_apply,
    TauCeti.one_tangentSpace_Icc_apply]
  -- The unit vector `1` has the chart sign as its coordinate, so its image is `sign * sign = 1`;
  -- what is left is `q.1 - a = q.1 - a` between `V` and the tangent space of `U`, equal by
  -- definition of `TangentSpace`.
  split_ifs <;> norm_num <;> rfl

end StarConvex

namespace TauCeti

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {U : Opens V} {a : V} (hU : StarConvex ℝ a (U : Set V)) {k : ℕ}

/-- **The homotopy operator of a straight-line contraction is the Poincaré homotopy operator.**
For an open set `U` star-shaped about `a`, a `(k + 1)`-form `ω` on `U` and any ambient
representative `ω₀` of `ω`, the homotopy operator of the pullback of `ω` along the straight-line
contraction `H (p, t) = a + t • (p - a)` is, at every point `p` of `U`,
`∫₀¹ t ^ k ω₀ (a + t (p - a)) (p - a, ·) dt`, the flat Poincaré homotopy operator centred at
`a`. -/
theorem homotopyOperator_mpullback_opensContraction {ω : RoughForm 𝓘(ℝ, V) U F (k + 1)}
    {ω₀ : V → V [⋀^Fin (k + 1)]→L[ℝ] F} (hω₀ : ∀ x : U, ω x = ω₀ x) (p : U) :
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
  have hpt : ((hU.opensContraction (p, s) : U) : V) = AffineMap.lineMap a (p : V) t := by
    rw [StarConvex.coe_opensContraction, AffineMap.lineMap_apply_module', hs, add_comm]
  rw [hpt]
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
theorem homotopyOperator_mpullback_opensContraction_apply_center (ha : a ∈ U)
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
