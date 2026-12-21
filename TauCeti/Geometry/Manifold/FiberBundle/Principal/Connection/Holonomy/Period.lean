/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path

/-!
# Periods of one-forms along horizontal lifts

Let `A` be a connection form on a smooth principal `G`-bundle `P → B`, with Lie algebra `𝔤`, and
let `b` be a `𝔤`-valued one-form on the total space. For a `C²` path `γ : ℝ → B` and a point `p`
over `γ s`, the **horizontal period** of `b` along `γ` from `s` to `t`, based at `p`, is the line
integral

`∫_{L_p} b = ∫ τ in s..t, b(L_p'(τ))`

of `b` along the horizontal lift `L_p` of `γ` through `p`
(`TauCeti.PrincipalBundle.horizontalPeriod`). When `γ` is a loop and `b` is a tensorial one-form
with `d_A b = 0`, a first-order deformation of a flat connection, these periods are how the de Rham
class of `b` is compared with group cocycles of the holonomy representation, in the description of
the first-order deformations of flat connections by their holonomies. This file proves the
algebraic laws of the periods, which hold for every connection and every path.

* **Change of the point of the fibre.** For a tensorial one-form `b` the period based at `p · g` is
  `Ad(g⁻¹)` of the period based at `p`
  (`TauCeti.PrincipalBundle.IsConnectionForm.horizontalPeriod_op_smul`), as the holonomy changes by
  conjugation.
* **The cocycle law.** Periods over adjacent intervals add up, the second one being based at the
  transported point (`TauCeti.PrincipalBundle.IsConnectionForm.horizontalPeriod_add_adjacent`).
  For a path through the same point of the base at times `s` and `t` this reads
  `c_[s,u] - c_[s,t] = Ad(hol_[s,t]⁻¹) c_[t,u]`
  (`TauCeti.PrincipalBundle.IsConnectionForm.horizontalPeriod_trans`), while the holonomies
  multiply as `hol_[s,u] = hol_[t,u] hol_[s,t]`
  (`TauCeti.PrincipalBundle.IsConnectionForm.holonomy_trans`).
* **Covariant derivatives.** Along a horizontal curve `A` vanishes, so `d_A ξ = dξ + [A, ξ]`
  integrates to the change of `ξ`: the period of `d_A ξ` is `ξ(L_p(t)) - ξ(p)`
  (`TauCeti.PrincipalBundle.IsConnectionForm.horizontalPeriod_gaugeCovariantDeriv`). For a
  tensorial zero-form `ξ`, a section of the adjoint bundle, and a loop, this is the group
  coboundary `Ad(hol⁻¹) ξ(p) - ξ(p)`
  (`horizontalPeriod_gaugeCovariantDeriv_eq_adjointContinuousLinearMap_sub_id_apply`
  in the namespace `TauCeti.PrincipalBundle.IsConnectionForm`), which vanishes when `ξ(p) = 0`.

## Main definitions

* `TauCeti.PrincipalBundle.horizontalPeriod A b γ s t p`: the period of `b` along the horizontal
  lift of `γ` through `p`, from time `s` to time `t`.
* `TauCeti.PrincipalBundle.IsConnectionForm.horizontalPeriodₗ`: the horizontal period of a `C²`
  path as a linear map on one-forms.

## References

* W. M. Goldman, *The symplectic nature of fundamental groups of surfaces*, Adv. Math. 54 (1984),
  200–225, §1 (the tangent space of the representation variety as group cocycles, and its
  identification with the de Rham cohomology of the flat adjoint bundle).
* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6 (the deformation complex of a flat
  connection).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite MeasureTheory
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti

namespace PrincipalBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [T2Space G] [BoundarylessManifold IG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]

/-- The **horizontal period** of a `𝔤`-valued one-form `b` on the total space along a path
`γ : ℝ → B` from time `s` to time `t`, based at a point `p` of the total space: the line integral of
`b` along the horizontal lift `TauCeti.PrincipalBundle.horizontalLift A γ s p` of `γ` through `p`
over `s..t`. -/
def horizontalPeriod (A b : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) (γ : ℝ → B)
    (s t : ℝ) (p : ManifoldTotalSpace G P) : EG :=
  pathIntegral b.val (horizontalLift A γ s p) s t

omit [CompleteSpace EG] [T2Space G] [BoundarylessManifold IG G] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [PrincipalBundle G P] in
theorem horizontalPeriod_def (A b : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (γ : ℝ → B) (s t : ℝ) (p : ManifoldTotalSpace G P) :
    horizontalPeriod A b γ s t p = pathIntegral b.val (horizontalLift A γ s p) s t :=
  (rfl)

omit [CompleteSpace EG] [T2Space G] [BoundarylessManifold IG G] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [PrincipalBundle G P] in
/-- The horizontal period over a degenerate interval vanishes. -/
@[simp]
theorem horizontalPeriod_same (A b : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (γ : ℝ → B) (s : ℝ) (p : ManifoldTotalSpace G P) : horizontalPeriod A b γ s s p = 0 :=
  pathIntegral_same _ _ _

omit [CompleteSpace EG] [T2Space G] [BoundarylessManifold IG G] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [PrincipalBundle G P] in
/-- The horizontal period commutes with scalar multiplication of the form. -/
@[simp]
theorem horizontalPeriod_smul (A b : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (c : ℝ) (γ : ℝ → B) (s t : ℝ) (p : ManifoldTotalSpace G P) :
    horizontalPeriod A (c • b) γ s t p = c • horizontalPeriod A b γ s t p :=
  pathIntegral_smul c b.val _ s t

omit [CompleteSpace EG] [T2Space G] [BoundarylessManifold IG G] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [PrincipalBundle G P] in
/-- The horizontal period of the zero form vanishes. -/
@[simp]
theorem horizontalPeriod_zero (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (γ : ℝ → B) (s t : ℝ) (p : ManifoldTotalSpace G P) : horizontalPeriod A 0 γ s t p = 0 :=
  pathIntegral_zero _ s t

omit [CompleteSpace EG] [T2Space G] [BoundarylessManifold IG G] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [PrincipalBundle G P] in
/-- The horizontal period commutes with negation of the form. -/
@[simp]
theorem horizontalPeriod_neg (A b : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (γ : ℝ → B) (s t : ℝ) (p : ManifoldTotalSpace G P) :
    horizontalPeriod A (-b) γ s t p = -horizontalPeriod A b γ s t p :=
  pathIntegral_neg b.val _ s t

namespace IsConnectionForm

variable {A b b' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} {γ : ℝ → B} {s t u : ℝ}
  {p : ManifoldTotalSpace G P}

/-- The horizontal lift of a `C²` path is `C¹`. -/
private theorem contMDiff_one_horizontalLift (hA : IsConnectionForm A)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) (hp : proj G P p = γ s) :
    ContMDiff 𝓘(ℝ, ℝ) (IB.prod IG) 1 (horizontalLift A γ s p) :=
  hA.contMDiff_horizontalLift le_rfl (hγ.of_le (by norm_cast)) hp

/-- A smooth one-form evaluated on the velocity of a horizontal lift is interval integrable. -/
private theorem intervalIntegrable_apply_curveVelocity_horizontalLift (hA : IsConnectionForm A)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) (hp : proj G P p = γ s)
    (b : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) (t u : ℝ) :
    IntervalIntegrable (fun τ ↦ b.val (horizontalLift A γ s p τ)
      fun _ ↦ Manifold.curveVelocity (IB.prod IG) (horizontalLift A γ s p) τ) volume t u :=
  (b.isSmoothForm.of_le (by simp)).intervalIntegrable_apply_curveVelocity
    (hA.contMDiff_one_horizontalLift hγ hp) t u

/-- **Change of the point of the fibre.** For a tensorial one-form `b`, the horizontal period
based at `p · g` is the image under `Ad(g⁻¹)` of the horizontal period based at `p`. -/
theorem horizontalPeriod_op_smul (hA : IsConnectionForm A) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
    (hp : proj G P p = γ s) (hb : IsAdTensorialForm b) (g : G) (t : ℝ) :
    horizontalPeriod A b γ s t (op g • p) =
      Lie.adjointContinuousLinearMap (I := IG) g⁻¹ (horizontalPeriod A b γ s t p : EG) := by
  have hpg : proj G P (op g • p) = γ s := (ManifoldTotalSpace.proj_smul _ p).trans hp
  rw [horizontalPeriod_def, horizontalPeriod_def, pathIntegral_def, pathIntegral_def]
  refine (intervalIntegral.integral_congr fun τ _ ↦ ?_).trans
    (ContinuousLinearMap.intervalIntegral_comp_comm (E := EG) (F := EG)
      (Lie.adjointContinuousLinearMap (I := IG) g⁻¹)
      (hA.intervalIntegrable_apply_curveVelocity_horizontalLift hγ hp b s t))
  -- The two lifts differ by right translation by `g`, and their velocities lie over `γ' τ`.
  refine hb.apply_eq_adjointContinuousLinearMap_apply g
    (congrFun (hA.horizontalLift_op_smul hγ hp g) τ).symm _ _ fun _ ↦ ?_
  rw [hA.mfderiv_proj_curveVelocity_horizontalLift hγ hpg,
    hA.mfderiv_proj_curveVelocity_horizontalLift hγ hp]

/-- **Horizontal periods over adjacent intervals add up**, the period over the second interval
being based at the parallel transport of `p` to its initial time. -/
theorem horizontalPeriod_add_adjacent (hA : IsConnectionForm A) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
    (hp : proj G P p = γ s) (b : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (t u : ℝ) :
    horizontalPeriod A b γ s t p + horizontalPeriod A b γ t u (horizontalLift A γ s p t) =
      horizontalPeriod A b γ s u p := by
  rw [horizontalPeriod_def, horizontalPeriod_def, horizontalPeriod_def,
    hA.horizontalLift_horizontalLift hγ hp t]
  exact pathIntegral_add_adjacent
    (hA.intervalIntegrable_apply_curveVelocity_horizontalLift hγ hp b s t)
    (hA.intervalIntegrable_apply_curveVelocity_horizontalLift hγ hp b t u)

/-- **The cocycle law of horizontal periods.** For a `C²` path through the same point of the base
at times `s` and `t`, and a tensorial one-form `b`, the period from `s` to `u` is the period from
`s` to `t` plus the image under `Ad(hol_[s,t]⁻¹)` of the period from `t` to `u`, all based at `p`:
`c_[s,u] - c_[s,t] = Ad(hol_[s,t]⁻¹) c_[t,u]`.
The holonomies multiply as `hol_[s,u] = hol_[t,u] hol_[s,t]`
(`TauCeti.PrincipalBundle.IsConnectionForm.holonomy_trans`). -/
theorem horizontalPeriod_trans (hA : IsConnectionForm A) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
    (hp : proj G P p = γ s) (hts : γ t = γ s) (hb : IsAdTensorialForm b) (u : ℝ) :
    horizontalPeriod A b γ s u p - horizontalPeriod A b γ s t p =
      Lie.adjointContinuousLinearMap (I := IG) (holonomy A γ s t p)⁻¹
        (horizontalPeriod A b γ t u p : EG) := by
  rw [← hA.horizontalPeriod_add_adjacent hγ hp b t u, add_sub_cancel_left,
    hA.horizontalLift_eq_op_holonomy_smul hγ hp hts,
    hA.horizontalPeriod_op_smul hγ (hp.trans hts.symm) hb]

/-- **Horizontal periods are linear in the form.** -/
theorem horizontalPeriod_add (hA : IsConnectionForm A) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
    (hp : proj G P p = γ s) (b b' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (t : ℝ) :
    horizontalPeriod A (b + b') γ s t p =
      horizontalPeriod A b γ s t p + horizontalPeriod A b' γ s t p :=
  pathIntegral_add (hA.intervalIntegrable_apply_curveVelocity_horizontalLift hγ hp b s t)
    (hA.intervalIntegrable_apply_curveVelocity_horizontalLift hγ hp b' s t)

/-- Horizontal periods commute with differences of forms. -/
theorem horizontalPeriod_sub (hA : IsConnectionForm A) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
    (hp : proj G P p = γ s) (b b' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (t : ℝ) :
    horizontalPeriod A (b - b') γ s t p =
      horizontalPeriod A b γ s t p - horizontalPeriod A b' γ s t p :=
  pathIntegral_sub (hA.intervalIntegrable_apply_curveVelocity_horizontalLift hγ hp b s t)
    (hA.intervalIntegrable_apply_curveVelocity_horizontalLift hγ hp b' s t)

/-- The horizontal period along a `C²` path from time `s` to time `t`, based at a point `p` over
`γ s`, as a linear map on one-forms
(`TauCeti.PrincipalBundle.IsConnectionForm.horizontalPeriodₗ_apply`). -/
def horizontalPeriodₗ (hA : IsConnectionForm A) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
    (hp : proj G P p = γ s) (t : ℝ) :
    SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1 →ₗ[ℝ] EG where
  toFun b := horizontalPeriod A b γ s t p
  map_add' b b' := hA.horizontalPeriod_add hγ hp b b' t
  map_smul' c b := horizontalPeriod_smul A b c γ s t p

/-- The bundled horizontal period evaluates to the horizontal period of the form. -/
@[simp]
theorem horizontalPeriodₗ_apply (hA : IsConnectionForm A) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
    (hp : proj G P p = γ s) (t : ℝ) (b : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) :
    hA.horizontalPeriodₗ hγ hp t b = horizontalPeriod A b γ s t p :=
  (rfl)

/-- **Horizontal periods of covariant derivatives.** For a `C²` path and a `𝔤`-valued function
`ξ` on the total space, the horizontal period of `d_A ξ = dξ + [A, ξ]` is the change of `ξ` along
the horizontal lift, `ξ(L_p(t)) - ξ(p)`: the connection form vanishes along the lift. -/
theorem horizontalPeriod_gaugeCovariantDeriv (hA : IsConnectionForm A)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) (hp : proj G P p = γ s) (β : EG →L[ℝ] EG →L[ℝ] EG)
    (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0) (t : ℝ) :
    horizontalPeriod A (gaugeCovariantDeriv β A ξ) γ s t p =
      ξ.val (horizontalLift A γ s p t) 0 - ξ.val p 0 := by
  have hd : horizontalPeriod A (gaugeCovariantDeriv β A ξ) γ s t p =
      pathIntegral (mextDeriv ξ.val) (horizontalLift A γ s p) s t := by
    rw [horizontalPeriod_def, pathIntegral_def, pathIntegral_def]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [gaugeCovariantDeriv_val, hA.apply_curveVelocity_horizontalLift_eq_zero hγ hp τ, map_zero]
    exact add_zero _
  rw [hd, pathIntegral_mextDeriv (ξ.isSmoothForm.of_le (by simp))
    (hA.contMDiff_one_horizontalLift hγ hp), hA.horizontalLift_self hγ hp]

/-- **Horizontal periods of covariant derivatives along loops are group coboundaries.** For a
`C²` path with `γ t = γ s` and a tensorial zero-form `ξ`, a section of the adjoint bundle, the
horizontal period of `d_A ξ` based at `p` is `Ad(hol_p⁻¹) ξ(p) - ξ(p)`. -/
theorem horizontalPeriod_gaugeCovariantDeriv_eq_adjointContinuousLinearMap_sub_id_apply
    (hA : IsConnectionForm A) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) (hp : proj G P p = γ s)
    (hts : γ t = γ s) (β : EG →L[ℝ] EG →L[ℝ] EG)
    {ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0} (hξ : IsAdTensorialForm ξ) :
    horizontalPeriod A (gaugeCovariantDeriv β A ξ) γ s t p =
      (Lie.adjointContinuousLinearMap (I := IG) (holonomy A γ s t p)⁻¹ -
        ContinuousLinearMap.id ℝ (GroupLieAlgebra IG G)) (ξ.val p 0) := by
  rw [hA.horizontalPeriod_gaugeCovariantDeriv hγ hp,
    hA.horizontalLift_eq_op_holonomy_smul hγ hp hts, hξ.apply_op_smul_zero]
  -- `(Ad(h) - id) v` is `Ad(h) v - v` by definition of the difference of continuous linear maps,
  -- read in `GroupLieAlgebra IG G`, a type synonym of `EG` with the same additive structure.
  rfl

end IsConnectionForm

end PrincipalBundle

end TauCeti
