/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.ProperAction
public import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
public import TauCeti.Geometry.Manifold.Complex.Ball.Isometry
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.FreeLocus
import TauCeti.Topology.Algebra.ConstMulAction.TorsionFree

/-!
# `PU(1, n)` acts on the complex unit ball by holomorphic isometries

The action of `U(1, q)` on the open unit ball of `EuclideanSpace ℂ q` as a complex manifold,
`TauCeti.ComplexUnitBall`, factors through the quotient `PU(1, q)` by the unit scalars. The action
of `PU(1, q)` is the one on the subtype `Metric.ball 0 1`, carried over along the homeomorphism
`TauCeti.ComplexUnitBall.homeomorphBall`. It is continuous, transitive, and by holomorphic maps
preserving the Kähler form `ω = -i∂∂bar log (1 - ‖x‖²)` and its metric.

A discrete subgroup `Γ` of `PU(1, q)` acts properly discontinuously on the ball, so the stabilizers
of its points are finite. If `Γ` is moreover torsion free, then the stabilizers are trivial and `Γ`
acts freely.

## Main definitions

* `TauCeti.ComplexUnitBall.instMulActionProjective`: the action of `PU(1, q)` on the ball.

## Main results

* `TauCeti.ComplexUnitBall.projective_mk_smul`: the class of `g ∈ U(1, q)` acts as `g`.
* `TauCeti.ComplexUnitBall.instContinuousSMulProjective`,
  `TauCeti.ComplexUnitBall.instIsPretransitiveProjective` and
  `TauCeti.ComplexUnitBall.instContMDiffConstSMulProjective`: the action is continuous, transitive
  and by holomorphic maps.
* `TauCeti.ComplexUnitBall.isProperMap_projective_smul_zero` and
  `TauCeti.ComplexUnitBall.instProperSMulProjective`: the orbit map of the origin and the action
  are proper.
* `TauCeti.ComplexUnitBall.mpullback_projective_smul_kahlerForm` and
  `TauCeti.ComplexUnitBall.inner_mfderiv_projective_smul`: it preserves the Kähler form and the
  complex hyperbolic metric.
* `TauCeti.ComplexUnitBall.interior_fixedBy_eq_empty`: the fixed points of an element `γ ≠ 1` have
  empty interior.
* `TauCeti.ComplexUnitBall.instProperlyDiscontinuousSMul`: discrete subgroups act properly
  discontinuously.
* `TauCeti.ComplexUnitBall.isCancelSMul_of_isMulTorsionFree`: torsion-free discrete subgroups act
  freely.

## References

* W. M. Goldman, *Complex Hyperbolic Geometry*, Oxford Mathematical Monographs, Oxford University
  Press (1999), Chapter 3.
-/

public section

open Bundle TauCeti.Matrix
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.ComplexUnitBall

variable {q : Type*} [Fintype q] [DecidableEq q]

/-- `PU(1, q)` acts on the manifold `ComplexUnitBall` as it acts on the subtype `Metric.ball 0 1`,
through the homeomorphism `homeomorphBall`. -/
instance instMulActionProjective : MulAction (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ)
    (ComplexUnitBall (EuclideanSpace ℂ q)) :=
  (homeomorphBall (EuclideanSpace ℂ q)).toEquiv.mulAction _

/-- The homeomorphism `homeomorphBall` commutes with the actions of `PU(1, q)`. -/
@[simp]
theorem homeomorphBall_projective_smul (γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ)
    (x : ComplexUnitBall (EuclideanSpace ℂ q)) :
    homeomorphBall _ (γ • x) = γ • homeomorphBall _ x :=
  -- The action is by definition the conjugate `x ↦ e⁻¹ (γ • e x)` for `e = homeomorphBall`.
  (homeomorphBall (EuclideanSpace ℂ q)).apply_symm_apply _

/-- **The class of `g ∈ U(1, q)` acts on the ball as `g`.** -/
@[simp]
theorem projective_mk_smul (g : indefiniteUnitaryGroup (Fin 1) q ℂ)
    (x : ComplexUnitBall (EuclideanSpace ℂ q)) :
    (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) • x = g • x :=
  (homeomorphBall _).injective (by rw [homeomorphBall_projective_smul, homeomorphBall_smul])

/-- The class of `g ∈ U(1, q)` acts on the ball by the map `x ↦ g • x`. -/
private theorem projective_mk_smul_eq (g : indefiniteUnitaryGroup (Fin 1) q ℂ) :
    ((g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) • · :
      ComplexUnitBall (EuclideanSpace ℂ q) → ComplexUnitBall (EuclideanSpace ℂ q)) = (g • ·) :=
  funext (projective_mk_smul g)

/-- The action of `PU(1, q)` on the ball is jointly continuous. -/
instance instContinuousSMulProjective :
    ContinuousSMul (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ)
      (ComplexUnitBall (EuclideanSpace ℂ q)) where
  continuous_smul := by
    refine (homeomorphBall (EuclideanSpace ℂ q)).isInducing.continuous_iff.2 ?_
    refine (continuous_fst.smul
      ((homeomorphBall (EuclideanSpace ℂ q)).continuous.comp continuous_snd)).congr fun p ↦ ?_
    exact (homeomorphBall_projective_smul p.1 p.2).symm

/-- `PU(1, q)` acts transitively on the ball. -/
instance instIsPretransitiveProjective :
    MulAction.IsPretransitive (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ)
      (ComplexUnitBall (EuclideanSpace ℂ q)) :=
  .of_smul_eq (M := indefiniteUnitaryGroup (Fin 1) q ℂ)
    (fun g ↦ (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ)) fun {g x} ↦ projective_mk_smul g x

/-- **The orbit map `γ ↦ γ • 0` of `PU(1, q)` on the ball is proper.** -/
theorem isProperMap_projective_smul_zero :
    IsProperMap fun γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ ↦
      γ • (0 : ComplexUnitBall (EuclideanSpace ℂ q)) := by
  have h0 : homeomorphBall (EuclideanSpace ℂ q) 0 = indefiniteUnitaryGroup.origin :=
    Subtype.ext (by rw [coe_homeomorphBall, coe_zero, indefiniteUnitaryGroup.coe_origin])
  have h := (homeomorphBall (EuclideanSpace ℂ q)).symm.isProperMap.comp
    (ProjectiveIndefiniteUnitaryGroup.isProperMap_smul_origin (𝕜 := ℂ) (q := q))
  convert h using 1
  funext γ
  rw [Function.comp_apply, Homeomorph.eq_symm_apply, homeomorphBall_projective_smul, h0]

/-- **`PU(1, q)` acts properly on the ball.** -/
instance instProperSMulProjective :
    ProperSMul (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ)
      (ComplexUnitBall (EuclideanSpace ℂ q)) :=
  MulAction.properSMul_of_proper_orbitMap isProperMap_projective_smul_zero

/-- Each element of `PU(1, q)` acts on the ball by an analytic map, over every scalar field of `ℂ`;
over `ℂ` itself this says that the action is holomorphic. -/
instance instContMDiffConstSMulProjective {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] {n : ℕ∞ω} : ContMDiffConstSMul 𝓘(𝕜, EuclideanSpace ℂ q) n
      (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) (ComplexUnitBall (EuclideanSpace ℂ q)) where
  contMDiff_const_smul γ := by
    induction γ using QuotientGroup.induction_on with
    | H g => exact (contMDiff_const_smul g).congr (projective_mk_smul g)

/-- **The Kähler form of the ball is `PU(1, q)`-invariant**: `γ^* ω = ω` for `γ ∈ PU(1, q)`. -/
theorem mpullback_projective_smul_kahlerForm
    (γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) :
    SmoothForm.mpullback
        (γ • · : ComplexUnitBall (EuclideanSpace ℂ q) → ComplexUnitBall (EuclideanSpace ℂ q))
        (contMDiff_const_smul γ) kahlerForm = kahlerForm := by
  induction γ using QuotientGroup.induction_on with
  | H g =>
    exact (SmoothForm.mpullback_congr _ (contMDiff_const_smul g) (projective_mk_smul_eq g) _).trans
      (mpullback_smul_kahlerForm g)

/-- **The complex hyperbolic metric is `PU(1, q)`-invariant**: the differential of the action of
`γ ∈ PU(1, q)` on the ball preserves inner products. -/
theorem inner_mfderiv_projective_smul (γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ)
    (x : ComplexUnitBall (EuclideanSpace ℂ q)) (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℂ q) x) :
    inner ℝ (mfderiv 𝓘(ℝ, EuclideanSpace ℂ q) 𝓘(ℝ, EuclideanSpace ℂ q) (γ • ·) x v)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℂ q) 𝓘(ℝ, EuclideanSpace ℂ q) (γ • ·) x w) = inner ℝ v w := by
  induction γ using QuotientGroup.induction_on with
  | H g =>
    -- Generalize the map, since the type of its differential depends on it.
    have h : ∀ f : ComplexUnitBall (EuclideanSpace ℂ q) → ComplexUnitBall (EuclideanSpace ℂ q),
        f = (g • ·) →
          inner ℝ (mfderiv 𝓘(ℝ, EuclideanSpace ℂ q) 𝓘(ℝ, EuclideanSpace ℂ q) f x v)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℂ q) 𝓘(ℝ, EuclideanSpace ℂ q) f x w) = inner ℝ v w := by
      rintro _ rfl
      exact inner_mfderiv_smul g x v w
    exact h _ (projective_mk_smul_eq g)

/-- The fixed points in the ball of an element `γ ≠ 1` of `PU(1, q)` have empty interior. -/
theorem interior_fixedBy_eq_empty {γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ}
    (hγ : γ ≠ 1) :
    interior (MulAction.fixedBy (ComplexUnitBall (EuclideanSpace ℂ q)) γ) = ∅ := by
  have h : MulAction.fixedBy (ComplexUnitBall (EuclideanSpace ℂ q)) γ =
      homeomorphBall _ ⁻¹' MulAction.fixedBy (Metric.ball (0 : EuclideanSpace ℂ q) 1) γ := by
    ext x
    rw [Set.mem_preimage, MulAction.mem_fixedBy, MulAction.mem_fixedBy,
      ← homeomorphBall_projective_smul, (homeomorphBall _).injective.eq_iff]
  rw [h, ← (homeomorphBall _).preimage_interior,
    ProjectiveIndefiniteUnitaryGroup.interior_fixedBy_ball_eq_empty hγ, Set.preimage_empty]

/-! ### Discrete subgroups -/

variable (Γ : Subgroup (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ))

/-- **A discrete subgroup of `PU(1, q)` acts properly discontinuously on the ball.** -/
instance instProperlyDiscontinuousSMul [DiscreteTopology Γ] :
    ProperlyDiscontinuousSMul Γ (ComplexUnitBall (EuclideanSpace ℂ q)) :=
  (homeomorphBall (EuclideanSpace ℂ q)).continuous.properlyDiscontinuousSMul fun γ x ↦ by
    rw [Subgroup.smul_def, Subgroup.smul_def, homeomorphBall_projective_smul]

/-- **A torsion-free discrete subgroup of `PU(1, q)` acts freely on the ball**: the stabilizer of a
point is finite, hence trivial. -/
instance isCancelSMul_of_isMulTorsionFree [DiscreteTopology Γ] [IsMulTorsionFree Γ] :
    IsCancelSMul Γ (ComplexUnitBall (EuclideanSpace ℂ q)) :=
  ProperlyDiscontinuousSMul.isCancelSMul_of_isMulTorsionFree

end TauCeti.ComplexUnitBall
