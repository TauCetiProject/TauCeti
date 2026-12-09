/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection

/-!
# Connection forms pulled back from a left action

Let a Lie group `G` act smoothly on the left on a manifold `M`, and let `A` be a `𝔤`-valued
one-form on `M` with

* `A(ξ_M) = -ξ` for the fundamental vector field `ξ_M` of every `ξ ∈ 𝔤`, and
* `(a • ·)^* A = Ad(a) ∘ A` for every `a ∈ G`.

These are the two laws of a connection form for the right action `z · k = k⁻¹ • z` of `G` on `M`,
written for the left action. Such forms come from Riemannian metrics for locally free actions
(`TauCeti.exists_mpullback_smul_eq_mapCoeff_and_apply_fundamentalVectorField_eq_neg`), and from
connection forms of a bundle of orbits (`ProperSMul.orbitConnectionForm`).

Let `P` be a smooth principal `G`-bundle and `f` a smooth map from its total space to `M` with
`f (x · g) = g⁻¹ • f x`. Then `f^* A` is a connection form on `P`
(`TauCeti.PrincipalBundle.isConnectionForm_mpullback_of_apply_op_smul_eq_inv_smul`). Indeed the
right orbit map `g ↦ x · g` of `x`, followed by `f`, is the left orbit map of `f x` composed with
inversion, whose differential at `1` is `-id`; so `f` carries the fundamental vector field `ξ♯` of
the right action to `-ξ_M`
(`TauCeti.PrincipalBundle.mfderiv_rightFundamentalVectorField_of_apply_op_smul_eq_inv_smul`), on
which `A` takes the value `ξ`. And `f ∘ R_g = (g⁻¹ • ·) ∘ f`, so `R_g^* f^* A = f^* (g⁻¹ • ·)^* A =
Ad(g⁻¹) ∘ f^* A`.

This is how a connection on a locally free level of a moment map, given on the level itself,
becomes a principal connection on the bundle `X × G` of a slice presentation of its orbits, whose
projection `(x, t) ↦ t⁻¹ • σ x` has this equivariance.

## Main results

* `TauCeti.PrincipalBundle.mfderiv_rightFundamentalVectorField_of_apply_op_smul_eq_inv_smul`: a map
  with `f (x · g) = g⁻¹ • f x` carries `ξ♯` to `-ξ_M`.
* `TauCeti.PrincipalBundle.isConnectionForm_mpullback_of_apply_op_smul_eq_inv_smul`: the pullback
  of `A` along such a map is a connection form.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §1 (connection forms) and §6 (mappings of connections).
-/

public section

noncomputable section

open Bundle MulOpposite
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MulAction G M]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG]

omit [IsManifold IB ∞ B] [IsManifold I ∞ M] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- **Maps reversing the action negate fundamental vector fields.** If `f` from the total space of
a principal bundle to a manifold with a left action of `G` satisfies `f (x · g) = g⁻¹ • f x`, its
differential at `x` carries the fundamental vector field `ξ♯` of the right action to the negative
`-ξ_M` of the fundamental vector field of the left action at `f x`. -/
theorem mfderiv_rightFundamentalVectorField_of_apply_op_smul_eq_inv_smul
    {f : ManifoldTotalSpace G P → M} {x : ManifoldTotalSpace G P}
    (hf : MDifferentiableAt (IB.prod IG) I f x)
    (horbit : MDifferentiableAt IG I (fun g : G ↦ g • f x) 1)
    (hfx : ∀ g : G, f (op g • x) = g⁻¹ • f x) (ξ : GroupLieAlgebra IG G) :
    mfderiv (IB.prod IG) I f x (rightFundamentalVectorField (IB.prod IG) ξ x) =
      -fundamentalVectorField I ξ (f x) := by
  -- The right orbit map of `x` read through `f` is the left orbit map of `f x` composed with
  -- inversion, whose differential at `1` is `-id`.
  have hfun : (f ∘ fun g : G ↦ op g • x) = (fun g : G ↦ g • f x) ∘ fun g : G ↦ g⁻¹ :=
    funext hfx
  have hinv : MDifferentiableAt IG IG (fun g : G ↦ g⁻¹) 1 :=
    (contMDiff_inv IG ∞).mdifferentiableAt (by simp)
  rw [rightFundamentalVectorField_apply, ← mfderiv_comp_apply_of_eq (1 : G) hf
    (mdifferentiableAt_orbit (n := ∞) (by simp) x 1) (by simp), hfun,
    mfderiv_comp_apply_of_eq (1 : G) horbit hinv inv_one,
    GroupLieAlgebra.mfderiv_inv_one_apply, map_neg, fundamentalVectorField_apply]
  -- Both sides negate the same vector, once in `TangentSpace I (f x)` and once in the model space
  -- `E` it abbreviates.
  rfl

variable [ContMDiffSMul IG I ∞ G M]

/-- **Connection forms pulled back from a left action.** Let `A` be a `𝔤`-valued one-form on a
manifold with a smooth left action of `G` such that `A(ξ_M) = -ξ` and `(a • ·)^* A = Ad(a) ∘ A`.
For a smooth map `f` from the total space of a principal `G`-bundle with `f (x · g) = g⁻¹ • f x`,
the pullback `f^* A` is a connection form. -/
theorem isConnectionForm_mpullback_of_apply_op_smul_eq_inv_smul {A : SmoothForm I M EG 1}
    (hAξ : ∀ (y : M) (ξ : GroupLieAlgebra IG G), A.val y ![fundamentalVectorField I ξ y] = -ξ)
    (hAg : ∀ a : G, SmoothForm.mpullback (fun y : M ↦ a • y)
        (ContMDiffSMul.contMDiff_const_smul (I := IG) a) A =
      SmoothForm.mapCoeff (F := EG) (G := EG) (Lie.adjointContinuousLinearMap (I := IG) a) A)
    {f : ManifoldTotalSpace G P → M} (hf : ContMDiff (IB.prod IG) I ∞ f)
    (hfg : ∀ (x : ManifoldTotalSpace G P) (g : G), f (op g • x) = g⁻¹ • f x) :
    IsConnectionForm (SmoothForm.mpullback f hf A) := by
  refine ⟨fun x ξ ↦ ?_, fun g x v ↦ ?_⟩
  · rw [SmoothForm.mpullback_apply_one,
      mfderiv_rightFundamentalVectorField_of_apply_op_smul_eq_inv_smul
      ((hf x).mdifferentiableAt (by simp))
      ((ContMDiffSMul.contMDiff_smul_const (I := IG) (n := ∞) (f x) 1).mdifferentiableAt (by simp))
      (hfg x) ξ, ← neg_one_smul ℝ (fundamentalVectorField I ξ (f x)),
      ContinuousAlternatingMap.vecCons_smul, hAξ]
    -- The value `-(-ξ)` is read in the model space `EG`, which is the Lie algebra.
    exact (neg_one_smul ℝ (-ξ : EG)).trans (neg_neg ξ)
  · -- `f ∘ R_g = (g⁻¹ • ·) ∘ f`, so the differential of `f` at `x · g` after that of `R_g` is the
    -- differential of the action of `g⁻¹` after that of `f`.
    have hsmul : MDifferentiableAt I I (fun y : M ↦ g⁻¹ • y) (f x) :=
      (ContMDiffSMul.contMDiff_const_smul (I := IG) (n := ∞) g⁻¹ (f x)).mdifferentiableAt
        (by simp)
    have hcomp : HasMFDerivAt (IB.prod IG) I (f ∘ fun y ↦ op g • y) x
        ((mfderiv I I (fun y : M ↦ g⁻¹ • y) (f x)).comp (mfderiv (IB.prod IG) I f x)) :=
      (hsmul.hasMFDerivAt.comp x ((hf x).mdifferentiableAt (by simp)).hasMFDerivAt
        ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ hfg y g)
    have hv : mfderiv (IB.prod IG) I f (op g • x)
        (mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x v) =
          mfderiv I I (fun y : M ↦ g⁻¹ • y) (f x) (mfderiv (IB.prod IG) I f x v) := by
      rw [← mfderiv_comp_apply_of_eq x ((hf _).mdifferentiableAt (by simp))
        ((contMDiff_const_smul (I := IB.prod IG) (n := ∞) (op g) x).mdifferentiableAt (by simp))
        rfl, hcomp.mfderiv]
      rfl
    -- The equivariance of `A` under `g⁻¹`, read at `f x`.
    have hA : A.val (g⁻¹ • f x) ![mfderiv I I (fun y : M ↦ g⁻¹ • y) (f x)
        (mfderiv (IB.prod IG) I f x v)] =
          Lie.adjointContinuousLinearMap (I := IG) g⁻¹ (A.val (f x) ![mfderiv (IB.prod IG) I f x v])
        := by
      have h := congrArg
        (fun α : SmoothForm I M EG 1 ↦ α.val (f x) ![mfderiv (IB.prod IG) I f x v]) (hAg g⁻¹)
      rw [SmoothForm.mpullback_apply_one, SmoothForm.coe_mapCoeff (F := EG) (G := EG)
        (Lie.adjointContinuousLinearMap (I := IG) g⁻¹)] at h
      exact h.trans (RoughForm.mapCoeff_apply _ _ _ _)
    rw [SmoothForm.mpullback_apply_one, SmoothForm.mpullback_apply_one, hv, hfg x g, hA]

end TauCeti.PrincipalBundle
