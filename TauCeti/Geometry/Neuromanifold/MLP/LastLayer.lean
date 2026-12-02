/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Neuromanifold.MLP.Append
public import TauCeti.Geometry.Neuromanifold.MLP.Composition

/-!
# Splitting off the last layer of an MLP

An MLP specification `A` of depth `L + 2` splits, by `MLPSpec.splitParameters` at its last hidden
layer, into its first `L + 1` layers `A.lowerLayers` and a one-layer upper part. Read as a model
on the parameters of its first `L + 1` layers and of its last layer, `A.realize` is the
composition model of three models: the realization of `A.lowerLayers`, the coordinatewise
activation layer of the junction activation `A.junctionActivation` (with its one-point parameter
space), and the dense affine layer of the last layer
(`realize_eq_compose_comp_lastLayerParameters`). The bias-free realization is the same composite
with the linear layer `Matrix.mulVec` in place of the dense layer
(`realizeWeights_eq_compose_comp_lastLayerWeights`).

The depth is written `L + 1 + 1` in the statements, which is `L + 2` by definition, so that the
splitting API of `MLPSpec.splitParameters`, stated for depth `(L + 1) + (M + 1)`, applies with
`M = 0` without naming `M`.

The parameter identifications `lastLayerParameters` and `lastLayerWeights` only reassociate the
parameter products: they are `splitParameters` and `splitWeights` followed by the identification
of the parameters of the one-layer upper part with a single weight-bias pair, or a single weight
matrix, and by the insertion of the trivial parameter of the activation layer.

This is the last-layer counterpart of the first-layer splitting `MLPSpec.realize_comp_consEquiv`.

The layer-by-layer reading of a network as a composite of realization maps follows
Marchetti–Shahverdi–Mereta–Trager–Kohn,
*Algebra Unveils Deep Learning — An Invitation to Neuroalgebraic Geometry*,
[arXiv:2501.18915v2](https://arxiv.org/abs/2501.18915v2), §3, equation (2).
-/

public section

namespace TauCeti.Neuromanifold

namespace MLPSpec

variable {K : Type*} {L : ℕ}

/-- The affine parameters of an MLP specification of depth `L + 2`, as the parameters of the
composition of its first `L + 1` layers, the junction activation layer (with its one-point
parameter space) and the dense last layer. -/
def lastLayerParameters (A : MLPSpec K (L + 1 + 1)) :
    A.Parameters ≃ (A.lowerLayers.Parameters × Unit) ×
      (Matrix (Fin (A.width (Fin.last (L + 2)))) (Fin (A.lowerLayers.width (Fin.last (L + 1)))) K ×
        (Fin (A.width (Fin.last (L + 2))) → K)) :=
  A.splitParameters.trans
    (Equiv.prodCongr (Equiv.prodPUnit _).symm (Equiv.piUnique fun i : Fin 1 =>
      Matrix (Fin (A.width (Fin.natAdd (L + 1) i.succ)))
          (Fin (A.width (Fin.natAdd (L + 1) i.castSucc))) K ×
        (Fin (A.width (Fin.natAdd (L + 1) i.succ)) → K)))

/-- The lower part of `lastLayerParameters` is the lower part of `splitParameters`, paired with
the trivial parameter of the activation layer. -/
theorem lastLayerParameters_apply_fst (A : MLPSpec K (L + 1 + 1)) (θ : A.Parameters) :
    (A.lastLayerParameters θ).1 = ((A.splitParameters θ).1, ()) := (rfl)

/-- The first component of `lastLayerParameters` records the parameters of the first `L + 1`
layers. -/
@[simp]
theorem lastLayerParameters_apply_fst_fst (A : MLPSpec K (L + 1 + 1)) (θ : A.Parameters)
    (i : Fin (L + 1)) : (A.lastLayerParameters θ).1.1 i = θ i.castSucc :=
  A.splitParameters_apply_fst θ i

/-- The second component of `lastLayerParameters` is the weight-bias pair of the last layer. -/
@[simp]
theorem lastLayerParameters_apply_snd (A : MLPSpec K (L + 1 + 1)) (θ : A.Parameters) :
    (A.lastLayerParameters θ).2 = θ (Fin.last (L + 1)) :=
  A.splitParameters_apply_snd θ 0

/-- Parameters joined by `lastLayerParameters` agree with the given parameters on the first
`L + 1` layers. -/
@[simp]
theorem lastLayerParameters_symm_apply_castSucc (A : MLPSpec K (L + 1 + 1))
    (p : (A.lowerLayers.Parameters × Unit) ×
      (Matrix (Fin (A.width (Fin.last (L + 2)))) (Fin (A.lowerLayers.width (Fin.last (L + 1)))) K ×
        (Fin (A.width (Fin.last (L + 2))) → K)))
    (i : Fin (L + 1)) : A.lastLayerParameters.symm p i.castSucc = p.1.1 i :=
  (lastLayerParameters_apply_fst_fst A _ i).symm.trans
    (congrArg (fun q => q.1.1 i) (A.lastLayerParameters.apply_symm_apply p))

/-- Parameters joined by `lastLayerParameters` have the given last layer. -/
@[simp]
theorem lastLayerParameters_symm_apply_last (A : MLPSpec K (L + 1 + 1))
    (p : (A.lowerLayers.Parameters × Unit) ×
      (Matrix (Fin (A.width (Fin.last (L + 2)))) (Fin (A.lowerLayers.width (Fin.last (L + 1)))) K ×
        (Fin (A.width (Fin.last (L + 2))) → K))) :
    A.lastLayerParameters.symm p (Fin.last (L + 1)) = p.2 :=
  (lastLayerParameters_apply_snd A _).symm.trans
    (congrArg Prod.snd (A.lastLayerParameters.apply_symm_apply p))

/-- The bias-free parameters of an MLP specification of depth `L + 2`, as the parameters of the
composition of its first `L + 1` layers, the junction activation layer (with its one-point
parameter space) and the linear last layer. -/
def lastLayerWeights (A : MLPSpec K (L + 1 + 1)) :
    A.Weights ≃ (A.lowerLayers.Weights × Unit) ×
      Matrix (Fin (A.width (Fin.last (L + 2)))) (Fin (A.lowerLayers.width (Fin.last (L + 1)))) K :=
  A.splitWeights.trans
    (Equiv.prodCongr (Equiv.prodPUnit _).symm (Equiv.piUnique fun i : Fin 1 =>
      Matrix (Fin (A.width (Fin.natAdd (L + 1) i.succ)))
        (Fin (A.width (Fin.natAdd (L + 1) i.castSucc))) K))

/-- The lower part of `lastLayerWeights` is the lower part of `splitWeights`, paired with the
trivial parameter of the activation layer. -/
theorem lastLayerWeights_apply_fst (A : MLPSpec K (L + 1 + 1)) (w : A.Weights) :
    (A.lastLayerWeights w).1 = ((A.splitWeights w).1, ()) := (rfl)

/-- The first component of `lastLayerWeights` records the weights of the first `L + 1`
layers. -/
@[simp]
theorem lastLayerWeights_apply_fst_fst (A : MLPSpec K (L + 1 + 1)) (w : A.Weights)
    (i : Fin (L + 1)) : (A.lastLayerWeights w).1.1 i = w i.castSucc :=
  A.splitWeights_apply_fst w i

/-- The second component of `lastLayerWeights` is the weight matrix of the last layer. -/
@[simp]
theorem lastLayerWeights_apply_snd (A : MLPSpec K (L + 1 + 1)) (w : A.Weights) :
    (A.lastLayerWeights w).2 = w (Fin.last (L + 1)) :=
  A.splitWeights_apply_snd w 0

/-- Weights joined by `lastLayerWeights` agree with the given weights on the first `L + 1`
layers. -/
@[simp]
theorem lastLayerWeights_symm_apply_castSucc (A : MLPSpec K (L + 1 + 1))
    (p : (A.lowerLayers.Weights × Unit) ×
      Matrix (Fin (A.width (Fin.last (L + 2)))) (Fin (A.lowerLayers.width (Fin.last (L + 1)))) K)
    (i : Fin (L + 1)) : A.lastLayerWeights.symm p i.castSucc = p.1.1 i :=
  (lastLayerWeights_apply_fst_fst A _ i).symm.trans
    (congrArg (fun q => q.1.1 i) (A.lastLayerWeights.apply_symm_apply p))

/-- Weights joined by `lastLayerWeights` have the given last weight matrix. -/
@[simp]
theorem lastLayerWeights_symm_apply_last (A : MLPSpec K (L + 1 + 1))
    (p : (A.lowerLayers.Weights × Unit) ×
      Matrix (Fin (A.width (Fin.last (L + 2)))) (Fin (A.lowerLayers.width (Fin.last (L + 1)))) K) :
    A.lastLayerWeights.symm p (Fin.last (L + 1)) = p.2 :=
  (lastLayerWeights_apply_snd A _).symm.trans
    (congrArg Prod.snd (A.lastLayerWeights.apply_symm_apply p))

/-- On zero-bias parameters, `lastLayerParameters` is `lastLayerWeights` with zero biases. -/
@[simp]
theorem lastLayerParameters_zeroBias [Zero K] (A : MLPSpec K (L + 1 + 1)) (w : A.Weights) :
    A.lastLayerParameters (A.zeroBias w) =
      ((A.lowerLayers.zeroBias (A.lastLayerWeights w).1.1, ()), ((A.lastLayerWeights w).2, 0)) := by
  refine Prod.ext ?_ ?_
  · rw [lastLayerParameters_apply_fst, lastLayerWeights_apply_fst, splitParameters_zeroBias]
  · rw [lastLayerParameters_apply_snd, lastLayerWeights_apply_snd]
    exact zeroBias_apply _ _ _

section Evaluation

variable [NonUnitalNonAssocSemiring K]

/-- The affine realization of an MLP specification of depth `L + 2` is, through
`lastLayerParameters`, the composition model of the realization of its first `L + 1` layers, the
coordinatewise junction activation layer, and the dense last layer. -/
theorem realize_eq_compose_comp_lastLayerParameters (A : MLPSpec K (L + 1 + 1)) :
    A.realize =
      compose (compose A.lowerLayers.realize
          (Neuromanifold.activation A.junctionActivation)) dense ∘
        A.lastLayerParameters := by
  funext θ x
  rw [Function.comp_apply, realize_eq_upperLayers_realize, realize_depth_one_eq_dense]
  refine Eq.trans ?_ (compose_apply_apply _ _ _ x).symm
  refine Eq.trans ?_ (congrArg _ (compose_apply_apply _ _ _ x).symm)
  simp only [lastLayerParameters_apply_fst, lastLayerParameters_apply_snd,
    splitParameters_apply_snd, activation_def]
  -- The last layer is indexed by `Fin.natAdd (L + 1) 0`, which is `Fin.last (L + 1)`.
  rfl

/-- The bias-free realization of an MLP specification of depth `L + 2` is, through
`lastLayerWeights`, the composition model of the bias-free realization of its first `L + 1`
layers, the coordinatewise junction activation layer, and the linear last layer
`Matrix.mulVec`. -/
theorem realizeWeights_eq_compose_comp_lastLayerWeights (A : MLPSpec K (L + 1 + 1)) :
    A.realizeWeights =
      compose (compose A.lowerLayers.realizeWeights
          (Neuromanifold.activation A.junctionActivation)) Matrix.mulVec ∘
        A.lastLayerWeights := by
  funext w x
  rw [Function.comp_apply, realizeWeights_eq_upperLayers_realizeWeights, realizeWeights_depth_one]
  refine Eq.trans ?_ (compose_apply_apply _ _ _ x).symm
  refine Eq.trans ?_ (congrArg _ (compose_apply_apply _ _ _ x).symm)
  simp only [lastLayerWeights_apply_fst, lastLayerWeights_apply_snd, splitWeights_apply_snd,
    activation_def]
  -- As for `realize_eq_compose_comp_lastLayerParameters`.
  rfl

end Evaluation

end MLPSpec

end TauCeti.Neuromanifold
