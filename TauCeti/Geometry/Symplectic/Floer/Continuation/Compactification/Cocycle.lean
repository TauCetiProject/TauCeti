/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.ContinuationChainSystem
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactification
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.FreeLoop.BarraudCornea
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Exact.ShiftedCylinder

/-!
# The continuation cocycle of Floer moduli spaces

Let `ω = dα` be a nondegenerate exact two-form on a manifold `M`, let `Q ⊆ M` be compact, and let
`(G, J)` be a homotopy of Floer data from `(H₀, J₀)` to `(H₁, J₁)`. The compactified moduli spaces
`N(p, q)` of continuation cylinders with values in `Q`, from a one-periodic orbit `p` of `H₀` to a
one-periodic orbit `q` of `H₁`
(`TauCeti.SmoothTwoForm.IsNondegenerate.IsTiltedFloerHomotopy.brokenContinuationSpace`), have
composition maps with the compactified moduli spaces of Floer trajectories of both ends. This file
evaluates them into loops, and so carries a continuation chain system on them to a continuation
cocycle between the Barraud–Cornea cocycles of the two ends. Its continuation map
(`TauCeti.ContinuationCocycle.continuationHom`) compares the twisted complexes of the two ends with
coefficients in any DG local system.

## The evaluation

A point of `N(p, q)` is a broken orbit of the translation flow on the space of shifted cylinders
`(σ, u)`, along which the tilted action `A(σ, u) - m tanh σ` decreases. Parametrized by the tilted
action it is a Moore path of shifted cylinders (`Flow.brokenOrbitPath`). Restricting each pair
`(σ, u)` to the loop `u(0, ·)` gives a Moore path in the free loop space from the loop of `p` to the
loop of `q`. Its length is the difference of the actions of `p` and `q` plus `2m`.

A Floer cylinder `u` of an end has the same loop as its shifted cylinder `(∓∞, u)`, and the tilted
action over an end is the action of the end up to a constant. So the path of a broken continuation
cylinder that breaks over an end is the concatenation of the path of a broken Floer trajectory of
this end and the path of a broken continuation cylinder. The paths of the ends do not depend on the
homotopy nor on the tilt `m`. Hence mapping by a map `θ` from the free loop space to a space `Y`
that sends the loops of the orbits of both ends to one point `y₀` gives evaluations into Moore loops
that are multiplicative along both kinds of composition maps.

The continuation chain system is an input: fundamental chains of the spaces `N(p, q)` are not
constructed here, and no transversality is assumed.

## Main definitions

* `TauCeti.SmoothTwoForm.shiftedCylinderLoop`: the loop `u(0, ·)` of a shifted cylinder `(σ, u)`.

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate.IsTiltedFloerHomotopy`:

* `brokenContinuationPath`: the evaluation of the compactified moduli spaces of continuation
  cylinders into Moore paths in the free loop space.
* `brokenContinuationEvaluation`: the evaluation into Moore loops.
* `continuationCocycle`: the continuation cocycle of a continuation chain system.

## Main results

In the same namespace:

* `brokenContinuationPath_brokenContinuationSpaceSourceComp`,
  `brokenContinuationPath_brokenContinuationSpaceTargetComp`: the path of a composite is the
  concatenation of the paths.
* `brokenContinuationEvaluation_brokenContinuationSpaceSourceComp`,
  `brokenContinuationEvaluation_brokenContinuationSpaceTargetComp`: the evaluation into Moore loops
  is multiplicative.
* `continuationCocycle_ν`: the entries of the continuation cocycle are the push-forwards of the
  chains.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Definition 3.17 and Propositions 3.18 and
  3.19 (continuation cocycles).
-/

public section

open Function Set
open scoped Manifold NNReal

namespace TauCeti.SmoothTwoForm

open Floer

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {r : ℝ≥0} {G : ℝ × ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {Q : Set M}
  {H₀ H₁ : ℝ → M → ℝ} {J₀ J₁ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {ι₀ ι₁ : Type*} {c₀ : ι₀ → ℝ} {c₁ : ι₁ → ℝ} {m : ℝ}

/-! ### The loop of a shifted cylinder -/

/-- **The loop `u(0, ·)` of a shifted cylinder `(σ, u)`**, as a continuous map to the free loop
space. -/
noncomputable def shiftedCylinderLoop (ω : SmoothTwoForm I M) (r : ℝ≥0) (G : ℝ × ℝ → M → ℝ)
    (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (Q : Set M) :
    C(shiftedCylinderSpace ω r G J Q, C(AddCircle (1 : ℝ), M)) :=
  AddCircle.liftCurry (fun z ↦ z.1.val.2 (0, z.2))
    (continuous_eval.comp ((continuous_snd.comp (continuous_subtypeVal.comp continuous_fst)).prodMk
      (continuous_const.prodMk continuous_snd)))
    fun x ↦ (isShiftedFloerCylinder_val x).apply_add_one 0

/-- The loop of the shifted cylinder `(σ, u)` is `t ↦ u(0, t)`. -/
@[simp]
theorem shiftedCylinderLoop_apply_coe (x : shiftedCylinderSpace ω r G J Q) (t : ℝ) :
    shiftedCylinderLoop ω r G J Q x t = x.val.2 (0, t) :=
  AddCircle.liftCurry_apply_coe ..

variable [FiniteDimensional ℝ E] [I.Boundaryless] {hω : ω.IsNondegenerate}

/-- **The loop of a Floer cylinder of an end** is the loop of its shifted cylinder. -/
@[simp]
theorem IsNondegenerate.IsFloerHomotopy.shiftedCylinderLoop_endCylinder
    (h : hω.IsFloerHomotopy r G J) {σ : EReal} {H' : ℝ → M → ℝ}
    {J' : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hE : IsFloerEnd r G J σ H' J') (u : floerCylinderSpace ω H' J' Q) :
    shiftedCylinderLoop ω r G J Q (h.endCylinder hE u) = floerCylinderLoop ω H' J' Q u :=
  TauCeti.AddCircle.continuousMap_ext_coe fun t ↦ by simp

namespace IsNondegenerate.IsTiltedFloerHomotopy

variable [T2Space M] (h : hω.IsTiltedFloerHomotopy α r G J Q H₀ J₀ H₁ J₁ c₀ c₁ m)
  (h₀ : hω.IsSeparatedFloerData α H₀ J₀ Q c₀) (h₁ : hω.IsSeparatedFloerData α H₁ J₁ Q c₁)

/-! ### The evaluation into Moore paths of loops -/

section Path

omit [T2Space M] in
/-- The record of a broken continuation cylinder is a record of a broken orbit of the flow of
shifted cylinders. -/
private theorem coe_mem_brokenOrbitSpace {p : floerCylinderSpace ω H₀ J₀ Q}
    {q : floerCylinderSpace ω H₁ J₁ Q} (w : h.brokenContinuationSpace p q) :
    w.val ∈ Flow.brokenOrbitSpace (shiftedCylinderFlow ω r G J Q)
      (fun x ↦ tiltedAction α r G m x.val) (tiltedLevels c₀ c₁ m) (h.endCylinder h.left p)
      (h.endCylinder h.right q) :=
  h.brokenContinuationSpace_eq_brokenOrbitSpace ▸ w.property

/-- **The evaluation of the compactified moduli spaces of continuation cylinders into Moore paths**
in the free loop space: a broken continuation cylinder from `p` to `q`, parametrized by the tilted
action, runs through its loops. -/
noncomputable def brokenContinuationPath (p : floerCylinderSpace ω H₀ J₀ Q)
    (q : floerCylinderSpace ω H₁ J₁ Q) :
    C(h.brokenContinuationSpace p q, MoorePath C(AddCircle (1 : ℝ), M)) :=
  have := h.compactSpace_shiftedCylinderSpace h.mextDeriv_eq h.isCompact
  ContinuousMap.comp ⟨MoorePath.map (shiftedCylinderLoop ω r G J Q), MoorePath.continuous_map _⟩ <|
    (Flow.brokenOrbitPath h.tiltedAction_lt
      (h.continuous_tiltedAction h.mextDeriv_eq h.isCompact m)
      (h.exists_tiltedLevels_mem_Ioo h₀.exists_level_mem_Ioo h₁.exists_level_mem_Ioo)
      (h.finite_setOf_forall_shiftedCylinderFlow_eq h.left h.right h₀.finite h₁.finite)).comp
      ⟨fun w ↦ ⟨w.val, h.coe_mem_brokenOrbitSpace w⟩, continuous_subtypeVal.subtype_mk _⟩

variable {p : floerCylinderSpace ω H₀ J₀ Q} {q : floerCylinderSpace ω H₁ J₁ Q}

/-- The path of a broken continuation cylinder is the path of a broken orbit of the flow of shifted
cylinders, with every shifted cylinder restricted to its loop. -/
theorem brokenContinuationPath_apply [CompactSpace (shiftedCylinderSpace ω r G J Q)]
    (w : h.brokenContinuationSpace p q) :
    h.brokenContinuationPath h₀ h₁ p q w =
      (Flow.brokenOrbitPath h.tiltedAction_lt
        (h.continuous_tiltedAction h.mextDeriv_eq h.isCompact m)
        (h.exists_tiltedLevels_mem_Ioo h₀.exists_level_mem_Ioo h₁.exists_level_mem_Ioo)
        (h.finite_setOf_forall_shiftedCylinderFlow_eq h.left h.right h₀.finite h₁.finite)
        ⟨w.val, h.brokenContinuationSpace_eq_brokenOrbitSpace ▸ w.property⟩).map
          (shiftedCylinderLoop ω r G J Q) :=
  (rfl)

/-- The path of a broken continuation cylinder from `p` to `q` starts at the loop of `p`. -/
@[simp]
theorem source_brokenContinuationPath (w : h.brokenContinuationSpace p q) :
    (h.brokenContinuationPath h₀ h₁ p q w).source = floerCylinderLoop ω H₀ J₀ Q p := by
  have := h.compactSpace_shiftedCylinderSpace h.mextDeriv_eq h.isCompact
  rw [h.brokenContinuationPath_apply, MoorePath.source_map, Flow.source_brokenOrbitPath,
    h.shiftedCylinderLoop_endCylinder]

/-- The path of a broken continuation cylinder from `p` to `q` ends at the loop of `q`. -/
@[simp]
theorem target_brokenContinuationPath (w : h.brokenContinuationSpace p q) :
    (h.brokenContinuationPath h₀ h₁ p q w).target = floerCylinderLoop ω H₁ J₁ Q q := by
  have := h.compactSpace_shiftedCylinderSpace h.mextDeriv_eq h.isCompact
  rw [h.brokenContinuationPath_apply, MoorePath.target_map, Flow.target_brokenOrbitPath,
    h.shiftedCylinderLoop_endCylinder]

/-- The length of the path of a broken continuation cylinder from `p` to `q` is the action of `p`
for `H₀` minus the action of `q` for `H₁`, plus `2m`. -/
@[simp]
theorem length_brokenContinuationPath (w : h.brokenContinuationSpace p q) :
    (h.brokenContinuationPath h₀ h₁ p q w).length =
      ((exactLoopAction α.val H₀ fun t ↦ p.val (0, t)) -
        (exactLoopAction α.val H₁ fun t ↦ q.val (0, t)) + 2 * m).toNNReal := by
  have := h.compactSpace_shiftedCylinderSpace h.mextDeriv_eq h.isCompact
  rw [h.brokenContinuationPath_apply, MoorePath.length_map, Flow.length_brokenOrbitPath,
    h.tiltedAction_endCylinder, h.tiltedAction_endCylinder, EReal.tanh_bot, EReal.tanh_top]
  congr 1
  ring

/-- **The path of a composite breaking over `-∞`** is the concatenation of the path of the broken
Floer trajectory of `(H₀, J₀)` and the path of the broken continuation cylinder. -/
theorem brokenContinuationPath_brokenContinuationSpaceSourceComp
    (z : {z | ∀ s, floerCylinderFlow ω H₀ J₀ Q s z = z})
    (u : floerBrokenCylinderSpace ω α H₀ J₀ Q c₀ p z.val)
    (v : h.brokenContinuationSpace z.val q) :
    h.brokenContinuationPath h₀ h₁ p q (h.brokenContinuationSpaceSourceComp p z q (u, v)) =
      (h₀.brokenCylinderPath p z.val u).trans (h.brokenContinuationPath h₀ h₁ z.val q v)
        (by simp) := by
  have := h.compactSpace_shiftedCylinderSpace h.mextDeriv_eq h.isCompact
  have := h₀.compactSpace_floerCylinderSpace
  have he := h.isBrokenOrbitEmbedding_left
  have hcont := h.continuous_tiltedAction h.mextDeriv_eq h.isCompact m
  have hz := h.tiltedLevels_ne _ (he.forall_flow_apply_eq_iff.2 z.property)
  have hloop : (shiftedCylinderLoop ω r G J Q).comp ⟨_, he.isEmbedding.continuous⟩ =
      floerCylinderLoop ω H₀ J₀ Q :=
    ContinuousMap.ext fun _ ↦ h.shiftedCylinderLoop_endCylinder h.left _
  have key := congrArg (MoorePath.map (shiftedCylinderLoop ω r G J Q)) <|
    he.brokenOrbitPath_concatLeft h.tiltedAction_lt hcont
      (h.exists_tiltedLevels_mem_Ioo h₀.exists_level_mem_Ioo h₁.exists_level_mem_Ioo)
      (h.finite_setOf_forall_shiftedCylinderFlow_eq h.left h.right h₀.finite h₁.finite)
      h₀.exactLoopAction_floerCylinderFlow_lt h₀.continuous_exactLoopAction
      h₀.exists_level_mem_Ioo_of_forall_eq h₀.finite_setOf_forall_floerCylinderFlow_eq hz
      u ⟨v.val, h.coe_mem_brokenOrbitSpace v⟩
  simp only [MoorePath.map_trans, MoorePath.map_map, hloop] at key
  simp only [h.brokenContinuationPath_apply, h₀.brokenCylinderPath_apply]
  refine .trans ?_ key
  -- Both records are the concatenation of the records of `u` and `v`.
  congr 2
  refine Subtype.ext ?_
  rw [he.concatLeft_apply, Flow.coe_brokenOrbitSpaceConcat_apply]
  exact h.coe_brokenContinuationSpaceSourceComp_apply z (u, v)

/-- **The path of a composite breaking over `+∞`** is the concatenation of the path of the broken
continuation cylinder and the path of the broken Floer trajectory of `(H₁, J₁)`. -/
theorem brokenContinuationPath_brokenContinuationSpaceTargetComp
    (z : {z | ∀ s, floerCylinderFlow ω H₁ J₁ Q s z = z})
    (u : h.brokenContinuationSpace p z.val)
    (v : floerBrokenCylinderSpace ω α H₁ J₁ Q c₁ z.val q) :
    h.brokenContinuationPath h₀ h₁ p q (h.brokenContinuationSpaceTargetComp p z q (u, v)) =
      (h.brokenContinuationPath h₀ h₁ p z.val u).trans (h₁.brokenCylinderPath z.val q v)
        (by simp) := by
  have := h.compactSpace_shiftedCylinderSpace h.mextDeriv_eq h.isCompact
  have := h₁.compactSpace_floerCylinderSpace
  have he := h.isBrokenOrbitEmbedding_right
  have hcont := h.continuous_tiltedAction h.mextDeriv_eq h.isCompact m
  have hz := h.tiltedLevels_ne _ (he.forall_flow_apply_eq_iff.2 z.property)
  have hloop : (shiftedCylinderLoop ω r G J Q).comp ⟨_, he.isEmbedding.continuous⟩ =
      floerCylinderLoop ω H₁ J₁ Q :=
    ContinuousMap.ext fun _ ↦ h.shiftedCylinderLoop_endCylinder h.right _
  have key := congrArg (MoorePath.map (shiftedCylinderLoop ω r G J Q)) <|
    he.brokenOrbitPath_concatRight h.tiltedAction_lt hcont
      (h.exists_tiltedLevels_mem_Ioo h₀.exists_level_mem_Ioo h₁.exists_level_mem_Ioo)
      (h.finite_setOf_forall_shiftedCylinderFlow_eq h.left h.right h₀.finite h₁.finite)
      h₁.exactLoopAction_floerCylinderFlow_lt h₁.continuous_exactLoopAction
      h₁.exists_level_mem_Ioo_of_forall_eq h₁.finite_setOf_forall_floerCylinderFlow_eq hz
      ⟨u.val, h.coe_mem_brokenOrbitSpace u⟩ v
  simp only [MoorePath.map_trans, MoorePath.map_map, hloop] at key
  simp only [h.brokenContinuationPath_apply, h₁.brokenCylinderPath_apply]
  refine .trans ?_ key
  -- Both records are the concatenation of the records of `u` and `v`.
  congr 2
  refine Subtype.ext ?_
  rw [he.concatRight_apply, Flow.coe_brokenOrbitSpaceConcat_apply]
  exact h.coe_brokenContinuationSpaceTargetComp_apply z (u, v)

end Path

/-! ### The evaluation into Moore loops -/

variable {Y : Type*} [TopologicalSpace Y] {θ : C(C(AddCircle (1 : ℝ), M), Y)} {y₀ : Y}
  (hθ₀ : ∀ x : {u : floerCylinderSpace ω H₀ J₀ Q | ∀ s, floerCylinderFlow ω H₀ J₀ Q s u = u},
    θ (floerCylinderLoop ω H₀ J₀ Q x.val) = y₀)
  (hθ₁ : ∀ x : {u : floerCylinderSpace ω H₁ J₁ Q | ∀ s, floerCylinderFlow ω H₁ J₁ Q s u = u},
    θ (floerCylinderLoop ω H₁ J₁ Q x.val) = y₀)

/-- **The evaluation of the compactified moduli spaces of continuation cylinders into Moore loops**:
the Moore path of loops of a broken continuation cylinder, mapped by `θ`, which sends the loops of
the orbits of both ends to `y₀`. -/
noncomputable def brokenContinuationEvaluation
    (x : {u : floerCylinderSpace ω H₀ J₀ Q | ∀ s, floerCylinderFlow ω H₀ J₀ Q s u = u})
    (y : {u : floerCylinderSpace ω H₁ J₁ Q | ∀ s, floerCylinderFlow ω H₁ J₁ Q s u = u}) :
    C(h.brokenContinuationSpace x.val y.val, MooreLoopSpace Y y₀) where
  toFun w := ⟨(h.brokenContinuationPath h₀ h₁ x.val y.val w).map θ,
    by rw [MoorePath.source_map, source_brokenContinuationPath, hθ₀],
    by rw [MoorePath.target_map, target_brokenContinuationPath, hθ₁]⟩
  continuous_toFun := MooreLoopSpace.isEmbedding_toMoorePath.continuous_iff.2 <|
    (MoorePath.continuous_map θ).comp (h.brokenContinuationPath h₀ h₁ x.val y.val).continuous

/-- The Moore loop of a broken continuation cylinder is its Moore path of loops, mapped by `θ`. -/
@[simp]
theorem toMoorePath_brokenContinuationEvaluation
    (x : {u : floerCylinderSpace ω H₀ J₀ Q | ∀ s, floerCylinderFlow ω H₀ J₀ Q s u = u})
    (y : {u : floerCylinderSpace ω H₁ J₁ Q | ∀ s, floerCylinderFlow ω H₁ J₁ Q s u = u})
    (w : h.brokenContinuationSpace x.val y.val) :
    (h.brokenContinuationEvaluation h₀ h₁ hθ₀ hθ₁ x y w).toMoorePath =
      (h.brokenContinuationPath h₀ h₁ x.val y.val w).map θ :=
  (rfl)

/-- **The evaluation into Moore loops is multiplicative when breaking over `-∞`.** This is the
hypothesis `hκ` of `TauCeti.ContinuationChainSystem.continuationCocycle`. -/
theorem brokenContinuationEvaluation_brokenContinuationSpaceSourceComp
    (x z : {u : floerCylinderSpace ω H₀ J₀ Q | ∀ s, floerCylinderFlow ω H₀ J₀ Q s u = u})
    (y : {u : floerCylinderSpace ω H₁ J₁ Q | ∀ s, floerCylinderFlow ω H₁ J₁ Q s u = u})
    (u : floerBrokenCylinderSpace ω α H₀ J₀ Q c₀ x.val z.val)
    (v : h.brokenContinuationSpace z.val y.val) :
    h.brokenContinuationEvaluation h₀ h₁ hθ₀ hθ₁ x y
        (h.brokenContinuationSpaceSourceComp x.val z y.val (u, v)) =
      h₀.brokenCylinderEvaluation hθ₀ x z u * h.brokenContinuationEvaluation h₀ h₁ hθ₀ hθ₁ z y v :=
  MooreLoopSpace.ext <| by
    simp only [MooreLoopSpace.toMoorePath_mul, toMoorePath_brokenContinuationEvaluation,
      IsSeparatedFloerData.toMoorePath_brokenCylinderEvaluation,
      brokenContinuationPath_brokenContinuationSpaceSourceComp, MoorePath.map_trans]

/-- **The evaluation into Moore loops is multiplicative when breaking over `+∞`.** This is the
hypothesis `hκ'` of `TauCeti.ContinuationChainSystem.continuationCocycle`. -/
theorem brokenContinuationEvaluation_brokenContinuationSpaceTargetComp
    (x : {u : floerCylinderSpace ω H₀ J₀ Q | ∀ s, floerCylinderFlow ω H₀ J₀ Q s u = u})
    (z y : {u : floerCylinderSpace ω H₁ J₁ Q | ∀ s, floerCylinderFlow ω H₁ J₁ Q s u = u})
    (u : h.brokenContinuationSpace x.val z.val)
    (v : floerBrokenCylinderSpace ω α H₁ J₁ Q c₁ z.val y.val) :
    h.brokenContinuationEvaluation h₀ h₁ hθ₀ hθ₁ x y
        (h.brokenContinuationSpaceTargetComp x.val z y.val (u, v)) =
      h.brokenContinuationEvaluation h₀ h₁ hθ₀ hθ₁ x z u * h₁.brokenCylinderEvaluation hθ₁ z y v :=
  MooreLoopSpace.ext <| by
    simp only [MooreLoopSpace.toMoorePath_mul, toMoorePath_brokenContinuationEvaluation,
      IsSeparatedFloerData.toMoorePath_brokenCylinderEvaluation,
      brokenContinuationPath_brokenContinuationSpaceTargetComp, MoorePath.map_trans]

/-! ### The continuation cocycle -/

variable {R : Type*} [CommRing R]
  [Fintype {u : floerCylinderSpace ω H₀ J₀ Q | ∀ s, floerCylinderFlow ω H₀ J₀ Q s u = u}]
  [Fintype {u : floerCylinderSpace ω H₁ J₁ Q | ∀ s, floerCylinderFlow ω H₁ J₁ Q s u = u}]
  {ind₀ : {u : floerCylinderSpace ω H₀ J₀ Q | ∀ s, floerCylinderFlow ω H₀ J₀ Q s u = u} → ℤ}
  {ind₁ : {u : floerCylinderSpace ω H₁ J₁ Q | ∀ s, floerCylinderFlow ω H₁ J₁ Q s u = u} → ℤ}
  {S₀ : TwistingChainSystem ind₀ h₀.brokenCylinderComp R}
  {S₁ : TwistingChainSystem ind₁ h₁.brokenCylinderComp R}

/-- **The continuation cocycle of Floer moduli spaces.** Let `T` be a continuation chain system on
the compactified moduli spaces of continuation cylinders, from a twisting chain system `S₀` on the
moduli spaces of `(H₀, J₀)` to a twisting chain system `S₁` on those of `(H₁, J₁)`. The
push-forwards of its chains along the evaluations into the Moore loops at `y₀` form a continuation
cocycle from the Barraud–Cornea cocycle of `S₀` to that of `S₁`. When the chain systems are given by
fundamental chains of the moduli spaces, its continuation map
`TauCeti.ContinuationCocycle.continuationHom` is the continuation map of Floer complexes with DG
coefficients of the homotopy. -/
noncomputable def continuationCocycle
    (T : ContinuationChainSystem
      (fun x z y ↦ h.brokenContinuationSpaceSourceComp x.val z y.val)
      (fun x z y ↦ h.brokenContinuationSpaceTargetComp x.val z y.val) S₀ S₁) :
    ContinuationCocycle (h₀.barraudCorneaCocycle hθ₀ S₀) (h₁.barraudCorneaCocycle hθ₁ S₁) :=
  let ν := T.continuationCocycle (h.brokenContinuationEvaluation h₀ h₁ hθ₀ hθ₁)
    (h₀.brokenCylinderEvaluation_brokenCylinderComp hθ₀)
    (h₁.brokenCylinderEvaluation_brokenCylinderComp hθ₁)
    (h.brokenContinuationEvaluation_brokenContinuationSpaceSourceComp h₀ h₁ hθ₀ hθ₁)
    (h.brokenContinuationEvaluation_brokenContinuationSpaceTargetComp h₀ h₁ hθ₀ hθ₁)
  { ν := ν.ν
    mem_graded := ν.mem_graded
    continuation := fun x y ↦ by
      simpa only [IsSeparatedFloerData.barraudCorneaCocycle_eq_twistingCocycle] using
        ν.continuation x y }

/-- The entries of the continuation cocycle are the push-forwards of the chains of the continuation
chain system along the evaluations into Moore loops. -/
@[simp]
theorem continuationCocycle_ν
    (T : ContinuationChainSystem
      (fun x z y ↦ h.brokenContinuationSpaceSourceComp x.val z y.val)
      (fun x z y ↦ h.brokenContinuationSpaceTargetComp x.val z y.val) S₀ S₁)
    (x : {u : floerCylinderSpace ω H₀ J₀ Q | ∀ s, floerCylinderFlow ω H₀ J₀ Q s u = u})
    (y : {u : floerCylinderSpace ω H₁ J₁ Q | ∀ s, floerCylinderFlow ω H₁ J₁ Q s u = u}) :
    (h.continuationCocycle h₀ h₁ hθ₀ hθ₁ T).ν x y =
      cubicalChainSumMap R (h.brokenContinuationEvaluation h₀ h₁ hθ₀ hθ₁ x y) (T.chain x y) :=
  ContinuationChainSystem.continuationCocycle_ν ..

end IsNondegenerate.IsTiltedFloerHomotopy

end TauCeti.SmoothTwoForm
