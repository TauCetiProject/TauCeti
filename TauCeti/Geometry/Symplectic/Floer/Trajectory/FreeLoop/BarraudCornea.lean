/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.MooreEvaluation
public import TauCeti.Dynamics.Flow.BrokenOrbit.Path
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.FreeLoop.Compactification

/-!
# The Barraud–Cornea cocycle of Floer moduli spaces in an exact symplectic manifold

Let `ω = dα` be a nondegenerate exact two-form on a manifold `M`, which need not be compact, `H` a
time-dependent Hamiltonian and `J` a family of `ω`-tame almost complex structures, and let `Q ⊆ M`
be compact. Suppose that `H` has finitely many one-periodic orbits with values in `Q`; they need not
be contractible. The compactified moduli spaces of Floer trajectories with values in `Q`
(`TauCeti.SmoothTwoForm.floerBrokenCylinderSpace`) are spaces of broken orbits of the translation
flow on the Floer cylinders, whose rest points are the one-periodic orbits. This file evaluates them
into loops, and constructs the twisting cocycle of a twisting chain system on them.

A broken trajectory from `x` to `y`, parametrized by the action, is a Moore path of Floer cylinders
(`Flow.brokenOrbitPath`). Restricting each cylinder `u` to its loop `u(0, ·)`
(`TauCeti.SmoothTwoForm.floerCylinderLoop`) gives a Moore path in the free loop space
`C(AddCircle 1, M)` from the loop of `x` to the loop of `y`, of length the difference of the
actions. To obtain loops, map it by a map `θ` from the free loop space to a space `Y` that sends the
loops of all the orbits to one point `y₀`, such as the collapse of a tree through the orbits. The
evaluations into the Moore loops of `Y` are multiplicative along the composition maps of the moduli
spaces. So the push-forwards of the chains of a twisting chain system on the moduli spaces form a
twisting cocycle over the cubical chains of the Moore loop space.

The levels of the action on which the broken trajectories are recorded only have to avoid and to
separate the actions of the orbits in `Q`
(`TauCeti.SmoothTwoForm.IsNondegenerate.IsSeparatedFloerData`), so there is a finite set of levels
to which all of this applies
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_finite_isSeparatedFloerData`).
These assumptions and the composition maps of the moduli spaces
(`TauCeti.SmoothTwoForm.IsNondegenerate.IsSeparatedFloerData.brokenCylinderComp`) are in
`TauCeti.Geometry.Symplectic.Floer.Trajectory.FreeLoop.Compactification`.

For closed weakly exact manifolds and contractible orbits the analogous cocycle, for levels that are
dense between the actions, is `TauCeti.SmoothTwoForm.floerBarraudCorneaCocycle`. No transversality
is assumed, and the existence of chain systems representing the fundamental classes of the moduli
spaces is not proved here.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate.IsSeparatedFloerData`:

* `brokenCylinderPath`: the evaluation into Moore paths in the free loop space.
* `brokenCylinderEvaluation`: the evaluation into Moore loops.
* `barraudCorneaCocycle`: the twisting cocycle of a twisting chain system.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate.IsSeparatedFloerData`:

* `brokenCylinderPath_brokenCylinderComp`, `brokenCylinderEvaluation_brokenCylinderComp`: composites
  are evaluated to concatenations and to products.
* `barraudCorneaCocycle_m`: the entries of the cocycle are the push-forwards of the chains.
* `barraudCorneaCocycle_m_eq_zero_of_le`: the entry from `x` to `y` vanishes unless the action drops
  from `x` to `y`.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) **166** (2007), 657–722.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.3.
-/

public section

open Function Set
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {Q : Set M} {ι : Type*} {c : ι → ℝ}

namespace IsNondegenerate.IsSeparatedFloerData

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] {hω : ω.IsNondegenerate}
  (h : hω.IsSeparatedFloerData α H J Q c)

include h

/-! ### The evaluation into Moore paths of loops -/

/-- **The evaluation of the compactified moduli spaces into Moore paths** in the free loop space: a
broken trajectory from `p` to `q`, parametrized by the action, runs through its loops. -/
noncomputable def brokenCylinderPath (p q : floerCylinderSpace ω H J Q) :
    C(floerBrokenCylinderSpace ω α H J Q c p q, MoorePath C(AddCircle (1 : ℝ), M)) :=
  have := h.compactSpace_floerCylinderSpace
  ContinuousMap.comp ⟨MoorePath.map (floerCylinderLoop ω H J Q), MoorePath.continuous_map _⟩
    (Flow.brokenOrbitPath h.exactLoopAction_floerCylinderFlow_lt h.continuous_exactLoopAction
      h.exists_level_mem_Ioo_of_forall_eq h.finite_setOf_forall_floerCylinderFlow_eq)

variable {p q : floerCylinderSpace ω H J Q}

/-- The path of a broken trajectory is the path of a broken orbit of the translation flow, with
every cylinder restricted to its loop. -/
theorem brokenCylinderPath_apply [CompactSpace (floerCylinderSpace ω H J Q)]
    (w : floerBrokenCylinderSpace ω α H J Q c p q) :
    h.brokenCylinderPath p q w =
      (Flow.brokenOrbitPath h.exactLoopAction_floerCylinderFlow_lt h.continuous_exactLoopAction
        h.exists_level_mem_Ioo_of_forall_eq h.finite_setOf_forall_floerCylinderFlow_eq w).map
          (floerCylinderLoop ω H J Q) :=
  (rfl)

/-- The path of a broken trajectory from `p` to `q` starts at the loop of `p`. -/
@[simp]
theorem source_brokenCylinderPath (w : floerBrokenCylinderSpace ω α H J Q c p q) :
    (h.brokenCylinderPath p q w).source = floerCylinderLoop ω H J Q p := by
  have := h.compactSpace_floerCylinderSpace
  rw [h.brokenCylinderPath_apply, MoorePath.source_map, Flow.source_brokenOrbitPath]

/-- The path of a broken trajectory from `p` to `q` ends at the loop of `q`. -/
@[simp]
theorem target_brokenCylinderPath (w : floerBrokenCylinderSpace ω α H J Q c p q) :
    (h.brokenCylinderPath p q w).target = floerCylinderLoop ω H J Q q := by
  have := h.compactSpace_floerCylinderSpace
  rw [h.brokenCylinderPath_apply, MoorePath.target_map, Flow.target_brokenOrbitPath]

/-- The length of the path of a broken trajectory is the difference of the actions of its ends. -/
@[simp]
theorem length_brokenCylinderPath (w : floerBrokenCylinderSpace ω α H J Q c p q) :
    (h.brokenCylinderPath p q w).length = ((exactLoopAction α.val H fun t ↦ p.val (0, t)) -
      exactLoopAction α.val H fun t ↦ q.val (0, t)).toNNReal := by
  have := h.compactSpace_floerCylinderSpace
  rw [h.brokenCylinderPath_apply, MoorePath.length_map, Flow.length_brokenOrbitPath]

/-- The path of a broken trajectory passes through the loop of its record on the level `c i` at the
time `A_H(p) - c i`. -/
@[simp]
theorem brokenCylinderPath_apply_level (w : floerBrokenCylinderSpace ω α H J Q c p q)
    (i : c ⁻¹' Ioo (exactLoopAction α.val H fun t ↦ q.val (0, t))
      (exactLoopAction α.val H fun t ↦ p.val (0, t))) :
    h.brokenCylinderPath p q w
        ((exactLoopAction α.val H fun t ↦ p.val (0, t)) - c i).toNNReal =
      floerCylinderLoop ω H J Q (w.val i) := by
  have := h.compactSpace_floerCylinderSpace
  rw [h.brokenCylinderPath_apply, MoorePath.map_apply]
  exact congrArg _ (Flow.brokenOrbitPath_apply_level _ _ _ _ w i)

/-- **The path of a composite is the concatenation of the paths.** -/
theorem brokenCylinderPath_brokenCylinderComp
    (x y z : {u : floerCylinderSpace ω H J Q | ∀ s, floerCylinderFlow ω H J Q s u = u})
    (u : floerBrokenCylinderSpace ω α H J Q c x.val y.val)
    (v : floerBrokenCylinderSpace ω α H J Q c y.val z.val) :
    h.brokenCylinderPath x.val z.val (h.brokenCylinderComp x y z (u, v)) =
      (h.brokenCylinderPath x.val y.val u).trans (h.brokenCylinderPath y.val z.val v)
        (by simp) := by
  have := h.compactSpace_floerCylinderSpace
  simp only [h.brokenCylinderPath_apply, h.brokenCylinderComp_eq_brokenOrbitSpaceConcat,
    Flow.brokenOrbitPath_concat, MoorePath.map_trans]

/-! ### The evaluation into Moore loops and the twisting cocycle -/

variable {Y : Type*} [TopologicalSpace Y] {θ : C(C(AddCircle (1 : ℝ), M), Y)} {y₀ : Y}
  (hθ : ∀ x : {u : floerCylinderSpace ω H J Q | ∀ s, floerCylinderFlow ω H J Q s u = u},
    θ (floerCylinderLoop ω H J Q x.val) = y₀)

/-- **The evaluation of the compactified moduli spaces into Moore loops**: the Moore path of loops
of a broken trajectory, mapped by `θ`, which sends the loops of all the orbits to `y₀`. -/
noncomputable def brokenCylinderEvaluation
    (x y : {u : floerCylinderSpace ω H J Q | ∀ s, floerCylinderFlow ω H J Q s u = u}) :
    C(floerBrokenCylinderSpace ω α H J Q c x.val y.val, MooreLoopSpace Y y₀) :=
  mooreLoopEvaluation (e := fun x y ↦ h.brokenCylinderPath x.val y.val)
    (c := fun x ↦ floerCylinderLoop ω H J Q x.val) (fun _ _ ↦ h.source_brokenCylinderPath)
    (fun _ _ ↦ h.target_brokenCylinderPath) hθ x y

/-- The Moore loop of a broken trajectory is its Moore path of loops, mapped by `θ`. -/
@[simp]
theorem toMoorePath_brokenCylinderEvaluation
    (x y : {u : floerCylinderSpace ω H J Q | ∀ s, floerCylinderFlow ω H J Q s u = u})
    (w : floerBrokenCylinderSpace ω α H J Q c x.val y.val) :
    (h.brokenCylinderEvaluation hθ x y w).toMoorePath =
      (h.brokenCylinderPath x.val y.val w).map θ :=
  toMoorePath_mooreLoopEvaluation ..

/-- **The evaluation into Moore loops is multiplicative** along the composition maps. -/
theorem brokenCylinderEvaluation_brokenCylinderComp
    (x y z : {u : floerCylinderSpace ω H J Q | ∀ s, floerCylinderFlow ω H J Q s u = u})
    (u : floerBrokenCylinderSpace ω α H J Q c x.val y.val)
    (v : floerBrokenCylinderSpace ω α H J Q c y.val z.val) :
    h.brokenCylinderEvaluation hθ x z (h.brokenCylinderComp x y z (u, v)) =
      h.brokenCylinderEvaluation hθ x y u * h.brokenCylinderEvaluation hθ y z v :=
  mooreLoopEvaluation_mul _ _ hθ h.brokenCylinderPath_brokenCylinderComp x y z u v

variable {R : Type*} [CommRing R]
  [Fintype {u : floerCylinderSpace ω H J Q | ∀ s, floerCylinderFlow ω H J Q s u = u}]
  {ind : {u : floerCylinderSpace ω H J Q | ∀ s, floerCylinderFlow ω H J Q s u = u} → ℤ}

/-- **The Barraud–Cornea cocycle** of a twisting chain system `S` on the compactified moduli spaces
of Floer trajectories with values in `Q`, graded by `ind`: the push-forwards of its chains along the
evaluations into the Moore loops at `y₀`. It is the cocycle
`TauCeti.TwistingChainSystem.mooreTwistingCocycle` of the evaluations into Moore paths. -/
@[expose] noncomputable def barraudCorneaCocycle
    (S : TwistingChainSystem ind h.brokenCylinderComp R) :
    TwistingCocycle (R := R) (A := loopChainAlgebra Y y₀ R)
      (cubicalChainGrading (MooreLoopSpace Y y₀) R)
      (cubicalChainDifferential (MooreLoopSpace Y y₀) R)
      {u : floerCylinderSpace ω H J Q | ∀ s, floerCylinderFlow ω H J Q s u = u} ind :=
  S.mooreTwistingCocycle (e := fun x y ↦ h.brokenCylinderPath x.val y.val)
    (c := fun x ↦ floerCylinderLoop ω H J Q x.val) (fun _ _ ↦ h.source_brokenCylinderPath)
    (fun _ _ ↦ h.target_brokenCylinderPath) hθ h.brokenCylinderPath_brokenCylinderComp

/-- The Barraud–Cornea cocycle is the cocycle `TauCeti.TwistingChainSystem.mooreTwistingCocycle` of
the evaluations into Moore paths, through which it reaches the general API, such as naturality in
the target of `θ` (`TauCeti.TwistingChainSystem.map_loopChainMap_mooreTwistingCocycle`). -/
theorem barraudCorneaCocycle_eq_mooreTwistingCocycle
    (S : TwistingChainSystem ind h.brokenCylinderComp R) :
    h.barraudCorneaCocycle hθ S =
      S.mooreTwistingCocycle (e := fun x y ↦ h.brokenCylinderPath x.val y.val)
        (c := fun x ↦ floerCylinderLoop ω H J Q x.val) (fun _ _ ↦ h.source_brokenCylinderPath)
        (fun _ _ ↦ h.target_brokenCylinderPath) hθ h.brokenCylinderPath_brokenCylinderComp :=
  rfl

/-- The entry of the Barraud–Cornea cocycle at `(x, y)` is the push-forward of the chain of the
compactified moduli space from `x` to `y`. -/
@[simp]
theorem barraudCorneaCocycle_m (S : TwistingChainSystem ind h.brokenCylinderComp R)
    (x y : {u : floerCylinderSpace ω H J Q | ∀ s, floerCylinderFlow ω H J Q s u = u}) :
    (h.barraudCorneaCocycle hθ S).m x y =
      cubicalChainSumMap R (h.brokenCylinderEvaluation hθ x y) (S.chain x y) :=
  S.mooreTwistingCocycle_m ..

/-- **The Barraud–Cornea cocycle decreases the action**: its entry from `x` to `y` vanishes when the
action of `x` is at most that of `y`, since there are no broken trajectories from `x` to `y`. -/
theorem barraudCorneaCocycle_m_eq_zero_of_le (S : TwistingChainSystem ind h.brokenCylinderComp R)
    {x y : {u : floerCylinderSpace ω H J Q | ∀ s, floerCylinderFlow ω H J Q s u = u}}
    (hxy : (exactLoopAction α.val H fun t ↦ x.val.val (0, t)) ≤
      exactLoopAction α.val H fun t ↦ y.val.val (0, t)) :
    (h.barraudCorneaCocycle hθ S).m x y = 0 := by
  have : IsEmpty (floerBrokenCylinderSpace ω α H J Q c x.val y.val) :=
    isEmpty_coe_sort.2 <| Flow.brokenOrbitSpace_eq_empty_of_le
      h.exactLoopAction_floerCylinderFlow_lt h.continuous_exactLoopAction hxy
  rw [h.barraudCorneaCocycle_m, Subsingleton.elim (S.chain x y) 0, map_zero]

end IsNondegenerate.IsSeparatedFloerData

end TauCeti.SmoothTwoForm
