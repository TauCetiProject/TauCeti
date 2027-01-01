/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.MooreEvaluation
public import TauCeti.Dynamics.Flow.BrokenOrbit.Path
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.FreeLoop.Compactification
public import TauCeti.Topology.Instances.AddCircle.Coe
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Exact.CylinderSpace
import TauCeti.Order.Interval.Set.Infinite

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
(`Flow.brokenOrbitPath`). Restricting each cylinder `u` to its loop `u(0, ·)` gives a Moore path in
the free loop space `C(AddCircle 1, M)` from the loop of `x` to the loop of `y`, of length the
difference of the actions. To obtain loops, map it by a map `θ` from the free loop space to a space
`Y` that sends the loops of all the orbits to one point `y₀`, such as the collapse of a tree through
the orbits. The evaluations into the Moore loops of `Y` are multiplicative along the composition
maps of the moduli spaces. So the push-forwards of the chains of a twisting chain system on the
moduli spaces form a twisting cocycle over the cubical chains of the Moore loop space.

The levels of the action on which the broken trajectories are recorded only have to avoid and to
separate the actions of the orbits in `Q`, so there is a finite set of levels to which all of this
applies (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_finite_isSeparatedFloerData`).

For closed weakly exact manifolds and contractible orbits the analogous cocycle, for levels that are
dense between the actions, is `TauCeti.SmoothTwoForm.floerBarraudCorneaCocycle`. No transversality
is assumed, and the existence of chain systems representing the fundamental classes of the moduli
spaces is not proved here.

## Main definitions

* `TauCeti.SmoothTwoForm.floerCylinderLoop`: the loop `u(0, ·)` of a Floer cylinder `u`.
* `TauCeti.SmoothTwoForm.IsNondegenerate.IsSeparatedFloerData`: the assumptions on the data, the
  compact set and the levels.

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate.IsSeparatedFloerData`:

* `brokenCylinderComp`: the composition maps of the moduli spaces between the rest points.
* `brokenCylinderPath`: the evaluation into Moore paths in the free loop space.
* `brokenCylinderEvaluation`: the evaluation into Moore loops.
* `barraudCorneaCocycle`: the twisting cocycle of a twisting chain system.

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.exists_finite_isSeparatedFloerData`: admissible finite sets
  of levels exist.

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

/-! ### The loop of a Floer cylinder -/

/-- **The loop `u(0, ·)` of a Floer cylinder `u`**, as a continuous map to the free loop space. -/
noncomputable def floerCylinderLoop (ω : SmoothTwoForm I M) (H : ℝ → M → ℝ)
    (J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (Q : Set M) :
    C(floerCylinderSpace ω H J Q, C(AddCircle (1 : ℝ), M)) :=
  AddCircle.liftCurry (fun z ↦ z.1.val (0, z.2))
    (continuous_eval.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_const.prodMk continuous_snd)))
    fun u ↦ (mem_floerCylinderSpace.1 u.property).1.apply_add_one 0

/-- The loop of the cylinder `u` is `t ↦ u(0, t)`. -/
@[simp]
theorem floerCylinderLoop_apply_coe (u : floerCylinderSpace ω H J Q) (t : ℝ) :
    floerCylinderLoop ω H J Q u t = u.val (0, t) :=
  AddCircle.liftCurry_apply_coe ..

/-! ### The data -/

variable [FiniteDimensional ℝ E]

/-- **Exact Floer data with separating levels.** The form `ω = dα` is exact, the set `Q` is compact
and contains finitely many one-periodic orbits of the smooth Hamiltonian `H`, the almost complex
structures `J` are smooth and tamed by `ω`, and the levels `c` avoid and separate the actions of the
orbits in `Q`. -/
structure IsNondegenerate.IsSeparatedFloerData (hω : ω.IsNondegenerate) (α : SmoothForm I M ℝ 1)
    (H : ℝ → M → ℝ) (J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (Q : Set M)
    (c : ι → ℝ) : Prop where
  /-- The form is exact, with primitive `α`. -/
  mextDeriv_eq : mextDeriv α.val = ω.val
  /-- The set `Q` is compact. -/
  isCompact : IsCompact Q
  /-- The Hamiltonians are smooth. -/
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H)
  /-- The almost complex structures are smooth in the charts of `M`. -/
  contDiffOn : ∀ β, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I β J)
    (univ ×ˢ (extChartAt I β).target)
  /-- The almost complex structures are tamed by `ω`. -/
  tames : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)
  /-- There are finitely many one-periodic orbits in `Q`. -/
  finite : {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∀ t, x t ∈ Q}.Finite
  /-- No level is the action of an orbit in `Q`. -/
  level_ne : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
    (∀ t, x t ∈ Q) → ∀ i, c i ≠ exactLoopAction α.val H x
  /-- There is a level between any two different actions of orbits in `Q`. -/
  exists_level_mem_Ioo : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
    (∀ t, x t ∈ Q) → ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      (∀ t, y t ∈ Q) → exactLoopAction α.val H x < exactLoopAction α.val H y →
        ∃ i, c i ∈ Ioo (exactLoopAction α.val H x) (exactLoopAction α.val H y)

/-- **Separating levels exist**, and finitely many are enough. -/
theorem IsNondegenerate.exists_finite_isSeparatedFloerData (hω : ω.IsNondegenerate)
    (hα : mextDeriv α.val = ω.val) (hQ : IsCompact Q)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H))
    (hJ : ∀ β, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I β J)
      (univ ×ˢ (extChartAt I β).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hfin :
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∀ t, x t ∈ Q}.Finite) :
    ∃ C : Set ℝ, C.Finite ∧ hω.IsSeparatedFloerData α H J Q ((↑) : C → ℝ) := by
  obtain ⟨C, hC, hdisj, hsep⟩ :=
    (hfin.image (exactLoopAction α.val H)).exists_finite_disjoint_inter_Ioo_nonempty
  refine ⟨C, hC, hα, hQ, hH, hJ, hJt, hfin, fun x hx hxQ i hi ↦
    disjoint_right.1 hdisj (mem_image_of_mem _ ⟨hx, hxQ⟩) (hi ▸ i.property),
    fun x hx hxQ y hy hyQ hxy ↦ ?_⟩
  obtain ⟨a, haC, ha⟩ := hsep _ (mem_image_of_mem _ ⟨hx, hxQ⟩) _ (mem_image_of_mem _ ⟨hy, hyQ⟩) hxy
  exact ⟨⟨a, haC⟩, ha⟩

namespace IsNondegenerate.IsSeparatedFloerData

variable {hω : ω.IsNondegenerate} (h : hω.IsSeparatedFloerData α H J Q c)

include h

/-- No level is the action of a rest point of the translation flow. -/
theorem level_ne_of_forall_eq {u : floerCylinderSpace ω H J Q}
    (hu : ∀ s, floerCylinderFlow ω H J Q s u = u) (i : ι) :
    c i ≠ exactLoopAction α.val H fun t ↦ u.val (0, t) :=
  h.level_ne _ (mem_periodicSolutions_of_floerCylinderFlow_eq hu)
    (fun _ ↦ (mem_floerCylinderSpace.1 u.property).2 _) i

/-- There is a level between any two different actions of rest points of the translation flow. -/
theorem exists_level_mem_Ioo_of_forall_eq (u v : floerCylinderSpace ω H J Q)
    (hu : ∀ s, floerCylinderFlow ω H J Q s u = u) (hv : ∀ s, floerCylinderFlow ω H J Q s v = v)
    (huv : (exactLoopAction α.val H fun t ↦ u.val (0, t)) <
      exactLoopAction α.val H fun t ↦ v.val (0, t)) :
    ∃ i, c i ∈ Ioo (exactLoopAction α.val H fun t ↦ u.val (0, t))
      (exactLoopAction α.val H fun t ↦ v.val (0, t)) :=
  h.exists_level_mem_Ioo _ (mem_periodicSolutions_of_floerCylinderFlow_eq hu)
    (fun _ ↦ (mem_floerCylinderSpace.1 u.property).2 _) _
    (mem_periodicSolutions_of_floerCylinderFlow_eq hv)
    (fun _ ↦ (mem_floerCylinderSpace.1 v.property).2 _) huv

variable [I.Boundaryless]

/-- The translation flow has finitely many rest points. -/
theorem finite_setOf_forall_floerCylinderFlow_eq :
    {u : floerCylinderSpace ω H J Q | ∀ s, floerCylinderFlow ω H J Q s u = u}.Finite :=
  have := h.finite.to_subtype
  (hω.stationaryCylinderEquiv (h.contMDiff.of_le (by simp)) J Q).finite_iff.2 ‹_›

variable [T2Space M]

/-- The action decreases strictly along the translation flow, away from its rest points. -/
theorem exactLoopAction_floerCylinderFlow_lt (u : floerCylinderSpace ω H J Q) (s : ℝ) (hs : 0 < s)
    (hu : floerCylinderFlow ω H J Q s u ≠ u) :
    exactLoopAction α.val H (fun t ↦ (floerCylinderFlow ω H J Q s u).val (0, t)) <
      exactLoopAction α.val H fun t ↦ u.val (0, t) :=
  hω.exactLoopAction_floerCylinderFlow_lt h.mextDeriv_eq h.contMDiff h.contDiffOn h.tames u s hs hu

/-- The action of the loop at `s = 0` is continuous on the space of Floer cylinders. -/
theorem continuous_exactLoopAction :
    Continuous fun u : floerCylinderSpace ω H J Q ↦ exactLoopAction α.val H fun t ↦ u.val (0, t) :=
  hω.continuous_exactLoopAction_floerCylinderSpace h.mextDeriv_eq h.isCompact h.contMDiff
    h.contDiffOn h.tames

/-- The space of Floer cylinders with values in `Q` is compact. -/
theorem compactSpace_floerCylinderSpace : CompactSpace (floerCylinderSpace ω H J Q) :=
  isCompact_iff_compactSpace.1 <| hω.isCompact_floerCylinderSpace_of_mextDeriv_eq h.mextDeriv_eq
    h.isCompact h.contMDiff h.contDiffOn h.tames

/-! ### Composition maps -/

/-- **The composition maps of the compactified moduli spaces** between the rest points of the
translation flow: a broken trajectory from `x` to `y` followed by one from `y` to `z`. -/
noncomputable def brokenCylinderComp
    (x y z : {u : floerCylinderSpace ω H J Q | ∀ s, floerCylinderFlow ω H J Q s u = u}) :
    C(floerBrokenCylinderSpace ω α H J Q c x.val y.val ×
        floerBrokenCylinderSpace ω α H J Q c y.val z.val,
      floerBrokenCylinderSpace ω α H J Q c x.val z.val) :=
  Flow.brokenOrbitSpaceConcat h.exactLoopAction_floerCylinderFlow_lt h.continuous_exactLoopAction
    (h.level_ne_of_forall_eq y.property)

/-- The composition maps are the concatenation maps of broken orbits. -/
theorem brokenCylinderComp_eq_brokenOrbitSpaceConcat
    (x y z : {u : floerCylinderSpace ω H J Q | ∀ s, floerCylinderFlow ω H J Q s u = u}) :
    h.brokenCylinderComp x y z = Flow.brokenOrbitSpaceConcat
      h.exactLoopAction_floerCylinderFlow_lt h.continuous_exactLoopAction
      (h.level_ne_of_forall_eq y.property) :=
  (rfl)

/-- **The composition maps are associative.** -/
theorem brokenCylinderComp_assoc
    (x y y' z : {u : floerCylinderSpace ω H J Q | ∀ s, floerCylinderFlow ω H J Q s u = u})
    (u : floerBrokenCylinderSpace ω α H J Q c x.val y.val)
    (v : floerBrokenCylinderSpace ω α H J Q c y.val y'.val)
    (w : floerBrokenCylinderSpace ω α H J Q c y'.val z.val) :
    h.brokenCylinderComp x y' z (h.brokenCylinderComp x y y' (u, v), w) =
      h.brokenCylinderComp x y z (u, h.brokenCylinderComp y y' z (v, w)) :=
  Flow.brokenOrbitSpaceConcat_assoc _ _ _ _ u v w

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
evaluations into the Moore loops at `y₀`. -/
noncomputable def barraudCorneaCocycle (S : TwistingChainSystem ind h.brokenCylinderComp R) :
    TwistingCocycle (R := R) (A := loopChainAlgebra Y y₀ R)
      (cubicalChainGrading (MooreLoopSpace Y y₀) R)
      (cubicalChainDifferential (MooreLoopSpace Y y₀) R)
      {u : floerCylinderSpace ω H J Q | ∀ s, floerCylinderFlow ω H J Q s u = u} ind :=
  S.twistingCocycle (h.brokenCylinderEvaluation hθ)
    (h.brokenCylinderEvaluation_brokenCylinderComp hθ)

/-- The Barraud–Cornea cocycle is the twisting cocycle of push-forwards along the evaluations into
Moore loops. -/
theorem barraudCorneaCocycle_eq_twistingCocycle
    (S : TwistingChainSystem ind h.brokenCylinderComp R) :
    h.barraudCorneaCocycle hθ S = S.twistingCocycle (h.brokenCylinderEvaluation hθ)
      (h.brokenCylinderEvaluation_brokenCylinderComp hθ) :=
  (rfl)

/-- The entry of the Barraud–Cornea cocycle at `(x, y)` is the push-forward of the chain of the
compactified moduli space from `x` to `y`. -/
@[simp]
theorem barraudCorneaCocycle_m (S : TwistingChainSystem ind h.brokenCylinderComp R)
    (x y : {u : floerCylinderSpace ω H J Q | ∀ s, floerCylinderFlow ω H J Q s u = u}) :
    (h.barraudCorneaCocycle hθ S).m x y =
      cubicalChainSumMap R (h.brokenCylinderEvaluation hθ x y) (S.chain x y) :=
  S.twistingCocycle_m ..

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
