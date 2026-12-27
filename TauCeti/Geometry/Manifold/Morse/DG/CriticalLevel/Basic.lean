/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Fibration
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
import TauCeti.Algebra.Homology.DG.Module.Filtration
import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.Singular.Fibration.Cubical.Deformation
import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Band
import TauCeti.Geometry.Manifold.Morse.Deformation
import TauCeti.Topology.Homotopy.SerreFibration.MooreReplacement

/-!
# The fibration theorem for the DG Morse complex, one critical level at a time

Let `f` be a Morse function on a compact boundaryless manifold `M` with a Morse–Smale adapted
pseudo-gradient, and `θ : M → Y` a map sending every critical point to one point `y₀`. The
fibration theorem of Barraud, Damian, Humilière and Oancea (their Theorem 7.2.1) says that for
`Y = M` and `θ` homotopic to the identity, the DG Morse complex with coefficients in the DG local
system of a Hurewicz fibration `p : Z → Y` computes the homology of the total space. In
`TauCeti.Geometry.Manifold.Morse.DG.Fibration` the same conclusion, for every map `p` whose
Moore-path replacement has its end points in a CW complex containing the path component of `y₀`, is
deduced from a statement about the path-loop fibration alone: the DG Morse complex with coefficients
in the loop chains, the free module `K_m = ⟨Crit f⟩ ⊗ C_*(Ω_{y₀} Y)`, has the homology of a point.
This file reduces that global statement to one about each critical level of `f`, when `θ` is a weak
homotopy equivalence; without a hypothesis of this kind on `θ` the statement can fail, for instance
for a constant map.

The space in between is the **pulled-back path fibration** `θ^*P_{y₀} Y`
(`TauCeti.MoorePathPullback`), the pairs of a point `y` of `M` and a Moore path from `y₀` to `θ y`.
A point of the Latour cell of `x` is a broken half-trajectory leaving `x`; keeping its end point in
`M` as well as the path along which it runs in `Y` evaluates the cell into `θ^*P_{y₀} Y`
(`TauCeti.IsAdaptedPseudoGradient.morsePathPullbackEvaluation`), equivariantly along the composition
maps. So the evaluated chains of the Latour cells give a map of DG modules over the loop chains

`K_m → C_*(θ^*P_{y₀} Y)`

(`TauCeti.IsAdaptedPseudoGradient.morsePathPullbackComparison`). As the cell of `x` lies in
`{f ≤ f x}`, this comparison preserves the filtrations by the sublevels of `f`, by the critical
points in `{f ≤ b}` on one side and by the chains over `{f ≤ b}` on the other.

* **Bands without critical points do not matter.** The gradient flow deforms `{f ≤ b}` into
  `{f ≤ a}` when `f⁻¹[a, b]` contains no critical point. The projection `θ^*P_{y₀} Y → M` is a
  Hurewicz fibration, so the deformation lifts, and the chains over `{f ≤ b}` relative to those over
  `{f ≤ a}` are acyclic
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSublevelQuasiIso.of_forall_notMem_criticalPoints`).
* **Successive levels compose**
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSublevelQuasiIso.trans`), so if the comparison is a
  quasi-isomorphism across each critical level, it is one between any two regular levels
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSublevelQuasiIso.of_forall_criticalPoints`). Below the
  minimum of `f` there is nothing and above its maximum there is everything, so the comparison
  itself is a quasi-isomorphism.
* **The pulled-back path fibration is contractible up to weak equivalence** when `θ` is a weak
  homotopy equivalence, since it is then weakly equivalent to `P_{y₀} Y`. So `K_m` has the homology
  of a point.

The condition that remains, `TauCeti.IsAdaptedPseudoGradient.IsMorseCriticalLevelQuasiIso`, is
local to a critical level: the free module over the loop chains on the critical points on it maps
quasi-isomorphically, by their Latour cells, to the relative chains of the pulled-back path
fibration across the level. It does not depend on the levels used to isolate the critical one
(`TauCeti.IsAdaptedPseudoGradient.IsMorseCriticalLevelQuasiIso.isMorseSublevelQuasiIso`). It is a
hypothesis of the theorems here, and is proved for cell chain systems representing the fundamental
classes of the Latour cells in `TauCeti.Geometry.Manifold.Morse.DG.CriticalLevel.LatourCell`.

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `morsePathPullbackEvaluation`: the evaluation of a Latour cell into `θ^*P_{y₀} Y`.
* `morsePathPullbackComparison`: the comparison `K_m → C_*(θ^*P_{y₀} Y)`.
* `IsMorseSublevelQuasiIso`: the comparison is a quasi-isomorphism between two levels of `f`.
* `IsMorseCriticalLevelQuasiIso`: it is a quasi-isomorphism at the critical level of a point.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `cubicalChainModuleLinearMap_morsePathPullbackComparison`: it lifts the comparison of the Latour
  cells with the based path space.
* `morsePathPullbackComparison_eq_linearCombination`: it is given by the evaluated Latour cells.
* `morsePathPullbackComparison_differential`: the comparison commutes with the differentials.
* `morsePathPullbackComparison_mem_cubicalChainModuleSupportedIn`: it preserves sublevels.
* `isMorseSublevelQuasiIso_iff`, `isMorseCriticalLevelQuasiIso_iff`: the two conditions, written
  out.
* `IsMorseSublevelQuasiIso.of_forall_notMem_criticalPoints`: it is a quasi-isomorphism between two
  levels with no critical point between them.
* `IsMorseSublevelQuasiIso.of_forall_criticalPoints`: it is a quasi-isomorphism between two regular
  levels as soon as it is one at every critical level between them.
* `exists_rowFiniteTwistedDifferential_eq_and_morsePathPullbackComparison_add_eq`: if it is a
  quasi-isomorphism at every critical level, it is a quasi-isomorphism.
* `exists_rowFiniteTwistedDifferential_eq_and_linearCombination_add_eq_of_criticalLevels`: then, for
  a weak homotopy equivalence `θ`, the path-loop fibration has the homology of a point.
* `exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_of_criticalLevels`: then
  the fibration theorem holds for every map `p` over `Y` whose Moore-path replacement ends in a CW
  complex containing the path component of `y₀`.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J. Milnor, *Morse theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.1.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (Theorem 7.2.1).
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

universe u v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*} [Countable ι]
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type u} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)

/-! ### The Latour cells in the pulled-back path fibration -/

/-- **The evaluation of a Latour cell into the pulled-back path fibration.** A point of the Latour
cell of the critical point `x`, a broken half-trajectory leaving `x` and ending at `y`, goes to the
pair of its end `y` and the Moore path from `y₀` to `θ y` along which it runs in `Y`. -/
def morsePathPullbackEvaluation (x : criticalPoints 𝓘(ℝ, E) f) :
    C(hX.morseLatourCell c x, MoorePathPullback θ y₀) where
  toFun v := ⟨(v.val.1, hX.morseCellEvaluation h hf hc hdense hθ x v),
    (MoorePathFrom.endpoint_apply _).symm.trans
      (hX.endpoint_morseCellEvaluation h hf hc hdense hθ x v)⟩
  continuous_toFun := ((continuous_fst.comp continuous_subtypeVal).prodMk
    (map_continuous _)).subtype_mk _

/-- The evaluation of a point `(y, w)` of a Latour cell lies over `y`. -/
@[simp]
theorem point_morsePathPullbackEvaluation (x : criticalPoints 𝓘(ℝ, E) f)
    (v : hX.morseLatourCell c x) :
    (hX.morsePathPullbackEvaluation h hf hc hdense hθ x v).point = v.val.1 :=
  MoorePathPullback.point_mk _ _ _

/-- Forgetting the end point in `M`, the evaluation into the pulled-back path fibration is the
evaluation into the based path space. -/
@[simp]
theorem toMoorePathFrom_morsePathPullbackEvaluation (x : criticalPoints 𝓘(ℝ, E) f)
    (v : hX.morseLatourCell c x) :
    MoorePathPullback.toMoorePathFrom (hX.morsePathPullbackEvaluation h hf hc hdense hθ x v) =
      hX.morseCellEvaluation h hf hc hdense hθ x v :=
  MoorePathPullback.toMoorePathFrom_apply _

/-- **The evaluation into the pulled-back path fibration is equivariant along the composition maps
of the Latour cells**: a broken trajectory put in front of a half-trajectory acts by its loop. -/
theorem morsePathPullbackEvaluation_morseLatourCellComp (x q : criticalPoints 𝓘(ℝ, E) f)
    (u : hX.morseBrokenTrajectorySpace c x q) (v : hX.morseLatourCell c q) :
    hX.morsePathPullbackEvaluation h hf hc hdense hθ x (hX.morseLatourCellComp hc x q (u, v)) =
      (hX.morseLoopEvaluation hf hdense hθ x q).comp
          (ContinuousMap.inclusion (morseBrokenTrajectorySpace_subset _ _)) u •
        hX.morsePathPullbackEvaluation h hf hc hdense hθ q v := by
  refine MoorePathPullback.ext ?_ ?_
  · rw [MoorePathPullback.smul_eq_leftAct, MoorePathPullback.point_leftAct,
      point_morsePathPullbackEvaluation, point_morsePathPullbackEvaluation,
      coe_morseLatourCellComp_apply]
  · rw [← MoorePathPullback.toMoorePathFrom_toMoorePath,
      ← MoorePathPullback.toMoorePathFrom_toMoorePath, MoorePathPullback.smul_eq_leftAct,
      MoorePathPullback.toMoorePathFrom_leftAct, toMoorePathFrom_morsePathPullbackEvaluation,
      toMoorePathFrom_morsePathPullbackEvaluation, morseCellEvaluation_morseLatourCellComp]

variable {R : Type*} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  {ind : criticalPoints 𝓘(ℝ, E) f → ℤ}
  {S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R}
  (K : Type*) (Γ : CellChainSystem (hX.morseLatourCellComp hc) S)

/-- **The comparison with the pulled-back path fibration.** The map from the free module
`K_m = ⟨Crit f⟩ ⊗ C_*(Ω_{y₀} Y)`, the DG Morse complex with coefficients in the loop chains, to the
chains on the space `θ^*P_{y₀} Y` of pairs of a point `y` of `M` and a Moore path from `y₀` to
`θ y`, linear over the loop chains, which sends a critical point to the evaluated chain of its
Latour cell. -/
def morsePathPullbackComparison :
    (criticalPoints 𝓘(ℝ, E) f →₀ loopChainAlgebra Y y₀ R) →ₗ[loopChainAlgebra Y y₀ R]
      cubicalChainModule (MoorePathPullback θ y₀) K R :=
  Finsupp.linearCombination _
    (Γ.evaluatedChain (hX.morsePathPullbackEvaluation h hf hc hdense hθ) K)

/-- The comparison sends `(αₓ)ₓ` to the sum of the `αₓ` acting on the evaluated chains of the Latour
cells. -/
theorem morsePathPullbackComparison_eq_linearCombination :
    hX.morsePathPullbackComparison h hf hc hdense hθ K Γ = Finsupp.linearCombination _
      (Γ.evaluatedChain (hX.morsePathPullbackEvaluation h hf hc hdense hθ) K) :=
  (rfl)

/-- The comparison of a coefficient `a` at the critical point `x` is the action of `a` on the
evaluated chain of the Latour cell of `x`. -/
@[simp]
theorem morsePathPullbackComparison_single (x : criticalPoints 𝓘(ℝ, E) f)
    (a : loopChainAlgebra Y y₀ R) :
    hX.morsePathPullbackComparison h hf hc hdense hθ K Γ (Finsupp.single x a) =
      a • Γ.evaluatedChain (hX.morsePathPullbackEvaluation h hf hc hdense hθ) K x :=
  Finsupp.linearCombination_single _ _ _

/-- **Forgetting the end point in `M`**, the comparison with the pulled-back path fibration is the
comparison with the based path space, which sends a critical point to the evaluated chain of its
Latour cell. -/
theorem cubicalChainModuleLinearMap_morsePathPullbackComparison
    (u : criticalPoints 𝓘(ℝ, E) f →₀ loopChainAlgebra Y y₀ R) :
    cubicalChainModuleLinearMap R MoorePathPullback.toMoorePathFrom
        (hX.morsePathPullbackComparison h hf hc hdense hθ K Γ u) =
      Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
        (Γ.evaluatedChain (hX.morseCellEvaluation h hf hc hdense hθ) K) u := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add]
  | single x a =>
    rw [morsePathPullbackComparison_single, Finsupp.linearCombination_single,
      cubicalChainModuleLinearMap_smul _ MoorePathPullback.toMoorePathFrom_leftAct,
      CellChainSystem.cubicalChainModuleLinearMap_evaluatedChain]
    congr 3
    exact funext fun x ↦ ContinuousMap.ext fun v ↦
      hX.toMoorePathFrom_morsePathPullbackEvaluation h hf hc hdense hθ x v

/-- **The comparison commutes with the differentials**, the twisted differential of the
Barraud–Cornea cocycle and the boundary of chains. -/
theorem morsePathPullbackComparison_differential
    (u : criticalPoints 𝓘(ℝ, E) f →₀ loopChainAlgebra Y y₀ R) :
    hX.morsePathPullbackComparison h hf hc hdense hθ K Γ
        (rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
          (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
          (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.m u) =
      cubicalChainModuleDifferential (MoorePathPullback θ y₀) K R
        (hX.morsePathPullbackComparison h hf hc hdense hθ K Γ u) := by
  refine linearCombination_rowFiniteTwistedDifferential
    (cubicalChainModule_isDGLeftModule (MooreLoopSpace Y y₀) (MoorePathPullback θ y₀) K R) _
    (fun x ↦ ?_) u
  rw [barraudCorneaCocycle_eq_twistingCocycle]
  exact Γ.linearCombination_evaluatedChain
    (hX.morseLoopEvaluation_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense hθ hc)
    (hX.morsePathPullbackEvaluation_morseLatourCellComp h hf hc hdense hθ) x

/-- **The comparison preserves sublevels**: the Latour cell of `x` lies in `{f ≤ f x}`, so a
combination of critical points in `{f ≤ b}` goes to a chain over `{f ≤ b}`. -/
theorem morsePathPullbackComparison_mem_cubicalChainModuleSupportedIn {b : ℝ}
    {u : criticalPoints 𝓘(ℝ, E) f →₀ loopChainAlgebra Y y₀ R}
    (hu : u ∈ Finsupp.supported (loopChainAlgebra Y y₀ R) R
      {x : criticalPoints 𝓘(ℝ, E) f | f x ≤ b}) :
    hX.morsePathPullbackComparison h hf hc hdense hθ K Γ u ∈
      cubicalChainModuleSupportedIn K R (MoorePathPullback.proj θ y₀ ⁻¹' {y | f y ≤ b}) := by
  rw [← Finsupp.sum_single u, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun x hx ↦ ?_
  rw [morsePathPullbackComparison_single]
  refine smul_mem_cubicalChainModuleSupportedIn
    (S := MoorePathPullback.proj θ y₀ ⁻¹' {y | f y ≤ b}) (fun g z hz ↦ ?_) _
    (Γ.evaluatedChain_mem_cubicalChainModuleSupportedIn fun v ↦ ?_)
  · simpa [MoorePathPullback.proj_apply, MoorePathPullback.smul_eq_leftAct] using hz
  · rw [mem_preimage, MoorePathPullback.proj_apply, point_morsePathPullbackEvaluation]
    exact (hX.value_fst_le_of_mem_morseBrokenUnstableRecords
      (mem_morseLatourCell.1 v.property)).trans (hu hx)

/-! ### The comparison on the quotients of the sublevel filtrations -/

/-- **The comparison is a quasi-isomorphism between the levels `a` and `b`**: it induces a
quasi-isomorphism from the quotient of the span of the critical points in `{f ≤ b}` by that of the
critical points in `{f ≤ a}`, over the loop chains, onto the chains of the pulled-back path
fibration over `{f ≤ b}` relative to those over `{f ≤ a}`. This is stated on elements: every
relative cycle is a relative boundary
(`TauCeti.IsAdaptedPseudoGradient.isMorseSublevelQuasiIso_iff`). When a single critical value lies
between `a` and `b`, it says that the free module over the loop chains on the critical points on
that level maps quasi-isomorphically, by their evaluated Latour cells, to the relative chains of the
pulled-back path fibration. -/
def IsMorseSublevelQuasiIso (a b : ℝ) : Prop :=
  ∀ u ∈ Finsupp.supported (loopChainAlgebra Y y₀ R) R {x : criticalPoints 𝓘(ℝ, E) f | f x ≤ b},
    ∀ w ∈ cubicalChainModuleSupportedIn K R (MoorePathPullback.proj θ y₀ ⁻¹' {y | f y ≤ b}),
      rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
          (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
          (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.m u ∈
        Finsupp.supported (loopChainAlgebra Y y₀ R) R
          {x : criticalPoints 𝓘(ℝ, E) f | f x ≤ a} →
      hX.morsePathPullbackComparison h hf hc hdense hθ K Γ u -
          cubicalChainModuleDifferential (MoorePathPullback θ y₀) K R w ∈
        cubicalChainModuleSupportedIn K R (MoorePathPullback.proj θ y₀ ⁻¹' {y | f y ≤ a}) →
      ∃ u' ∈ Finsupp.supported (loopChainAlgebra Y y₀ R) R
          {x : criticalPoints 𝓘(ℝ, E) f | f x ≤ b},
        ∃ w' ∈ cubicalChainModuleSupportedIn K R
            (MoorePathPullback.proj θ y₀ ⁻¹' {y | f y ≤ b}),
          rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
              (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
              (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
              (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.m u' - u ∈
            Finsupp.supported (loopChainAlgebra Y y₀ R) R
              {x : criticalPoints 𝓘(ℝ, E) f | f x ≤ a} ∧
          hX.morsePathPullbackComparison h hf hc hdense hθ K Γ u' +
              cubicalChainModuleDifferential (MoorePathPullback θ y₀) K R w' - w ∈
            cubicalChainModuleSupportedIn K R (MoorePathPullback.proj θ y₀ ⁻¹' {y | f y ≤ a})

/-- The comparison is a quasi-isomorphism between the levels `a` and `b` exactly when every
relative cycle `(u, w)` between them is a relative boundary: if `u` is a combination of critical
points in `{f ≤ b}` and `w` a chain over `{f ≤ b}`, with `D u` in `{f ≤ a}` and `g(u) - ∂ w` over
`{f ≤ a}`, then `u = D u'` and `w = g(u') + ∂ w'` modulo `{f ≤ a}`, for some `u'` and `w'` in
`{f ≤ b}`. -/
theorem isMorseSublevelQuasiIso_iff {a b : ℝ} :
    hX.IsMorseSublevelQuasiIso h hf hc hdense hθ K Γ a b ↔
      ∀ u ∈ Finsupp.supported (loopChainAlgebra Y y₀ R) R {x : criticalPoints 𝓘(ℝ, E) f | f x ≤ b},
        ∀ w ∈ cubicalChainModuleSupportedIn K R (MoorePathPullback.proj θ y₀ ⁻¹' {y | f y ≤ b}),
          rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
              (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
              (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
              (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.m u ∈
            Finsupp.supported (loopChainAlgebra Y y₀ R) R
              {x : criticalPoints 𝓘(ℝ, E) f | f x ≤ a} →
          hX.morsePathPullbackComparison h hf hc hdense hθ K Γ u -
              cubicalChainModuleDifferential (MoorePathPullback θ y₀) K R w ∈
            cubicalChainModuleSupportedIn K R (MoorePathPullback.proj θ y₀ ⁻¹' {y | f y ≤ a}) →
          ∃ u' ∈ Finsupp.supported (loopChainAlgebra Y y₀ R) R
              {x : criticalPoints 𝓘(ℝ, E) f | f x ≤ b},
            ∃ w' ∈ cubicalChainModuleSupportedIn K R
                (MoorePathPullback.proj θ y₀ ⁻¹' {y | f y ≤ b}),
              rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
                  (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
                  (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
                  (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.m u' - u ∈
                Finsupp.supported (loopChainAlgebra Y y₀ R) R
                  {x : criticalPoints 𝓘(ℝ, E) f | f x ≤ a} ∧
              hX.morsePathPullbackComparison h hf hc hdense hθ K Γ u' +
                  cubicalChainModuleDifferential (MoorePathPullback θ y₀) K R w' - w ∈
                cubicalChainModuleSupportedIn K R (MoorePathPullback.proj θ y₀ ⁻¹' {y | f y ≤ a}) :=
  Iff.rfl

/-- **The comparison is a quasi-isomorphism at the critical level of `x`**: it is a
quasi-isomorphism between two levels `a < f x < b` with no critical value in `[a, b]` other than
`f x`. The choice of `a` and `b` does not matter
(`TauCeti.IsAdaptedPseudoGradient.IsMorseCriticalLevelQuasiIso.isMorseSublevelQuasiIso`). -/
def IsMorseCriticalLevelQuasiIso (x : criticalPoints 𝓘(ℝ, E) f) : Prop :=
  ∃ a b, a < f x ∧ f x < b ∧ (∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ∈ Icc a b → f y = f x) ∧
    hX.IsMorseSublevelQuasiIso h hf hc hdense hθ K Γ a b

/-- The comparison is a quasi-isomorphism at the critical level of `x` exactly when it is one
between some two levels `a < f x < b` with no critical value in `[a, b]` other than `f x`. -/
theorem isMorseCriticalLevelQuasiIso_iff {x : criticalPoints 𝓘(ℝ, E) f} :
    hX.IsMorseCriticalLevelQuasiIso h hf hc hdense hθ K Γ x ↔
      ∃ a b, a < f x ∧ f x < b ∧ (∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ∈ Icc a b → f y = f x) ∧
        hX.IsMorseSublevelQuasiIso h hf hc hdense hθ K Γ a b :=
  Iff.rfl

omit [CompactSpace M] [T2Space M] in
/-- The chains of the pulled-back path fibration over a sublevel grow with the level. -/
private theorem supportedIn_sublevel_mono {a b : ℝ} (hab : a ≤ b) :
    cubicalChainModuleSupportedIn K R (MoorePathPullback.proj θ y₀ ⁻¹' {y | f y ≤ a}) ≤
      cubicalChainModuleSupportedIn K R (MoorePathPullback.proj θ y₀ ⁻¹' {y | f y ≤ b}) :=
  cubicalChainModuleSupportedIn_mono fun _ hz ↦ le_trans hz hab

omit [Fintype (criticalPoints 𝓘(ℝ, E) f)] in
include hf in
/-- **The pulled-back path fibration is acyclic over a band without critical points**: if
`f⁻¹[a, b]` contains no critical point, a chain over `{f ≤ b}` with boundary over `{f ≤ a}` is the
boundary of a chain over `{f ≤ b}`, up to a chain over `{f ≤ a}`. The fibration over `{f ≤ b}`
deforms into its part over `{f ≤ a}`, along a lift of the gradient flow. -/
private theorem exists_sub_differential_mem_of_forall_notMem {a b : ℝ}
    (hcrit : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, a ≤ f y → b < f y)
    {w : cubicalChainModule (MoorePathPullback θ y₀) K R}
    (hw : w ∈ cubicalChainModuleSupportedIn K R (MoorePathPullback.proj θ y₀ ⁻¹' {y | f y ≤ b}))
    (hdw : cubicalChainModuleDifferential (MoorePathPullback θ y₀) K R w ∈
      cubicalChainModuleSupportedIn K R (MoorePathPullback.proj θ y₀ ⁻¹' {y | f y ≤ a})) :
    ∃ y ∈ cubicalChainModuleSupportedIn K R (MoorePathPullback.proj θ y₀ ⁻¹' {y | f y ≤ b}),
      w - cubicalChainModuleDifferential (MoorePathPullback θ y₀) K R y ∈
        cubicalChainModuleSupportedIn K R (MoorePathPullback.proj θ y₀ ⁻¹' {y | f y ≤ a}) := by
  obtain ⟨Φ, hΦ₀, hΦ, hΦ₁⟩ := exists_ambientSublevelDeformation hf.contMDiff
    (isClosed_Icc.preimage hf.contMDiff.continuous).isCompact fun y hay hyb hy ↦
      (hcrit y (mem_criticalPoints_iff_mfderiv_eq_zero.2 hy) hay).not_ge hyb
  exact (MoorePathPullback.isHurewiczFibration_proj θ y₀
    ).exists_sub_differential_mem_cubicalChainModuleSupportedIn (S := {y | f y ≤ b})
      (A := {y | f y ≤ a}) Φ hΦ₀ (fun t z hz ↦ (hΦ t z).trans hz) (fun t z hz ↦ (hΦ t z).trans hz)
      (fun z hz ↦ (hΦ₁ z hz).le) hw hdw

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  [Fintype (criticalPoints 𝓘(ℝ, E) f)] in
/-- Across a band without critical points, the critical points in the two sublevels agree. -/
private theorem mem_supported_of_forall_notMem {a b : ℝ}
    (hcrit : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, a ≤ f y → b < f y)
    {u : criticalPoints 𝓘(ℝ, E) f →₀ loopChainAlgebra Y y₀ R}
    (hu : u ∈ Finsupp.supported (loopChainAlgebra Y y₀ R) R
      {x : criticalPoints 𝓘(ℝ, E) f | f x ≤ b}) :
    u ∈ Finsupp.supported (loopChainAlgebra Y y₀ R) R
      {x : criticalPoints 𝓘(ℝ, E) f | f x ≤ a} := fun x hx ↦
  not_lt.1 fun hax ↦ (hcrit x x.property hax.le).not_ge (hu hx)

namespace IsMorseSublevelQuasiIso

variable {hX h hf hc hdense hθ K Γ} {a a' b b' : ℝ}

/-- **Quasi-isomorphisms between successive levels compose.** -/
theorem trans (hab : a ≤ b) (hbb' : b ≤ b')
    (h₁ : hX.IsMorseSublevelQuasiIso h hf hc hdense hθ K Γ a b)
    (h₂ : hX.IsMorseSublevelQuasiIso h hf hc hdense hθ K Γ b b') :
    hX.IsMorseSublevelQuasiIso h hf hc hdense hθ K Γ a b' :=
  fun _ hu _ hw hdu huw ↦ exists_differential_sub_mem_and_add_sub_mem_of_le
    (f := (hX.morsePathPullbackComparison h hf hc hdense hθ K Γ).restrictScalars R)
    (hX.morsePathPullbackComparison_differential h hf hc hdense hθ K Γ)
    ((hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.differential_sq_zero
      (loopChain_isDGAlgebra Y y₀ R))
    cubicalChainModuleDifferential_cubicalChainModuleDifferential
    (Finsupp.supported_mono fun _ hx ↦ le_trans hx hab) (supportedIn_sublevel_mono K hab)
    (Finsupp.supported_mono fun _ hx ↦ le_trans hx hbb') (supportedIn_sublevel_mono K hbb')
    h₁ h₂ hu hw hdu huw

/-- **Bands without critical points do not matter**: if `f⁻¹[a, b]` contains no critical point, the
comparison is a quasi-isomorphism between the levels `a` and `b`. -/
theorem of_forall_notMem_criticalPoints
    (hcrit : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, a ≤ f y → b < f y) :
    hX.IsMorseSublevelQuasiIso h hf hc hdense hθ K Γ a b := by
  intro u hu w hw _ huw
  have hua := mem_supported_of_forall_notMem hcrit hu
  -- The boundary of `w` lies over `{f ≤ a}`, so `w` is a boundary up to a chain over `{f ≤ a}`.
  have hdw := sub_mem
    (hX.morsePathPullbackComparison_mem_cubicalChainModuleSupportedIn h hf hc hdense hθ K Γ hua) huw
  rw [sub_sub_cancel] at hdw
  obtain ⟨y, hy, hwy⟩ := exists_sub_differential_mem_of_forall_notMem hf K hcrit hw hdw
  refine ⟨0, zero_mem _, y, hy, by simpa using hua, ?_⟩
  rw [map_zero, zero_add, ← neg_sub]
  exact neg_mem hwy

/-- **The upper level may be lowered** through levels between which the comparison is a
quasi-isomorphism. -/
theorem cancel_right (hab : a ≤ b) (hbb' : b ≤ b')
    (h₁ : hX.IsMorseSublevelQuasiIso h hf hc hdense hθ K Γ a b')
    (h₂ : hX.IsMorseSublevelQuasiIso h hf hc hdense hθ K Γ b b') :
    hX.IsMorseSublevelQuasiIso h hf hc hdense hθ K Γ a b :=
  fun _ hu _ hw hdu huw ↦ exists_differential_sub_mem_and_add_sub_mem_cancel_right
    (f := (hX.morsePathPullbackComparison h hf hc hdense hθ K Γ).restrictScalars R)
    (hX.morsePathPullbackComparison_differential h hf hc hdense hθ K Γ)
    ((hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.differential_sq_zero
      (loopChain_isDGAlgebra Y y₀ R))
    cubicalChainModuleDifferential_cubicalChainModuleDifferential
    (Finsupp.supported_mono fun _ hx ↦ le_trans hx hab) (supportedIn_sublevel_mono K hab)
    (Finsupp.supported_mono fun _ hx ↦ le_trans hx hbb') (supportedIn_sublevel_mono K hbb')
    h₁ h₂ hu hw hdu huw

/-- **The lower level may be raised** through levels between which the comparison is a
quasi-isomorphism. -/
theorem cancel_left (haa' : a' ≤ a) (hab : a ≤ b)
    (h₁ : hX.IsMorseSublevelQuasiIso h hf hc hdense hθ K Γ a' b)
    (h₂ : hX.IsMorseSublevelQuasiIso h hf hc hdense hθ K Γ a' a) :
    hX.IsMorseSublevelQuasiIso h hf hc hdense hθ K Γ a b :=
  fun _ hu _ hw hdu huw ↦ exists_differential_sub_mem_and_add_sub_mem_cancel_left
    (f := (hX.morsePathPullbackComparison h hf hc hdense hθ K Γ).restrictScalars R)
    (hX.morsePathPullbackComparison_differential h hf hc hdense hθ K Γ)
    ((hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.differential_sq_zero
      (loopChain_isDGAlgebra Y y₀ R))
    cubicalChainModuleDifferential_cubicalChainModuleDifferential
    (Finsupp.supported_mono fun _ hx ↦ le_trans hx haa') (supportedIn_sublevel_mono K haa')
    (Finsupp.supported_mono fun _ hx ↦ le_trans hx hab) (supportedIn_sublevel_mono K hab)
    h₁ h₂ hu hw hdu huw

/-- **From the critical levels to all levels.** Let `a ≤ b` be regular values of `f`, and suppose
that the comparison is a quasi-isomorphism at every critical level between them. Then it is a
quasi-isomorphism between the levels `a` and `b`. -/
theorem of_forall_criticalPoints (hab : a ≤ b) (ha : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, f x ≠ a)
    (hb : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, f x ≠ b)
    (hlevel : ∀ x : criticalPoints 𝓘(ℝ, E) f, a < f x → f x < b →
      hX.IsMorseCriticalLevelQuasiIso h hf hc hdense hθ K Γ x) :
    hX.IsMorseSublevelQuasiIso h hf hc hdense hθ K Γ a b := by
  have : IsManifold 𝓘(ℝ, E) 1 M := .of_le (n := ∞) (by simp)
  refine hf.band_induction (P := fun s t _ ↦ hX.IsMorseSublevelQuasiIso h hf hc hdense hθ K Γ s t)
    hab (isClosed_Icc.preimage hf.contMDiff.continuous).isCompact
    (isRegularValue_iff_notMem_image_criticalPoints.2 fun ⟨x, hx, hxa⟩ ↦ ha x hx hxa)
    (isRegularValue_iff_notMem_image_criticalPoints.2 fun ⟨x, hx, hxb⟩ ↦ hb x hx hxb)
    (fun s t _ _ hst ↦ of_forall_notMem_criticalPoints fun y hy hsy ↦
      not_le.1 fun hyt ↦ hst y hy ⟨hsy, hyt⟩)
    (fun p hp hap hpb δ hδ _ ↦ ?_) (fun _ _ _ hsm hmt _ ↦ trans hsm hmt)
  -- Shrink an isolating interval `[a', b']` of the level of `p` to `[f p - ε, f p + ε]`.
  obtain ⟨a', b', hap', hpb', hiso, hQ⟩ := hlevel ⟨p, hp⟩ hap hpb
  dsimp only at hap' hpb' hiso
  obtain ⟨ε, hε, hεδ⟩ : ∃ ε, 0 < ε ∧ ε ≤ min δ (min (f p - a') (b' - f p)) :=
    ⟨_, lt_min hδ (lt_min (sub_pos.2 hap') (sub_pos.2 hpb')), le_rfl⟩
  simp only [le_min_iff] at hεδ
  obtain ⟨hεδ, hεa, hεb⟩ := hεδ
  refine ⟨ε, hε, hεδ, cancel_left (a' := a') (by linarith) (by linarith)
    (cancel_right (b' := b') (by linarith) (by linarith) hQ
      (of_forall_notMem_criticalPoints fun y hy hby ↦ ?_))
    (of_forall_notMem_criticalPoints fun y hy hay ↦ ?_)⟩
  · by_contra! hyb
    linarith [hiso y hy ⟨by linarith, hyb⟩]
  · by_contra! hya
    linarith [hiso y hy ⟨hay, by linarith⟩]

end IsMorseSublevelQuasiIso

variable {hX h hf hc hdense hθ K Γ} in
/-- **Every isolating interval sees a critical level**: if the comparison is a quasi-isomorphism at
the critical level of `x`, it is one between any two levels `a < f x < b` with no critical value in
`[a, b]` other than `f x`. -/
theorem IsMorseCriticalLevelQuasiIso.isMorseSublevelQuasiIso
    {x : criticalPoints 𝓘(ℝ, E) f} {a b : ℝ}
    (hx : hX.IsMorseCriticalLevelQuasiIso h hf hc hdense hθ K Γ x) (hax : a < f x) (hxb : f x < b)
    (hiso : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ∈ Icc a b → f y = f x) :
    hX.IsMorseSublevelQuasiIso h hf hc hdense hθ K Γ a b := by
  refine .of_forall_criticalPoints (hax.trans hxb).le
    (fun y hy hya ↦ hax.ne (hya ▸ hiso y hy ⟨hya.ge, hya.trans_le (hax.trans hxb).le⟩))
    (fun y hy hyb ↦ hxb.ne' (hyb ▸ hiso y hy ⟨(hax.trans hxb).le.trans hyb.ge, hyb.le⟩))
    fun y hay hyb ↦ ?_
  rw [IsMorseCriticalLevelQuasiIso, hiso y y.property ⟨hay.le, hyb.le⟩]
  exact hx

/-! ### The fibration theorem from the critical levels -/

/-- **The comparison with the pulled-back path fibration, from the critical levels.** If the
comparison is a quasi-isomorphism at every critical level, it is a quasi-isomorphism from the DG
Morse complex with coefficients in the loop chains onto the chains of the pulled-back path
fibration `θ^*P_{y₀} Y`: every relative cycle `(u, w)`, with `D u = 0` and `g(u) = ∂ w`, is a
relative boundary `(D u', g(u') + ∂ w')`. -/
theorem exists_rowFiniteTwistedDifferential_eq_and_morsePathPullbackComparison_add_eq
    (hlevel : ∀ x, hX.IsMorseCriticalLevelQuasiIso h hf hc hdense hθ K Γ x)
    (u : criticalPoints 𝓘(ℝ, E) f →₀ loopChainAlgebra Y y₀ R)
    (w : cubicalChainModule (MoorePathPullback θ y₀) K R)
    (hu : rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
      (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
      (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
      (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.m u = 0)
    (hw : hX.morsePathPullbackComparison h hf hc hdense hθ K Γ u =
      cubicalChainModuleDifferential (MoorePathPullback θ y₀) K R w) :
    ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
        (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
        (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.m u' = u ∧
      hX.morsePathPullbackComparison h hf hc hdense hθ K Γ u' +
        cubicalChainModuleDifferential (MoorePathPullback θ y₀) K R w' = w := by
  -- All of `M` lies strictly between two levels `-(|C| + 1)` and `|C| + 1`.
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    hf.contMDiff.continuous.continuousOn
  have hC' (y : M) : -(|C| + 1) < f y ∧ f y < |C| + 1 :=
    abs_lt.1 (((hC y (mem_univ y)).trans (le_abs_self C)).trans_lt (lt_add_one _))
  -- Below the first there is nothing, and below the second there is everything.
  have hbot : MoorePathPullback.proj θ y₀ ⁻¹' {y | f y ≤ -(|C| + 1)} = ∅ :=
    eq_empty_of_forall_notMem fun z hz ↦ (hC' _).1.not_ge hz
  have htop : MoorePathPullback.proj θ y₀ ⁻¹' {y | f y ≤ |C| + 1} = univ :=
    eq_univ_of_forall fun z ↦ (hC' _).2.le
  have hbot' : {x : criticalPoints 𝓘(ℝ, E) f | f x ≤ -(|C| + 1)} = ∅ :=
    eq_empty_of_forall_notMem fun x hx ↦ (hC' _).1.not_ge hx
  have htop' : {x : criticalPoints 𝓘(ℝ, E) f | f x ≤ |C| + 1} = univ :=
    eq_univ_of_forall fun x ↦ (hC' _).2.le
  have hQ : hX.IsMorseSublevelQuasiIso h hf hc hdense hθ K Γ (-(|C| + 1)) (|C| + 1) :=
    .of_forall_criticalPoints (neg_le_self (by positivity)) (fun x _ ↦ (hC' x).1.ne')
      (fun x _ ↦ (hC' x).2.ne) fun x _ _ ↦ hlevel x
  rw [IsMorseSublevelQuasiIso, hbot, htop, hbot', htop'] at hQ
  simp only [cubicalChainModuleSupportedIn_empty, cubicalChainModuleSupportedIn_univ,
    Finsupp.supported_empty, Finsupp.supported_univ, Submodule.mem_top, Submodule.mem_bot,
    true_and, forall_const, sub_eq_zero] at hQ
  exact hQ u w hu hw

end IsAdaptedPseudoGradient

namespace IsAdaptedPseudoGradient

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*} [Countable ι]
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type u} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  [Fintype (criticalPoints 𝓘(ℝ, E) f)] {ind : criticalPoints 𝓘(ℝ, E) f → ℤ}

/-- **The path-loop fibration has the homology of a point, from the critical levels.** Let
`θ : M → Y` be a weak homotopy equivalence, for instance the quotient of `M` by a contractible
subcomplex containing the critical points. If the comparison with the pulled-back path fibration is
a quasi-isomorphism at every critical level, then the augmentation `u ↦ ε(g(u))` of the evaluated
Latour cells is a quasi-isomorphism from the DG Morse complex with coefficients in the loop chains
onto the ground ring: the hypothesis of `TauCeti.IsAdaptedPseudoGradient.morseBrownModel`. -/
theorem exists_rowFiniteTwistedDifferential_eq_and_linearCombination_add_eq_of_criticalLevels
    {R : Type u} [CommRing R] {S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R}
    (K : Type*) (Γ : CellChainSystem (hX.morseLatourCellComp hc) S)
    (hθw : θ.IsWeakHomotopyEquivalence)
    (hlevel : ∀ x, hX.IsMorseCriticalLevelQuasiIso h hf hc hdense hθ K Γ x)
    (u : criticalPoints 𝓘(ℝ, E) f →₀ loopChainAlgebra Y y₀ R)
    (w : Bimodule (loopChainAugmentation Y y₀ R).toGradedAlgHom.toAlgHom)
    (hu : rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
      (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
      (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
      (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.m u = 0)
    (hw : Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
        (pathFromChainAugmentationHom Y y₀ K R ∘
          Γ.evaluatedChain (hX.morseCellEvaluation h hf hc hdense hθ) K) u =
      (loopChainAugmentation Y y₀ R).bimoduleDifferential w) :
    ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
        (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
        (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.m u' = u ∧
      Finsupp.linearCombination (loopChainAlgebra Y y₀ R) (pathFromChainAugmentationHom Y y₀ K R ∘
          Γ.evaluatedChain (hX.morseCellEvaluation h hf hc hdense hθ) K) u' +
        (loopChainAugmentation Y y₀ R).bimoduleDifferential w' = w := by
  -- The augmentation factors through the chains on `θ^*P_{y₀} Y` and on `P_{y₀} Y`.
  have hlc (v) : Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
      (pathFromChainAugmentationHom Y y₀ K R ∘
        Γ.evaluatedChain (hX.morseCellEvaluation h hf hc hdense hθ) K) v =
      pathFromChainAugmentationHom Y y₀ K R (cubicalChainModuleLinearMap R
        MoorePathPullback.toMoorePathFrom
          (hX.morsePathPullbackComparison h hf hc hdense hθ K Γ v)) := by
    rw [cubicalChainModuleLinearMap_morsePathPullbackComparison, Finsupp.apply_linearCombination]
  simp only [hlc] at hw ⊢
  -- All three maps are quasi-isomorphisms.
  exact exists_differential_eq_and_comp_add_eq
    (g := (hX.morsePathPullbackComparison h hf hc hdense hθ K Γ).restrictScalars R)
    (f := (pathFromChainAugmentationHom Y y₀ K R).restrictScalars R ∘ₗ
      cubicalChainModuleLinearMap R MoorePathPullback.toMoorePathFrom)
    (hX.morsePathPullbackComparison_differential h hf hc hdense hθ K Γ)
    (fun x ↦ by simp [← cubicalChainModuleDifferential_linearMap,
      pathFromChainAugmentationHom_differential])
    (hX.exists_rowFiniteTwistedDifferential_eq_and_morsePathPullbackComparison_add_eq
      h hf hc hdense hθ K Γ hlevel)
    (exists_differential_eq_and_comp_add_eq
      (f := (pathFromChainAugmentationHom Y y₀ K R).restrictScalars R)
      (fun x ↦ (cubicalChainModuleDifferential_linearMap _ x).symm)
      pathFromChainAugmentationHom_differential
      (fun _ _ ↦ (MoorePathPullback.isWeakHomotopyEquivalence_toMoorePathFrom hθw y₀
        ).exists_cubicalChainModuleDifferential_eq_and_linearMap_add_eq)
      exists_differential_eq_and_pathFromChainAugmentationHom_add_eq) u w hu hw

end IsAdaptedPseudoGradient

/-! ### Brown's theorem from the critical levels -/

namespace IsAdaptedPseudoGradient

open Topology Topology.RelCWComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*} [Countable ι]
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type} [TopologicalSpace Y] [T2Space Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  {R : Type} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  {ind : criticalPoints 𝓘(ℝ, E) f → ℤ}
  {S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R}
  (K : Type*) (Γ : CellChainSystem (hX.morseLatourCellComp hc) S) {W : Set Y} [CWComplex W]

/-- **The fibration theorem from the critical levels.** Let `θ : M → Y` be a weak homotopy
equivalence, and suppose that the comparison with the pulled-back path fibration is a
quasi-isomorphism at every critical level. Let `W ⊆ Y` be a CW complex containing the path
component of `y₀`, with Moore paths `τ` from `y₀` to the centres of its cells, and `p : Z → Y` a map
whose Moore-path replacement has its end points in `W`. Then the Morse fibration comparison of `p`
is a quasi-isomorphism: every relative cycle `(u, w)`, with `D u = 0` and `Ψ u = ∂ w`, is a relative
boundary `(D u', Ψ u' + ∂ w')`. So the DG Morse complex with coefficients in the DG local system of
`p` computes the homology of the total space. -/
theorem exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_of_criticalLevels
    (hθw : θ.IsWeakHomotopyEquivalence)
    (hlevel : ∀ x, hX.IsMorseCriticalLevelQuasiIso h hf hc hdense hθ K Γ x)
    (τ : ∀ (n : ℕ) (j : cell W n), MoorePathBetween Y y₀ (map n j 0)) (hW : pathComponent y₀ ⊆ W)
    {Z : Type} [TopologicalSpace Z] {p : C(Z, Y)}
    (hpW : range (MooreReplacement.endpoint p) ⊆ W)
    (u : criticalPoints 𝓘(ℝ, E) f →₀
      cubicalChainModule (MooreReplacement.Fiber p y₀) (MooreLoopSpace Y y₀) R)
    (w : cubicalChainModule (MooreReplacement p) K R)
    (hu : (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.coefficientDifferential
      (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p y₀)
        (MooreLoopSpace Y y₀) R) u = 0)
    (hw : hX.morseFibrationComparison h hf hc hdense hθ K Γ p u =
      cubicalChainModuleDifferential (MooreReplacement p) K R w) :
    ∃ u' w', (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.coefficientDifferential
        (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p y₀)
          (MooreLoopSpace Y y₀) R) u' = u ∧
      hX.morseFibrationComparison h hf hc hdense hθ K Γ p u' +
        cubicalChainModuleDifferential (MooreReplacement p) K R w' = w :=
  hX.exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq h hf hc hdense hθ K Γ
    (hX.exists_rowFiniteTwistedDifferential_eq_and_linearCombination_add_eq_of_criticalLevels
      h hf hc hdense hθ K Γ hθw hlevel) τ hW hpW u w hu hw

end IsAdaptedPseudoGradient

end TauCeti
