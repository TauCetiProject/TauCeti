/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Invertible
public import TauCeti.AlgebraicTopology.DGLocalSystem.MooreEvaluation
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactification.LevelPath
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.LinearAlgebra.Matrix.Triangular.Inverse

/-!
# The Barraud–Cornea cocycle of Floer moduli spaces

Let `(M, ω)` be a closed weakly exact symplectic manifold, `H` a one-periodic Hamiltonian whose
contractible one-periodic orbits are nondegenerate, and `J` a one-periodic family of `ω`-tame
almost complex structures. Let `P` be the finite set of contractible one-periodic orbits of `H`.
The compactified moduli spaces `L(x, y)` of Floer trajectories between orbits `x, y ∈ P`
(`TauCeti.SmoothTwoForm.floerBrokenTrajectorySpace`), of every dimension, have strictly associative
composition maps `L(x, y) × L(y, z) → L(x, z)`
(`TauCeti.SmoothTwoForm.floerBrokenTrajectorySpaceOrbitComp`). This file evaluates them into loops:
for any map `θ` of the free loop space to a space `Y` collapsing the loops of the orbits to a point
`y₀`, it constructs the twisting cocycle over the cubical chains on the Moore loops `Ω_{y₀} Y`. For
`θ` the collapse of a tree through the orbits followed by a homotopy inverse, this is the
Barraud–Cornea cocycle.

A broken trajectory from `x` to `y`, parametrized by the action, is a Moore path in the free loop
space `C(AddCircle 1, M)` from the loop of `x` to the loop of `y`
(`TauCeti.SmoothTwoForm.floerLevelPath`). To obtain loops, map it by a map
`θ : C(AddCircle 1, M) → Y` sending the loops of all the orbits to one point `y₀`. In the source `θ`
is the collapse of a tree through the orbits, in the component of contractible loops, followed by a
homotopy inverse. Any `θ` with this property is allowed here. This gives evaluations
`L(x, y) → Ω_{y₀} Y` into Moore loops (`TauCeti.SmoothTwoForm.floerLoopEvaluation`), multiplicative
along the composition maps
(`TauCeti.SmoothTwoForm.floerLoopEvaluation_floerBrokenTrajectorySpaceOrbitComp`).

A twisting chain system `S` on the spaces `L(x, y)` is a family of cubical chains `s x y` whose
boundaries are given by the products `s x z × s z y`; the ones used in Floer theory represent the
fundamental classes of the `L(x, y)` relative to their boundaries. The push-forwards of the chains
of any such `S` form a twisting cocycle over `C^□_*(Ω_{y₀} Y; R)`
(`TauCeti.SmoothTwoForm.floerBarraudCorneaCocycle`), and a homotopy between two chain systems gives
a continuation cocycle between their twisting cocycles
(`TauCeti.SmoothTwoForm.floerBarraudCorneaContinuationCocycle`). The existence of representing chain
systems, which needs transversality and the corner structure of the spaces, is not proved here.

The levels `c` have to avoid the actions of the orbits and to be dense between any two of them. As
there are finitely many orbits, the inclusion into `ℝ` of the set of real numbers which are not the
action of an orbit is such a family.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm`:

* `floerLoopEvaluation`: the evaluation of the compactified moduli spaces into Moore loops.
* `floerBarraudCorneaCocycle`: the Barraud–Cornea cocycle of a twisting chain system on the
  compactified moduli spaces.
* `Tames.autonomousBarraudCorneaCocycle`: this cocycle for an autonomous Hamiltonian and a fixed
  almost complex structure.
* `floerBarraudCorneaContinuationCocycle`: the continuation cocycle of a homotopy of chain systems.
* `floerBarraudCorneaInverseContinuationCocycle`: the inverse of this continuation cocycle.

## Main results

* `floerLoopEvaluation_floerBrokenTrajectorySpaceOrbitComp`: composites are evaluated to products.
* `floerBarraudCorneaCocycle_m`: the entries of the cocycle are the push-forwards of the chains.
* `floerBarraudCorneaCocycle_m_eq_zero_of_le`: the entry from `x` to `y` vanishes unless the action
  drops from `x` to `y`.
* `floerBarraudCorneaContinuationCocycle_ν_eq_one_of_le`,
  `isUnit_floerBarraudCorneaContinuationCocycle`: the continuation cocycle of a homotopy is
  unitriangular for the order by action, hence invertible.
* `floerBarraudCorneaInverseContinuationCocycle_ν_eq_one_of_le`: its inverse is unitriangular for
  the order by action too.
* `floerBarraudCorneaContinuationCocycle_ν_eq_zero_of_lt`,
  `floerBarraudCorneaInverseContinuationCocycle_ν_eq_zero_of_lt`: neither of them raises the action.
* `floerBarraudCorneaContinuationCocycle_refl`, `floerBarraudCorneaContinuationCocycle_trans`: the
  continuation cocycles of the zero homotopy and of a composite of homotopies.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) **166** (2007), 657–722.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Definition 3.7, Propositions 3.8 and 3.9.
-/

public section

open Function Set
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {ι : Type*} {c : ι → ℝ}
  (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
  (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I α J)
    (univ ×ˢ (extChartAt I α).target))
  (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
  (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
  (hc : ∀ x ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
    ∀ i, c i ≠ contractibleLoopAction ω.val H x)
  (hnd : ∀ x ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1) (x 0))
  (hdense : ∀ x y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
    Ioo (contractibleLoopAction ω.val H y) (contractibleLoopAction ω.val H x) ⊆
      closure (range c))
  {Y : Type*} [TopologicalSpace Y] {θ : C(C(AddCircle (1 : ℝ), M), Y)} {y₀ : Y}
  (hθ : ∀ x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
    θ (orbitCircleLoop x) = y₀)

/-! ### The evaluation into Moore loops -/

/-- **The evaluation of the compactified Floer moduli spaces into Moore loops.** A broken Floer
trajectory from the orbit `x` to the orbit `y`, parametrized by the action, is a Moore path in the
free loop space from the loop of `x` to the loop of `y`. Mapped by `θ`, which sends the loops of all
the orbits to `y₀`, it is a Moore loop at `y₀`. -/
noncomputable def floerLoopEvaluation
    (x y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) :
    C(floerBrokenTrajectorySpace ω H J c x y, MooreLoopSpace Y y₀) :=
  mooreLoopEvaluation (c := orbitCircleLoop)
    (e := fun x y ↦ floerLevelPath hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd (hdense x y))
    (fun _ _ _ ↦ source_floerLevelPath ..) (fun _ _ _ ↦ target_floerLevelPath ..) hθ x y

/-- The Moore loop of a broken trajectory is its Moore path, parametrized by the action, mapped by
`θ`. -/
@[simp]
theorem toMoorePath_floerLoopEvaluation
    (x y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (w : floerBrokenTrajectorySpace ω H J c x y) :
    (floerLoopEvaluation hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ x y w).toMoorePath =
      (floerLevelPath hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd (hdense x y) w).map θ :=
  toMoorePath_mooreLoopEvaluation ..

/-- **The evaluation into Moore loops is multiplicative**: the loop of the composite at `y` of
broken trajectories from `x` to `y` and from `y` to `z` is the product of their loops. -/
theorem floerLoopEvaluation_floerBrokenTrajectorySpaceOrbitComp
    (x y z : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (u : floerBrokenTrajectorySpace ω H J c x y) (v : floerBrokenTrajectorySpace ω H J c y z) :
    floerLoopEvaluation hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ x z
        (floerBrokenTrajectorySpaceOrbitComp hω hωe hH hHper hJ hJper hJt hJ₀ hc x y z (u, v)) =
      floerLoopEvaluation hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ x y u *
        floerLoopEvaluation hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ y z v :=
  mooreLoopEvaluation_mul _ _ hθ
    (fun x z y ↦ floerLevelPath_floerBrokenTrajectorySpaceOrbitComp hω hωe hH hHper hJ hJper hJt hJ₀
      hc hnd (hdense x y) (hdense x z) (hdense z y)) x y z u v

/-! ### The twisting cocycle -/

variable {R : Type*} [CommRing R]
  [Fintype (contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)]
  {ind : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 → ℤ}

/-- **The Barraud–Cornea cocycle of the Floer moduli spaces.** Let `S` be a twisting chain system on
the compactified moduli spaces of Floer trajectories between the contractible one-periodic orbits,
graded by `ind`. The push-forwards of its chains along the evaluations into the Moore loops at `y₀`
form a twisting cocycle over `C^□_*(Ω_{y₀} Y; R)`: the cocycle
`TauCeti.TwistingChainSystem.mooreTwistingCocycle` of the evaluations into Moore paths. When `S`
represents the fundamental classes of the moduli spaces, `ind` is the index of the orbits, and `θ`
is the collapse of a tree through the orbits followed by a homotopy inverse (arXiv:2404.07953,
§3.3), this is the twisting cocycle from which the Floer complex with DG coefficients is built. Any
other `θ` collapsing the loops of the orbits is allowed here, such as a constant map, which forgets
the loops. -/
noncomputable def floerBarraudCorneaCocycle
    (S : TwistingChainSystem ind
      (floerBrokenTrajectorySpaceOrbitComp hω hωe hH hHper hJ hJper hJt hJ₀ hc) R) :
    TwistingCocycle (R := R) (A := loopChainAlgebra Y y₀ R)
      (cubicalChainGrading (MooreLoopSpace Y y₀) R)
      (cubicalChainDifferential (MooreLoopSpace Y y₀) R)
      (contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) ind :=
  S.mooreTwistingCocycle (c := orbitCircleLoop)
    (e := fun x y ↦ floerLevelPath hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd (hdense x y))
    (fun _ _ _ ↦ source_floerLevelPath ..) (fun _ _ _ ↦ target_floerLevelPath ..) hθ
    (fun x z y ↦ floerLevelPath_floerBrokenTrajectorySpaceOrbitComp hω hωe hH hHper hJ hJper hJt hJ₀
      hc hnd (hdense x y) (hdense x z) (hdense z y))

/-- The Barraud–Cornea cocycle is the cocycle
`TauCeti.TwistingChainSystem.mooreTwistingCocycle` of the evaluations into Moore paths, through
which it reaches the general API, such as naturality in the target of `θ`
(`TauCeti.TwistingChainSystem.map_loopChainMap_mooreTwistingCocycle`). It holds by `rfl`, since
it is the definition. -/
theorem floerBarraudCorneaCocycle_eq_mooreTwistingCocycle
    (S : TwistingChainSystem ind
      (floerBrokenTrajectorySpaceOrbitComp hω hωe hH hHper hJ hJper hJt hJ₀ hc) R) :
    floerBarraudCorneaCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S =
      S.mooreTwistingCocycle (c := orbitCircleLoop)
        (e := fun x y ↦ floerLevelPath hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd (hdense x y))
        (fun _ _ _ ↦ source_floerLevelPath ..) (fun _ _ _ ↦ target_floerLevelPath ..) hθ
        (fun x z y ↦ floerLevelPath_floerBrokenTrajectorySpaceOrbitComp hω hωe hH hHper hJ hJper
          hJt hJ₀ hc hnd (hdense x y) (hdense x z) (hdense z y)) :=
  (rfl)

/-- The entry of the Barraud–Cornea cocycle at `(x, y)` is the push-forward of the chain of the
compactified moduli space from `x` to `y` along its evaluation into Moore loops. -/
@[simp]
theorem floerBarraudCorneaCocycle_m
    (S : TwistingChainSystem ind
      (floerBrokenTrajectorySpaceOrbitComp hω hωe hH hHper hJ hJper hJt hJ₀ hc) R)
    (x y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) :
    (floerBarraudCorneaCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S).m x y =
      cubicalChainSumMap R
        (floerLoopEvaluation hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ x y)
        (S.chain x y) :=
  S.mooreTwistingCocycle_m ..

/-- **The Barraud–Cornea cocycle decreases the action**: its entry from `x` to `y` vanishes when the
action of `x` is at most that of `y`, since there are no broken trajectories from `x` to `y`. -/
theorem floerBarraudCorneaCocycle_m_eq_zero_of_le
    (S : TwistingChainSystem ind
      (floerBrokenTrajectorySpaceOrbitComp hω hωe hH hHper hJ hJper hJt hJ₀ hc) R)
    {x y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1}
    (hxy : contractibleLoopAction ω.val H x ≤ contractibleLoopAction ω.val H y) :
    (floerBarraudCorneaCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S).m x y = 0 := by
  have : IsEmpty (floerBrokenTrajectorySpace ω H J c x y) := by
    rw [floerBrokenTrajectorySpace_eq_empty_of_le hω hωe hH hHper hJ hJper hJt hJ₀ hxy]
    infer_instance
  rw [floerBarraudCorneaCocycle_m, Subsingleton.elim (S.chain x y) 0, map_zero]

variable [DecidableEq (contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)]

/-- **The continuation cocycle of a homotopy of chain systems.** A homotopy `T` between two twisting
chain systems `S` and `S'` on the compactified Floer moduli spaces gives a continuation cocycle from
the Barraud–Cornea cocycle of `S` to that of `S'`. Two chain systems representing the same classes
are homotopic by `TauCeti.TwistingChainSystem.IsRepresenting.nonempty_homotopy`, whose associativity
hypothesis is `TauCeti.SmoothTwoForm.floerBrokenTrajectorySpaceOrbitComp_assoc`, provided that its
injectivity hypothesis holds for the moduli spaces. -/
noncomputable def floerBarraudCorneaContinuationCocycle
    {S S' : TwistingChainSystem ind
      (floerBrokenTrajectorySpaceOrbitComp hω hωe hH hHper hJ hJper hJt hJ₀ hc) R}
    (T : S.Homotopy S') :
    ContinuationCocycle
      (floerBarraudCorneaCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S)
      (floerBarraudCorneaCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S') :=
  -- `T.continuationCocycle` goes from `S.twistingCocycle` to `S'.twistingCocycle`, both taken
  -- along the evaluations into Moore loops. These are the Barraud–Cornea cocycles by definition:
  -- `floerBarraudCorneaCocycle` is `mooreTwistingCocycle`, an exposed definition equal to
  -- `S.twistingCocycle` of `mooreLoopEvaluation`, and `floerLoopEvaluation` is
  -- `mooreLoopEvaluation`. The same unfolding makes `floerBarraudCorneaContinuationCocycle_ν` an
  -- application of `continuationCocycle_ν`.
  T.continuationCocycle (floerLoopEvaluation hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ)
    (floerLoopEvaluation_floerBrokenTrajectorySpaceOrbitComp hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd
      hdense hθ)

/-- The entries of the continuation cocycle of a homotopy are those of the identity matrix plus the
push-forwards of the chains of the homotopy. -/
@[simp]
theorem floerBarraudCorneaContinuationCocycle_ν
    {S S' : TwistingChainSystem ind
      (floerBrokenTrajectorySpaceOrbitComp hω hωe hH hHper hJ hJper hJt hJ₀ hc) R}
    (T : S.Homotopy S')
    (x y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) :
    (floerBarraudCorneaContinuationCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ T).ν
        x y =
      (1 : Matrix _ _ (loopChainAlgebra Y y₀ R)) x y + cubicalChainSumMap R
        (floerLoopEvaluation hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ x y)
        (T.chain x y) :=
  T.continuationCocycle_ν _ x y

/-! ### Unitriangularity and functoriality of the continuation cocycle -/

section Continuation

variable {S S' S'' : TwistingChainSystem ind
  (floerBrokenTrajectorySpaceOrbitComp hω hωe hH hHper hJ hJper hJt hJ₀ hc) R}

/-- **The continuation cocycle of a homotopy of chain systems is unitriangular for the order by
action**: its entry from `x` to `y` is the Kronecker symbol when the action of `x` is at most that
of `y`, since there are no broken trajectories from `x` to `y`. -/
theorem floerBarraudCorneaContinuationCocycle_ν_eq_one_of_le (T : S.Homotopy S')
    {x y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1}
    (hxy : contractibleLoopAction ω.val H x ≤ contractibleLoopAction ω.val H y) :
    (floerBarraudCorneaContinuationCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ T).ν
      x y = (1 : Matrix _ _ (loopChainAlgebra Y y₀ R)) x y := by
  have : IsEmpty (floerBrokenTrajectorySpace ω H J c x y) := by
    rw [floerBrokenTrajectorySpace_eq_empty_of_le hω hωe hH hHper hJ hJper hJt hJ₀ hxy]
    infer_instance
  rw [floerBarraudCorneaContinuationCocycle_ν, Subsingleton.elim (T.chain x y) 0, map_zero,
    add_zero]

/-- The continuation cocycle of the zero homotopy is the Kronecker cocycle. -/
@[simp]
theorem floerBarraudCorneaContinuationCocycle_refl :
    floerBarraudCorneaContinuationCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
        (TwistingChainSystem.Homotopy.refl S) =
      .refl (loopChain_isDGAlgebra Y y₀ R).map_one_eq_zero _ :=
  TwistingChainSystem.Homotopy.continuationCocycle_refl S
    (floerLoopEvaluation_floerBrokenTrajectorySpaceOrbitComp hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd
      hdense hθ)

/-- The continuation cocycle of a composite of homotopies of chain systems is the product of their
continuation cocycles. -/
@[simp]
theorem floerBarraudCorneaContinuationCocycle_trans (T : S.Homotopy S') (T' : S'.Homotopy S'') :
    floerBarraudCorneaContinuationCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
        (T.trans T'
          (floerBrokenTrajectorySpaceOrbitComp_assoc hω hωe hH hHper hJ hJper hJt hJ₀ hc)) =
      (floerBarraudCorneaContinuationCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
        T).comp (loopChain_isDGAlgebra Y y₀ R)
        (floerBarraudCorneaContinuationCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
          T') := by
  have h := T.continuationCocycle_trans T'
    (floerBrokenTrajectorySpaceOrbitComp_assoc hω hωe hH hHper hJ hJper hJt hJ₀ hc)
    (floerLoopEvaluation_floerBrokenTrajectorySpaceOrbitComp hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd
      hdense hθ)
  refine ContinuationCocycle.ext fun x y ↦ ?_
  -- The general composition law `h`, transported along the unfolding of both sides to entries.
  simpa only [floerBarraudCorneaContinuationCocycle_ν, ContinuationCocycle.comp_ν, Matrix.mul_apply,
    Matrix.of_apply, TwistingChainSystem.Homotopy.continuationCocycle_ν] using congrArg (·.ν x y) h

/-- **The continuation cocycle of a homotopy of chain systems is invertible**: it is unitriangular
for the order by action
(`TauCeti.SmoothTwoForm.floerBarraudCorneaContinuationCocycle_ν_eq_one_of_le`). -/
theorem isUnit_floerBarraudCorneaContinuationCocycle (T : S.Homotopy S') :
    IsUnit (Matrix.of (floerBarraudCorneaContinuationCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd
      hdense hθ T).ν) :=
  Matrix.isUnit_of_apply_eq_one_of_le
    (fun x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 ↦
      contractibleLoopAction ω.val H x)
    fun _ _ ↦ floerBarraudCorneaContinuationCocycle_ν_eq_one_of_le hω hωe hH hHper hJ hJper hJt hJ₀
      hc hnd hdense hθ T

/-- **The inverse of the continuation cocycle of a homotopy of chain systems**, a continuation
cocycle in the opposite direction. Its matrix is the inverse matrix, which exists by
`TauCeti.SmoothTwoForm.isUnit_floerBarraudCorneaContinuationCocycle`. -/
noncomputable abbrev floerBarraudCorneaInverseContinuationCocycle (T : S.Homotopy S') :
    ContinuationCocycle
      (floerBarraudCorneaCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S')
      (floerBarraudCorneaCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S) :=
  have hT := isUnit_floerBarraudCorneaContinuationCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd
    hdense hθ T
  (floerBarraudCorneaContinuationCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
    T).inverse (loopChain_isDGAlgebra Y y₀ R) ↑hT.unit⁻¹ hT.mul_val_inv hT.val_inv_mul

/-- **The inverse of the continuation cocycle of a homotopy of chain systems is unitriangular for
the order by action**, like the cocycle itself
(`TauCeti.SmoothTwoForm.floerBarraudCorneaContinuationCocycle_ν_eq_one_of_le`): its entry from `x`
to `y` is the Kronecker symbol when the action of `x` is at most that of `y`. -/
theorem floerBarraudCorneaInverseContinuationCocycle_ν_eq_one_of_le (T : S.Homotopy S')
    {x y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1}
    (hxy : contractibleLoopAction ω.val H x ≤ contractibleLoopAction ω.val H y) :
    (floerBarraudCorneaInverseContinuationCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
      T).ν x y = (1 : Matrix _ _ (loopChainAlgebra Y y₀ R)) x y := by
  rw [ContinuationCocycle.inverse_ν]
  exact Matrix.apply_eq_one_of_mul_eq_one_of_le
    (fun x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 ↦
      contractibleLoopAction ω.val H x)
    (fun _ _ ↦ floerBarraudCorneaContinuationCocycle_ν_eq_one_of_le hω hωe hH hHper hJ hJper hJt
      hJ₀ hc hnd hdense hθ T)
    (isUnit_floerBarraudCorneaContinuationCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
      T).mul_val_inv x y hxy

/-- **The continuation cocycle of a homotopy of chain systems does not raise the action**: its entry
from `x` to `y` vanishes when the action of `x` is less than that of `y`. -/
theorem floerBarraudCorneaContinuationCocycle_ν_eq_zero_of_lt (T : S.Homotopy S')
    {x y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1}
    (hxy : contractibleLoopAction ω.val H x < contractibleLoopAction ω.val H y) :
    (floerBarraudCorneaContinuationCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ T).ν
      x y = 0 := by
  rw [floerBarraudCorneaContinuationCocycle_ν_eq_one_of_le hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd
    hdense hθ T hxy.le, Matrix.one_apply_ne (by rintro rfl; exact hxy.false)]

/-- **The inverse of the continuation cocycle of a homotopy of chain systems does not raise the
action**: its entry from `x` to `y` vanishes when the action of `x` is less than that of `y`. -/
theorem floerBarraudCorneaInverseContinuationCocycle_ν_eq_zero_of_lt (T : S.Homotopy S')
    {x y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1}
    (hxy : contractibleLoopAction ω.val H x < contractibleLoopAction ω.val H y) :
    (floerBarraudCorneaInverseContinuationCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
      T).ν x y = 0 := by
  rw [floerBarraudCorneaInverseContinuationCocycle_ν_eq_one_of_le hω hωe hH hHper hJ hJper hJt hJ₀
    hc hnd hdense hθ T hxy.le, Matrix.one_apply_ne (by rintro rfl; exact hxy.false)]

end Continuation

/-! ### The cocycle of an autonomous Hamiltonian -/

/-- **The Barraud–Cornea cocycle of an autonomous Hamiltonian** `H` and a fixed almost complex
structure `J₀` tamed by `ω`: `TauCeti.SmoothTwoForm.floerBarraudCorneaCocycle` for the constant
families. -/
noncomputable abbrev Tames.autonomousBarraudCorneaCocycle {H : M → ℝ}
    {J₀ : SmoothAlmostComplexStructure I M} (hJ : ω.Tames J₀) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) H)
    (hc : ∀ x ∈ contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1,
      ∀ i, c i ≠ contractibleLoopAction ω.val (fun _ ↦ H) x)
    (hnd : ∀ x ∈ contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun _ ↦ ω.hamiltonianVectorField H) 0 1) (x 0))
    (hdense : ∀ x y : contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1,
      Ioo (contractibleLoopAction ω.val (fun _ ↦ H) y)
        (contractibleLoopAction ω.val (fun _ ↦ H) x) ⊆ closure (range c))
    (hθ : ∀ x : contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1,
      θ (orbitCircleLoop x) = y₀)
    [Fintype (contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1)]
    {ind : contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1 → ℤ}
    (S : TwistingChainSystem ind (hJ.autonomousBrokenTrajectorySpaceComp hωe hH hc) R) :
    TwistingCocycle (R := R) (A := loopChainAlgebra Y y₀ R)
      (cubicalChainGrading (MooreLoopSpace Y y₀) R)
      (cubicalChainDifferential (MooreLoopSpace Y y₀) R)
      (contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1) ind :=
  floerBarraudCorneaCocycle (H := fun _ ↦ H) (J := fun _ ↦ J₀.almostComplexStructureAt)
    hJ.isNondegenerate hωe (hH.comp contMDiff_snd)
    (fun _ ↦ rfl) (fun α ↦ Floer.contDiffOn_almostComplexInChartAt_const J₀ α) (fun _ ↦ rfl)
    (fun _ ↦ (hJ.isNondegenerate.tames_iff).1 hJ)
    (fun _ ↦ ⟨J₀, J₀.almostComplexStructureAt_apply⟩) hc hnd hdense hθ S

end TauCeti.SmoothTwoForm
