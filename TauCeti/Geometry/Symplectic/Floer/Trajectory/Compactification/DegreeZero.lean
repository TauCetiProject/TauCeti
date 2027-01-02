/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.RepresentingChainSystem
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cubical
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactification.BarraudCornea
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Count.Differential
import TauCeti.AlgebraicTopology.Singular.Cubical.Augment
import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Relative.TotallyDisconnected
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactification.IndexOne
import TauCeti.Topology.Order.OrderClosed

/-!
# The degree-zero part of the Barraud–Cornea cocycle of Floer moduli spaces

Let `(M, ω)` be a closed weakly exact symplectic manifold, `H` a one-periodic Hamiltonian with
nondegenerate contractible one-periodic orbits, and `J` a one-periodic family of `ω`-tame almost
complex structures. Let `S` be a twisting chain system on the compactified moduli spaces `L(x, y)`
of Floer trajectories between the contractible orbits. Its Barraud–Cornea cocycle
(`TauCeti.SmoothTwoForm.floerBarraudCorneaCocycle`) has as entry at `(x, y)` the push-forward of
the chain of `L(x, y)` into the chains `C^□_*(Ω_{y₀} Y; R)` on the Moore loops, along the evaluation
of broken trajectories into loops through a map `θ : C(AddCircle 1, M) → Y` of the free loop space
that sends the loops of all the orbits to `y₀`. This file computes the degree-zero truncation of
these entries, their image in the group ring `R[π₁(Y, y₀)]` (`TauCeti.loopChainToGroupAlgebra`),
which is the part of the cocycle seen by classical local coefficients. It is the Floer differential
in which each trajectory is weighted by the homotopy class of its loop.

* **The truncation counts loops.** If `∑ r_w [w]` is the `0`-chain of `L(x, y)` in `S`, the
  truncated entry is `∑ r_w [θ ∘ w]`, where `[θ ∘ w]` is the class in `π₁(Y, y₀)` of the loop of the
  broken trajectory `w`.
* **Between consecutive indices only unbroken trajectories contribute.** Suppose that the index
  drops along every Floer trajectory between different orbits, as for regular data. If
  `ind x = ind y + 1`, no trajectory from `x` to `y` breaks, and the sum is over the moduli space of
  Floer trajectories from `x` to `y` up to translation.
* **The coefficients are units, and `1` modulo two.** If the trajectories from `x` to `y` are
  isolated and `ind x = ind y + 1`, a chain of `L(x, y)` represents a fundamental class relative to
  the boundary exactly when its coefficients are units of the coefficient ring. So if the only unit
  is `1`, a chain system that represents the fundamental classes of the spaces `L(x, y)` relative to
  their boundaries gives every one of these trajectories the coefficient `1`.
* **Forgetting the loops gives the Floer differential.** Suppose that the area and the first Chern
  number of every sphere vanish, and that `ind` is minus the Conley–Zehnder grading `μ` of
  `TauCeti.Floer.CappedOrbit.hamiltonianGrading`. Then, for a chain system modulo two as in the
  previous item, the augmentation of the truncated entry at `(x, y)` is the coefficient
  `TauCeti.SmoothTwoForm.floerDifferentialKernel` of `x` in the differential of `y`.

The cocycle and the differential run in opposite directions along the trajectories: the entry at
`(x, y)` is the coefficient of `y` in the twisted differential of `x`, and
`TauCeti.SmoothTwoForm.floerDifferential` goes from the end of a trajectory at `s = ∞` to its end at
`s = -∞`. So the matrix of the augmented cocycle is the transpose of the matrix of the Floer
differential, which is why the grading changes its sign.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `loopChainToGroupAlgebra_floerBarraudCorneaCocycle_m`: the truncated entry is the sum, over the
  points `w` of the `0`-chain of `L(x, y)`, of the classes of the loops `θ ∘ w`.
* `zeroEquiv_sum_eq_finsum`: between consecutive indices, a sum over a `0`-chain of `L(x, y)` is
  a sum over the moduli space of Floer trajectories.
* `loopChainToGroupAlgebra_floerBarraudCorneaCocycle_m_eq_finsum`: between consecutive indices the
  truncated entry is such a sum.
* `isFundamentalClassRel_floerBrokenTrajectorySpace_iff`: between consecutive indices, a class of
  `L(x, y)` relative to the boundary is a fundamental class exactly when a chain representing it has
  unit coefficients.
* `zeroEquiv_chain_apply_eq_one_of_isRepresenting_floerBrokenTrajectorySpace`: modulo two, a
  representing chain system gives every trajectory between consecutive indices the coefficient `1`.
* `augmentation_loopChainToGroupAlgebra_floerBarraudCorneaCocycle_m`: the augmentation of the
  truncated entry is then the number of trajectories.
* `augmentation_loopChainToGroupAlgebra_floerBarraudCorneaCocycle_m_eq_floerDifferentialKernel`:
  modulo two it is the coefficient of the Floer differential, for all pairs of orbits.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) **166** (2007), 657–722.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.3.
-/

public section

open Function Set
open scoped Manifold

universe u v

namespace TauCeti.SmoothTwoForm

section Truncation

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
  {Y : Type u} [TopologicalSpace Y] {θ : C(C(AddCircle (1 : ℝ), M), Y)} {y₀ : Y}
  (hθ : ∀ x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
    θ (orbitCircleLoop x) = y₀)
  {R : Type u} [CommRing R]
  [Fintype (contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)]
  {ind : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 → ℤ}
  (S : TwistingChainSystem ind
    (floerBrokenTrajectorySpaceOrbitComp hω hωe hH hHper hJ hJper hJt hJ₀ hc) R)

/-- **The truncated Barraud–Cornea cocycle counts loops.** The image in the group ring
`R[π₁(Y, y₀)]` of the entry at `(x, y)` of the Barraud–Cornea cocycle of `S` only sees the
`0`-chain `∑ r_w [w]` of the compactified moduli space in the chain of `S`: it is `∑ r_w [θ ∘ w]`,
each broken trajectory `w` contributing the class of its loop with the coefficient of `w`. -/
theorem loopChainToGroupAlgebra_floerBarraudCorneaCocycle_m
    (x y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) :
    loopChainToGroupAlgebra Y y₀ R
        ((floerBarraudCorneaCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S).m x y) =
      (NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0)).sum fun w r ↦
        MonoidAlgebra.single (MooreLoopSpace.fundamentalGroupHom y₀
          (floerLoopEvaluation hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ x y w)) r := by
  rw [floerBarraudCorneaCocycle_m, loopChainToGroupAlgebra_cubicalChainSumMap]

variable
  (hind : ∀ ⦃x y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1⦄,
    x ≠ y → (floerTrajectorySpace ω H J x y).Nonempty → ind y < ind x)
  {x y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1}

omit [Fintype (contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)] in
include hind in
/-- **Between consecutive indices a sum over a `0`-chain is a sum over Floer trajectories.** Let the
index drop along every Floer trajectory between different orbits, and let `x ≠ y` and
`ind x ≤ ind y + 1`. Then no trajectory from `x` to `y` breaks, so, if there is a level between the
actions of `x` and `y`, summing a function `F` with `F w 0 = 0` over a `0`-chain `a = ∑ r_w [w]` of
`L(x, y)` is summing `F q r_q` over the Floer trajectories `q` from `x` to `y`, up to translation.
-/
theorem zeroEquiv_sum_eq_finsum
    (hlev : contractibleLoopAction ω.val H y < contractibleLoopAction ω.val H x →
      (floerLevels ω H c x y).Nonempty)
    (hne : x.val ≠ y.val) (hxy : ind x ≤ ind y + 1) {R : Type*} [CommRing R]
    (a : NormalizedCubicalChain (floerBrokenTrajectorySpace ω H J c x y) R 0)
    {N : Type*} [AddCommMonoid N] (F : floerBrokenTrajectorySpace ω H J c x y → R → N)
    (hF : ∀ w, F w 0 = 0) :
    (NormalizedCubicalChain.zeroEquiv _ R a).sum F =
      ∑ᶠ q : FloerModuliSpace ω H J x y,
        F (floerModuliSpaceRecord hω hωe hH hHper hJ hJper hJt hJ₀ c hne q)
          (NormalizedCubicalChain.zeroEquiv _ R a
            (floerModuliSpaceRecord hω hωe hH hHper hJ hJper hJt hJ₀ c hne q)) := by
  have hrec := (isHomeomorph_floerModuliSpaceRecord_of_index_le_add_one hind hω hH hHper hJ hJper
    hJt hωe hJ₀ hlev hne hxy).bijective
  rw [finsum_comp (g := fun w ↦ F w (NormalizedCubicalChain.zeroEquiv _ R a w)) _ hrec,
    Finsupp.sum, finsum_eq_sum_of_support_subset]
  intro w hw
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  exact fun h ↦ hw (by simp [h, hF])

include hind in
/-- **Between consecutive indices the truncated Barraud–Cornea cocycle is the Floer differential
with monodromy.** Let the index drop along every Floer trajectory between different orbits, and let
`x ≠ y` and `ind x ≤ ind y + 1`. Then the truncated entry at `(x, y)` is a sum over the Floer
trajectories `q` from `x` to `y`, up to translation: each contributes the class in `π₁(Y, y₀)` of
its loop, with its coefficient in the `0`-chain of `S`. The sum has finitely many nonzero terms. If
`ind x ≤ ind y` there are no such trajectories, and both sides vanish. -/
theorem loopChainToGroupAlgebra_floerBarraudCorneaCocycle_m_eq_finsum
    (hne : x.val ≠ y.val) (hxy : ind x ≤ ind y + 1) :
    loopChainToGroupAlgebra Y y₀ R
        ((floerBarraudCorneaCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S).m x y) =
      ∑ᶠ q : FloerModuliSpace ω H J x y,
        MonoidAlgebra.single (MooreLoopSpace.fundamentalGroupHom y₀
          (floerLoopEvaluation hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ x y
            (floerModuliSpaceRecord hω hωe hH hHper hJ hJper hJt hJ₀ c hne q)))
          (NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0)
            (floerModuliSpaceRecord hω hωe hH hHper hJ hJper hJt hJ₀ c hne q)) := by
  rw [loopChainToGroupAlgebra_floerBarraudCorneaCocycle_m]
  exact zeroEquiv_sum_eq_finsum hω hωe hH hHper hJ hJper hJt hJ₀ hind
    (fun hlt ↦ exists_mem_Ioo_of_Ioo_subset_closure_range (c := c) hlt (hdense x y)) hne hxy _ _
    fun _ ↦ MonoidAlgebra.single_zero _

include hind in
/-- **Between consecutive indices the truncated Barraud–Cornea cocycle counts trajectories.** Let
the index drop along every Floer trajectory between different orbits, let `ind x = ind y + 1`, and
let the chain of `S` give every trajectory from `x` to `y` the coefficient `1`. Then the truncated
entry at `(x, y)`, the sum of the classes of the loops of the trajectories, has as augmentation the
number of Floer trajectories from `x` to `y` up to translation. If `R` is nontrivial there are
finitely many, since the chain is a finite sum. -/
theorem augmentation_loopChainToGroupAlgebra_floerBarraudCorneaCocycle_m
    (hxy : ind x = ind y + 1)
    (hS : ∀ w, NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) w = 1) :
    MonoidAlgebra.augmentation R (FundamentalGroup Y y₀) (loopChainToGroupAlgebra Y y₀ R
        ((floerBarraudCorneaCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S).m x y)) =
      Nat.card (FloerModuliSpace ω H J x y) := by
  have hne : x.val ≠ y.val := fun h ↦ by rw [Subtype.ext h] at hxy; lia
  rw [← natCard_floerBrokenTrajectorySpace_of_index_le_add_one hind hω hH hHper hJ hJper hJt hωe
      hJ₀ (fun hlt ↦ exists_mem_Ioo_of_Ioo_subset_closure_range (c := c) hlt (hdense x y)) hne
      hxy.le,
    loopChainToGroupAlgebra_floerBarraudCorneaCocycle_m, map_finsuppSum]
  simp only [MonoidAlgebra.augmentation_single]
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  -- Every point has a nonzero coefficient, so there are finitely many.
  have : Finite (floerBrokenTrajectorySpace ω H J c x y) :=
    finite_univ_iff.1 <| (NormalizedCubicalChain.zeroEquiv _ R
      (S.chain x y 0)).support.finite_toSet.subset fun w _ ↦ by simp [hS w]
  rw [← NormalizedCubicalChain.augment_eq_sum_zeroEquiv,
    NormalizedCubicalChain.augment_eq_natCard_of_forall_zeroEquiv_eq_one _ hS]

end Truncation

section Representing

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [T2Space M] [CompactSpace M] {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {ind : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 → ℤ}
  (hind : ∀ ⦃x y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1⦄,
    x ≠ y → (floerTrajectorySpace ω H J x y).Nonempty → ind y < ind x)

include hind in
/-- **Fundamental chains between consecutive indices are the chains with unit coefficients.** Let
the index drop along every Floer trajectory between different orbits, let `ind x ≤ ind y + 1`, and
let the points of the moduli space from `x` to `y` be isolated, as for regular data. Let the chain
`a` represent a class `ν` of the compactified moduli space relative to its boundary, with
coefficients in a commutative ring `k`. Then `ν` is a fundamental class exactly when the `0`-chain
of `a` gives every broken trajectory from `x` to `y` a unit of `k` as coefficient. Over `ℤ` the
units are `±1`, the signs in a signed count of trajectories. -/
theorem isFundamentalClassRel_floerBrokenTrajectorySpace_iff
    {ι : Type v} {c : ι → ℝ} (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    {k : Type (max u v)} [CommRing k]
    {x y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1}
    [DiscreteTopology (FloerModuliSpace ω H J x y)] (hxy : ind x ≤ ind y + 1)
    {a : normalizedCubicalChainAlgebra (TopCat.of (floerBrokenTrajectorySpace ω H J c x y)) k}
    {ν : ((TopPair.ofSubset (X := TopCat.of (floerBrokenTrajectorySpace ω H J c x y))
      (floerBrokenTrajectorySpaceBoundary ω H J c x y)).cubicalChainComplex k).homology
      (ind x - ind y - 1).toNat}
    (ha : IsRepresentingChain a ν) :
    IsFundamentalClassRel ν ↔ ∀ w, IsUnit (NormalizedCubicalChain.zeroEquiv _ k (a 0) w) := by
  -- The compactified moduli space is discrete with empty boundary. Without levels between the
  -- actions it has at most one point, and it is empty if `x = y`.
  have : DiscreteTopology (floerBrokenTrajectorySpace ω H J c x y) := by
    by_cases hne : x.val = y.val
    · have : IsEmpty (floerBrokenTrajectorySpace ω H J c x y) :=
        ⟨fun w ↦ (mem_floerBrokenTrajectorySpace.1 w.property).1 hne⟩
      infer_instance
    rcases (floerLevels ω H c x y).eq_empty_or_nonempty with hl | hl
    · have := isEmpty_coe_sort.2 hl
      infer_instance
    · exact (isHomeomorph_floerModuliSpaceRecord_of_index_le_add_one hind hω hH hHper hJ hJper hJt
        hωe hJ₀ (fun _ ↦ hl) hne hxy).homeomorph.symm.isEmbedding.discreteTopology
  have hB := floerBrokenTrajectorySpaceBoundary_eq_empty_of_index_le_add_one (c := c) hind hω hH
    hHper hJ hJper hJt hxy
  -- The class has degree `(ind x - ind y - 1).toNat = 0`.
  generalize hn : (ind x - ind y - 1).toNat = n at ν ha
  obtain rfl : n = 0 := by lia
  exact ha.isFundamentalClassRel_iff.trans
    ⟨fun h w ↦ h w (hB ▸ notMem_empty w), fun h w _ ↦ h w⟩

include hind in
/-- **Representing chain systems take the value `1` between consecutive indices.** Let the index
drop along every Floer trajectory between different orbits, let `ind x ≤ ind y + 1`, and let the
points of the moduli space from `x` to `y` be isolated, as for regular data. With coefficients in a
commutative ring `k` whose only unit is `1`, such as `ZMod 2`, a twisting chain system representing
fundamental classes of the compactified moduli spaces relative to their boundaries gives every
trajectory from `x` to `y` the coefficient `1`. For other rings the coefficients are units, by
`TauCeti.SmoothTwoForm.isFundamentalClassRel_floerBrokenTrajectorySpace_iff`. -/
theorem zeroEquiv_chain_apply_eq_one_of_isRepresenting_floerBrokenTrajectorySpace
    [Fintype (contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)]
    {ι : Type v} {c : ι → ℝ} {hω : ω.IsNondegenerate} {hωe : IsWeaklyExact ω.val}
    {hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H)} {hHper : Periodic H 1}
    {hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target)}
    {hJper : Periodic J 1} {hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)}
    {hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v}
    {hc : ∀ x ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ i, c i ≠ contractibleLoopAction ω.val H x}
    (k : Type (max u v)) [CommRing k] [Subsingleton kˣ]
    {μ : ∀ x y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ((TopPair.ofSubset (X := TopCat.of (floerBrokenTrajectorySpace ω H J c x y))
        (floerBrokenTrajectorySpaceBoundary ω H J c x y)).cubicalChainComplex k).homology
        (ind x - ind y - 1).toNat}
    {S : TwistingChainSystem
      (M := fun x y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 ↦
        TopCat.of (floerBrokenTrajectorySpace ω H J c x y)) ind
      (floerBrokenTrajectorySpaceOrbitComp hω hωe hH hHper hJ hJper hJt hJ₀ hc) k}
    (hS : S.IsRepresenting
      (M := fun x y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 ↦
        TopCat.of (floerBrokenTrajectorySpace ω H J c x y))
      (ι := floerBrokenTrajectorySpaceOrbitComp hω hωe hH hHper hJ hJper hJt hJ₀ hc)
      (fun x y ↦ floerBrokenTrajectorySpaceBoundary ω H J c x y) μ)
    {x y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1}
    (hxy : ind x ≤ ind y + 1) (hμ : IsFundamentalClassRel (μ x y))
    [DiscreteTopology (FloerModuliSpace ω H J x y)] (w : floerBrokenTrajectorySpace ω H J c x y) :
    NormalizedCubicalChain.zeroEquiv _ k (S.chain x y 0) w = 1 :=
  isUnit_iff_eq_one.1 <| (isFundamentalClassRel_floerBrokenTrajectorySpace_iff hind hω hωe hH hHper
    hJ hJper hJt hJ₀ hxy ((TwistingChainSystem.isRepresenting_iff _ _).1 hS x y
      (index_lt_of_mem_floerBrokenTrajectorySpace hind hω hH hHper hJ hJper hJt w.property))).1 hμ w

end Representing

section FloerDifferential

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [T2Space M] [CompactSpace M] {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  [Fintype (contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)]
  {ind : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 → ℤ}
  (hind : ∀ ⦃x y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1⦄,
    x ≠ y → (floerTrajectorySpace ω H J x y).Nonempty → ind y < ind x)

open Floer AlgebraicTopology HomotopyGroup

include hind in
/-- **Modulo two the augmented Barraud–Cornea cocycle is the Floer differential.** Let `(M, ω)` be a
closed symplectic manifold such that the area and the first Chern number of every sphere vanish
(so that the period group is trivial, by `TauCeti.Floer.SphericalPeriodGroup.subsingleton_iff`).
Let `ind` be minus the Conley–Zehnder grading of the orbits, for any caps `κ`, and let it drop along
every Floer trajectory between different orbits, as for regular data. Let `x` and `y` be orbits
and, if `ind x = ind y + 1`, let the chain of `S` at `(x, y)`, with coefficients in `ZMod 2`, give
every trajectory from `x` to `y` the coefficient `1`, as those of representing chain systems do
when the moduli space from `x` to `y` is discrete
(`TauCeti.SmoothTwoForm.zeroEquiv_chain_apply_eq_one_of_isRepresenting_floerBrokenTrajectorySpace`).
Then the augmentation of the truncated entry at `(x, y)` is the coefficient of `x` in the mod-two
Floer differential of `y`. -/
theorem augmentation_loopChainToGroupAlgebra_floerBarraudCorneaCocycle_m_eq_floerDifferentialKernel
    {ι : Type*} {c : ι → ℝ} (hσ : ω.IsSymplectic) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hσ.isNondegenerate.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (hc : ∀ x ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ i, c i ≠ contractibleLoopAction ω.val H x)
    (hnd : ∀ x ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1) (x 0))
    (hdense : ∀ x y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      Ioo (contractibleLoopAction ω.val H y) (contractibleLoopAction ω.val H x) ⊆
        closure (range c))
    {Y : Type} [TopologicalSpace Y] {θ : C(C(AddCircle (1 : ℝ), M), Y)} {y₀ : Y}
    (hθ : ∀ x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      θ (orbitCircleLoop x) = y₀)
    {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of M) →+ ℝ}
    {c₁ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of M) →+ ℤ}
    (hc₁ : ∀ y b, c₁ (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
    [Subsingleton (SphericalPeriodGroup a c₁)]
    (κ : ∀ x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      OrbitCapClass a c₁ x)
    (hgr : ∀ x, ind x = -CappedOrbit.hamiltonianGrading hσ hc₁ hH ⟨x, κ x⟩)
    (S : TwistingChainSystem ind (floerBrokenTrajectorySpaceOrbitComp hσ.isNondegenerate hωe hH
      hHper hJ hJper hJt hJ₀ hc) (ZMod 2))
    (x y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (hS : ind x = ind y + 1 →
      ∀ w, NormalizedCubicalChain.zeroEquiv _ (ZMod 2) (S.chain x y 0) w = 1) :
    MonoidAlgebra.augmentation (ZMod 2) (FundamentalGroup Y y₀)
        (loopChainToGroupAlgebra Y y₀ (ZMod 2) ((floerBarraudCorneaCocycle hσ.isNondegenerate hωe
          hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S).m x y)) =
      floerDifferentialKernel hσ hc₁ hH J ⟨y, κ y⟩ ⟨x, κ x⟩ := by
  by_cases hxy : ind x = ind y + 1
  · rw [augmentation_loopChainToGroupAlgebra_floerBarraudCorneaCocycle_m hσ.isNondegenerate hωe hH
        hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S hind hxy (hS hxy),
      floerDifferentialKernel_def, floerTrajectoryCount_eq_natCard (by rw [hgr, hgr] at hxy; lia)]
  · -- Otherwise both sides vanish for degree reasons.
    rw [loopChainToGroupAlgebra_eq_zero_of_mem (by lia)
      ((floerBarraudCorneaCocycle hσ.isNondegenerate hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
        S).mem_graded x y), map_zero]
    by_contra h
    have := hamiltonianGrading_eq_of_floerDifferentialKernel_ne_zero (Ne.symm h)
    rw [hgr, hgr] at hxy
    lia

end FloerDifferential

end TauCeti.SmoothTwoForm
