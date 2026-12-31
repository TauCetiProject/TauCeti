/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.FreeLoop.Compactification
public import TauCeti.Geometry.Symplectic.Liouville.Floer.Breaking

/-!
# Compactified moduli spaces of Floer trajectories on Liouville completions

Let `M` be a completion of the Liouville domain `W ⊆ M` for the symplectic form `ω = dα`, with
radial coordinate `r = TauCeti.liouvilleRadialCoordinate Z W` on its cylindrical end, and let
`R ≥ 1`. Let `G` be a smooth time-dependent Hamiltonian that is linear at infinity,
`G_t = a r + b(t)` on `{r > R}`, and let `J_t` be almost complex structures tamed by `ω` and of
contact type on `{r > R}`. Suppose that all one-periodic orbits of `G` lie in `{r ≤ R}` and are
nondegenerate. The first condition holds when the slope `a ≠ 0` is not a period of the radial field
`X_r` (`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_periodic`), that is, of the
Reeb flow on the boundary.

Under these assumptions `G` has finitely many one-periodic orbits, contractible or not, and the
moduli space of Floer trajectories between any two of them has a compactification by broken
trajectories, although `M` is not compact. By the maximum principle every Floer trajectory stays in
the compact set `{r ≤ R}`, whatever its ends, since these are one-periodic orbits. So the results
for exact manifolds (`TauCeti.Geometry.Symplectic.Floer.Trajectory.FreeLoop.Compactification`)
apply. The points of the compactified space
`TauCeti.SmoothTwoForm.freeLoopFloerBrokenTrajectorySpace` are the records of broken trajectories on
levels `c i` of the action `A_G(x) = -∫_x α - ∫₀¹ G(t, x(t)) dt` (`TauCeti.exactLoopAction`), which
avoid the actions of the orbits.

The description of the boundary as the union of the images of the composition maps
(`TauCeti.SmoothTwoForm.freeLoopFloerBrokenTrajectorySpaceBoundary_eq_iUnion`) and the associativity
of these maps (`TauCeti.SmoothTwoForm.freeLoopFloerBrokenTrajectorySpaceComp_assoc`) need no
condition at infinity, and hold here for the nondegenerate form `ω` and the primitive `α`.

No transversality is assumed, and nothing is said about gluing.

## Main results

In the namespace `TauCeti.IsLiouvilleCompletion`:

* `finite_periodicSolutions_hamiltonianVectorField`: there are finitely many one-periodic orbits.
* `exists_finite_separating_exactLoopAction`: finitely many levels separate their actions.
* `isCompact_freeLoopFloerBrokenTrajectorySpace`: the compactified moduli space is compact.
* `isClosedEmbedding_freeLoopFloerBrokenTrajectorySpaceComp`: the composition maps are closed
  embeddings.
* `isClosed_freeLoopFloerBrokenTrajectorySpaceBoundary`: the boundary is closed.
* `isOpenEmbedding_freeLoopFloerModuliSpaceRecord`: the moduli space is an open subspace of its
  compactification.

## References

* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Section 3 (Floer trajectories of Hamiltonians linear at infinity).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3 (compactness up to breaking).
* J.-F. Barraud and O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) **166** (2007), 657–722 (compactified moduli spaces and their product faces).
-/

public section

open Filter Function Set Topology
open scoped Manifold

namespace TauCeti.IsLiouvilleCompletion

open SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M} {Z : (x : M) → TangentSpace I x}
  {R : ℝ} {G : ℝ → M → ℝ} {J : ℝ → SmoothAlmostComplexStructure I M} {a : ℝ} {b : ℝ → ℝ}
  {x₀ x₁ q : ℝ → M} {ι : Type*} {c : ι → ℝ}

variable (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val)
  (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry G))
  (hGR : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (G t)) 1,
    ∀ t, liouvilleRadialCoordinate Z W (x t) ≤ R)
  (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (G t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) 0 1) (x 0))

/-! ### The orbits -/

section Orbits

include h hZ hG hGR hnd

/-- **A Hamiltonian on a Liouville completion has finitely many one-periodic orbits**, contractible
or not, if they are nondegenerate and lie in `{r ≤ R}`. For a Hamiltonian that is linear on
`{r > R}` they lie there when the slope is not a period
(`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_periodic`). -/
theorem finite_periodicSolutions_hamiltonianVectorField :
    (periodicSolutions (fun t ↦ ω.hamiltonianVectorField (G t)) 1).Finite :=
  (finite_setOf_mem_periodicSolutions_of_isCompact
    (h.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp)
      (hG.of_le (by norm_num)))
    (h.isCompact_setOf_liouvilleRadialCoordinate_le hZ R) 0
    (h.isNondegenerate.forall_mem_periodicSolutions_hamiltonianVectorField_eventually_eq
      (hG.of_le (by simp)) fun x hx _ ↦ hnd x hx)).subset fun x hx ↦ ⟨hx, hGR x hx⟩

/-- **Separating levels exist.** There is a finite set of levels that contains no action of a
one-periodic orbit and contains a level between any two different ones, if the orbits are
nondegenerate and lie in `{r ≤ R}`. -/
theorem exists_finite_separating_exactLoopAction :
    ∃ C : Set ℝ, C.Finite ∧
      (∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (G t)) 1,
        exactLoopAction α.val G x ∉ C) ∧
      ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (G t)) 1,
        ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (G t)) 1,
          exactLoopAction α.val G x < exactLoopAction α.val G y →
            (C ∩ Ioo (exactLoopAction α.val G x) (exactLoopAction α.val G y)).Nonempty :=
  SmoothTwoForm.exists_finite_separating_exactLoopAction
    (h.finite_periodicSolutions_hamiltonianVectorField hZ hG hGR hnd) α

end Orbits

/-! ### The compactified moduli spaces -/

variable (hR : 1 ≤ R)
  (hGlin : ∀ t x, R < liouvilleRadialCoordinate Z W x →
    G t x = a * liouvilleRadialCoordinate Z W x + b t)
  (hJ : ∀ β, ContDiffOn ℝ (⊤ : ℕ∞)
    (Floer.almostComplexInChartAt I β fun t ↦ (J t).almostComplexStructureAt)
    (univ ×ˢ (extChartAt I β).target))
  (hJt : ∀ t, ω.Tames (J t))
  (hJc : ∀ t x, R < liouvilleRadialCoordinate Z W x → ∀ v,
    mvfderiv I (liouvilleRadialCoordinate Z W) x (J t x v) = -α.val x ![v])

include h hZ hG hGR hR hGlin hJ hJt hJc

/-- **All Floer trajectories on a Liouville completion lie in `{r ≤ R}`**, if the one-periodic
orbits do: the ends of a trajectory are one-periodic orbits, and the maximum principle applies. -/
theorem liouvilleRadialCoordinate_le_of_forall_mem_periodicSolutions (x₀ x₁ : ℝ → M)
    (u : ℝ × ℝ → M)
    (hu : IsFreeLoopFloerTrajectory ω G (fun t ↦ (J t).almostComplexStructureAt) x₀ x₁ u)
    (z : ℝ × ℝ) : liouvilleRadialCoordinate Z W (u z) ≤ R :=
  have hJt' (t : ℝ) := h.isNondegenerate.tames_iff.1 (hJt t)
  h.liouvilleRadialCoordinate_le_of_isFreeLoopFloerTrajectory hZ hR hG hGlin hJ hJt hJc
    (fun t _ ↦ hGR _ (hu.left_mem_periodicSolutions h.isNondegenerate h.mextDeriv_eq hG hJ hJt') t)
    (fun t _ ↦ hGR _ (hu.right_mem_periodicSolutions h.isNondegenerate h.mextDeriv_eq hG hJ hJt') t)
    hu z

variable (hc : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (G t)) 1,
  ∀ i, c i ≠ exactLoopAction α.val G x)

section Nondegenerate

variable [Countable ι]

include hnd hc

/-- **The compactified moduli space of Floer trajectories on a Liouville completion is compact**,
in every index difference. The one-periodic orbits of `G` are assumed to be nondegenerate and to
lie in `{r ≤ R}`, and none of the countably many levels is the action of one of them. -/
theorem isCompact_freeLoopFloerBrokenTrajectorySpace :
    IsCompact (freeLoopFloerBrokenTrajectorySpace ω α G
      (fun t ↦ (J t).almostComplexStructureAt) c x₀ x₁) :=
  SmoothTwoForm.isCompact_freeLoopFloerBrokenTrajectorySpace h.isNondegenerate h.mextDeriv_eq hG hJ
    (fun t ↦ h.isNondegenerate.tames_iff.1 (hJt t))
    (h.isCompact_setOf_liouvilleRadialCoordinate_le hZ R)
    (h.liouvilleRadialCoordinate_le_of_forall_mem_periodicSolutions hZ hG hGR hR hGlin hJ hJt hJc)
    (fun x hx ↦ h.isNondegenerate.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq
      (hG.of_le (by simp)) hx (hnd x hx)) hc

/-- **The composition maps are closed embeddings**, for the compactified moduli spaces of Floer
trajectories on a Liouville completion. -/
theorem isClosedEmbedding_freeLoopFloerBrokenTrajectorySpaceComp
    (hq : ∀ i, c i ≠ exactLoopAction α.val G q)
    (hq' : exactLoopAction α.val G q ∈
      Ioo (exactLoopAction α.val G x₁) (exactLoopAction α.val G x₀)) :
    IsClosedEmbedding (freeLoopFloerBrokenTrajectorySpaceComp (x₀ := x₀) (x₁ := x₁) ω α G
      (fun t ↦ (J t).almostComplexStructureAt) hq hq') :=
  SmoothTwoForm.isClosedEmbedding_freeLoopFloerBrokenTrajectorySpaceComp h.isNondegenerate
    h.mextDeriv_eq hG hJ (fun t ↦ h.isNondegenerate.tames_iff.1 (hJt t))
    (h.isCompact_setOf_liouvilleRadialCoordinate_le hZ R)
    (h.liouvilleRadialCoordinate_le_of_forall_mem_periodicSolutions hZ hG hGR hR hGlin hJ hJt hJc)
    (fun x hx ↦ h.isNondegenerate.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq
      (hG.of_le (by simp)) hx (hnd x hx)) hc hq hq'

variable (hsep : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (G t)) 1,
  ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (G t)) 1,
    exactLoopAction α.val G x < exactLoopAction α.val G y →
      ∃ i, c i ∈ Ioo (exactLoopAction α.val G x) (exactLoopAction α.val G y))

include hsep

/-- **The boundary is closed** in the compactified moduli space of Floer trajectories on a Liouville
completion, for levels that avoid and separate the actions of the one-periodic orbits. -/
theorem isClosed_freeLoopFloerBrokenTrajectorySpaceBoundary :
    IsClosed (freeLoopFloerBrokenTrajectorySpaceBoundary ω α G
      (fun t ↦ (J t).almostComplexStructureAt) c x₀ x₁) :=
  SmoothTwoForm.isClosed_freeLoopFloerBrokenTrajectorySpaceBoundary h.isNondegenerate
    h.mextDeriv_eq hG hJ (fun t ↦ h.isNondegenerate.tames_iff.1 (hJt t))
    (h.isCompact_setOf_liouvilleRadialCoordinate_le hZ R)
    (h.liouvilleRadialCoordinate_le_of_forall_mem_periodicSolutions hZ hG hGR hR hGlin hJ hJt hJc)
    (fun x hx ↦ h.isNondegenerate.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq
      (hG.of_le (by simp)) hx (hnd x hx)) hc hsep

/-- **The moduli space of Floer trajectories on a Liouville completion is an open subspace of its
compactification**, for levels that avoid and separate the actions of the one-periodic orbits. Its
image is the complement of the boundary
(`TauCeti.SmoothTwoForm.range_freeLoopFloerModuliSpaceRecord`). -/
theorem isOpenEmbedding_freeLoopFloerModuliSpaceRecord (hne : x₀ ≠ x₁) :
    IsOpenEmbedding (freeLoopFloerModuliSpaceRecord h.isNondegenerate h.mextDeriv_eq hG hJ
      (fun t ↦ h.isNondegenerate.tames_iff.1 (hJt t))
      (h.isCompact_setOf_liouvilleRadialCoordinate_le hZ R)
      (h.liouvilleRadialCoordinate_le_of_forall_mem_periodicSolutions hZ hG hGR hR hGlin hJ hJt hJc)
      c hne) :=
  SmoothTwoForm.isOpenEmbedding_freeLoopFloerModuliSpaceRecord h.isNondegenerate h.mextDeriv_eq hG
    hJ (fun t ↦ h.isNondegenerate.tames_iff.1 (hJt t))
    (h.isCompact_setOf_liouvilleRadialCoordinate_le hZ R)
    (h.liouvilleRadialCoordinate_le_of_forall_mem_periodicSolutions hZ hG hGR hR hGlin hJ hJt hJc)
    hne
    (fun x hx ↦ h.isNondegenerate.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq
      (hG.of_le (by simp)) hx (hnd x hx)) hc hsep

end Nondegenerate

end TauCeti.IsLiouvilleCompletion
