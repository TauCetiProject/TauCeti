/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactification

/-!
# Compactified moduli spaces of Floer trajectories of index one

Let `(M, ω)` be a closed weakly exact symplectic manifold, `H` a one-periodic Hamiltonian and `J`
a one-periodic family of `ω`-tame almost complex structures. Let `ind` be a grading of the
contractible one-periodic orbits of `H` by integers which drops along every Floer trajectory
between different orbits. For regular data on a symplectically aspherical manifold the
Conley–Zehnder index is such a grading: the trajectories from `x` to `y` form a manifold of
dimension `ind x - ind y`, on which the translations act freely if `x ≠ y`.

Each component of a broken trajectory lowers the index by at least one, so a broken trajectory from
`x` to `y` has at most `ind x - ind y` components
(`TauCeti.SmoothTwoForm.IsBrokenFloerTrajectory.index_last_add_le`). Hence nothing breaks between
orbits `x` and `y` with `ind x ≤ ind y + 1`: the boundary of the compactified moduli space is empty,
and the compactification is the moduli space `FloerModuliSpace ω H J x y` itself. So this moduli
space is compact if the orbits are nondegenerate, and finite if moreover its points are isolated, as
they are for regular data. These finite sets are what the Floer differential counts.

That the index drops is a hypothesis on `ind` here, since the regularity of the data enters only
through it.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `IsBrokenFloerTrajectory.index_last_add_le`: the number of components of a broken trajectory is
  at most the difference of the indices of its ends.
* `floerBrokenTrajectorySpaceBoundary_eq_empty_of_index_le_add_one`: nothing breaks between orbits
  of index difference at most one.
* `isHomeomorph_floerModuliSpaceRecord_of_index_le_add_one`: the compactified moduli space is then
  the moduli space, so that it has the same number of points
  (`natCard_floerBrokenTrajectorySpace_of_index_le_add_one`).
* `compactSpace_floerModuliSpace_of_index_le_add_one`,
  `finite_floerModuliSpace_of_index_le_add_one`: the moduli space is then compact, and finite if it
  is discrete.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on the finiteness of the trajectories of index one.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.3.
-/

public section

open Function Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {ι : Type*} {c : ι → ℝ}
  {ind : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 → ℤ}
  (hind : ∀ ⦃x y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1⦄,
    x ≠ y → (floerTrajectorySpace ω H J x y).Nonempty → ind y < ind x)

include hind

/-- **The number of components of a broken trajectory is at most the drop of the index.** Let the
index drop along every Floer trajectory between different orbits. If a broken trajectory runs
through the orbits `x 0, …, x k`, then `ind (x k) + k ≤ ind (x 0)`. -/
theorem IsBrokenFloerTrajectory.index_last_add_le {k : ℕ}
    {x : Fin (k + 1) → contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1}
    {z : Fin k → C(ℝ × ℝ, M)} (h : IsBrokenFloerTrajectory ω H J (fun j ↦ (x j).val) z) :
    ind (x (Fin.last k)) + k ≤ ind (x 0) := by
  suffices ∀ j : Fin (k + 1), ind (x j) + (j : ℕ) ≤ ind (x 0) by simpa using this (Fin.last k)
  refine Fin.induction (by simp) fun j hj ↦ ?_
  have := hind (Subtype.coe_ne_coe.1 (h.ne j)) ⟨z j, h.rel j⟩
  simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at hj ⊢
  lia

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M]
  (hω : ω.IsNondegenerate)
  (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I α J)
    (univ ×ˢ (extChartAt I α).target))
  (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
  {x y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1}

include hω hH hHper hJ hJper hJt

omit hind in
/-- A point of the compactified moduli space from an orbit `x` to an orbit `y` records a broken
trajectory with at least one component, which runs through orbits. -/
private theorem exists_isBrokenFloerTrajectory_of_mem
    {w : floerLevels ω H c x y → C(ℝ × ℝ, M)} (hw : w ∈ floerBrokenTrajectorySpace ω H J c x y) :
    ∃ (k : ℕ) (γ : Fin (k + 1) →
        contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
      (z : Fin k → C(ℝ × ℝ, M)), k ≠ 0 ∧ IsBrokenFloerTrajectory ω H J (fun j ↦ (γ j).val) z ∧
        γ 0 = x ∧ γ (Fin.last k) = y ∧ ∀ i,
          contractibleLoopAction ω.val H (fun t ↦ w i (0, t)) = c i ∧
            ∃ j s, translationFlow ((1, 0) : ℝ × ℝ) s (z j) = w i := by
  obtain ⟨hne, k, γ, z, h, h₀, h₁, hz⟩ := mem_floerBrokenTrajectorySpace.1 hw
  have hk : k ≠ 0 := by rintro rfl; exact hne (h₀.symm.trans h₁)
  lift γ to Fin (k + 1) → contractiblePeriodicSolutions
    (fun t ↦ ω.hamiltonianVectorField (H t)) 1 using
    h.mem_contractiblePeriodicSolutions hω hH hHper hJ hJper hJt hk
  exact ⟨k, γ, z, hk, h, Subtype.ext h₀, Subtype.ext h₁, hz⟩

/-- **The index drops along broken trajectories**, if it drops along every Floer trajectory between
different orbits. -/
theorem index_lt_of_mem_floerBrokenTrajectorySpace
    {w : floerLevels ω H c x y → C(ℝ × ℝ, M)} (hw : w ∈ floerBrokenTrajectorySpace ω H J c x y) :
    ind y < ind x := by
  obtain ⟨k, γ, z, hk, h, rfl, rfl, -⟩ := exists_isBrokenFloerTrajectory_of_mem hω hH hHper hJ hJper
    hJt hw
  have := h.index_last_add_le hind
  lia

/-- **Nothing breaks in index difference at most one.** Let the index drop along every Floer
trajectory between different orbits. If `ind x ≤ ind y + 1`, the compactified moduli space from `x`
to `y` has empty boundary. -/
theorem floerBrokenTrajectorySpaceBoundary_eq_empty_of_index_le_add_one
    (hxy : ind x ≤ ind y + 1) : floerBrokenTrajectorySpaceBoundary ω H J c x y = ∅ := by
  refine eq_empty_of_forall_notMem fun w hw ↦ mem_floerBrokenTrajectorySpaceBoundary.1 hw ?_
  have hne := (mem_floerBrokenTrajectorySpace.1 w.property).1
  obtain ⟨k, γ, z, hk, h, rfl, rfl, hz⟩ :=
    exists_isBrokenFloerTrajectory_of_mem hω hH hHper hJ hJper hJt w.property
  have := h.index_last_add_le hind
  -- There is only one component.
  obtain rfl : k = 1 := by lia
  refine mem_floerTrajectoryRecords.2 ⟨hne, z 0, h.rel 0, fun i ↦ ⟨(hz i).1, ?_⟩⟩
  obtain ⟨-, j, s, hs⟩ := hz i
  exact ⟨s, by rwa [Fin.fin_one_eq_zero j] at hs⟩

variable (hωe : IsWeaklyExact ω.val)
  (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)

/-- **In index difference at most one the compactified moduli space is the moduli space.** Let the
index drop along every Floer trajectory between different orbits, and let the levels separate the
actions of the orbits. If `x ≠ y` and `ind x ≤ ind y + 1`, sending a Floer trajectory from `x` to
`y`, up to translation, to its record is a homeomorphism of the moduli space onto its
compactification. -/
theorem isHomeomorph_floerModuliSpaceRecord_of_index_le_add_one
    (hsep : ∀ x ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ y ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        contractibleLoopAction ω.val H x < contractibleLoopAction ω.val H y →
          ∃ i, c i ∈ Ioo (contractibleLoopAction ω.val H x) (contractibleLoopAction ω.val H y))
    (hne : x.val ≠ y.val) (hxy : ind x ≤ ind y + 1) :
    IsHomeomorph (floerModuliSpaceRecord hω hωe hH hHper hJ hJper hJt hJ₀ c hne) := by
  have hsurj : Surjective (floerModuliSpaceRecord hω hωe hH hHper hJ hJper hJt hJ₀ c hne) := by
    rw [← range_eq_univ, range_floerModuliSpaceRecord,
      floerBrokenTrajectorySpaceBoundary_eq_empty_of_index_le_add_one hind hω hH hHper hJ hJper hJt
        hxy, compl_empty]
  refine isHomeomorph_iff_isEmbedding_surjective.2 ⟨?_, hsurj⟩
  rcases isEmpty_or_nonempty (FloerModuliSpace ω H J x y) with hE | ⟨⟨m⟩⟩
  · exact .of_subsingleton _
  · -- Along a trajectory the action drops, so there is a level between the actions of `x` and `y`.
    obtain ⟨u, -⟩ := Quotient.exists_rep m
    exact isEmbedding_floerModuliSpaceRecord hω hωe hH hHper hJ hJper hJt hJ₀ hne
      (hsep y y.property x x.property ((mem_floerTrajectorySpace.1
        u.property).contractibleLoopAction_lt hω hωe hH hHper hJ hJper hJt hJ₀ hne))

include hωe hJ₀ in
/-- **Counting broken trajectories in index difference at most one.** Under the assumptions of
`TauCeti.SmoothTwoForm.isHomeomorph_floerModuliSpaceRecord_of_index_le_add_one`, the compactified
moduli space has as many points as the moduli space. -/
theorem natCard_floerBrokenTrajectorySpace_of_index_le_add_one
    (hsep : ∀ x ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ y ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        contractibleLoopAction ω.val H x < contractibleLoopAction ω.val H y →
          ∃ i, c i ∈ Ioo (contractibleLoopAction ω.val H x) (contractibleLoopAction ω.val H y))
    (hne : x.val ≠ y.val) (hxy : ind x ≤ ind y + 1) :
    Nat.card (floerBrokenTrajectorySpace ω H J c x y) = Nat.card (FloerModuliSpace ω H J x y) :=
  (Nat.card_congr (isHomeomorph_floerModuliSpaceRecord_of_index_le_add_one hind hω hH hHper hJ
    hJper hJt hωe hJ₀ hsep hne hxy).homeomorph.toEquiv).symm

variable (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
  IsNondegenerateFixedPt I
    (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1) (x 0))

include hωe hJ₀ hnd

/-- **The moduli space is compact in index difference at most one.** Let all one-periodic orbits of
`H` be nondegenerate, and let the index drop along every Floer trajectory between different orbits.
If `ind x ≤ ind y + 1`, the space of Floer trajectories from `x` to `y` modulo translation is
compact. No condition on the actions of the other orbits is needed, unlike in
`TauCeti.SmoothTwoForm.compactSpace_floerModuliSpace`. -/
theorem compactSpace_floerModuliSpace_of_index_le_add_one (hxy : ind x ≤ ind y + 1) :
    CompactSpace (FloerModuliSpace ω H J x y) := by
  by_cases hne : x.val = y.val
  · have := (subsingleton_floerTrajectorySpace_of_le hω hωe hH hHper hJ hJper hJt hJ₀
      (congrArg (contractibleLoopAction ω.val H) hne).le).coe_sort
    infer_instance
  obtain ⟨C, hC, hCc, hCsep⟩ := exists_finite_separating_contractibleLoopAction hω hH
    fun x hx ↦ hnd x (contractiblePeriodicSolutions_subset hx)
  have := hC.to_subtype
  have : CompactSpace (floerBrokenTrajectorySpace ω H J (Subtype.val : C → ℝ) x y) :=
    isCompact_iff_compactSpace.1 <| isCompact_floerBrokenTrajectorySpace hω hωe hH hHper hJ hJper
      hJt hJ₀ (fun x hx i h ↦ hCc x hx (h ▸ i.property)) hnd
  have hhom := isHomeomorph_floerModuliSpaceRecord_of_index_le_add_one (c := (Subtype.val : C → ℝ))
    hind hω hH hHper hJ hJper hJt hωe hJ₀ (fun x hx y hy hlt ↦
      let ⟨l, hl, hl'⟩ := hCsep x hx y hy hlt; ⟨⟨l, hl⟩, hl'⟩) hne hxy
  exact hhom.homeomorph.symm.compactSpace

/-- **Finitely many trajectories in index difference at most one.** Under the assumptions of
`TauCeti.SmoothTwoForm.compactSpace_floerModuliSpace_of_index_le_add_one`, if the points of the
moduli space are isolated, as they are for regular data, then there are finitely many Floer
trajectories from `x` to `y` up to translation. -/
theorem finite_floerModuliSpace_of_index_le_add_one [DiscreteTopology (FloerModuliSpace ω H J x y)]
    (hxy : ind x ≤ ind y + 1) : Finite (FloerModuliSpace ω H J x y) :=
  have := compactSpace_floerModuliSpace_of_index_le_add_one hind hω hH hHper hJ hJper hJt hωe hJ₀
    hnd hxy
  finite_of_compact_of_discrete

end TauCeti.SmoothTwoForm
