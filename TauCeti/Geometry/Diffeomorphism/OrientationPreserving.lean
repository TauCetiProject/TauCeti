/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Topology
public import TauCeti.Geometry.Manifold.Degree.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Orientation
import TauCeti.Geometry.Manifold.Orientation.Pullback
import TauCeti.Geometry.Manifold.Topology

/-!
# The orientation-preserving diffeomorphisms and the degree

Let `M` be a manifold with an orientation `o`. The `C^n` diffeomorphisms of `M` preserving `o` at
every point form the subgroup `Diff⁺(M)`, written `Diffeomorph.orientationPreservingSubgroup o`,
of the group `Diff(M) = TauCeti.Diff I M n`. The topology and degree results below assume `n ≠ 0`.

**Topology.** For compact `M`, where `Diff(M)` carries the weak Whitney topology, `Diff⁺(M)` is open
and closed (`Diffeomorph.isClopen_orientationPreservingSubgroup`). This holds for diffeomorphisms
between two oriented manifolds: those preserving the orientations at every point form an open and
closed set (`Diffeomorph.isClopen_setOf_forall_isOrientationPreservingAt`). At a single point,
preservation is open (`ContMDiffMap.isOpen_setOf_isOrientationPreservingAt`) and so is its
complement, reversal, since a diffeomorphism does one of the two at each point. On a connected
component, preservation at one point gives it at every point, and a compact manifold has finitely
many components.

**The degree.** If `M` is moreover preconnected, a diffeomorphism either preserves `o` everywhere or
reverses it everywhere
(`Diffeomorph.forall_isOrientationPreservingAt_or_forall_isOrientationReversingAt`). The degree
homomorphism `Diffeomorph.degreeHom hn o : Diff(M) →* ℤˣ` sends the diffeomorphisms of the first
kind to `1` and the others to `-1`. Its kernel is `Diff⁺(M)` (`Diffeomorph.ker_degreeHom`), which
therefore has index at most two (`Diffeomorph.index_orientationPreservingSubgroup_le_two`). It is
the orientation sign at any point (`Diffeomorph.degreeHom_eq_orientationSign`), and it is the
degree: the signed count `TauCeti.degreeAtRegularValue o o Φ y` of the fibre over any point `y`
(`Diffeomorph.degreeAtRegularValue_eq_degreeHom`), and so the mapping degree
(`Diffeomorph.degree_eq_degreeHom`). For compact `M` it is continuous
(`Diffeomorph.continuous_degreeHom`), so `Diff⁺(M)` is a union of components of `Diff(M)`.

Without connectedness the signed count depends on the point: on `S¹ ⊔ S¹`, the diffeomorphism that
is the identity on one circle and a reflection on the other has signed count `1` over the first
circle and `-1` over the second, and preserves no orientation.

## Main definitions

* `Diffeomorph.degreeHom hn o`: the degree homomorphism `Diff(M) →* ℤˣ` of a preconnected oriented
  manifold.

## Main results

* `Diffeomorph.isClopen_setOf_isOrientationPreservingAt`: preserving the orientations at a point
  is an open and closed condition on diffeomorphisms of a compact manifold.
* `Diffeomorph.isClopen_setOf_forall_isOrientationPreservingAt`,
  `Diffeomorph.isClopen_orientationPreservingSubgroup`: `Diff⁺(M)` is open and closed.
* `Diffeomorph.ker_degreeHom`: the kernel of the degree homomorphism is `Diff⁺(M)`.
* `Diffeomorph.index_orientationPreservingSubgroup_le_two`: `Diff⁺(M)` has index at most two.
* `Diffeomorph.degreeHom_eq_orientationSign`: the degree homomorphism is the orientation sign at
  any point.
* `Diffeomorph.degreeAtRegularValue_eq_degreeHom`, `Diffeomorph.degree_eq_degreeHom`: the degree
  homomorphism computes the signed count of every fibre and the mapping degree.
* `Diffeomorph.continuous_degreeHom`: the degree homomorphism is continuous.

## References

* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapter 2, §1 (the weak topology) and Chapter 5, §1 (the degree).
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 15 (orientation-preserving maps) and Chapter 17 (degree theory).
-/

public section

noncomputable section

open Set Topology TauCeti TauCeti.Manifold.Orientation
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney TauCeti.DiffeomorphWeakWhitney

namespace Diffeomorph

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold J 1 N]
  {ι : Type*} [Fintype ι] {n : ℕ∞ω}

section Topology

variable [CompactSpace M] [IsManifold I n M] [IsManifold J n N]

/-- For `1 ≤ n`, the `C^n` diffeomorphisms of a compact manifold `M` onto `N` preserving the
orientations `o` and `o'` at `x` form an open and closed set in the weak Whitney topology: its
complement is the open set of those reversing them at `x`. -/
theorem isClopen_setOf_isOrientationPreservingAt (hn : 1 ≤ n)
    (o : TauCeti.Manifold.Orientation I M ι) (o' : TauCeti.Manifold.Orientation J N ι) (x : M) :
    IsClopen {Φ : M ≃ₘ^n⟮I, J⟯ N | IsOrientationPreservingAt o o' Φ x} := by
  have hn₀ : n ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hn
  have hcompl : {Φ : M ≃ₘ^n⟮I, J⟯ N | IsOrientationPreservingAt o o' Φ x}ᶜ =
      {Φ : M ≃ₘ^n⟮I, J⟯ N | IsOrientationReversingAt o o' Φ x} :=
    Set.ext fun Φ ↦ (Φ.isLocalDiffeomorph x).not_isOrientationPreservingAt_iff hn₀ o o'
  refine ⟨isOpen_compl_iff.1 ?_, ?_⟩
  · rw [hcompl]
    exact (ContMDiffMap.isOpen_setOf_isOrientationReversingAt hn o o' x).preimage
      continuous_toContMDiffMap
  · exact (ContMDiffMap.isOpen_setOf_isOrientationPreservingAt hn o o' x).preimage
      continuous_toContMDiffMap

/-- For `1 ≤ n`, the `C^n` diffeomorphisms of a compact manifold `M` onto `N` preserving the
orientations `o` and `o'` at every point form an open and closed set in the weak Whitney
topology. -/
theorem isClopen_setOf_forall_isOrientationPreservingAt (hn : 1 ≤ n)
    (o : TauCeti.Manifold.Orientation I M ι) (o' : TauCeti.Manifold.Orientation J N ι) :
    IsClopen {Φ : M ≃ₘ^n⟮I, J⟯ N | ∀ x, IsOrientationPreservingAt o o' Φ x} := by
  have hn₀ : n ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hn
  have := I.locallyPathConnectedSpace_of_chartedSpace M
  -- Finitely many connected components cover the compact manifold `M`.
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : M ↦ connectedComponent x)
    (fun _ ↦ isOpen_connectedComponent) fun x _ ↦ mem_iUnion.2 ⟨x, mem_connectedComponent⟩
  -- Preservation at one point of a component gives it on the whole component.
  have heq : {Φ : M ≃ₘ^n⟮I, J⟯ N | ∀ x, IsOrientationPreservingAt o o' Φ x} =
      ⋂ x ∈ t, {Φ : M ≃ₘ^n⟮I, J⟯ N | IsOrientationPreservingAt o o' Φ x} := by
    ext Φ
    simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun h x _ ↦ h x, fun h z ↦ ?_⟩
    obtain ⟨x, hx, hz⟩ := mem_iUnion₂.1 (ht (mem_univ z))
    exact (Φ.isOrientationPreservingAt_iff_of_isPreconnected hn₀ isPreconnected_connectedComponent
      o o' mem_connectedComponent hz).1 (h x hx)
  refine ⟨?_, ?_⟩
  · rw [ofPred_forall]
    exact isClosed_iInter fun x ↦ (isClopen_setOf_isOrientationPreservingAt hn o o' x).isClosed
  · rw [heq]
    exact isOpen_biInter_finset fun x _ ↦
      (isClopen_setOf_isOrientationPreservingAt hn o o' x).isOpen

/-- **`Diff⁺(M)` is open and closed.** For `n ≠ 0`, the subgroup of the `C^n` diffeomorphisms of a
compact manifold `M` preserving an orientation `o` is open and closed in the weak Whitney
topology. -/
theorem isClopen_orientationPreservingSubgroup (hn : n ≠ 0)
    (o : TauCeti.Manifold.Orientation I M ι) :
    IsClopen (orientationPreservingSubgroup (n := n) o : Set (TauCeti.Diff I M n)) := by
  have h : (orientationPreservingSubgroup (n := n) o : Set (TauCeti.Diff I M n)) =
      {Φ : TauCeti.Diff I M n | ∀ x, IsOrientationPreservingAt o o Φ x} :=
    Set.ext fun _ ↦ mem_orientationPreservingSubgroup_iff
  exact h ▸ isClopen_setOf_forall_isOrientationPreservingAt
    (ENat.one_le_iff_ne_zero_withTop.mpr hn) o o

end Topology

section Degree

variable [PreconnectedSpace M]

open Classical in
/-- **The degree homomorphism.** On a preconnected manifold `M` with an orientation `o`, the degree
of a `C^n` diffeomorphism, `n ≠ 0`: `1` if it preserves `o` and `-1` if it reverses it. Its kernel
is `Diff⁺(M)` (`Diffeomorph.ker_degreeHom`), and it computes the signed count of every fibre
(`Diffeomorph.degreeAtRegularValue_eq_degreeHom`). -/
def degreeHom (hn : n ≠ 0) (o : TauCeti.Manifold.Orientation I M ι) :
    TauCeti.Diff I M n →* ℤˣ where
  toFun Φ := if Φ ∈ orientationPreservingSubgroup o then 1 else -1
  map_one' := by simp
  map_mul' Φ Ψ := by
    set S := orientationPreservingSubgroup (n := n) o
    by_cases hΦ : Φ ∈ S <;> by_cases hΨ : Ψ ∈ S
    · simp [hΦ, hΨ, mul_mem hΦ hΨ]
    · simp [hΦ, hΨ, Subgroup.mul_mem_cancel_left S hΦ]
    · simp [hΦ, hΨ, Subgroup.mul_mem_cancel_right S hΨ]
    · -- A composite of two orientation-reversing diffeomorphisms preserves orientation.
      have hΦΨ : Φ * Ψ ∈ S := mem_orientationPreservingSubgroup_iff.2 fun x ↦ by
        rw [coe_mul]
        exact (isOrientationReversingAt_of_notMem_orientationPreservingSubgroup hn hΦ (Ψ x)).comp
          (isOrientationReversingAt_of_notMem_orientationPreservingSubgroup hn hΨ x)
      simp [hΦ, hΨ, hΦΨ]

variable {hn : n ≠ 0} {o : TauCeti.Manifold.Orientation I M ι} {Φ : TauCeti.Diff I M n}

/-- The degree of an orientation-preserving diffeomorphism is `1`. -/
theorem degreeHom_of_mem (h : Φ ∈ orientationPreservingSubgroup o) : degreeHom hn o Φ = 1 := by
  simp [degreeHom, h]

/-- The degree of a diffeomorphism outside `Diff⁺(M)` is `-1`. -/
theorem degreeHom_of_notMem (h : Φ ∉ orientationPreservingSubgroup o) :
    degreeHom hn o Φ = -1 := by
  simp [degreeHom, h]

/-- A diffeomorphism has degree `1` exactly when it preserves the orientation. -/
@[simp]
theorem degreeHom_eq_one_iff : degreeHom hn o Φ = 1 ↔ Φ ∈ orientationPreservingSubgroup o := by
  refine ⟨fun h ↦ by_contra fun h' ↦ ?_, degreeHom_of_mem⟩
  rw [degreeHom_of_notMem h'] at h
  exact absurd h (by decide)

/-- A diffeomorphism has degree `-1` exactly when it does not preserve the orientation. -/
@[simp]
theorem degreeHom_eq_neg_one_iff :
    degreeHom hn o Φ = -1 ↔ Φ ∉ orientationPreservingSubgroup o := by
  refine ⟨fun h h' ↦ ?_, degreeHom_of_notMem⟩
  rw [degreeHom_of_mem h'] at h
  exact absurd h (by decide)

/-- A diffeomorphism preserving the orientation at one point has degree `1`. -/
theorem degreeHom_of_isOrientationPreservingAt {x : M} (h : IsOrientationPreservingAt o o Φ x) :
    degreeHom hn o Φ = 1 :=
  degreeHom_of_mem <| mem_orientationPreservingSubgroup_iff.2 fun y ↦
    (Φ.isOrientationPreservingAt_iff_of_isPreconnected hn isPreconnected_univ o o (mem_univ x)
      (mem_univ y)).1 h

/-- A diffeomorphism reversing the orientation at one point has degree `-1`. -/
theorem degreeHom_of_isOrientationReversingAt {x : M} (h : IsOrientationReversingAt o o Φ x) :
    degreeHom hn o Φ = -1 :=
  degreeHom_of_notMem fun hΦ ↦ not_isOrientationPreservingAt_and_isOrientationReversingAt o o Φ x
    ⟨mem_orientationPreservingSubgroup_iff.1 hΦ x, h⟩

variable (hn o)

/-- The degree of a diffeomorphism is its orientation sign at any point. -/
theorem degreeHom_eq_orientationSign (Φ : TauCeti.Diff I M n) (x : M) :
    (degreeHom hn o Φ : ℤ) = orientationSign o o Φ x := by
  rcases Φ.forall_isOrientationPreservingAt_or_forall_isOrientationReversingAt hn o o with h | h
  · rw [degreeHom_of_isOrientationPreservingAt (h x), orientationSign_of_isOrientationPreservingAt
      (h x), Units.val_one]
  · rw [degreeHom_of_isOrientationReversingAt (h x), orientationSign_of_isOrientationReversingAt
      (h x), Units.val_neg, Units.val_one]

/-- **`Diff⁺(M)` is the kernel of the degree.** -/
@[simp]
theorem ker_degreeHom : (degreeHom hn o).ker = orientationPreservingSubgroup o :=
  Subgroup.ext fun _ ↦ degreeHom_eq_one_iff

include hn in
/-- For `n ≠ 0`, `Diff⁺(M)` has index at most two in the group of `C^n` diffeomorphisms. -/
theorem index_orientationPreservingSubgroup_le_two :
    (orientationPreservingSubgroup (n := n) o).index ≤ 2 := by
  rw [← ker_degreeHom hn o, Subgroup.index_ker]
  exact (Subgroup.card_le_card_group _).trans_eq
    (Nat.card_eq_fintype_card.trans Fintype.card_units_int)

/-- **The degree homomorphism is the signed count.** The signed count of the fibre of a
diffeomorphism of a preconnected oriented manifold over any point is its degree. -/
theorem degreeAtRegularValue_eq_degreeHom (Φ : TauCeti.Diff I M n) (y : M) :
    degreeAtRegularValue o o Φ y = degreeHom hn o Φ := by
  by_cases h : Φ ∈ orientationPreservingSubgroup o
  · rw [degreeHom_of_mem h, Units.val_one, ← degreeAtRegularValue_id o y]
    exact Φ.degreeAtRegularValue_comp_diffeomorph_of_isOrientationPreservingAt hn o
      (mem_orientationPreservingSubgroup_iff.1 h) id y
  · rw [degreeHom_of_notMem h, Units.val_neg, Units.val_one,
      ← degreeAtRegularValue_id o y]
    exact Φ.degreeAtRegularValue_comp_diffeomorph_of_isOrientationReversingAt hn o
      (isOrientationReversingAt_of_notMem_orientationPreservingSubgroup hn h) id y

/-- The mapping degree of a diffeomorphism of a nonempty preconnected oriented manifold is its
degree. -/
theorem degree_eq_degreeHom [Nonempty M] (Φ : TauCeti.Diff I M n) :
    TauCeti.degree o o Φ = degreeHom hn o Φ := by
  by_cases h : Φ ∈ orientationPreservingSubgroup o
  · rw [degreeHom_of_mem h, Units.val_one, ← degree_id o]
    exact Φ.degree_comp_diffeomorph_of_isOrientationPreservingAt hn o
      (mem_orientationPreservingSubgroup_iff.1 h) id
  · rw [degreeHom_of_notMem h, Units.val_neg, Units.val_one, ← degree_id o]
    exact Φ.degree_comp_diffeomorph_of_isOrientationReversingAt hn o
      (isOrientationReversingAt_of_notMem_orientationPreservingSubgroup hn h) id

/-- **The degree homomorphism is continuous.** For a compact preconnected manifold `M`, the degree
homomorphism is continuous for the weak Whitney topology on `Diff(M)` and the discrete topology on
`ℤˣ`. -/
theorem continuous_degreeHom [CompactSpace M] [IsManifold I n M] : Continuous (degreeHom hn o) := by
  have hS := isClopen_orientationPreservingSubgroup hn o
  refine continuous_discrete_rng.2 fun u ↦ ?_
  rcases Int.units_eq_one_or u with rfl | rfl
  · have : degreeHom hn o ⁻¹' {1} = orientationPreservingSubgroup (n := n) o :=
      Set.ext fun _ ↦ degreeHom_eq_one_iff
    exact this ▸ hS.isOpen
  · have : degreeHom hn o ⁻¹' {-1} = (orientationPreservingSubgroup (n := n) o : Set _)ᶜ :=
      Set.ext fun _ ↦ degreeHom_eq_neg_one_iff
    exact this ▸ hS.compl.isOpen

end Degree

end Diffeomorph
