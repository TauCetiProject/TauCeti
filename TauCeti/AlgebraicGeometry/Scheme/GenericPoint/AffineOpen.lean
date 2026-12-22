/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Topology.JacobsonSpace
public import Mathlib.Topology.KrullDimension
import TauCeti.Topology.KrullDimension.Irreducible
import TauCeti.Topology.NoetherianSpace.ClosedPoints
import TauCeti.Topology.Sober

/-!
# An affine open through the generic points of a scheme

A scheme with finitely many irreducible components has an affine open subset containing the
generic point of every irreducible component, hence a dense affine open subset. Around the generic
point of each component choose an affine open missing the other, finitely many, components; these
affine opens are pairwise disjoint, as every point lies on some component, and a finite disjoint
union of affine opens is affine (`AlgebraicGeometry.IsAffineOpen.iSup_of_disjoint`).

On a scheme whose underlying space is Noetherian of dimension at most one, every point outside such
an open is closed, as it is not the generic point of an irreducible component, and so the
complement is a closed set of closed points, which is finite. This is the starting point for
computing the cohomology of a quasi-coherent sheaf on such a scheme from an affine open with finite
complement.

## Main declarations

* `AlgebraicGeometry.Scheme.exists_isAffineOpen_genericPoints_subset`: a scheme with finitely many
  irreducible components has an affine open containing all of their generic points;
* `AlgebraicGeometry.Scheme.exists_isAffineOpen_finite_compl_subset_closedPoints`: a scheme whose
  underlying space is Noetherian of dimension at most one has an affine open whose complement is a
  finite set of closed points.
-/

public section

open CategoryTheory TopologicalSpace Topology

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

/-- **A dense affine open.** A scheme with finitely many irreducible components has an affine open
subset containing the generic point of every irreducible component. -/
theorem exists_isAffineOpen_genericPoints_subset (hX : (irreducibleComponents X).Finite) :
    ∃ U : X.Opens, IsAffineOpen U ∧ genericPoints X ⊆ U := by
  have hfin : (genericPoints X).Finite := genericPoints.finite hX
  -- Around each generic point `η`, the complement of the closures of the other generic points.
  let O (η : genericPoints X) : Set X := (⋃ η' ∈ genericPoints X \ {η.val}, closure {η'})ᶜ
  have hmem (η : genericPoints X) : η.val ∈ O η := by
    simp only [O, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    intro η' hη' hηη'
    have h := (specializes_iff_mem_closure.mpr hηη').closure_eq_of_mem_genericPoints η.property
    exact hη'.2 (inseparable_iff_closure_eq.mpr h).eq
  have hopen (η : genericPoints X) : IsOpen (O η) :=
    ((hfin.sdiff).isClosed_biUnion fun _ _ ↦ isClosed_closure).isOpen_compl
  choose A hA hηA hAsub using fun η : genericPoints X ↦
    exists_isAffineOpen_mem_and_subset (U := ⟨_, hopen η⟩) (hmem η)
  -- The only generic point specializing to a point of `A η` is `η`.
  have huniq (η : genericPoints X) {x : X} (hx : x ∈ A η) {η' : X} (hη' : η' ∈ genericPoints X)
      (hη'x : η' ⤳ x) : η' = η.val := by
    by_contra hne
    exact hAsub η hx (Set.mem_iUnion₂.mpr ⟨η', ⟨hη', hne⟩, specializes_iff_mem_closure.mp hη'x⟩)
  have : Finite (genericPoints X) := hfin.to_subtype
  refine ⟨⨆ η, A η, .iSup_of_disjoint hA fun η₁ η₂ hne ↦ ?_, fun η hη ↦ ?_⟩
  · rw [Function.onFun, ← Opens.coe_disjoint, Set.disjoint_left]
    intro x hx₁ hx₂
    -- Every point lies on an irreducible component, whose generic point specializes to it.
    let C : irreducibleComponents X :=
      ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
    have hC := (genericPoints.isGenericPoint_ofComponent C).specializes mem_irreducibleComponent
    exact hne (Subtype.ext ((huniq η₁ hx₁ (genericPoints.ofComponent C).property hC).symm.trans
      (huniq η₂ hx₂ (genericPoints.ofComponent C).property hC)))
  · exact Opens.mem_iSup.mpr ⟨⟨η, hη⟩, hηA ⟨η, hη⟩⟩

/-- **An affine open with finite complement.** A scheme whose underlying space is Noetherian of
dimension at most one has an affine open subset whose complement is a finite set of closed
points. -/
theorem exists_isAffineOpen_finite_compl_subset_closedPoints [NoetherianSpace X]
    (hX : topologicalKrullDim X ≤ 1) :
    ∃ U : X.Opens, IsAffineOpen U ∧ (U : Set X)ᶜ.Finite ∧ (U : Set X)ᶜ ⊆ closedPoints X := by
  obtain ⟨U, hU, hgen⟩ :=
    exists_isAffineOpen_genericPoints_subset (NoetherianSpace.finite_irreducibleComponents (X := X))
  have hcl : (U : Set X)ᶜ ⊆ closedPoints X := fun x hx ↦
    TauCeti.isClosed_singleton_of_topologicalKrullDim_le_one_of_notMem_genericPoints hX
      fun hgx ↦ hx (hgen hgx)
  exact ⟨U, hU, U.isOpen.isClosed_compl.finite_of_subset_closedPoints hcl, hcl⟩

end AlgebraicGeometry.Scheme
