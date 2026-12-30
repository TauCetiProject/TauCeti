/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.Topology.CWComplex.Classical.CWType
public import TauCeti.Topology.CWComplex.Classical.Skeleton.Basic
public import TauCeti.Topology.Constructions.ReducedSuspension
public import TauCeti.Topology.Homotopy.Extension.Basic
import TauCeti.AlgebraicTopology.Homotopy.CWType.Polyhedron
import TauCeti.Topology.CWComplex.Classical.ReducedSuspension
import TauCeti.Topology.CWComplex.Classical.Skeleton.Compression
import TauCeti.Topology.CWComplex.Comparison
import TauCeti.Topology.Homotopy.Extension.CWComplex
import TauCeti.Topology.Homotopy.Extension.HomotopyEquivRel
import TauCeti.Topology.Homotopy.HomotopyEquiv.Basic

/-!
# Pointed spaces of CW type

Let `X` be a space of the homotopy type of a CW complex and let `x₀` be a point of `X` with the
homotopy extension property. Then `X` is homotopy equivalent to a CW complex based at a
`0`-cell, by maps and homotopies which respect the basepoints
(`TauCeti.CWType.exists_homotopicRel_cwComplex`). So a construction on pointed spaces which
preserves pointed homotopy and pointed CW complexes takes `(X, x₀)` to a space of CW type. We
record this for the reduced suspension (`TauCeti.ReducedSuspension.cwType`).

To find the model, start with a homotopy equivalence `e` from `X` to a CW complex `K`. The point
`e x₀` is joined by a path to a `0`-cell `w` of `K`, and by the homotopy extension property `e` is
homotopic to a map sending `x₀` to `w`. A homotopy equivalence preserving basepoints with the
homotopy extension property has a pointed homotopy inverse.

## Main results

* `TauCeti.CWType.exists_homotopicRel_cwComplex`: pointed CW models of pointed spaces of CW type.
* `TauCeti.ReducedSuspension.cwType`: the reduced suspension of a space of CW type has CW type.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Chapter 0, Propositions 0.16 and 0.19.
-/

public section

open ContinuousMap Set Topology

universe u

namespace TauCeti

variable {X : Type u} [TopologicalSpace X] [CWType X] {x₀ : X}

/-- **Pointed CW models.** Let `X` have CW type and let `x₀` be a point of `X` with the homotopy
extension property. Then there are a Hausdorff CW complex `K`, a `0`-cell `w` of `K` and
maps `f : X → K` and `g : K → X` exchanging `x₀` and `w` which are inverse to each other up to
homotopies relative to the basepoints. -/
theorem CWType.exists_homotopicRel_cwComplex (h : HasHomotopyExtensionProperty ({x₀} : Set X)) :
    ∃ (K : Type u) (_ : TopologicalSpace K) (_ : T2Space K) (_ : CWComplex (univ : Set K))
      (w : K) (f : C(X, K)) (g : C(K, X)), w ∈ RelCWComplex.skeletonLT (univ : Set K) 1 ∧
        f x₀ = w ∧ g w = x₀ ∧ (g.comp f).HomotopicRel (.id X) {x₀} ∧
          (f.comp g).HomotopicRel (.id K) {w} := by
  obtain ⟨Y, _, _, C, _, ⟨e⟩⟩ := CWType.exists_homotopyEquiv (X := X)
  let := cwComplexUniv C
  -- Move `e x₀` along a path to a `0`-cell.
  obtain ⟨⟨w, hw⟩, ⟨γ⟩⟩ := exists_joined_skeletonLT (C := (univ : Set C)) (n := 0) (by simp)
    (RelCWComplex.skeletonLT (univ : Set C) 1).subset_complex ⟨e x₀, mem_univ _⟩
  obtain ⟨G, hG₀, hG₁⟩ := h.exists_extension e.toFun
    ⟨fun p : unitInterval × ({x₀} : Set X) ↦ (γ.symm p.1).val, by fun_prop⟩
    (by rintro ⟨_, rfl⟩; exact congrArg Subtype.val γ.symm.source)
  let f : C(X, C) := G.comp ((ContinuousMap.const X 1).prodMk (.id X))
  have hf : f x₀ = w := by simpa [f] using hG₁ 1 ⟨x₀, rfl⟩
  have hfe : f.Homotopic e.toFun := .symm ⟨⟨G, hG₀, by simp [f]⟩⟩
  obtain ⟨g, hg, hgf, hfg⟩ := h.exists_basedInverse_homotopicRel
    (hasHomotopyExtensionProperty_singleton_of_cwComplex w) (e.ofHomotopic f hfe)
    (by rw [HomotopyEquiv.coe_ofHomotopic, hf])
  rw [HomotopyEquiv.ofHomotopic_toFun] at hgf hfg
  exact ⟨C, inferInstance, inferInstance, inferInstance, w, f, g, hw, hf, hg, hgf, hfg⟩

/-- **The reduced suspension of a space of CW type has CW type**, if the basepoint has the homotopy
extension property. -/
theorem ReducedSuspension.cwType (h : HasHomotopyExtensionProperty ({x₀} : Set X)) :
    CWType (ReducedSuspension X x₀) := by
  obtain ⟨K, _, _, _, w, f, g, hw, hf, hg, hgf, -⟩ := CWType.exists_homotopicRel_cwComplex h
  have : Fact (w ∈ RelCWComplex.skeletonLT (univ : Set K) 1) := ⟨hw⟩
  have hS : ((map g hg).comp (map f hf)).Homotopic (.id (ReducedSuspension X x₀)) := by
    rw [← map_comp, ← map_id]
    exact (hgf.reducedSuspensionMap _ rfl).homotopic
  exact hS.cwType

end TauCeti
