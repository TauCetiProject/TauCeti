/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.Path.Consistency
public import TauCeti.Geometry.ScatteringDiagram.Path.Restriction
import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Perturbation
import TauCeti.Geometry.ScatteringDiagram.Path.Perturbation

/-!
# Consistency after deleting identity walls

Deleting walls with identity labels enlarges the admissible locus. On that locus the transport
is still consistent. To test a loop there, choose a basepoint off the original walls and perturb
its interior vertices to give a loop admissible for the full family. The transport of the
restricted loop is locally constant under that perturbation.
-/

public section

open CategoryTheory Set

namespace TauCeti.WallComplement

variable {V ι κ G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Finite ι] [Finite κ] [Group G] {W : ι → Set V} {ν : ι → V →ₗ[ℝ] ℝ}
  {label : ι → G} {hcomm : ∀ i j, affineSpan ℝ (W i) = affineSpan ℝ (W j) →
    Commute (label i) (label j)}

/-- Deleting identity-labelled walls preserves consistency, allowing the new paths to cross
the deleted supports or begin on them. -/
theorem IsConsistent.restrict [FiniteDimensional ℝ V] (h : IsConsistent ν label hcomm)
    (f : κ → ι) (hf : Function.Injective f) (hlabel : ∀ i, i ∉ range f → label i = 1)
    (hpoly : ∀ i, IsConvexPolyhedron (W i))
    (hdim : ∀ i, Module.finrank ℝ (affineSpan ℝ (W i)).direction + 1 = Module.finrank ℝ V)
    (hν : ∀ j, (ν (f j)).ker ≤ (affineSpan ℝ (W (f j))).direction) :
    IsConsistent (ν ∘ f) (label ∘ f) (fun j j' he => hcomm (f j) (f j') he) := by
  obtain ⟨w, hw⟩ := (dense_admissibleChains hpoly hdim 0).nonempty
  let b : WallComplement W := ⟨w 0, notMem_of_mem_admissibleChains hw 0⟩
  rw [isConsistent_iff_wallPathProduct_eq_one_at (fun j => hpoly (f j)) (fun j => hdim (f j))
    ((restrictPrefunctor W f).obj b)]
  intro p
  refine p.wallPathProduct_eq_one_of_mapPath (fun j => (hpoly (f j)).isClosed)
    (ν ∘ f) hν _ _ hpoly hdim (restrictPrefunctor W f) b rfl (fun q => ?_) (fun q => ?_)
  · rw [vertices_restrictPrefunctor]
  · rw [q.wallPathProduct_restrict ν label hcomm f hf hlabel]
    exact h.wallPathProduct_eq_one q

end TauCeti.WallComplement
