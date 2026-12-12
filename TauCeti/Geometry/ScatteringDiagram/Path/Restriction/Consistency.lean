/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.Path.Consistency
public import TauCeti.Geometry.ScatteringDiagram.Path.Restriction
import TauCeti.Data.List.Forall2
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

private theorem wallPathProduct_restrict_loop
    [FiniteDimensional ℝ V] (f : κ → ι) (hf : Function.Injective f)
    (hlabel : ∀ i, i ∉ range f → label i = 1)
    (hpoly : ∀ i, IsConvexPolyhedron (W i))
    (hdim : ∀ i, Module.finrank ℝ (affineSpan ℝ (W i)).direction + 1 = Module.finrank ℝ V)
    (hν : ∀ j, (ν (f j)).ker ≤ (affineSpan ℝ (W (f j))).direction)
    (h : IsConsistent ν label hcomm) (b : WallComplement W)
    (p : AdmissiblePLPath ((restrictPrefunctor W f).obj b) ((restrictPrefunctor W f).obj b))
    (n : ℕ) (v : Fin (n + 1) → V)
    (hp : p.vertices.map val = b.val :: (List.ofFn v).concat b.val) :
    p.wallPathProduct (ν ∘ f) (label ∘ f) (fun j j' he => hcomm (f j) (f j') he) = 1 := by
  obtain ⟨ε, hε, hstable⟩ := p.exists_pos_wallPathProduct_eq_of_forall₂_dist_lt
    (fun j => (hpoly (f j)).isClosed) (ν ∘ f) hν (label ∘ f)
    (fun j j' he => hcomm (f j) (f j') he)
  obtain ⟨w, hw, hdist⟩ :=
    (dense_admissibleInteriorVertices hpoly hdim n b.notMem b.notMem).exists_dist_lt v hε
  obtain ⟨q, hq⟩ := exists_path_of_mem_admissibleInteriorVertices hw
  have huv : List.Forall₂ (fun a c => dist a c < ε) (List.ofFn v) (List.ofFn w) :=
    List.forall₂_ofFn_left_iff.mpr ⟨w, (dist_pi_lt_iff hε).mp hdist, rfl⟩
  have hclose : List.Forall₂ (fun a c => dist a c < ε) (p.vertices.map val)
      (((restrictPrefunctor W f).mapPath q).vertices.map val) := by
    rw [hp, vertices_restrictPrefunctor, hq]
    simp only [List.concat_eq_append]
    exact .cons (by simpa using hε) (List.rel_append huv (.cons (by simpa using hε) .nil))
  rw [← hstable _ hclose, q.wallPathProduct_restrict ν label hcomm f hf hlabel]
  exact h.wallPathProduct_eq_one q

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
  cases p with
  | nil => simp
  | cons q last =>
    cases q with
    | nil => simp
    | cons q e =>
      let a := (q.cons e).end
      -- The intermediate list is nonempty because it includes the penultimate vertex.
      let l := (q.vertices.map val).tail.concat a.val
      have hl : l.length = (q.vertices.map val).tail.length + 1 := by simp [l]
      let v : Fin ((q.vertices.map val).tail.length + 1) → V := fun j => l.get (Fin.cast hl.symm j)
      have hv : List.ofFn v = l := (List.ofFn_congr hl l.get).symm.trans (List.ofFn_get l)
      refine wallPathProduct_restrict_loop f hf hlabel hpoly hdim hν h b _ _ v ?_
      have he : q.vertices.map val = b.val :: (q.vertices.map val).tail := by
        have hn : q.vertices.map val ≠ [] := by simpa using q.vertices_ne_nil
        exact (List.cons_head_tail hn).symm.trans (by simp)
      simp only [Quiver.Path.vertices_cons, List.map_concat, hv, l, a,
        Quiver.Path.end_cons]
      rw [he]
      simp only [List.tail_cons, List.concat_eq_append, List.cons_append]

end TauCeti.WallComplement
