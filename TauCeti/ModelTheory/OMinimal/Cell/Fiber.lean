/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.OMinimal.Cell.Basic
import TauCeti.Geometry.RealAlgebraic.Stack.Band

/-!
# Fibres of cells

Let `S` be an o-minimal structure on `R`. The projection of a cell `C ⊆ Rᵐ⁺ⁿ` to the last `m`
coordinates is a cell, and the fibres of `C` over the points of this projection are cells of `Rⁿ` of
one and the same dimension. The dimension of `C` is the sum of the dimensions of the projection and
of a fibre. This is what makes the dimension of the fibres of a definable set a definable function
of the base point. If the fibres have dimension `0`, then `C` is closed over its projection.

Cells are built by adding coordinate `0`, so the coordinates of the fibre come first: the point with
fibre coordinates `y : Rⁿ` over `x : Rᵐ` is `Fin.append y x`, read in `Rᵐ⁺ⁿ` through `Fin.cast`, and
the projection is `z ↦ z ∘ (Fin.addNat · n)`.

## Main results

* `TauCeti.OMinimalStructure.IsCell.exists_isCell_fiber`: the projection of a cell and its fibres
  are cells, and their dimensions add up.
* `TauCeti.OMinimalStructure.IsCell.mem_of_mem_closure`: a cell with the same dimension as its
  projection is closed over its projection.

## References

L. van den Dries, *Tame Topology and o-minimal Structures*, London Mathematical Society Lecture
Note Series 248, Cambridge University Press, 1998, Chapter 3, (3.5).
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti.OMinimalStructure

variable {R : Type*} [LinearOrder R] {S : OMinimalStructure R} {m n d : ℕ}

omit [LinearOrder R] in
/-- Forgetting `n + 1` coordinates amounts to forgetting coordinate `0` and then `n` coordinates. -/
private theorem image_comp_addNat_succ (C : Set (Fin (m + (n + 1)) → R)) :
    (fun z => z ∘ (Fin.addNat · (n + 1))) '' C =
      (fun z : Fin (m + n) → R => z ∘ (Fin.addNat · n)) '' (Fin.tail '' C) := by
  rw [image_image]
  rfl

/-- The inclusion of a fibre `Rⁿ` into `Rᵐ⁺ⁿ` is a definable map. -/
private theorem definableMapOn_append_comp_cast (S : OMinimalStructure R) (x : Fin m → R) :
    S.DefinableMapOn (fun y : Fin n → R => Fin.append y x ∘ Fin.cast (m.add_comm n)) univ := by
  refine (definableMapOn_iff_forall_definableFunOn (S.definable_univ n)).2 fun i => ?_
  obtain ⟨j, rfl⟩ := (finCongr (n.add_comm m)).surjective i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simpa using definableFunOn_apply (S.definable_univ n) j
  · simpa using definableFunOn_const (S.definable_univ n) (x j)

variable [TopologicalSpace R]

/-- A continuous definable function on `D ⊆ Rᵐ⁺ⁿ` restricts to a continuous definable function on
each fibre of `D`. -/
private theorem comp_append_comp_cast {D : Set (Fin (m + n) → R)} {f : (Fin (m + n) → R) → R}
    (hf : S.DefinableFunOn f D ∧ ContinuousOn f D) (x : Fin m → R) :
    S.DefinableFunOn (fun y => f (Fin.append y x ∘ Fin.cast (m.add_comm n)))
      {y | Fin.append y x ∘ Fin.cast (m.add_comm n) ∈ D} ∧
    ContinuousOn (fun y => f (Fin.append y x ∘ Fin.cast (m.add_comm n)))
      {y | Fin.append y x ∘ Fin.cast (m.add_comm n) ∈ D} := by
  have h := definableMapOn_append_comp_cast (n := n) S x
  have hD := h.definable_inter_preimage hf.1.definable
  rw [univ_inter] at hD
  have hcont : Continuous fun y : Fin n → R => Fin.append y x ∘ Fin.cast (m.add_comm n) :=
    (Pi.continuous_precomp _).comp
      ((Fin.appendHomeomorph n m).continuous.comp (Continuous.prodMk_left x))
  exact ⟨hf.1.comp (h.mono hD (subset_univ _)) fun _ => id,
    hf.2.comp hcont.continuousOn fun _ => id⟩

variable [Nonempty R] [DenselyOrdered R] [NoMinOrder R] [NoMaxOrder R]

/-- The projection of a cell `C` of `Rᵐ⁺ⁿ` to the last `m` coordinates is a cell, the fibres of `C`
over the points of this projection are cells of `Rⁿ` of one dimension, and the dimension of `C` is
the sum of the two dimensions (van den Dries, Chapter 3, (3.5)). -/
theorem IsCell.exists_isCell_fiber {C : Set (Fin (m + n) → R)} (h : S.IsCell (m + n) d C) :
    ∃ e c : ℕ, d = e + c ∧ S.IsCell m e ((fun z => z ∘ (Fin.addNat · n)) '' C) ∧
      ∀ x ∈ (fun z => z ∘ (Fin.addNat · n)) '' C,
        S.IsCell n c {y | Fin.append y x ∘ Fin.cast (m.add_comm n) ∈ C} := by
  induction n generalizing d with
  | zero =>
    refine ⟨d, 0, rfl, by simpa [Function.comp_def] using h, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [isCell_zero_iff, eq_univ_iff_forall]
    refine ⟨rfl, fun y => ?_⟩
    rw [mem_ofPred_eq, Fin.append_left_nil _ _ rfl]
    exact hx
  | succ n ih =>
    have happend (y : Fin (n + 1) → R) (x : Fin m → R) :
        (Fin.append y x ∘ Fin.cast (m.add_comm (n + 1)) : Fin (m + (n + 1)) → R) =
          Fin.cons (y 0) (Fin.append (Fin.tail y) x ∘ Fin.cast (m.add_comm n)) := by
      conv_lhs => rw [← Fin.cons_self_tail y, Fin.append_cons]
      ext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp [Function.comp_def]
    rw [image_comp_addNat_succ]
    obtain ⟨D, f, hD, hf, hfc, rfl⟩ | ⟨d, D, l, u, rfl, hD, hl, hu, hlu, rfl⟩ :=
      isCell_succ_iff.1 h
    · obtain ⟨e, c, rfl, hcell, hfib⟩ := ih hD
      rw [image_tail_graph]
      refine ⟨e, c, rfl, hcell, fun x hx => ?_⟩
      obtain ⟨h₁, h₂⟩ := comp_append_comp_cast ⟨hf, hfc⟩ x
      convert (hfib x hx).graph _ h₁ h₂ using 1
      ext y
      -- What remains is `Fin.tail (Fin.cons a z) = z` and `Fin.cons a z 0 = a`.
      rw [mem_ofPred_eq, happend]
      rfl
    · obtain ⟨e, c, rfl, hcell, hfib⟩ := ih hD
      rw [image_tail_band _ hlu]
      refine ⟨e, c + 1, rfl, hcell, fun x hx => ?_⟩
      convert (hfib x hx).band
        (l.map fun f y => f (Fin.append y x ∘ Fin.cast (m.add_comm n)))
        (u.map fun g y => g (Fin.append y x ∘ Fin.cast (m.add_comm n)))
        (by simpa using fun f hf => comp_append_comp_cast (hl f hf) x)
        (by simpa using fun g hg => comp_append_comp_cast (hu g hg) x)
        (by simpa using fun f hf g hg y =>
          hlu f hf g hg (Fin.append y x ∘ Fin.cast (m.add_comm n))) using 1
      ext y
      -- `Fin.tail (Fin.cons a z) = z` and `Fin.cons a z 0 = a`, as in the case of a graph.
      rw [mem_ofPred_eq, happend]
      simp only [mem_ofPred_eq, Option.forall_mem_map]
      rfl

/-- If a cell of `Rᵐ⁺ⁿ` has the same dimension as its projection to the last `m` coordinates, then
it is closed over this projection: it contains each point of its closure lying over the
projection. -/
theorem IsCell.mem_of_mem_closure [OrderClosedTopology R] {C : Set (Fin (m + n) → R)}
    (h : S.IsCell (m + n) d C) (hC : S.IsCell m d ((fun z => z ∘ (Fin.addNat · n)) '' C))
    {z : Fin (m + n) → R} (hz : z ∈ closure C)
    (hzC : z ∘ (Fin.addNat · n) ∈ (fun z => z ∘ (Fin.addNat · n)) '' C) : z ∈ C := by
  induction n generalizing d with
  | zero => simpa [Function.comp_def] using hzC
  | succ n ih =>
    have htail : Continuous (Fin.tail : (Fin (m + n + 1) → R) → Fin (m + n) → R) := by fun_prop
    rw [image_comp_addNat_succ] at hC hzC
    obtain ⟨D, f, hD, -, hfc, rfl⟩ | ⟨e, D, l, u, rfl, hD, -, -, hlu, rfl⟩ :=
      isCell_succ_iff.1 h
    · rw [image_tail_graph] at hC hzC
      let C : Set (Fin (m + n + 1) → R) := {x | Fin.tail x ∈ D ∧ x 0 = f (Fin.tail x)}
      have hCD : MapsTo Fin.tail C D := fun _ hw => hw.1
      have hzD : Fin.tail z ∈ D := ih hD hC (map_mem_closure htail hz hCD) hzC
      -- Along the graph, coordinate `0` tends both to `z 0` and to `f (Fin.tail z)`.
      have : (𝓝[C] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz
      exact ⟨hzD, tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[C] z)
        (((continuous_apply 0).tendsto z).mono_left nhdsWithin_le_nhds)
        ((hfc _ hzD).tendsto.comp (htail.continuousWithinAt.tendsto_nhdsWithin hCD))
        (eventually_nhdsWithin_of_forall fun w hw => hw.2)⟩
    · -- The projection of the base has at most the dimension of the base.
      rw [image_tail_band _ hlu] at hC
      obtain ⟨e', c, rfl, hcell, -⟩ := hD.exists_isCell_fiber
      have := hcell.dim_unique hC
      omega

end TauCeti.OMinimalStructure
