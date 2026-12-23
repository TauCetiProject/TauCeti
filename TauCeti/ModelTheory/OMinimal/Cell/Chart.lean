/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.OMinimal.Cell.Basic
import Mathlib.Order.Fin.Tuple
import TauCeti.Geometry.RealAlgebraic.Stack.Band

/-!
# Coordinate charts of cells

A cell of dimension `d` in `Rⁿ` is, up to a coordinate projection, an open cell of `Rᵈ`: the
projection to the `d` coordinates introduced by the band steps in the construction of the cell is
injective on the cell, its image is an open cell, and its inverse is continuous and definable.
So statements about cells, such as the invariance of dimension under definable bijections, reduce to
open cells.

## Main results

* `TauCeti.OMinimalStructure.IsCell.exists_isOpen_image_comp`: a coordinate projection carries a
  cell homeomorphically and definably onto an open cell.

## References

L. van den Dries, *Tame Topology and o-minimal Structures*, London Mathematical Society Lecture
Note Series 248, Cambridge University Press, 1998, Chapter 3, §2.
-/

public section

open Set

namespace TauCeti.OMinimalStructure

variable {R : Type*} [LinearOrder R] [TopologicalSpace R] [OrderClosedTopology R]
  {S : OMinimalStructure R} {n d : ℕ}

/-- A cell `C` of dimension `d` in `Rⁿ` is carried by a coordinate projection `x ↦ x ∘ ι`, with
`ι : Fin d → Fin n` strictly increasing, onto an open cell of `Rᵈ`, and this projection has a left
inverse on `C` that is continuous and definable on the image of `C` (van den Dries, Chapter 3,
§2). -/
theorem IsCell.exists_isOpen_image_comp {C : Set (Fin n → R)} (h : S.IsCell n d C) :
    ∃ ι : Fin d → Fin n, StrictMono ι ∧ S.IsCell d d ((fun x => x ∘ ι) '' C) ∧
      IsOpen ((fun x => x ∘ ι) '' C) ∧
      ∃ g : (Fin d → R) → Fin n → R, S.DefinableMapOn g ((fun x => x ∘ ι) '' C) ∧
        ContinuousOn g ((fun x => x ∘ ι) '' C) ∧ ∀ x ∈ C, g (x ∘ ι) = x := by
  suffices ∃ ι : Fin d → Fin n, StrictMono ι ∧ S.IsCell d d ((fun x => x ∘ ι) '' C) ∧
      ∃ g : (Fin d → R) → Fin n → R, S.DefinableMapOn g ((fun x => x ∘ ι) '' C) ∧
        ContinuousOn g ((fun x => x ∘ ι) '' C) ∧ ∀ x ∈ C, g (x ∘ ι) = x by
    obtain ⟨ι, hι, hC, hg⟩ := this
    exact ⟨ι, hι, hC, hC.isOpen, hg⟩
  induction h with
  | zero =>
    have huniv : (fun x : Fin 0 → R => x ∘ id) '' univ = univ := by simp
    refine ⟨id, strictMono_id, ?_⟩
    rw [huniv]
    exact ⟨.zero, id, definableMapOn_precomp (S.definable_univ 0) id, continuousOn_id,
      fun _ _ => rfl⟩
  | @graph n d D f _ hf hfc ih =>
    obtain ⟨ι, hι, hD, g, hg, hgc, hgD⟩ := ih
    have hmaps : MapsTo g ((fun x => x ∘ ι) '' D) D := forall_mem_image.2 fun x hx => by
      rwa [hgD x hx]
    refine ⟨Fin.succ ∘ ι, Fin.strictMono_succ.comp hι, ?_⟩
    rw [image_comp_succ_graph]
    refine ⟨hD, fun y => Fin.cons (f (g y)) (g y), (hf.comp hg hmaps).definableMapOn_finCons hg,
      (hfc.comp hgc hmaps).finCons hgc, fun x hx => ?_⟩
    have hx' : g (x ∘ Fin.succ ∘ ι) = Fin.tail x := by
      simpa only [Fin.tail_def, Function.comp_def] using hgD (Fin.tail x) hx.1
    simp only [hx']
    rw [← hx.2, Fin.cons_self_tail]
  | @band n d D l u _ hl hu hlu ih =>
    obtain ⟨ι, hι, hD, g, hg, hgc, hgD⟩ := ih
    have hmaps : MapsTo g ((fun x => x ∘ ι) '' D) D := forall_mem_image.2 fun x hx => by
      rwa [hgD x hx]
    have hcell := hD.band (l.map (· ∘ g)) (u.map (· ∘ g))
      (by simpa using fun f hf => ⟨(hl f hf).1.comp hg hmaps, (hl f hf).2.comp hgc hmaps⟩)
      (by simpa using fun f hf => ⟨(hu f hf).1.comp hg hmaps, (hu f hf).2.comp hgc hmaps⟩)
      (by simpa using fun f hf f' hf' x hx =>
        hlu f hf f' hf' (g (x ∘ ι)) (hmaps (mem_image_of_mem (· ∘ ι) hx)))
    have htail : Continuous (Fin.tail : (Fin (d + 1) → R) → Fin d → R) := by fun_prop
    refine ⟨Fin.cons 0 (Fin.succ ∘ ι), Fin.strictMono_cons.2
      ⟨fun _ => Fin.succ_pos _, Fin.strictMono_succ.comp hι⟩, ?_⟩
    rw [image_comp_cons_band l u hgD]
    refine ⟨hcell, fun y => Fin.cons (y 0) (g (Fin.tail y)),
      (definableFunOn_apply hcell.definable 0).definableMapOn_finCons
        (hg.comp_tail.mono hcell.definable fun _ => And.left),
      ContinuousOn.finCons (π := fun _ => R) (continuous_apply 0).continuousOn
        (hgc.comp htail.continuousOn fun _ => And.left), fun x hx => ?_⟩
    have hx' : g (x ∘ Fin.succ ∘ ι) = Fin.tail x := by
      simpa only [Fin.tail_def, Function.comp_def] using hgD (Fin.tail x) hx.1
    simp only [Fin.comp_cons, Fin.cons_zero, Fin.tail_cons, hx', Fin.cons_self_tail]

end TauCeti.OMinimalStructure
