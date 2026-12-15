/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Coloring.Edge.Basic

/-!
# Recolouring a single edge

If a colour `d` is missing at both ends `u` and `v` of an edge, in a proper edge-colouring of `G`
minus that edge, then the colouring extends to `G` by giving the edge `s(u, v)` the colour `d`.
Applied to the restriction of a colouring of `G`, this recolours one edge by a colour missing at
both its ends and keeps every other edge; colours other than `d` that were missing at a vertex
stay missing. These are the single-edge recolouring steps of the proof of Vizing's theorem.

The definitions and proofs are adapted from the Vizing's-theorem stack of Mathlib pull requests
[#43128](https://github.com/leanprover-community/mathlib4/pull/43128) and
[#43130](https://github.com/leanprover-community/mathlib4/pull/43130), by Yiyang He and
Daniel Raggi, to the `SimpleGraph.EdgeColoring` API of this library.

## Main declarations

* `SimpleGraph.edgeOfNe`: an edge of `G` other than `f`, as an edge of `G` minus `f`.
* `SimpleGraph.EdgeColoring.extendOfMissing`: a colouring of `G` minus an edge extends to `G` when
  one colour is missing at both ends of that edge, agreeing with it on the other edges
  (`extendOfMissing_apply_of_ne`) and giving the edge that colour (`extendOfMissing_apply_self`).
* `SimpleGraph.EdgeColoring.edgeColorableWith_of_mem_missingColors`: the resulting
  colourability statement.
* `SimpleGraph.EdgeColoring.exists_recolor`: recolouring one edge by a colour missing at both
  ends; `SimpleGraph.EdgeColoring.mem_missingColors_of_recolor`: the colours that stay missing.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {α : Type*}

/-- An edge `e` of `G` other than `f`, as an edge of `G` minus `f`. -/
def edgeOfNe {f : Sym2 V} (e : G.edgeSet) (h : (e : Sym2 V) ≠ f) :
    (G.deleteEdges {f}).edgeSet :=
  ⟨e, by
    rw [edgeSet_deleteEdges]
    exact ⟨e.property, h⟩⟩

/-- `edgeOfNe e h` is the edge `e`. -/
@[simp]
theorem coe_edgeOfNe {f : Sym2 V} (e : G.edgeSet) (h : (e : Sym2 V) ≠ f) :
    (edgeOfNe e h : Sym2 V) = e :=
  (rfl)

namespace EdgeColoring

/-! ### Colouring one more edge -/

/-- The colour function of `extendOfMissing`: `d` on `s(u, v)` and `c` on every other edge. -/
private noncomputable def extendColor {u v : V} (c : (G.deleteEdges {s(u, v)}).EdgeColoring α)
    (d : α) (e : G.edgeSet) : α :=
  open Classical in if h : (e : Sym2 V) = s(u, v) then d else c (edgeOfNe e h)

/-- If a colour `d` is missing at both ends `u` and `v` of an edge, in an edge-colouring `c` of
`G` minus that edge, then `c` extends to an edge-colouring of `G` giving that edge colour `d`. -/
noncomputable def extendOfMissing {u v : V} (c : (G.deleteEdges {s(u, v)}).EdgeColoring α)
    {d : α} (hu : d ∈ missingColors c u) (hv : d ∈ missingColors c v) : G.EdgeColoring α :=
  mk (extendColor c d) fun e₁ e₂ y hne hy₁ hy₂ ↦ by
    classical
    have hmiss : ∀ {x : V}, x ∈ s(u, v) → ∀ (e : G.edgeSet) (h : (e : Sym2 V) ≠ s(u, v)),
        x ∈ (e : Sym2 V) → c (edgeOfNe e h) ≠ d := by
      intro x hx e h hxe
      rcases Sym2.mem_iff.1 hx with rfl | rfl
      exacts [mem_missingColors.1 hu _ hxe, mem_missingColors.1 hv _ hxe]
    by_cases h₁ : (e₁ : Sym2 V) = s(u, v) <;> by_cases h₂ : (e₂ : Sym2 V) = s(u, v)
    · exact absurd (Subtype.ext (h₁.trans h₂.symm)) hne
    · simpa [extendColor, h₁, h₂] using (hmiss (h₁ ▸ hy₁) e₂ h₂ hy₂).symm
    · simpa [extendColor, h₁, h₂] using hmiss (h₂ ▸ hy₂) e₁ h₁ hy₁
    · simp only [extendColor, h₁, h₂, dite_false]
      refine ne_of_mem c (fun h ↦ hne (Subtype.ext ?_)) (x := y) hy₁ hy₂
      exact congrArg (fun e : (G.deleteEdges {s(u, v)}).edgeSet ↦ (e : Sym2 V)) h

/-- The extension agrees with `c` on every edge other than `s(u, v)`. -/
@[simp]
theorem extendOfMissing_apply_of_ne {u v : V} (c : (G.deleteEdges {s(u, v)}).EdgeColoring α)
    {d : α} (hu : d ∈ missingColors c u) (hv : d ∈ missingColors c v) (e : G.edgeSet)
    (h : (e : Sym2 V) ≠ s(u, v)) : extendOfMissing c hu hv e = c (edgeOfNe e h) := by
  simp [extendOfMissing, extendColor, h]

/-- The extension gives the edge `s(u, v)` the colour `d`. -/
@[simp]
theorem extendOfMissing_apply_self {u v : V} (c : (G.deleteEdges {s(u, v)}).EdgeColoring α)
    {d : α} (hu : d ∈ missingColors c u) (hv : d ∈ missingColors c v) (huv : G.Adj u v) :
    extendOfMissing c hu hv ⟨s(u, v), huv⟩ = d := by
  simp [extendOfMissing, extendColor]

/-- If a colour `d` is missing at both ends `u` and `v` of an edge of `G`, in an edge-colouring of
`G` minus that edge, then `G` is edge-colourable by the same colours. -/
theorem edgeColorableWith_of_mem_missingColors {u v : V}
    (c : (G.deleteEdges {s(u, v)}).EdgeColoring α) {d : α} (hu : d ∈ missingColors c u)
    (hv : d ∈ missingColors c v) : G.EdgeColorableWith α :=
  ⟨extendOfMissing c hu hv⟩

/-! ### Recolouring one edge -/

/-- An edge `s(u, x)` can be recoloured by a colour `d` missing at both ends, keeping the colour
of every other edge. -/
theorem exists_recolor {c : G.EdgeColoring α} {u x : V} {d : α} (hu : d ∈ missingColors c u)
    (hx : d ∈ missingColors c x) :
    ∃ c' : G.EdgeColoring α, (∀ e : G.edgeSet, (e : Sym2 V) = s(u, x) → c' e = d) ∧
      ∀ e : G.edgeSet, (e : Sym2 V) ≠ s(u, x) → c' e = c e := by
  have hle := G.deleteEdges_le {s(u, x)}
  refine ⟨extendOfMissing (c.ofLE hle) (mem_missingColors_ofLE hle hu)
    (mem_missingColors_ofLE hle hx), fun e he ↦ ?_, fun e he ↦ ?_⟩
  · obtain ⟨e, he'⟩ := e
    subst he
    exact extendOfMissing_apply_self _ _ _ he'
  · rw [extendOfMissing_apply_of_ne _ _ _ _ he, ofLE_apply]
    exact congrArg c (Subtype.ext (coe_edgeOfNe e he))

/-- After recolouring one edge by `d`, every other colour missing at a vertex stays missing. -/
theorem mem_missingColors_of_recolor {c c' : G.EdgeColoring α} {u x y : V} {d d' : α}
    (hc'd : ∀ e : G.edgeSet, (e : Sym2 V) = s(u, x) → c' e = d)
    (hc' : ∀ e : G.edgeSet, (e : Sym2 V) ≠ s(u, x) → c' e = c e) (hdd' : d' ≠ d)
    (h : d' ∈ missingColors c y) : d' ∈ missingColors c' y := by
  refine mem_missingColors_of_forall (fun e hy he ↦ ⟨e, hy, ?_⟩) h
  by_cases hex : (e : Sym2 V) = s(u, x)
  · exact absurd ((hc'd e hex).symm.trans he) hdd'.symm
  · exact (hc' e hex).symm.trans he

end EdgeColoring

end SimpleGraph
