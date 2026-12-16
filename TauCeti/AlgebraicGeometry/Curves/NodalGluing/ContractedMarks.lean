/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
public import TauCeti.Combinatorics.Graph.Serre.Leaf

/-!
# Marks on the contracted components of a tree of components

Let `u` be a map out of the normalization of a marked nodal curve that takes the same value at the
two points of every node, as a stable map does, and that is constant on every component other than
`i₀`. These are the contracted components of a stable map whose only nonconstant component is
`i₀`, as for a genus-zero stable map in a class indecomposable into classes of nonconstant
spheres, such as the line class of complex projective space. This file locates the values of `u`
at the points of the contracted components and at the marks they carry.

* **Contracted components sit at nodes of `i₀`.** If the Serre graph
  (`TauCeti.NodalGluing.serreGraph`) is preconnected, the value of `u` at a point of a component
  other than `i₀` is its value at a flag point of `i₀`
  (`NodalGluing.exists_flagPoint_fst_eq_and_apply_eq`): along a path of components from `i₀`, the
  value is carried across each node and is constant on each contracted component. So the image of
  `u` is the image of the component `i₀`.
* **Marks on contracted components share their image.** If the Serre graph is a finite tree and
  every component other than `i₀` carries at least three special points, the stability condition
  of a contracted component, then every mark on a contracted component has the same image as some
  other mark (`NodalGluing.Marking.exists_ne_apply_eq_of_isTree`). Indeed, among the contracted
  components on which `u` takes the value of that mark, one farthest from `i₀` is a leaf of the
  tree, since a further branch would lead to a farther such component. A leaf carries one flag
  point, so as a stable component it carries at least two marks, both with that image.

For a stable map that is injective on `i₀`, the marks off `i₀` are therefore exactly the marks
whose image is shared with another mark: a mark on `i₀` is not a flag point, while the other marks
take values at the marks of `i₀` or at its flag points. This describes the boundary strata of the
spaces of stable maps in the line class of complex projective space, where the marks of shared
image bubble off on contracted components.

## Main results

* `NodalGluing.exists_flagPoint_fst_eq_and_apply_eq`: on a preconnected curve, `u` takes its values
  off `i₀` at flag points of `i₀`.
* `NodalGluing.Marking.exists_ne_apply_eq_of_isTree`: on a finite tree of components, a mark off
  `i₀` has the same image as another mark.

## References

* W. Fulton and R. Pandharipande, *Notes on stable maps and quantum cohomology*, in *Algebraic
  geometry, Santa Cruz 1995*, Proc. Sympos. Pure Math. 62, Part 2 (1997), 45–96, §1, for stable
  maps and their contracted components.
* J.-P. Serre, *Trees*, Chapter I, §2.2, for trees and their paths without backtracking.
-/

public section

namespace TauCeti

namespace NodalGluing

variable {ι Flag : Type*} {X : ι → Type*} {d : FlagPairData ι Flag X} {L : Type*}
  {m : Marking d L} {Y : Type*} {u : (Σ i, X i) → Y} {i₀ : ι}

/-- A map taking the same value at the two points of every node takes the same value at the flag
points of a branch and of its reverse. -/
private theorem apply_flagPoint_rev (hnode : ∀ f, u (fstPoint d f) = u (sndPoint d f))
    (p : Flag × Bool) : u (flagPoint d ((serreGraph d).rev p)) = u (flagPoint d p) := by
  obtain ⟨f, _ | _⟩ := p <;> simp [hnode]

/-- A map constant on every component other than `i₀` takes the same value at two points of one
such component. -/
private theorem apply_eq_apply_of_fst_eq
    (hconst : ∀ i ≠ i₀, ∀ x y : X i, u ⟨i, x⟩ = u ⟨i, y⟩) {σ τ : Σ i, X i} (h : σ.1 = τ.1)
    (hσ : σ.1 ≠ i₀) : u σ = u τ := by
  obtain ⟨i, x⟩ := σ
  obtain ⟨j, y⟩ := τ
  obtain rfl : i = j := h
  exact hconst i hσ x y

/-- A map taking the same value at the two points of every node and constant on every component
other than `i₀` takes, at a point of such a component at the far end of a branch `p`, its value at
the flag point of `p`. -/
private theorem apply_eq_apply_flagPoint_of_fst_eq_tgt
    (hnode : ∀ f, u (fstPoint d f) = u (sndPoint d f))
    (hconst : ∀ i ≠ i₀, ∀ x y : X i, u ⟨i, x⟩ = u ⟨i, y⟩) {σ : Σ i, X i} {p : Flag × Bool}
    (hσ : σ.1 = (serreGraph d).tgt p) (hσ₀ : σ.1 ≠ i₀) : u σ = u (flagPoint d p) := by
  have hτ : σ.1 = (flagPoint d ((serreGraph d).rev p)).1 :=
    hσ.trans (((serreGraph d).tgt_def p).trans (serreGraph_src _))
  exact (apply_eq_apply_of_fst_eq hconst hτ hσ₀).trans (apply_flagPoint_rev hnode p)

/-- **Contracted components sit at nodes of the remaining component.** Let `u` be a map out of the
normalization of a nodal curve with preconnected Serre graph, taking the same value at the two
points of every node and constant on every component other than `i₀`. Then its value at a point
`σ` off `i₀` is its value at a flag point of `i₀`. In particular every value of `u` is a value of
`u` on `i₀`. -/
theorem exists_flagPoint_fst_eq_and_apply_eq (hΓ : (serreGraph d).Preconnected)
    (hnode : ∀ f, u (fstPoint d f) = u (sndPoint d f))
    (hconst : ∀ i ≠ i₀, ∀ x y : X i, u ⟨i, x⟩ = u ⟨i, y⟩) {σ : Σ i, X i} (hσ : σ.1 ≠ i₀) :
    ∃ p, (flagPoint d p).1 = i₀ ∧ u σ = u (flagPoint d p) := by
  -- Induction along a path of components from `i₀` to the component of `σ`.
  have key : ∀ {b}, (serreGraph d).Path i₀ b → b ≠ i₀ → ∀ σ : Σ i, X i, σ.1 = b →
      ∃ p, (flagPoint d p).1 = i₀ ∧ u σ = u (flagPoint d p) := by
    intro b P
    induction P with
    | nil => exact fun h ↦ absurd rfl h
    | cons _ e ih =>
      obtain ⟨e, rfl, rfl⟩ := e
      intro hc σ hσ
      -- On the contracted component at the end of the branch `e`, `u` takes its value at the
      -- other point of the node of `e`, which is its value at the flag point of `e`.
      have h₁ : u σ = u (flagPoint d e) :=
        apply_eq_apply_flagPoint_of_fst_eq_tgt hnode hconst hσ (hσ ▸ hc)
      by_cases hb : (serreGraph d).src e = i₀
      · exact ⟨e, (serreGraph_src e).symm.trans hb, h₁⟩
      · obtain ⟨p, hp, hp'⟩ := ih hb (flagPoint d e) (serreGraph_src e).symm
        exact ⟨p, hp, h₁.trans hp'⟩
  obtain ⟨P⟩ := (serreGraph d).preconnected_iff.1 hΓ i₀ σ.1
  exact key P hσ σ rfl

/-- **Marks on contracted components share their image.** Let `u` be a map out of the
normalization of a marked nodal curve whose Serre graph is a finite tree, taking the same value at
the two points of every node and constant on every component other than `i₀`, each of which
carries at least three special points. Then every mark `l` off `i₀` has the same image as some
other mark. -/
theorem Marking.exists_ne_apply_eq_of_isTree [Finite ι] (hT : (serreGraph d).IsTree)
    (hnode : ∀ f, u (fstPoint d f) = u (sndPoint d f))
    (hconst : ∀ i ≠ i₀, ∀ x y : X i, u ⟨i, x⟩ = u ⟨i, y⟩)
    (hstab : ∀ i ≠ i₀, 2 < (m.specialPoints i).encard) {l : L} (hl : (m.point l).1 ≠ i₀) :
    ∃ l' ≠ l, u (m.point l') = u (m.point l) := by
  -- The contracted components on which `u` takes the value of the mark `l`.
  let S : Set ι := {v | v ≠ i₀ ∧ ∀ σ : Σ i, X i, σ.1 = v → u σ = u (m.point l)}
  have hlS : (m.point l).1 ∈ S :=
    ⟨hl, fun σ hσ ↦ apply_eq_apply_of_fst_eq hconst hσ (hσ ▸ hl)⟩
  -- One of them farthest from `i₀` is a leaf: every branch at it but one leads neither to `i₀`
  -- nor into `S`, while the component across such a branch would lie in `S`.
  obtain ⟨w, hwS, g, -, hfar⟩ := hT.exists_mem_forall_tgt_notMem (S := S)
    (fun h ↦ h.1 rfl) ⟨_, hlS⟩
  have key : ∀ e, (serreGraph d).src e = w → e = g := by
    intro e hes
    by_contra heg
    obtain ⟨hne, hnS⟩ := hfar e hes heg
    exact hnS ⟨hne, fun σ hσ ↦ (apply_eq_apply_flagPoint_of_fst_eq_tgt hnode hconst hσ
      (hσ ▸ hne)).trans (hwS.2 _ ((serreGraph_src e).symm.trans hes))⟩
  have hdeg : (serreGraph d).degree w ≤ 1 :=
    SerreGraph.degree_le_one_iff.2 fun e f he hf ↦ (key e he).trans (key f hf).symm
  -- A stable leaf carries at least two marks, which take the value of the mark `l`.
  have h2 : 1 < {l' | (m.point l').1 = w}.encard := by
    have h3 : (2 : ℕ∞) < 1 + {l' | (m.point l').1 = w}.encard :=
      (hstab w hwS.1).trans_le
        ((m.encard_specialPoints_le_degree_add w).trans (by gcongr))
    contrapose! h3
    calc 1 + {l' | (m.point l').1 = w}.encard ≤ 1 + 1 := by gcongr
      _ = 2 := one_add_one_eq_two
  obtain ⟨l', hl', hne⟩ := Set.exists_ne_of_one_lt_encard h2 l
  exact ⟨l', hne, hwS.2 _ hl'⟩

end NodalGluing

end TauCeti
