/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Spaces
public import TauCeti.CategoryTheory.Topos.Quasicompact.Sheaf

/-!
# Quasicompact open sheaves on a topological space

The sheaf represented by an open subset of a topological space is a quasicompact object of the
topos of sheaves of sets if and only if the open subset is compact. This identifies the topos
theoretic notion with the topological one.

## Main results

* `TauCeti.Topos.isQuasicompact_sheafify_uliftYoneda_opens_iff`: the sheaf represented by `U` is
  quasicompact if and only if `U` is compact.

## References

* M. Artin, A. Grothendieck, J.-L. Verdier, *Théorie des topos et cohomologie étale des schémas*
  (SGA 4), Exposé VI, §1.
-/

public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace TauCeti.Topos

/-- The sheaf represented by an open subset `U` of a topological space is quasicompact if and only
if `U` is compact. -/
@[simp]
theorem isQuasicompact_sheafify_uliftYoneda_opens_iff {X : Type u} [TopologicalSpace X]
    (U : Opens X) :
    IsQuasicompact ((presheafToSheaf (Opens.grothendieckTopology X) (Type u)).obj
      (uliftYoneda.{u}.obj U)) ↔ IsCompact (U : Set X) := by
  classical
  rw [isQuasicompact_sheafify_uliftYoneda_iff]
  refine ⟨fun h ↦ isCompact_of_finite_subcover fun {ι} W hW hU ↦ ?_, fun h S hS ↦ ?_⟩
  · let S : Sieve U := Sieve.ofObjects (fun i ↦ (⟨W i, hW i⟩ : Opens X)) U
    have hS : S ∈ Opens.grothendieckTopology X U := by
      intro x hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hU hx)
      exact ⟨U ⊓ ⟨W i, hW i⟩, homOfLE inf_le_left,
        (Sieve.mem_ofObjects_iff _ _).2 ⟨i, ⟨homOfLE inf_le_right⟩⟩, ⟨hx, hi⟩⟩
    obtain ⟨s, hcov⟩ := h S hS
    choose i hi using fun g : s ↦ (Sieve.mem_ofObjects_iff _ _).1 g.val.property
    refine ⟨s.attach.image i, fun x hx ↦ ?_⟩
    obtain ⟨V, f, ⟨_, k, _, ⟨g⟩, rfl⟩, hxV⟩ := hcov x hx
    exact Set.mem_iUnion₂.2 ⟨i g, Finset.mem_image_of_mem _ (Finset.mem_attach _ _),
      leOfHom (hi g).some ((leOfHom k : _ ≤ _) hxV)⟩
  · obtain ⟨s, hs⟩ := h.elim_finite_subcover (fun g : S.arrows.category ↦ (g.obj.left : Set X))
      (fun g ↦ g.obj.left.isOpen) fun x hx ↦ by
        obtain ⟨V, f, hf, hxV⟩ := hS x hx
        exact Set.mem_iUnion.2 ⟨⟨Over.mk f, hf⟩, hxV⟩
    refine ⟨s, fun x hx ↦ ?_⟩
    obtain ⟨g, hg, hxg⟩ := Set.mem_iUnion₂.1 (hs hx)
    exact ⟨g.obj.left, g.obj.hom, Sieve.ofArrows_mk (fun g : s ↦ g.val.obj.left)
      (fun g ↦ g.val.obj.hom) ⟨g, hg⟩, hxg⟩

end TauCeti.Topos
