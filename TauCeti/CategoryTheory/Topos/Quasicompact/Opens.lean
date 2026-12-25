/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.Topology.Compactness.Compact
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
    obtain ⟨s, hs, hcov⟩ := h S hS
    choose i hi using fun g : s ↦ (Sieve.mem_ofObjects_iff _ _).1 (hs _ g.property)
    refine ⟨s.attach.image i, fun x hx ↦ ?_⟩
    obtain ⟨V, f, ⟨_, k, _, ⟨g⟩, rfl⟩, hxV⟩ := hcov x hx
    exact Set.mem_iUnion₂.2 ⟨i g, Finset.mem_image_of_mem _ (Finset.mem_attach _ _),
      leOfHom (hi g).some ((leOfHom k : _ ≤ _) hxV)⟩
  · obtain ⟨t, ht⟩ := h.elim_finite_subcover
      (fun g : Σ V : Opens X, {f : V ⟶ U // S f} ↦ (g.1 : Set X)) (fun g ↦ g.1.isOpen) fun x hx ↦ by
        obtain ⟨V, f, hf, hxV⟩ := hS x hx
        exact Set.mem_iUnion.2 ⟨⟨V, f, hf⟩, hxV⟩
    refine ⟨t.image fun g ↦ ⟨g.fst, g.snd.val⟩, fun g hg ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hg
      exact a.snd.property
    · obtain ⟨g, hg, hxg⟩ := Set.mem_iUnion₂.1 (ht hx)
      exact ⟨g.fst, g.snd.val, Sieve.ofArrows_mk _ _
        (⟨⟨g.fst, g.snd.val⟩, Finset.mem_image_of_mem _ hg⟩ :
          t.image fun g ↦ (⟨g.fst, g.snd.val⟩ : Σ V : Opens X, V ⟶ U)), hxg⟩

end TauCeti.Topos
