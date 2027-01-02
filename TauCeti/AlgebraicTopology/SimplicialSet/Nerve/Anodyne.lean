/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Contraction
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Preorder
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.NatTrans

/-!
# Anodyne inclusions of subposets

If `s` is a subposet of a join-semilattice and joining with some `p ∈ s` preserves
`s`, then the nerve of `s` includes by an anodyne extension. This applies in particular
to the subposet of parameters for boxes containing a given chain, when it has a least
element.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Lemma 5.35.
-/

public section

universe u

open SSet SSet.modelCategoryQuillen

namespace CategoryTheory.nerve

variable {P : Type u} [SemilatticeSup P] {s : Set P} {p : P}

/-- The nerve of a subposet containing `p` and stable under joining with `p` includes
into the nerve of the ambient join-semilattice by an anodyne extension. -/
lemma anodyneExtensions_nerveMap_subtype_of_sup_mem (hp : p ∈ s)
    (hs : ∀ x ∈ s, x ⊔ p ∈ s) :
    anodyneExtensions (nerveMap (OrderEmbedding.subtype (· ∈ s)).monotone.functor) := by
  let i := (OrderEmbedding.subtype (· ∈ s)).monotone.functor
  let r := (Functor.const P).obj (⟨p, hp⟩ : s)
  let k := (show Monotone (fun x : P ↦ x ⊔ p) from
    fun _ _ h ↦ sup_le_sup h le_rfl).functor
  let a := (show Monotone (fun x : s ↦ (⟨x.val ⊔ p, hs _ x.property⟩ : s)) from
    fun _ _ h ↦ sup_le_sup h le_rfl).functor
  -- Both natural transformations to joining with p restrict to the subposet.
  let H : 𝟭 P ⟶ k := { app _ := homOfLE le_sup_left }
  let h : 𝟭 s ⟶ a := { app _ := homOfLE le_sup_left }
  let H' : r ⋙ i ⟶ k := { app _ := homOfLE le_sup_right }
  let h' : i ⋙ r ⟶ a := { app _ := homOfLE le_sup_right }
  refine anodyneExtensions.of_pair_homotopies (nerveMap r)
    H.nerveHomotopy h.nerveHomotopy ?_ H'.nerveHomotopy h'.nerveHomotopy ?_
  · rw [← NatTrans.nerveHomotopy_whiskerRight_h, ← NatTrans.nerveHomotopy_whiskerLeft_h]
    rw [show Functor.whiskerRight h i = Functor.whiskerLeft i H from Subsingleton.elim _ _]
    rfl
  · rw [← NatTrans.nerveHomotopy_whiskerRight_h, ← NatTrans.nerveHomotopy_whiskerLeft_h]
    rw [show Functor.whiskerRight h' i = Functor.whiskerLeft i H' from Subsingleton.elim _ _]
    rfl

/-- A subposet with a least element includes into a join-semilattice by a map whose
nerve is anodyne. -/
lemma anodyneExtensions_nerveMap_subtype (hp : IsLeast s p) :
    anodyneExtensions (nerveMap (OrderEmbedding.subtype (· ∈ s)).monotone.functor) :=
  anodyneExtensions_nerveMap_subtype_of_sup_mem hp.1 fun _ hx ↦ by
    rwa [sup_eq_left.mpr (hp.2 hx)]

/-- The full subcomplex of a join-semilattice nerve on vertices with a least element
has anodyne inclusion. -/
lemma anodyneExtensions_range_nerveMap_subtype (hp : IsLeast s p) :
    anodyneExtensions
      (Subcomplex.range (nerveMap (OrderEmbedding.subtype (· ∈ s)).monotone.functor)).ι := by
  rw [← anodyneExtensions.cancel_left_of_respectsIso (Subcomplex.toRange _),
    Subcomplex.toRange_ι]
  exact anodyneExtensions_nerveMap_subtype hp

end CategoryTheory.nerve
