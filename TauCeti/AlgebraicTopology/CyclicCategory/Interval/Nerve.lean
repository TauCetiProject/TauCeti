/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CyclicCategory.Interval.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible
import Mathlib.Data.Fintype.Order
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Preorder
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.WeaklyContractible
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.FiniteFactorization

/-!
# Weak contractibility of the poset of short integer intervals

Every finite simplicial diagram in the nerve has all its vertices inside some fixed
interval `[-n, n]`. Clamping to that interval fixes the diagram and contracts the
bounded subposet by a zigzag of natural transformations. Thus the diagram factors
through a weakly contractible simplicial set.

This gives a contraction used to prove cofinality of the opposite simplex inclusion
in T. Nikolaus and P. Scholze, *On topological cyclic homology*, Theorem B.3.
-/

public section

open CategoryTheory Simplicial

namespace TauCeti.ParacyclicCategory.Window

/-- Intervals of positive maximum diameter, ordered by reverse inclusion, have weakly
contractible nerve. At diameter zero the poset is discrete. -/
instance (d : ℕ) [NeZero d] : SSet.IsWeaklyContractible (nerve (Window d)) := by
  apply SSet.isWeaklyContractible_iff_forall_finite_exists_comp_eq.2
  intro A _ a
  let v (x : A _⦋0⦌) := nerveEquiv (a.app _ x)
  obtain ⟨n, hn⟩ := Finite.exists_le fun x ↦ max (v x).left.natAbs (v x).right.natAbs
  let S := {w : Window d // -(n : ℤ) ≤ w.left ∧ w.right ≤ n}
  let i : S ⥤ Window d := (show Monotone (fun x : S ↦ x.val) from fun _ _ h ↦ h).functor
  let r : Window d ⥤ S :=
    { obj w := ⟨(clamp d n).obj w, neg_le_clamp_obj_left_and_clamp_obj_right_le d n w⟩
      map f := homOfLE ((clamp d n).map f).le }
  refine ⟨nerve S, ?_, a ≫ nerveMap r, nerveMap i, ?_⟩
  · -- Precompose the zigzag with inclusion and postcompose it with the retraction.
    have h := zigzag_obj_of_zigzag ((Functor.whiskeringLeft _ _ _).obj i) (zigzag_clamp d n)
    have h' := zigzag_obj_of_zigzag ((Functor.whiskeringRight _ _ _).obj r) h
    apply Zigzag.isWeaklyContractible_nerve (c := r.obj (zero d))
    refine Zigzag.trans (Zigzag.of_hom ?_) h'
    refine { app := fun x ↦ eqToHom (Subtype.ext ?_) }
    -- Unfold the whiskered functor on objects and the subtype projection of r:
    -- one clip comes from the middle functor, the other from r.
    change x.val = (clamp d n).obj ((clamp d n).obj x.val)
    have hx := clamp_obj_eq n x.val x.property.1 x.property.2
    rw [hx, hx]
  · apply nerve.hom_ext_of_preorder
    intro x
    simp only [NatTrans.comp_app, types_comp_apply, nerveEquiv_nerveMap_app]
    -- The inclusion i forgets the bound in r.obj, leaving exactly the clipped interval.
    change (clamp d n).obj (v x) = v x
    have := hn x
    exact clamp_obj_eq n _ (by omega) (by omega)

end TauCeti.ParacyclicCategory.Window
