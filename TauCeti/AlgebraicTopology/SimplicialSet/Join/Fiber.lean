/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Basic

/-!
# Fibres of maps of simplicial joins

A lift of `p : X ⟶ K' ⋆ L'` through `join.map f g` amounts to independent lifts of the two
components of its join data through `f` and `g` (`SSet.join.liftEquiv`). In both directions,
the two component lifts are the components of the join data of the lift
(`SSet.join.liftEquiv_fst_app`, `SSet.join.liftEquiv_snd_app`, `SSet.join.liftEquiv_symm_coe`).
The corresponding bijection on join data commutes with restriction and postcomposition
(`SSet.JoinData.postcompEquiv_precomp`, `SSet.JoinData.postcompEquiv_postcomp`).

The inverse images of the two factors under a map of joins are the corresponding factors.
These results allow one to recover the factors of an iterated join from its projection to a
join of standard simplices, handling the lift problems on each vertex fibre independently.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.8 (the simplicial join).
-/

public section

open CategoryTheory Opposite Simplicial

universe u

namespace SSet

variable {X Y K L K' L' : SSet.{u}}

namespace JoinData

/-- Lifts of join data along postcomposition are pairs of lifts of their two components. -/
noncomputable def postcompEquiv (f : K ⟶ K') (g : L ⟶ L') (d : JoinData X K' L') :
    {e : JoinData X K L // e.postcomp f g = d} ≃
      ({a : (joinFiber d.p 0 : SSet) ⟶ K // a ≫ f = d.left} ×
        {b : (joinFiber d.p 1 : SSet) ⟶ L // b ≫ g = d.right}) := by
  obtain ⟨p, l, r⟩ := d
  let assemble := fun ab :
      ({a : (joinFiber p 0 : SSet) ⟶ K // a ≫ f = l} ×
        {b : (joinFiber p 1 : SSet) ⟶ L // b ≫ g = r}) ↦
    (⟨⟨p, ab.1.val, ab.2.val⟩, by
      rw [postcomp_mk, ab.1.property, ab.2.property]⟩ :
      {e : JoinData X K L // e.postcomp f g = ⟨p, l, r⟩})
  refine (Equiv.ofBijective assemble ⟨?_, ?_⟩).symm
  · intro ab cd h
    have hd := congrArg Subtype.val h
    obtain ⟨_, hl, hr⟩ := mk.inj hd
    exact Prod.ext (Subtype.ext (eq_of_heq hl)) (Subtype.ext (eq_of_heq hr))
  · rintro ⟨⟨q, a, b⟩, h⟩
    obtain rfl : q = p := by simpa only [postcomp_p] using congrArg JoinData.p h
    rw [postcomp_mk] at h
    obtain ⟨_, ha, hb⟩ := mk.inj h
    exact ⟨(⟨a, eq_of_heq ha⟩, ⟨b, eq_of_heq hb⟩), Subtype.ext rfl⟩

@[simp]
lemma postcompEquiv_symm_coe (f : K ⟶ K') (g : L ⟶ L') (d : JoinData X K' L')
    (ab : ({a : (joinFiber d.p 0 : SSet) ⟶ K // a ≫ f = d.left} ×
      {b : (joinFiber d.p 1 : SSet) ⟶ L // b ≫ g = d.right})) :
    ((postcompEquiv f g d).symm ab).val = ⟨d.p, ab.1.val, ab.2.val⟩ := by
  cases d
  rfl

/-- The first component of `postcompEquiv f g d e` evaluates as the map to `K` of `e`. -/
@[simp]
lemma postcompEquiv_fst_app (f : K ⟶ K') (g : L ⟶ L') (d : JoinData X K' L')
    (e : {e : JoinData X K L // e.postcomp f g = d}) {n : SimplexCategoryᵒᵖ}
    (x : (joinFiber d.p 0 : SSet).obj n) :
    dsimp% (postcompEquiv f g d e).1.val.app n x =
      e.val.left.app n ⟨x.val, by simpa only [← e.property, postcomp_p] using x.property⟩ := by
  obtain ⟨ab, rfl⟩ := (postcompEquiv f g d).symm.surjective e
  rw [Equiv.apply_symm_apply]
  exact (congr_left_app (postcompEquiv_symm_coe f g d ab) x.val _ x.property).symm

/-- The second component of `postcompEquiv f g d e` evaluates as the map to `L` of `e`. -/
@[simp]
lemma postcompEquiv_snd_app (f : K ⟶ K') (g : L ⟶ L') (d : JoinData X K' L')
    (e : {e : JoinData X K L // e.postcomp f g = d}) {n : SimplexCategoryᵒᵖ}
    (x : (joinFiber d.p 1 : SSet).obj n) :
    dsimp% (postcompEquiv f g d e).2.val.app n x =
      e.val.right.app n ⟨x.val, by simpa only [← e.property, postcomp_p] using x.property⟩ := by
  obtain ⟨ab, rfl⟩ := (postcompEquiv f g d).symm.surjective e
  rw [Equiv.apply_symm_apply]
  exact (congr_right_app (postcompEquiv_symm_coe f g d ab) x.val _ x.property).symm

/-- The relative universal property commutes with restriction of join data. -/
lemma postcompEquiv_precomp (f : K ⟶ K') (g : L ⟶ L') (d : JoinData X K' L')
    (e : {e : JoinData X K L // e.postcomp f g = d}) (h : Y ⟶ X) :
    postcompEquiv f g (d.precomp h)
      ⟨e.val.precomp h, by rw [← precomp_postcomp, e.property]⟩ =
      (⟨(joinFiber d.p 0).fromPreimage h ≫ (postcompEquiv f g d e).1.val,
          by
            exact (Category.assoc ((joinFiber d.p 0).fromPreimage h) _ f).trans
              ((congrArg (((joinFiber d.p 0).fromPreimage h) ≫ ·)
                (postcompEquiv f g d e).1.property).trans (precomp_left d h).symm)⟩,
        ⟨(joinFiber d.p 1).fromPreimage h ≫ (postcompEquiv f g d e).2.val,
          by
            exact (Category.assoc ((joinFiber d.p 1).fromPreimage h) _ g).trans
              ((congrArg (((joinFiber d.p 1).fromPreimage h) ≫ ·)
                (postcompEquiv f g d e).2.property).trans (precomp_right d h).symm)⟩) := by
  -- Both sides are evaluated at `⟨y, hy⟩` on `joinFiber (d.precomp h).p e`, which is only
  -- definitionally `(joinFiber d.p e).preimage h`, so `NatTrans.comp_app` cannot rewrite the
  -- right-hand side. Each chain ends at `φ.app n ⟨h.app n y, hy⟩`, which is the definitional
  -- value of `((joinFiber d.p e).fromPreimage h ≫ φ).app n ⟨y, hy⟩`.
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> ext n ⟨y, hy⟩
  · exact (postcompEquiv_fst_app f g (d.precomp h) _ ⟨y, hy⟩).trans
      ((precomp_left_app e.val h y _).trans (postcompEquiv_fst_app f g d e ⟨h.app n y, hy⟩).symm)
  · exact (postcompEquiv_snd_app f g (d.precomp h) _ ⟨y, hy⟩).trans
      ((precomp_right_app e.val h y _).trans (postcompEquiv_snd_app f g d e ⟨h.app n y, hy⟩).symm)

/-- The relative universal property commutes with maps of the two lifted factors. -/
lemma postcompEquiv_postcomp {A B : SSet.{u}} (a : K ⟶ A) (b : L ⟶ B)
    (f : A ⟶ K') (g : B ⟶ L') (d : JoinData X K' L')
    (e : {e : JoinData X K L // e.postcomp (a ≫ f) (b ≫ g) = d}) :
    postcompEquiv f g d ⟨e.val.postcomp a b, by rw [postcomp_postcomp, e.property]⟩ =
      (⟨(postcompEquiv (a ≫ f) (b ≫ g) d e).1.val ≫ a,
          by rw [Category.assoc, (postcompEquiv (a ≫ f) (b ≫ g) d e).1.property]⟩,
        ⟨(postcompEquiv (a ≫ f) (b ≫ g) d e).2.val ≫ b,
          by rw [Category.assoc, (postcompEquiv (a ≫ f) (b ≫ g) d e).2.property]⟩) := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> ext n ⟨x, hx⟩ <;> simp

end JoinData

namespace join

/-- Lifts of a map into a join correspond to independent lifts on its two vertex fibres.
The inverse assembles the two lifts with the original map to `Δ[1]`. -/
noncomputable def liftEquiv (f : K ⟶ K') (g : L ⟶ L') (p : X ⟶ join K' L') :
    {F : X ⟶ join K L // F ≫ map f g = p} ≃
      ({a : (joinFiber (homEquiv p).p 0 : SSet) ⟶ K // a ≫ f = (homEquiv p).left} ×
        {b : (joinFiber (homEquiv p).p 1 : SSet) ⟶ L // b ≫ g = (homEquiv p).right}) :=
  (Equiv.subtypeEquiv homEquiv (fun F ↦ by
    rw [← homEquiv_comp_map, Equiv.apply_eq_iff_eq])).trans
      (JoinData.postcompEquiv f g (homEquiv p))

/-- The inverse of the relative universal property uses the given projection and the two
chosen component lifts as its join data. -/
@[simp]
lemma liftEquiv_symm_coe (f : K ⟶ K') (g : L ⟶ L') (p : X ⟶ join K' L')
    (ab : ({a : (joinFiber (homEquiv p).p 0 : SSet) ⟶ K // a ≫ f = (homEquiv p).left} ×
      {b : (joinFiber (homEquiv p).p 1 : SSet) ⟶ L // b ≫ g = (homEquiv p).right})) :
    ((liftEquiv f g p).symm ab).val = homEquiv.symm ⟨(homEquiv p).p, ab.1.val, ab.2.val⟩ := by
  simp [liftEquiv]

/-- The first component of `liftEquiv f g p F` evaluates as the map to `K` of the join data of
`F`. -/
@[simp]
lemma liftEquiv_fst_app (f : K ⟶ K') (g : L ⟶ L') (p : X ⟶ join K' L')
    (F : {F : X ⟶ join K L // F ≫ map f g = p}) {n : SimplexCategoryᵒᵖ}
    (x : (joinFiber (homEquiv p).p 0 : SSet).obj n) :
    dsimp% (liftEquiv f g p F).1.val.app n x =
      (homEquiv F.val).left.app n ⟨x.val, by
        simpa only [← F.property, homEquiv_comp_map, JoinData.postcomp_p] using x.property⟩ := by
  simpa only [liftEquiv, Equiv.trans_apply, Equiv.subtypeEquiv_apply] using
    JoinData.postcompEquiv_fst_app f g (homEquiv p)
      ⟨homEquiv F.val, by rw [← homEquiv_comp_map, F.property]⟩ x

/-- The second component of `liftEquiv f g p F` evaluates as the map to `L` of the join data of
`F`. -/
@[simp]
lemma liftEquiv_snd_app (f : K ⟶ K') (g : L ⟶ L') (p : X ⟶ join K' L')
    (F : {F : X ⟶ join K L // F ≫ map f g = p}) {n : SimplexCategoryᵒᵖ}
    (x : (joinFiber (homEquiv p).p 1 : SSet).obj n) :
    dsimp% (liftEquiv f g p F).2.val.app n x =
      (homEquiv F.val).right.app n ⟨x.val, by
        simpa only [← F.property, homEquiv_comp_map, JoinData.postcomp_p] using x.property⟩ := by
  simpa only [liftEquiv, Equiv.trans_apply, Equiv.subtypeEquiv_apply] using
    JoinData.postcompEquiv_snd_app f g (homEquiv p)
      ⟨homEquiv F.val, by rw [← homEquiv_comp_map, F.property]⟩ x

/-- A map of joins pulls the left factor back to the left factor. -/
@[simp]
lemma preimage_range_inl_map (f : K ⟶ K') (g : L ⟶ L') :
    (Subcomplex.range (inl K' L')).preimage (map f g) = Subcomplex.range (inl K L) := by
  simp only [range_inl, joinFiber, ← Subcomplex.preimage_comp, map_π]

/-- A map of joins pulls the right factor back to the right factor. -/
@[simp]
lemma preimage_range_inr_map (f : K ⟶ K') (g : L ⟶ L') :
    (Subcomplex.range (inr K' L')).preimage (map f g) = Subcomplex.range (inr K L) := by
  simp only [range_inr, joinFiber, ← Subcomplex.preimage_comp, map_π]

end join

end SSet
