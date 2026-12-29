/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.Basic

/-!
# Group extensions with a trivial kernel or quotient

If one end is trivial, the other structure map identifies the total group with
the opposite end. Two extensions with the same ends then admit a unique
equivalence fixing both ends. In particular every such automorphism is the identity.

A Galois gerb over `K/F` is an extension of `Gal(K/F)` by the `K`-points of its band.
Thus a trivial band identifies the total group with `Gal(K/F)`, while a trivial Galois group
identifies it with the band points. For the general criterion for two gerbs with the same band
to be isomorphic in terms of their cohomology classes, see R. E. Kottwitz,
*B(G) for all local and global fields* (2014), §2.9.
-/

public section

namespace GroupExtension

variable {N E E' G : Type*} [Group N] [Group E] [Group E'] [Group G]
  (S : GroupExtension N E G) (T : GroupExtension N E' G)

section Kernel

variable [Subsingleton N]

/-- With trivial kernel the projection identifies the total group with the quotient. -/
@[to_additive
  /-- With trivial kernel the projection identifies the total additive group with the quotient. -/]
noncomputable def rightHomEquivOfSubsingleton : E ≃* G :=
  MulEquiv.ofBijective S.rightHom ⟨by
    intro x y h
    obtain ⟨n, hn⟩ := S.exists_eq_inl_mul_of_rightHom_eq h
    simpa only [Subsingleton.elim n 1, map_one, one_mul] using hn, S.rightHom_surjective⟩

/-- The forward map is the original projection. -/
@[to_additive (attr := simp)
  /-- The forward additive equivalence acts by the projection. -/]
lemma rightHomEquivOfSubsingleton_apply (e : E) :
    S.rightHomEquivOfSubsingleton e = S.rightHom e := (rfl)

/-- Projecting the inverse image of a quotient element gives that element. -/
@[to_additive (attr := simp)
  /-- Projecting the inverse image of an additive quotient element gives that element. -/]
lemma rightHom_rightHomEquivOfSubsingleton_symm (g : G) :
    S.rightHom (S.rightHomEquivOfSubsingleton.symm g) = g := by
  rw [← rightHomEquivOfSubsingleton_apply, MulEquiv.apply_symm_apply]

/-- The inverse equivalence recovers an element of the total group from its projection. -/
@[to_additive (attr := simp)
  /-- The inverse additive equivalence recovers an element from its projection. -/]
lemma rightHomEquivOfSubsingleton_symm_rightHom (e : E) :
    S.rightHomEquivOfSubsingleton.symm (S.rightHom e) = e := by
  rw [← rightHomEquivOfSubsingleton_apply, MulEquiv.symm_apply_apply]

/-- Two extensions of `G` by a trivial kernel `N` admit a unique equivalence
that commutes with the inclusions and projections. -/
@[to_additive (attr := instance_reducible)
  /-- Two additive extensions of `G` by a trivial kernel `N` admit a unique equivalence
  that commutes with the inclusions and projections. -/]
noncomputable def uniqueEquivOfSubsingletonKernel : Unique (S.Equiv T) where
  default :=
    { toMulEquiv := S.rightHomEquivOfSubsingleton.trans T.rightHomEquivOfSubsingleton.symm
      inl_comm := by
        funext n
        rw [Subsingleton.elim n 1]
        simp
      rightHom_comm := by
        funext e
        simp only [Function.comp_apply, MulEquiv.trans_apply, rightHomEquivOfSubsingleton_apply,
          rightHom_rightHomEquivOfSubsingleton_symm] }
  uniq f := by
    apply DFunLike.ext
    intro e
    apply T.rightHomEquivOfSubsingleton.injective
    simp only [rightHomEquivOfSubsingleton_apply, Equiv.rightHom_map]

end Kernel

section Quotient

variable [Subsingleton G]

/-- Two extensions of a trivial quotient `G` by the same kernel `N` admit a unique equivalence
that commutes with the inclusions and projections. -/
@[to_additive (attr := instance_reducible)
  /-- Two additive extensions of a trivial quotient `G` by `N` admit a unique equivalence
  that commutes with the inclusions and projections. -/]
noncomputable def uniqueEquivOfSubsingletonQuotient : Unique (S.Equiv T) where
  default :=
    { toMulEquiv := S.inlEquivOfSubsingleton.symm.trans T.inlEquivOfSubsingleton
      inl_comm := by
        funext n
        simp only [Function.comp_apply, MulEquiv.trans_apply, inlEquivOfSubsingleton_apply,
          inlEquivOfSubsingleton_symm_inl]
      rightHom_comm := by funext e; exact Subsingleton.elim _ _ }
  uniq f := by
    apply DFunLike.ext
    intro e
    obtain ⟨n, rfl⟩ := S.inl_surjective e
    simp only [Equiv.map_inl]

end Quotient

/-- If either end is trivial, two equivalences with the same source and target agree.
Taking the second equivalence to be the identity gives the automorphism case. -/
@[to_additive
  /-- If either end is trivial, two equivalences of the same additive extensions agree.
  In particular every automorphism of such an extension is the identity. -/]
theorem Equiv.eq_of_subsingleton {S : GroupExtension N E G} {T : GroupExtension N E' G}
    (f g : S.Equiv T) (h : Subsingleton N ∨ Subsingleton G) : f = g := by
  rcases h with hn | hg
  · exact @Subsingleton.elim _
      (@Unique.instSubsingleton _ (S.uniqueEquivOfSubsingletonKernel T)) f g
  · exact @Subsingleton.elim _
      (@Unique.instSubsingleton _ (S.uniqueEquivOfSubsingletonQuotient T)) f g

end GroupExtension
