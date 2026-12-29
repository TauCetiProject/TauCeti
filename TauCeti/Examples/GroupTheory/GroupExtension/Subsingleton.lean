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

These are the group extension checks for a Galois gerb with trivial band or
trivial Galois group. See R. Kottwitz, *B(G) for all local and global fields*, §2.9.
-/

public section

namespace GroupExtension

variable {N E E' G : Type*} [Group N] [Group E] [Group E'] [Group G]
  (S : GroupExtension N E G) (T : GroupExtension N E' G)

section Kernel

variable [Subsingleton N]

/-- With trivial kernel the projection identifies the total group with the quotient. -/
noncomputable def rightHomEquivOfSubsingleton : E ≃* G :=
  MulEquiv.ofBijective S.rightHom ⟨by
    intro x y h
    obtain ⟨n, hn⟩ := S.exists_eq_inl_mul_of_rightHom_eq h
    simpa only [Subsingleton.elim n 1, map_one, one_mul] using hn, S.rightHom_surjective⟩

/-- The forward map is the original projection. -/
@[simp]
lemma rightHomEquivOfSubsingleton_apply (e : E) :
    S.rightHomEquivOfSubsingleton e = S.rightHom e := (rfl)

/-- With trivial kernel the image of each element is determined by its projection. -/
@[instance_reducible]
noncomputable def uniqueEquivOfSubsingletonKernel : Unique (S.Equiv T) where
  default :=
    { toMulEquiv := S.rightHomEquivOfSubsingleton.trans T.rightHomEquivOfSubsingleton.symm
      inl_comm := by
        funext n
        rw [Subsingleton.elim n 1]
        simp
      rightHom_comm := by
        funext e
        exact T.rightHomEquivOfSubsingleton.apply_symm_apply (S.rightHom e) }
  uniq f := by
    apply DFunLike.ext
    intro e
    apply T.rightHomEquivOfSubsingleton.injective
    simp only [rightHomEquivOfSubsingleton_apply, Equiv.rightHom_map]

end Kernel

section Quotient

variable [Subsingleton G]

/-- With trivial quotient the inclusion identifies the kernel with the total group. -/
noncomputable def inlEquivOfSubsingleton : N ≃* E :=
  MulEquiv.ofBijective S.inl ⟨S.inl_injective, S.inl_surjective⟩

/-- The forward map is the original inclusion. -/
@[simp]
lemma inlEquivOfSubsingleton_apply (n : N) : S.inlEquivOfSubsingleton n = S.inl n := (rfl)

/-- With trivial quotient every element comes from the kernel and its image is prescribed. -/
@[instance_reducible]
noncomputable def uniqueEquivOfSubsingletonQuotient : Unique (S.Equiv T) where
  default :=
    { toMulEquiv := S.inlEquivOfSubsingleton.symm.trans T.inlEquivOfSubsingleton
      inl_comm := by
        funext n
        exact congrArg T.inl (S.inlEquivOfSubsingleton.symm_apply_apply n)
      rightHom_comm := by funext e; exact Subsingleton.elim _ _ }
  uniq f := by
    apply DFunLike.ext
    intro e
    obtain ⟨n, rfl⟩ := S.inl_surjective e
    simp only [Equiv.map_inl]

end Quotient

/-- If either end is trivial, two equivalences with the same source and target agree.
Taking the second equivalence to be the identity gives the automorphism case. -/
theorem Equiv.eq_of_subsingleton {S : GroupExtension N E G} {T : GroupExtension N E' G}
    (f g : S.Equiv T) (h : Subsingleton N ∨ Subsingleton G) : f = g := by
  have eq (u : Unique (S.Equiv T)) : f = g := (u.uniq f).trans (u.uniq g).symm
  rcases h with hn | hg
  · exact eq (S.uniqueEquivOfSubsingletonKernel T)
  · exact eq (S.uniqueEquivOfSubsingletonQuotient T)

end GroupExtension
