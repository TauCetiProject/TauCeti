/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.GroupTheory.GroupExtension.Defs
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.Subgroup.Centralizer
import TauCeti.Algebra.Group.Conj
import TauCeti.GroupTheory.GroupExtension.Basic
import TauCeti.GroupTheory.Subgroup.Centralizer
import TauCeti.Logic.Function.Fiber

/-!
# Conjugacy classes of the kernel of a group extension

Let `1 → N → E → G → 1` be a group extension and `a ∈ N`. The elements of `N` that are conjugate
to `a` in `E` can form several conjugacy classes of `N`. These classes correspond to the cosets in
`G` of the image of the centralizer of `a` in `E`.

## Main definitions

* `GroupExtension.conjClassesFiberEquiv`: this bijection. The class of `g a g⁻¹` corresponds to the
  image of `g ∈ E` in `G`.
-/

public section

namespace GroupExtension

variable {N E G : Type*} [Group N] [Group E] [Group G] (S : GroupExtension N E G)

/-- The conjugates of `a : N` by `g` and `g'` in `E` are conjugate in `N` exactly when `g` and `g'`
have the same image in the quotient of `G` by the image of the centralizer of `a`. -/
theorem isConj_conjAct_iff (a : N) (g g' : E) :
    _root_.IsConj (S.conjAct g a) (S.conjAct g' a) ↔
      (QuotientGroup.mk (S.rightHom g) : G ⧸ (Subgroup.centralizer {S.inl a}).map S.rightHom) =
        QuotientGroup.mk (S.rightHom g') := by
  rw [isConj_iff, QuotientGroup.eq, Subgroup.mem_map]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨(S.inl n * g)⁻¹ * g', Subgroup.mul_mem_centralizer_singleton_iff.2 ?_, by simp⟩
    simpa only [inv_inv, map_mul, map_inv, inl_conjAct_comm, mul_inv_rev, mul_assoc] using
      congrArg S.inl hn
  · rintro ⟨z, hz, hzg⟩
    obtain ⟨n, rfl⟩ := S.exists_eq_inl_mul_of_rightHom_eq (e := g') (e' := g * z) (by
      rw [map_mul, hzg, mul_inv_cancel_left])
    refine ⟨n, S.inl_injective ?_⟩
    rw [map_mul, map_mul, map_inv, inl_conjAct_comm, inl_conjAct_comm]
    have hza := Subgroup.mem_centralizer_singleton_iff_mul_mul_inv_eq.mp hz
    conv_lhs => rw [← hza]
    simp only [mul_inv_rev, mul_assoc]

/-- The class of `g a g⁻¹` in `N` lies over the class of `a` in `E`. -/
theorem map_inl_mk_conjAct (a : N) (g : E) :
    (ConjClasses.mk (S.conjAct g a)).map S.inl = ConjClasses.mk (S.inl a) := by
  rw [ConjClasses.map_mk, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm, isConj_iff]
  exact ⟨g, S.inl_conjAct_comm.symm⟩

/-- The class in the fibre represented by conjugation by `g`. -/
private noncomputable def conjClassInFiber (a : N) (g : E) :
    {c : ConjClasses N // c.map S.inl = ConjClasses.mk (S.inl a)} :=
  ⟨ConjClasses.mk (S.conjAct g a), S.map_inl_mk_conjAct a g⟩

/-- Every class in the fibre has a representative obtained by conjugation in the extension. -/
private theorem conjClassInFiber_surjective (a : N) :
    Function.Surjective (S.conjClassInFiber a) := by
  rintro ⟨c, hc⟩
  obtain ⟨b, rfl⟩ := ConjClasses.exists_rep c
  rw [ConjClasses.map_mk, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm, isConj_iff] at hc
  obtain ⟨g, hg⟩ := hc
  exact ⟨g, Subtype.ext (congrArg ConjClasses.mk (S.inl_injective (S.inl_conjAct_comm.trans hg)))⟩

/-- The coset map and the conjugate class map have the same fibres. -/
private theorem quotient_eq_iff_conjClassInFiber_eq (a : N) (g g' : E) :
    (QuotientGroup.mk (S.rightHom g) : G ⧸ (Subgroup.centralizer {S.inl a}).map S.rightHom) =
      QuotientGroup.mk (S.rightHom g') ↔ S.conjClassInFiber a g = S.conjClassInFiber a g' := by
  rw [← S.isConj_conjAct_iff, Subtype.ext_iff]
  exact ConjClasses.mk_eq_mk_iff_isConj.symm

/-- **The classes of the kernel inside a class of the extension.** For `a : N`, the conjugacy
classes of `N` in the `E`-conjugacy class of `a` are in bijection with the quotient of `G` by the
image of the centralizer of `a` in `E`. -/
noncomputable def conjClassesFiberEquiv (a : N) :
    {c : ConjClasses N // c.map S.inl = ConjClasses.mk (S.inl a)} ≃
      G ⧸ (Subgroup.centralizer {S.inl a}).map S.rightHom :=
  .ofBijective _ <| (S.conjClassInFiber_surjective a).bijective_extend_of_same_fibers
    (QuotientGroup.mk_surjective.comp S.rightHom_surjective)
    (S.quotient_eq_iff_conjClassInFiber_eq a) (fun _ ↦ QuotientGroup.mk 1)

/-- The class of `g a g⁻¹` corresponds to the image of `g`. -/
@[simp]
theorem conjClassesFiberEquiv_mk (a : N) (g : E) :
    S.conjClassesFiberEquiv a ⟨ConjClasses.mk (S.conjAct g a), S.map_inl_mk_conjAct a g⟩ =
      QuotientGroup.mk (S.rightHom g) := by
  have hf : Function.FactorsThrough
      (fun g ↦ (QuotientGroup.mk (S.rightHom g) :
        G ⧸ (Subgroup.centralizer {S.inl a}).map S.rightHom))
      (S.conjClassInFiber a) := fun {x y} ↦ (S.quotient_eq_iff_conjClassInFiber_eq a x y).2
  exact hf.extend_apply (fun _ ↦ QuotientGroup.mk 1) g

/-- The inverse sends the coset of the image of `g` to the class of `g a g⁻¹`. -/
@[simp]
theorem conjClassesFiberEquiv_symm_mk (a : N) (g : E) :
    (S.conjClassesFiberEquiv a).symm (QuotientGroup.mk (S.rightHom g)) =
      ⟨ConjClasses.mk (S.conjAct g a), S.map_inl_mk_conjAct a g⟩ :=
  (Equiv.symm_apply_eq _).2 (S.conjClassesFiberEquiv_mk a g).symm

end GroupExtension
