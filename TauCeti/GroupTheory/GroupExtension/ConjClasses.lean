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
    refine ⟨g⁻¹ * (S.inl n)⁻¹ * g', ?_, by simp⟩
    have key := congrArg (fun x ↦ g⁻¹ * (S.inl n)⁻¹ * S.inl x * g') hn
    refine Subgroup.mem_centralizer_singleton_iff.2 ((commute_iff_eq _ _).2 ?_)
    simpa [inl_conjAct_comm, mul_assoc] using key.symm
  · rintro ⟨z, hz, hzg⟩
    rw [Subgroup.mem_centralizer_singleton_iff] at hz
    obtain ⟨n, hn⟩ : g' * z⁻¹ * g⁻¹ ∈ S.inl.range := by
      rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
      simp [hzg, mul_assoc]
    refine ⟨n, S.inl_injective ?_⟩
    have hza : z⁻¹ * S.inl a * z = S.inl a := by rw [mul_assoc, ← hz, inv_mul_cancel_left]
    calc S.inl (n * S.conjAct g a * n⁻¹) = g' * (z⁻¹ * S.inl a * z) * g'⁻¹ := by
          rw [map_mul, map_mul, map_inv, hn, inl_conjAct_comm]
          simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
      _ = S.inl (S.conjAct g' a) := by rw [hza, inl_conjAct_comm]

/-- The class of `g a g⁻¹` in `N` lies over the class of `a` in `E`. -/
theorem map_inl_mk_conjAct (a : N) (g : E) :
    (ConjClasses.mk (S.conjAct g a)).map S.inl = ConjClasses.mk (S.inl a) := by
  rw [ConjClasses.map_mk, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm, isConj_iff]
  exact ⟨g, S.inl_conjAct_comm.symm⟩

/-- Choose a conjugator in `E` representing a class in the fibre over the class of `a`. -/
private theorem exists_mk_conjAct_eq (a : N)
    (c : {c : ConjClasses N // c.map S.inl = ConjClasses.mk (S.inl a)}) :
    ∃ g : E, ConjClasses.mk (S.conjAct g a) = c.val := by
  obtain ⟨c, hc⟩ := c
  obtain ⟨b, rfl⟩ := ConjClasses.exists_rep c
  rw [ConjClasses.map_mk, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm, isConj_iff] at hc
  obtain ⟨g, hg⟩ := hc
  exact ⟨g, congrArg _ (S.inl_injective (S.inl_conjAct_comm.trans hg))⟩

/-- **The classes of the kernel inside a class of the extension.** For `a : N`, the conjugacy
classes of `N` in the `E`-conjugacy class of `a` are in bijection with the quotient of `G` by the
image of the centralizer of `a` in `E`. -/
noncomputable def conjClassesFiberEquiv (a : N) :
    {c : ConjClasses N // c.map S.inl = ConjClasses.mk (S.inl a)} ≃
      G ⧸ (Subgroup.centralizer {S.inl a}).map S.rightHom :=
  .ofBijective (fun c ↦ QuotientGroup.mk (S.rightHom (S.exists_mk_conjAct_eq a c).choose)) <| by
    refine ⟨fun c c' h ↦ Subtype.ext ?_, fun q ↦ ?_⟩
    · rw [← (S.exists_mk_conjAct_eq a c).choose_spec, ← (S.exists_mk_conjAct_eq a c').choose_spec]
      exact ConjClasses.mk_eq_mk_iff_isConj.2 ((S.isConj_conjAct_iff a _ _).2 h)
    · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨g, rfl⟩ := S.rightHom_surjective x
      have hg := (S.exists_mk_conjAct_eq a ⟨_, S.map_inl_mk_conjAct a g⟩).choose_spec
      exact ⟨_, (S.isConj_conjAct_iff a _ _).1 (ConjClasses.mk_eq_mk_iff_isConj.1 hg)⟩

/-- The class of `g a g⁻¹` corresponds to the image of `g`. -/
@[simp]
theorem conjClassesFiberEquiv_mk (a : N) (g : E) :
    S.conjClassesFiberEquiv a ⟨ConjClasses.mk (S.conjAct g a), S.map_inl_mk_conjAct a g⟩ =
      QuotientGroup.mk (S.rightHom g) := by
  have hg := (S.exists_mk_conjAct_eq a ⟨_, S.map_inl_mk_conjAct a g⟩).choose_spec
  exact (S.isConj_conjAct_iff a _ _).1 (ConjClasses.mk_eq_mk_iff_isConj.1 hg)

/-- The inverse sends the coset of the image of `g` to the class of `g a g⁻¹`. -/
@[simp]
theorem conjClassesFiberEquiv_symm_mk (a : N) (g : E) :
    (S.conjClassesFiberEquiv a).symm (QuotientGroup.mk (S.rightHom g)) =
      ⟨ConjClasses.mk (S.conjAct g a), S.map_inl_mk_conjAct a g⟩ :=
  (Equiv.symm_apply_eq _).2 (S.conjClassesFiberEquiv_mk a g).symm

end GroupExtension
