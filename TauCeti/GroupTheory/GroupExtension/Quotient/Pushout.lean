/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.Splitting

/-!
# Pushing an extension out along a surjective homomorphism of its kernel

Let `1 → N → E → G → 1` be a group extension and `f : N →* M` a surjective homomorphism whose kernel
is stable under conjugation by `E`. Then `ker f` is a normal subgroup of `E`, and the quotient is an
extension `1 → M → E ⧸ ker f → G → 1`, the push-out of the given extension along `f`. Neither `N`
nor `M` need be abelian. For an equivariant homomorphism to an abelian group which need not be
surjective, see `GroupExtension.Section.toMapFactorSetHom`, which uses factor sets.

## Main definitions

* `GroupExtension.pushoutOfSurjective`: the extension of `G` by `M` with middle group `E ⧸ ker f`.

## Main results

* `GroupExtension.normal_map_ker_inl`: if `ker f` is stable under conjugation by `E`, its image in
  `E` is normal.
* `GroupExtension.pushoutOfSurjective_inl_apply`, `GroupExtension.pushoutOfSurjective_rightHom_mk`:
  the quotient map `E → E ⧸ ker f` is `f` on the kernels and covers the identity of `G`.
-/

public section

namespace GroupExtension

variable {N E G M : Type*} [Group N] [Group E] [Group G] [Group M] (S : GroupExtension N E G)
  (f : N →* M)

variable {f} in
/-- If the kernel of `f : N →* M` is stable under conjugation by `E`, then its image in `E` is a
normal subgroup. -/
theorem normal_map_ker_inl (h : ∀ e n, f n = 1 → f (S.conjAct e n) = 1) :
    (f.ker.map S.inl).Normal where
  conj_mem := by
    rintro _ ⟨n, hn, rfl⟩ e
    exact ⟨S.conjAct e n, h e n hn, S.inl_conjAct_comm⟩

variable {S f} in
/-- The image in `E` of an element of `N` lies in the image of `ker f` exactly when the element lies
in `ker f`. -/
theorem inl_mem_map_ker_iff {n : N} : S.inl n ∈ f.ker.map S.inl ↔ f n = 1 := by
  rw [Subgroup.mem_map_iff_mem S.inl_injective, MonoidHom.mem_ker]

variable [(f.ker.map S.inl).Normal] {f} (hf : Function.Surjective f)

/-- **The push-out of an extension along a surjective homomorphism `f : N →* M`** whose kernel is
normal in `E`: the extension `1 → M → E ⧸ ker f → G → 1`. -/
noncomputable def pushoutOfSurjective : GroupExtension M (E ⧸ f.ker.map S.inl) G where
  inl := (QuotientGroup.map f.ker _ S.inl (Subgroup.le_comap_map _ _)).comp
    (QuotientGroup.quotientKerEquivOfSurjective f hf).symm.toMonoidHom
  rightHom := QuotientGroup.lift _ S.rightHom <| by
    rintro _ ⟨n, -, rfl⟩
    exact S.rightHom_inl n
  inl_injective := by
    rw [MonoidHom.coe_comp]
    refine .comp ?_ (QuotientGroup.quotientKerEquivOfSurjective f hf).symm.injective
    refine (injective_iff_map_eq_one _).2 fun q hq ↦ ?_
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective q
    rw [QuotientGroup.map_mk, QuotientGroup.eq_one_iff, inl_mem_map_ker_iff] at hq
    exact (QuotientGroup.eq_one_iff n).2 hq
  range_inl_eq_ker_rightHom := by
    ext q
    obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective q
    rw [MonoidHom.mem_ker, QuotientGroup.lift_mk, S.rightHom_eq_one_iff,
      MonoidHom.range_comp, MonoidHom.range_eq_top.2
        (QuotientGroup.quotientKerEquivOfSurjective f hf).symm.surjective, ← MonoidHom.range_eq_map]
    constructor
    · rintro ⟨q, hq⟩
      obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective q
      rw [QuotientGroup.map_mk, QuotientGroup.eq] at hq
      obtain ⟨m, -, hm⟩ := hq
      exact ⟨n * m, by rw [map_mul, hm, mul_inv_cancel_left]⟩
    · rintro ⟨n, rfl⟩
      exact ⟨n, QuotientGroup.map_mk _ _ _ _ _⟩
  rightHom_surjective := QuotientGroup.lift_surjective_of_surjective _ _ S.rightHom_surjective _

/-- The quotient map `E → E ⧸ ker f` is `f` on the kernels. -/
@[simp]
theorem pushoutOfSurjective_inl_apply (n : N) :
    (S.pushoutOfSurjective hf).inl (f n) = (S.inl n : E ⧸ f.ker.map S.inl) := by
  have h : (QuotientGroup.quotientKerEquivOfSurjective f hf).symm (f n) = (n : N ⧸ f.ker) :=
    (MulEquiv.symm_apply_eq _).2 rfl
  exact (congrArg (QuotientGroup.map f.ker _ S.inl (Subgroup.le_comap_map _ _)) h).trans
    (QuotientGroup.map_mk _ _ _ _ _)

/-- The quotient map `E → E ⧸ ker f` covers the identity of `G`. -/
@[simp]
theorem pushoutOfSurjective_rightHom_mk (e : E) :
    (S.pushoutOfSurjective hf).rightHom (e : E ⧸ f.ker.map S.inl) = S.rightHom e :=
  (rfl)

/-- Conjugation on the kernel of the push-out is conjugation on `N`, read through `f`. -/
@[simp]
theorem pushoutOfSurjective_conjAct_mk (e : E) (n : N) :
    (S.pushoutOfSurjective hf).conjAct (e : E ⧸ f.ker.map S.inl) (f n) = f (S.conjAct e n) :=
  (S.pushoutOfSurjective hf).inl_injective <| by
    rw [inl_conjAct_comm, pushoutOfSurjective_inl_apply, pushoutOfSurjective_inl_apply,
      inl_conjAct_comm, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]

end GroupExtension
