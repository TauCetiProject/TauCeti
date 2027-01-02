/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.KernelMap.Basic
import TauCeti.GroupTheory.GroupExtension.Lift

/-!
# Homomorphisms out of a push-out of group extensions

Let `j : E →* E'` be a map of extensions over a common quotient which restricts to `i : N →* N'`
on the kernels. Then `E'` is the push-out of `E` along `i`: homomorphisms `α` on `N'` and `β` on
`E` that agree on `N` and are compatible with conjugation glue to a homomorphism on `E'`. The
kernels may be nonabelian. The homomorphism is `GroupExtension.Section.lift` for the image under
`j` of a section of `E`.

## Main definitions

* `GroupExtension.liftOfKernelMap`: the glued homomorphism. Its values are given by
  `liftOfKernelMap_inl` and `liftOfKernelMap_apply`. It is the only
  homomorphism with these restrictions, by `GroupExtension.hom_ext_of_surjective_comp`.

## References

* R. Kottwitz, *B(G) for all local and global fields*, §2.10, p. 10.
-/

public section

namespace GroupExtension

open TauCeti.GroupExtension

variable {N N' E E' Q A : Type*} [Group N] [Group N'] [Group E] [Group E'] [Group Q] [Monoid A]
  {T : GroupExtension N' E' Q} {S : GroupExtension N E Q} {j : E →* E'} {i : N →* N'}

/-- The values of `β` on a section of `S` satisfy the factor-set law of the image section. -/
private theorem map_section_mul (hj : T.rightHom.comp j = S.rightHom)
    (hi : j.comp S.inl = T.inl.comp i) (α : N' →* A) (β : E →* A) (h : α.comp i = β.comp S.inl)
    (σ : S.Section) (q r : Q) :
    β (σ q) * β (σ r) = α (factorSetFun (σ.monoidHomComp j hj) (q, r)) * β (σ (q * r)) := by
  have hf : factorSetFun (σ.monoidHomComp j hj) (q, r) = i (factorSetFun σ (q, r)) := by
    apply T.inl_injective
    rw [← MonoidHom.comp_apply T.inl i, ← hi, MonoidHom.comp_apply]
    exact (σ.map_inl_factorSetFun (σ.monoidHomComp j hj) j (MonoidHom.id Q)
      (fun g ↦ (σ.monoidHomComp_apply j hj g).symm) q r).symm
  rw [hf, ← MonoidHom.comp_apply α i, h, MonoidHom.comp_apply, ← map_mul β, ← map_mul β,
    section_mul]

variable (T)

/-- **Universal property of a push-out of extensions.** Let `j : E →* E'` be a map of extensions
over a common quotient which restricts to `i : N →* N'` on the kernels. Homomorphisms `α` on `N'`
and `β` on `E` to a monoid that agree on `N` and are compatible with conjugation glue to a
homomorphism on `E'`. -/
noncomputable def liftOfKernelMap (hj : T.rightHom.comp j = S.rightHom)
    (hi : j.comp S.inl = T.inl.comp i) (α : N' →* A) (β : E →* A)
    (h : α.comp i = β.comp S.inl)
    (hc : ∀ e n, α (T.conjAct (j e) n) * β e = β e * α n) : E' →* A :=
  ((normalizeSection S.surjInvRightHom).monoidHomComp j hj).lift
    (by rw [Section.monoidHomComp_apply, normalizeSection_one, map_one]) α
    (fun q ↦ β (normalizeSection S.surjInvRightHom q))
    (by rw [normalizeSection_one, map_one])
    (fun q d ↦ by rw [Section.monoidHomComp_apply]; exact (hc _ d).symm)
    (map_section_mul hj hi α β h _)

variable (hj : T.rightHom.comp j = S.rightHom) (hi : j.comp S.inl = T.inl.comp i)
  (α : N' →* A) (β : E →* A) (h : α.comp i = β.comp S.inl)
  (hc : ∀ e n, α (T.conjAct (j e) n) * β e = β e * α n)

/-- On the kernel the glued homomorphism is the given one. -/
@[simp]
theorem liftOfKernelMap_inl (n : N') : T.liftOfKernelMap hj hi α β h hc (T.inl n) = α n :=
  Section.lift_inl _ _ _ _ _ _ _ n

/-- On the image of `j` the glued homomorphism is the given one. -/
@[simp]
theorem liftOfKernelMap_apply (x : E) : T.liftOfKernelMap hj hi α β h hc (j x) = β x := by
  have hs (q : Q) : T.liftOfKernelMap hj hi α β h hc
      (j (normalizeSection S.surjInvRightHom q)) = β (normalizeSection S.surjInvRightHom q) := by
    rw [← Section.monoidHomComp_apply _ j hj]
    exact Section.lift_section _ _ _ _ _ _ _ q
  obtain ⟨m, hm⟩ := (normalizeSection S.surjInvRightHom).exists_eq_inl_mul_section x
  rw [hm, map_mul, map_mul, map_mul, hs, ← MonoidHom.comp_apply j S.inl, hi, MonoidHom.comp_apply,
    liftOfKernelMap_inl, ← MonoidHom.comp_apply α i, h, MonoidHom.comp_apply]

end GroupExtension
