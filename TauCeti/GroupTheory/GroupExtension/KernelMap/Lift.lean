/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.KernelMap.Basic
import TauCeti.GroupTheory.GroupExtension.KernelMap.Range

/-!
# Homomorphisms out of a push-out of group extensions

Let `j : E →* E'` be a map of extensions over a common quotient which restricts to `i : N →* N'`
on the kernels. Then `E'` is the push-out of `E` along `i`: homomorphisms `α` on `N'` and `β` on
`E` that agree on `N` and are compatible with conjugation glue to a homomorphism on `E'`. The
kernels may be nonabelian.

## Main definitions

* `GroupExtension.liftOfKernelMap`: the glued homomorphism. Its values are given by
  `liftOfKernelMap_inl` and `liftOfKernelMap_apply`. It is the only
  homomorphism with these restrictions, by `GroupExtension.hom_ext_of_surjective_comp`.

## References

* R. Kottwitz, *B(G) for all local and global fields*, §2.10, p. 10.
-/

public section

namespace GroupExtension

variable {N N' E E' Q A : Type*} [Group N] [Group N'] [Group E] [Group E'] [Group Q] [Monoid A]
  {T : GroupExtension N' E' Q} {S : GroupExtension N E Q} {j : E →* E'} {i : N →* N'}

/-- The gluing for homomorphisms to a group. -/
private noncomputable def liftOfKernelMapAux {B : Type*} [Group B]
    (hj : T.rightHom.comp j = S.rightHom) (hi : j.comp S.inl = T.inl.comp i)
    (α : N' →* B) (β : E →* B) (h : α.comp i = β.comp S.inl)
    (hc : ∀ e n, α (T.conjAct (j e) n) * β e = β e * α n) :
    {φ : E' →* B // ∀ n x, φ (T.inl n * j x) = α n * β x} :=
  let π : N' ⋊[T.conjAct.comp j] E →* E' := SemidirectProduct.lift T.inl j fun e ↦ by
    ext n
    simp [inl_conjAct_comm, MulAut.conj_apply]
  let γ : N' ⋊[T.conjAct.comp j] E →* B := SemidirectProduct.lift α β fun e ↦ by
    ext n
    simpa [MulAut.conj_apply] using eq_mul_inv_of_mul_eq (hc e n)
  have hπ : Function.Surjective π := fun e ↦ by
    obtain ⟨n, x, rfl⟩ := T.exists_inl_mul_eq j
      (by rw [← MonoidHom.coe_comp, hj]; exact S.rightHom_surjective) e
    exact ⟨SemidirectProduct.inl n * SemidirectProduct.inr x, by simp [π]⟩
  have hk : π.ker ≤ γ.ker := fun y hy ↦ by
    obtain ⟨n, x, rfl⟩ : ∃ n x, SemidirectProduct.inl n * SemidirectProduct.inr x = y :=
      ⟨y.left, y.right, SemidirectProduct.inl_left_mul_inr_right y⟩
    simp only [π, γ, MonoidHom.mem_ker, map_mul, SemidirectProduct.lift_inl,
      SemidirectProduct.lift_inr] at hy ⊢
    have hx : x ∈ S.rightHom.ker := by
      have := congrArg T.rightHom hy
      rwa [map_mul, rightHom_inl, one_mul, map_one, ← MonoidHom.comp_apply, hj] at this
    rw [← S.range_inl_eq_ker_rightHom] at hx
    obtain ⟨m, rfl⟩ := hx
    have hm : j (S.inl m) = T.inl (i m) := DFunLike.congr_fun hi m
    have hm' : α (i m) = β (S.inl m) := DFunLike.congr_fun h m
    rw [hm, ← map_mul] at hy
    rw [← hm', ← map_mul, T.inl_injective (hy.trans (map_one _).symm), map_one]
  ⟨π.liftOfSurjective hπ ⟨γ, hk⟩, fun n x ↦ by
    have := π.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hπ) ⟨γ, hk⟩
      (SemidirectProduct.inl n * SemidirectProduct.inr x)
    simpa only [π, γ, map_mul, SemidirectProduct.lift_inl, SemidirectProduct.lift_inr] using this⟩

variable (T)

/-- **Universal property of a push-out of extensions.** Let `j : E →* E'` be a map of extensions
over a common quotient which restricts to `i : N →* N'` on the kernels. Homomorphisms `α` on `N'`
and `β` on `E` to a monoid that agree on `N` and are compatible with conjugation glue to a
homomorphism on `E'`. -/
noncomputable def liftOfKernelMap (hj : T.rightHom.comp j = S.rightHom)
    (hi : j.comp S.inl = T.inl.comp i) (α : N' →* A) (β : E →* A)
    (h : α.comp i = β.comp S.inl)
    (hc : ∀ e n, α (T.conjAct (j e) n) * β e = β e * α n) : E' →* A :=
  (Units.coeHom A).comp (liftOfKernelMapAux hj hi α.toHomUnits β.toHomUnits
    (MonoidHom.ext fun n ↦ Units.ext (DFunLike.congr_fun h n))
    (fun e n ↦ Units.ext (hc e n))).val

variable (hj : T.rightHom.comp j = S.rightHom) (hi : j.comp S.inl = T.inl.comp i)
  (α : N' →* A) (β : E →* A) (h : α.comp i = β.comp S.inl)
  (hc : ∀ e n, α (T.conjAct (j e) n) * β e = β e * α n)

/-- The glued homomorphism on a product of a kernel element and an element of the image. -/
private theorem liftOfKernelMap_inl_mul (n : N') (x : E) :
    T.liftOfKernelMap hj hi α β h hc (T.inl n * j x) = α n * β x :=
  congrArg Units.val ((liftOfKernelMapAux hj hi α.toHomUnits β.toHomUnits
    (MonoidHom.ext fun n ↦ Units.ext (DFunLike.congr_fun h n))
    (fun e n ↦ Units.ext (hc e n))).property n x)

/-- On the kernel the glued homomorphism is the given one. -/
@[simp]
theorem liftOfKernelMap_inl (n : N') : T.liftOfKernelMap hj hi α β h hc (T.inl n) = α n := by
  simpa using liftOfKernelMap_inl_mul T hj hi α β h hc n 1

/-- On the image of `j` the glued homomorphism is the given one. -/
@[simp]
theorem liftOfKernelMap_apply (x : E) : T.liftOfKernelMap hj hi α β h hc (j x) = β x := by
  simpa using liftOfKernelMap_inl_mul T hj hi α β h hc 1 x

end GroupExtension
