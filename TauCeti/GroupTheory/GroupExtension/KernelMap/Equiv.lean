/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.Basic
import TauCeti.GroupTheory.GroupExtension.KernelMap.Lift
import TauCeti.GroupTheory.GroupExtension.KernelMap.Range
import Mathlib.GroupTheory.GroupExtension.Basic

/-!
# Uniqueness of the pushout of a group extension

Let `S` be an extension of `G` by `M`, and let `T` and `U` be extensions of `G` by `N`. Suppose
that homomorphisms `j` from `S` to `T` and `k` from `S` to `U` over the identity of `G` restrict to
the same map `f : M →* N` of kernels, and that conjugation by `j x` and by `k x` agree on `N`.
Then exactly one equivalence of extensions from `T` to `U` takes `j` to `k`. Thus the pushout of
`S` along `f`, together with the map from `S`, is unique up to unique isomorphism. The kernels
need not be abelian, and no cohomology group has to vanish.

## Main results

* `GroupExtension.existsUnique_equiv_of_comp_inl_eq`: the unique equivalence under `S`.
* `GroupExtension.InducesAction.existsUnique_equiv_of_comp_inl_eq`: the case in which `T` and `U`
  induce the same given action of `G` on `N`.

## References

* R. Kottwitz, *B(G) for all local and global fields*, §2.8.
-/

public section

namespace GroupExtension

variable {G M N E E₁ E₂ : Type*} [Group G] [Group M] [Group N] [Group E] [Group E₁] [Group E₂]
  {S : GroupExtension M E G} {T : GroupExtension N E₁ G} {U : GroupExtension N E₂ G}

/-- **Uniqueness of the pushout extension.** Let `j` and `k` be homomorphisms from `S` to `T` and
to `U` over the identity of the quotient that restrict to the same map `f` of kernels. If
conjugation by `j x` and by `k x` agree on the kernel `N` for all `x`, then there is exactly one
equivalence of extensions `e` from `T` to `U` with `e (j x) = k x` for all `x`. -/
theorem existsUnique_equiv_of_comp_inl_eq {j : E →* E₁} {k : E →* E₂} {f : M →* N}
    (hj : T.rightHom.comp j = S.rightHom) (hk : U.rightHom.comp k = S.rightHom)
    (hjf : T.inl.comp f = j.comp S.inl) (hkf : U.inl.comp f = k.comp S.inl)
    (hconj : ∀ x n, T.conjAct (j x) n = U.conjAct (k x) n) :
    ∃! e : T.Equiv U, ∀ x, e (j x) = k x := by
  have hj' (x : E) : T.rightHom (j x) = S.rightHom x := DFunLike.congr_fun hj x
  have hk' (x : E) : U.rightHom (k x) = S.rightHom x := DFunLike.congr_fun hk x
  have hsurj : Function.Surjective (T.rightHom ∘ j) := by
    rw [← MonoidHom.coe_comp, hj]
    exact S.rightHom_surjective
  -- `T` is the push-out of `S` along `f`, so `U.inl` and `k` glue to a homomorphism on `T`.
  have hc (x : E) (n : N) : U.inl (T.conjAct (j x) n) * k x = k x * U.inl n := by
    rw [hconj, inl_conjAct_comm, inv_mul_cancel_right]
  let F : E₁ →* E₂ := T.liftOfKernelMap hj hjf.symm U.inl k hkf hc
  have hFinl : F.comp T.inl = U.inl := MonoidHom.ext fun _ ↦ liftOfKernelMap_inl ..
  have hFj (y : E) : F (j y) = k y := liftOfKernelMap_apply ..
  have hFright : U.rightHom.comp F = T.rightHom := by
    refine T.hom_ext_of_surjective_comp j hsurj ?_ fun y ↦ ?_
    · ext a
      simp [← MonoidHom.comp_apply F, hFinl]
    · simp [hFj, hj', hk']
  -- `Equiv.ofMonoidHom` has no evaluation lemma; its underlying function is `F` by definition.
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : T.Equiv U, ∀ t, e₀ t = F t :=
    ⟨Equiv.ofMonoidHom F hFinl hFright, fun _ ↦ rfl⟩
  have he₀j (y : E) : e₀ (j y) = k y := (he₀ _).trans (hFj y)
  refine ⟨e₀, he₀j, fun e he ↦ DFunLike.ext _ _ <| DFunLike.congr_fun (F := E₁ →* E₂)
    (f := e) (g := e₀) <| T.hom_ext_of_surjective_comp j hsurj ?_ fun y ↦ ?_⟩
  · ext a
    simp
  · simp [he, he₀j]

/-- **Uniqueness of the pushout extension for a given action.** Let `T` and `U` be extensions that
induce the given action of `G` on `N`. If homomorphisms `j` and `k` from `S` to `T` and to `U` over
the identity of the quotient restrict to the same map `f` of kernels, then there is exactly one
equivalence of extensions `e` from `T` to `U` with `e (j x) = k x` for all `x`. -/
theorem InducesAction.existsUnique_equiv_of_comp_inl_eq [MulDistribMulAction G N]
    (hT : T.InducesAction) (hU : U.InducesAction) {j : E →* E₁} {k : E →* E₂} {f : M →* N}
    (hj : T.rightHom.comp j = S.rightHom) (hk : U.rightHom.comp k = S.rightHom)
    (hjf : T.inl.comp f = j.comp S.inl) (hkf : U.inl.comp f = k.comp S.inl) :
    ∃! e : T.Equiv U, ∀ x, e (j x) = k x :=
  GroupExtension.existsUnique_equiv_of_comp_inl_eq hj hk hjf hkf fun x n ↦ by
    rw [T.inducesAction_iff.mp hT, U.inducesAction_iff.mp hU, ← MonoidHom.comp_apply, hj,
      ← MonoidHom.comp_apply, hk]

end GroupExtension
