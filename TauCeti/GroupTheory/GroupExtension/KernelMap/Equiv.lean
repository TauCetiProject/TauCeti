/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.Basic
import TauCeti.GroupTheory.GroupExtension.KernelMap.Range
import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.Tactic.Group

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
  have hjf' (m : M) : T.inl (f m) = j (S.inl m) := DFunLike.congr_fun hjf m
  have hkf' (m : M) : U.inl (f m) = k (S.inl m) := DFunLike.congr_fun hkf m
  have hsurj : Function.Surjective (T.rightHom.comp j) := hj ▸ S.rightHom_surjective
  -- Every element of `T` is `inl n * j x`; its image has to be `inl n * k x`.
  have hex (t : E₁) : ∃ (n : N) (x : E), t = T.inl n * j x := by
    obtain ⟨x, hx⟩ := S.rightHom_surjective (T.rightHom t)
    obtain ⟨n, hn⟩ := T.exists_eq_inl_mul_of_rightHom_eq ((hj' x).trans hx).symm
    exact ⟨n, x, hn⟩
  -- The image does not depend on the choice of `n` and `x`.
  have hwell {n n' : N} {x x' : E} (h : T.inl n * j x = T.inl n' * j x') :
      U.inl n * k x = U.inl n' * k x' := by
    have hx : S.rightHom x = S.rightHom x' := by simpa [hj'] using congr(T.rightHom $h)
    obtain ⟨m, rfl⟩ := S.exists_eq_inl_mul_of_rightHom_eq hx
    have hn : n * f m = n' := T.inl_injective <| mul_right_cancel (b := j x') <| by
      simpa [hjf', mul_assoc] using h
    simp [← hn, hkf', mul_assoc]
  choose n x hnx using hex
  let F : E₁ →* E₂ := MonoidHom.mk' (fun t ↦ U.inl (n t) * k (x t)) fun s t ↦ by
    have h : T.inl (n (s * t)) * j (x (s * t)) =
        T.inl (n s * T.conjAct (j (x s)) (n t)) * j (x s * x t) := by
      rw [← hnx, map_mul, inl_conjAct_comm, map_mul]
      nth_rw 1 [hnx s, hnx t]
      group
    rw [hwell h, map_mul, hconj, inl_conjAct_comm, map_mul]
    group
  have hF (a : N) (y : E) : F (T.inl a * j y) = U.inl a * k y := hwell (hnx _).symm
  have hFinl : F.comp T.inl = U.inl := by
    ext a
    simpa using hF a 1
  have hFright : U.rightHom.comp F = T.rightHom := by
    ext t
    rw [hnx t, MonoidHom.comp_apply, hF]
    simp [hj', hk']
  -- `Equiv.ofMonoidHom` has no evaluation lemma; its underlying function is `F` by definition.
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : T.Equiv U, ∀ t, e₀ t = F t :=
    ⟨Equiv.ofMonoidHom F hFinl hFright, fun _ ↦ rfl⟩
  have he₀j (y : E) : e₀ (j y) = k y := by simpa [he₀] using hF 1 y
  refine ⟨e₀, he₀j, fun e he ↦ DFunLike.ext _ _ <| DFunLike.congr_fun (F := E₁ →* E₂)
    (f := e) (g := e₀) <| T.hom_ext_of_surjective_comp j hsurj ?_ ?_⟩
  · ext a
    simp
  · ext y
    simp [he, he₀j]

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
