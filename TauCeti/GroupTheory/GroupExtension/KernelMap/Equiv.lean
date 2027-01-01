/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.Basic
import TauCeti.GroupTheory.GroupExtension.KernelMap.Range
import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.GroupTheory.SemidirectProduct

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
  -- Both `T` and `U` receive a map from the semidirect product of `N` and the middle group of `S`.
  let p : N ⋊[T.conjAct.comp j] E →* E₁ := SemidirectProduct.lift T.inl j fun x ↦ by
    ext n
    simp [inl_conjAct_comm]
  let q : N ⋊[T.conjAct.comp j] E →* E₂ := SemidirectProduct.lift U.inl k fun x ↦ by
    ext n
    simp [hconj, inl_conjAct_comm]
  have hp : Function.Surjective p := fun t ↦ by
    obtain ⟨_, ⟨n, rfl⟩, _, ⟨x, rfl⟩, rfl⟩ :=
      (T.range_inl_mul_range_eq_univ j hsurj).symm ▸ Set.mem_univ t
    exact ⟨.inl n * .inr x, by simp [p]⟩
  have hpq : p.ker ≤ q.ker := by
    rintro ⟨n, x⟩ hnx
    rw [SemidirectProduct.mk_eq_inl_mul_inr] at hnx ⊢
    have h : T.inl n * j x = 1 := by simpa [p] using hnx
    have hx : S.rightHom x = 1 := by simpa [hj'] using congr(T.rightHom $h)
    obtain ⟨m, rfl⟩ : x ∈ S.inl.range := S.range_inl_eq_ker_rightHom ▸ hx
    have hn : n * f m = 1 := T.inl_injective <| by simpa [hjf'] using h
    simpa [q, hkf'] using congr(U.inl $hn)
  -- The first map is surjective, so the second one descends to `T`.
  let F : E₁ →* E₂ := p.liftOfSurjective hp ⟨q, hpq⟩
  have hF (a : N) (y : E) : F (T.inl a * j y) = U.inl a * k y := by
    simpa [p, q] using p.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hp)
      ⟨q, hpq⟩ (.inl a * .inr y)
  have hFinl : F.comp T.inl = U.inl := by
    ext a
    simpa using hF a 1
  have hFright : U.rightHom.comp F = T.rightHom := by
    ext t
    obtain ⟨_, ⟨n, rfl⟩, _, ⟨x, rfl⟩, rfl⟩ :=
      (T.range_inl_mul_range_eq_univ j hsurj).symm ▸ Set.mem_univ t
    rw [MonoidHom.comp_apply, hF]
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
