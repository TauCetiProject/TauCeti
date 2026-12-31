/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Hom.TwistedNorm.Cyclic.Shapiro
public import TauCeti.GroupTheory.GroupAction.Coinduced
public import TauCeti.GroupTheory.SemidirectProduct.InlConjClasses
import TauCeti.GroupTheory.SemidirectProduct

/-!
# Twisted conjugacy classes of a coinduced group

Let `H` be a subgroup of a group `W` that acts on a group `A` through `α : H →* MulAut A`, and let
`C = MonoidHom.coindSubgroup α` be the coinduced group, the maps `b : W → A` with
`b (h * x) = α h (b x)`, on which `W` acts by right translation. Let `w ∈ W` and `m : ℕ` be such
that every right coset `H x` contains exactly one of the elements `1, w, …, w ^ (m - 1)`. Then
`w ^ m ∈ H` (`Subgroup.pow_mem_of_forall_existsUnique_mul_inv_pow_mem`), and an element `b` of `C`
is determined by its values `b (w ^ i)` for `i < m`, which can be prescribed
(`MonoidHom.bijective_coindSubgroup_apply_pow`).

So `C`, with the automorphism `F` by which `w` acts, is coinduced from `A`, with the automorphism
`τ = α (w ^ m)`, along evaluation at `1`, and Shapiro's lemma for twisted conjugacy
(`MonoidHom.TwistedConjClasses.normEquiv`) applies. The norm
`b ↦ b 1 * b w * ⋯ * b (w ^ (m - 1))` is a bijection from the `F`-twisted conjugacy classes of `C`
to the `τ`-twisted conjugacy classes of `A`. In the semidirect products `C ⋊ W` and `A ⋊ H` this
says: `x ↦ ((x ^ m).left 1, w ^ m)` induces a bijection from the classes under conjugation by `C`
of the elements `(b, w)` to the classes under conjugation by `A` of the elements `(a, w ^ m)`.

This is the shape of the Satake parameters of a Weil restriction. Let `L / F` be an unramified
extension of nonarchimedean local fields of degree `m`, let `W` be the Weil group of `F` (or the
Galois group of a finite unramified extension containing `L`), let `H` be the subgroup that
fixes `L`, and let `w` be a Frobenius element. The dual group of `Res_{L / F} G` is the group `C`
coinduced from the dual group `A` of `G`. The classes of the elements `(t, w)`, among which lie the
Satake parameters of `Res_{L / F} G`, correspond by the `m`-th power to the classes of the elements
over the Frobenius element `w ^ m` of `L`, among which lie the Satake parameters of `G` over `L`.

## Main definitions

* `MonoidHom.coindTwistedConjClassesEquiv`: the bijection on twisted conjugacy classes.
* `MonoidHom.coindInlConjClassesEquiv`: the bijection on the classes of the semidirect products.

## Main results

* `MonoidHom.bijective_coindSubgroup_apply_pow`: the coinduced group in the coordinates
  `b ↦ (b (w ^ i))ᵢ`.
* `MonoidHom.coindEval_twistedNorm_coindAction`: the norm is `b 1 * b w * ⋯ * b (w ^ (m - 1))`.
* `MonoidHom.coe_coindInlConjClassesEquiv_mk`: the bijection is induced by the `m`-th power.

## References

* R. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §1.10.
* A. Borel, *Automorphic L-functions*, §§4–5, for the L-group of a Weil restriction.
-/

public section

open SemidirectProduct

variable {W A : Type*} [Group W] [Group A] {H : Subgroup W} {w : W} {m : ℕ}

namespace Subgroup

/-- If every right coset of `H` contains exactly one of the elements `w ^ i` with `i < m`, then
`w ^ m ∈ H`. -/
theorem pow_mem_of_forall_existsUnique_mul_inv_pow_mem
    (hw : ∀ x : W, ∃! i : Fin m, x * (w ^ (i : ℕ))⁻¹ ∈ H) : w ^ m ∈ H := by
  obtain ⟨i, hi, -⟩ := hw (w ^ m)
  have hm : 0 < m := i.pos
  -- The coset of `1` contains `w ^ 0` and, if `0 < i`, also `w ^ (m - i)`, which is excluded.
  have hwi : w ^ m * (w ^ (i : ℕ))⁻¹ = w ^ (m - i) := by
    rw [← pow_sub _ i.is_lt.le]
  rw [hwi] at hi
  by_cases h0 : (i : ℕ) = 0
  · simpa [h0] using hi
  · have h := (hw 1).unique (y₁ := ⟨0, hm⟩) (y₂ := ⟨m - i, by omega⟩) (by simp)
      (by simpa using inv_mem hi)
    simp only [Fin.ext_iff] at h
    omega

end Subgroup

namespace MonoidHom

variable (α : H →* MulAut A)

/-- The iterates of the action of `w` on the coinduced group are the actions of the powers
of `w`. -/
theorem iterate_coindAction_apply (w : W) (i : ℕ) (b : α.coindSubgroup) :
    (⇑(α.coindAction w))^[i] b = α.coindAction (w ^ i) b := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', ih, pow_succ', map_mul, MulAut.mul_apply]

variable {α}

/-- **The coinduced group in the coordinates given by the powers of `w`.** If every right coset
of `H` contains exactly one of the elements `w ^ i` with `i < m`, then an element `b` of the
coinduced group is determined by its values `b (w ^ i)`, and these values can be prescribed. -/
theorem bijective_coindSubgroup_apply_pow
    (hw : ∀ x : W, ∃! i : Fin m, x * (w ^ (i : ℕ))⁻¹ ∈ H) :
    Function.Bijective fun (b : α.coindSubgroup) (i : Fin m) ↦ (b : W → A) (w ^ (i : ℕ)) := by
  choose j hj hj' using hw
  -- The value at `x` is determined by the value at the representative `w ^ j x` of `H x`.
  have hval (b : α.coindSubgroup) (x : W) :
      (b : W → A) x = α ⟨_, hj x⟩ ((b : W → A) (w ^ (j x : ℕ))) := by
    rw [← coindSubgroup_apply_mul, inv_mul_cancel_right]
  have hjpow (i : Fin m) : j (w ^ (i : ℕ)) = i := (hj' _ i (by simp)).symm
  refine ⟨fun b c hbc ↦ Subtype.ext (funext fun x ↦ ?_), fun p ↦ ?_⟩
  · rw [hval b, hval c]
    exact congrArg _ (congrFun hbc (j x))
  · have hjmul (h : H) (x : W) : j (h * x) = j x := by
      refine (hj' _ _ ?_).symm
      simpa only [mul_assoc] using H.mul_mem h.property (hj x)
    refine ⟨⟨fun x ↦ α ⟨_, hj x⟩ (p (j x)), mem_coindSubgroup.2 fun h x ↦ ?_⟩,
      funext fun i ↦ ?_⟩
    · rw [← MulAut.mul_apply, ← map_mul]
      exact congrArg₂ (fun (u : H) a ↦ α u a)
        (Subtype.ext (by simp only [Subgroup.coe_mul, hjmul, mul_assoc]))
        (congrArg p (hjmul h x))
    · beta_reduce
      exact (congrArg₂ (fun (u : H) a ↦ α u a) (Subtype.ext (a2 := (1 : H)) (by simp [hjpow]))
        (congrArg p (hjpow i))).trans (by simp)

/-- Evaluation at `1` intertwines the action of `w ^ m` on the coinduced group with the action of
`w ^ m` on `A`, if `w ^ m ∈ H`. -/
theorem coindEval_iterate_coindAction (hm : w ^ m ∈ H) (b : α.coindSubgroup) :
    α.coindEval ((⇑(α.coindAction w : α.coindSubgroup →* α.coindSubgroup))^[m] b) =
      (α ⟨w ^ m, hm⟩ : A →* A) (α.coindEval b) := by
  rw [MonoidHom.coe_ofClass, iterate_coindAction_apply, coindEval_apply, coindAction_apply_coe,
    one_mul, coindEval_apply, MonoidHom.coe_ofClass, ← coindSubgroup_apply_coe]

/-- The norm of `b` for the action of `w`, evaluated at `1`, is
`b 1 * b w * ⋯ * b (w ^ (m - 1))`. -/
theorem coindEval_twistedNorm_coindAction (n : ℕ) (b : α.coindSubgroup) :
    α.coindEval ((α.coindAction w : α.coindSubgroup →* α.coindSubgroup).twistedNorm n b) =
      ((List.range n).map fun i ↦ (b : W → A) (w ^ i)).prod := by
  rw [twistedNorm_eq_list_prod_iterate, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  simp [-map_pow, iterate_coindAction_apply]

variable (hw : ∀ x : W, ∃! i : Fin m, x * (w ^ (i : ℕ))⁻¹ ∈ H)

include hw in
/-- The coordinates `b ↦ (b (w ^ i))ᵢ`, written as the evaluations at `1` of the iterates of the
action of `w`, are bijective. -/
private theorem bijective_coindEval_iterate_coindAction :
    Function.Bijective fun (b : α.coindSubgroup) (i : Fin m) ↦
      α.coindEval ((⇑(α.coindAction w : α.coindSubgroup →* α.coindSubgroup))^[i] b) := by
  simpa [-map_pow, iterate_coindAction_apply] using bijective_coindSubgroup_apply_pow (α := α) hw

/-- **Shapiro's lemma for twisted conjugacy in a coinduced group.** If every right coset of `H`
contains exactly one of the elements `w ^ i` with `i < m`, then the norm
`b ↦ b 1 * b w * ⋯ * b (w ^ (m - 1))` induces a bijection from the twisted conjugacy classes of the
action of `w` on the coinduced group to the twisted conjugacy classes of the action of `w ^ m`
on `A`. -/
noncomputable def coindTwistedConjClassesEquiv :
    (α.coindAction w : α.coindSubgroup →* α.coindSubgroup).TwistedConjClasses ≃
      (α ⟨w ^ m, H.pow_mem_of_forall_existsUnique_mul_inv_pow_mem hw⟩ :
        A →* A).TwistedConjClasses :=
  TwistedConjClasses.normEquiv (Fin.pos (hw 1).exists.choose).ne'
    (coindEval_iterate_coindAction (H.pow_mem_of_forall_existsUnique_mul_inv_pow_mem hw))
    (bijective_coindEval_iterate_coindAction hw)

/-- The bijection `MonoidHom.coindTwistedConjClassesEquiv` sends the class of `b` to the class of
`b 1 * b w * ⋯ * b (w ^ (m - 1))`. -/
theorem coindTwistedConjClassesEquiv_mk (b : α.coindSubgroup) :
    coindTwistedConjClassesEquiv hw (TwistedConjClasses.mk _ b) =
      TwistedConjClasses.mk _ ((List.range m).map fun i ↦ (b : W → A) (w ^ i)).prod := by
  rw [coindTwistedConjClassesEquiv, TwistedConjClasses.normEquiv_apply,
    TwistedConjClasses.norm_mk, coindEval_twistedNorm_coindAction]

/-- **The `m`-th power on classes of semidirect products.** If every right coset of `H` contains
exactly one of the elements `w ^ i` with `i < m`, then the classes under conjugation by the
coinduced group `C` of the elements of `C ⋊ W` over `w` correspond to the classes under
conjugation by `A` of the elements of `A ⋊ H` over `w ^ m`. The class of `x` goes to the class of
`((x ^ m).left 1, w ^ m)` (`MonoidHom.coe_coindInlConjClassesEquiv_mk`). -/
noncomputable def coindInlConjClassesEquiv :
    {c : InlConjClasses α.coindAction // c.right = w} ≃
      {c : InlConjClasses α //
        c.right = ⟨w ^ m, H.pow_mem_of_forall_existsUnique_mul_inv_pow_mem hw⟩} :=
  (InlConjClasses.twistedConjClassesEquiv α.coindAction w).symm.trans <|
    (coindTwistedConjClassesEquiv hw).trans (InlConjClasses.twistedConjClassesEquiv α _)

/-- The bijection `MonoidHom.coindInlConjClassesEquiv` sends the class of `x` to the class of
`((x ^ m).left 1, w ^ m)`. -/
theorem coe_coindInlConjClassesEquiv_mk (x : α.coindSubgroup ⋊[α.coindAction] W)
    (hx : (InlConjClasses.mk x).right = w) :
    (coindInlConjClassesEquiv hw ⟨InlConjClasses.mk x, hx⟩ : InlConjClasses α) =
      InlConjClasses.mk ⟨((x ^ m).left : W → A) 1,
        ⟨w ^ m, H.pow_mem_of_forall_existsUnique_mul_inv_pow_mem hw⟩⟩ := by
  obtain rfl : x.right = w := (InlConjClasses.right_mk x).symm.trans hx
  rw [coindInlConjClassesEquiv, Equiv.trans_apply, Equiv.trans_apply,
    InlConjClasses.twistedConjClassesEquiv_symm_mk, coindTwistedConjClassesEquiv,
    TwistedConjClasses.normEquiv_apply, TwistedConjClasses.norm_mk,
    InlConjClasses.coe_twistedConjClassesEquiv_mk, pow_left, coindEval_apply,
    MulEquiv.toMonoidHom_eq_coe]

end MonoidHom
