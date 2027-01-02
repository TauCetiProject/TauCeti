/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import TauCeti.CategoryTheory.Action.TrivialOn.Basic
import TauCeti.CategoryTheory.Endomorphism.Power.Basic
import TauCeti.CategoryTheory.Preadditive.Endomorphism
import TauCeti.RingTheory.Nilpotent.GeomSum

/-!
# Trivial actions and resolutions

Let `C` be a triangulated category and let `M` be an object of `C` with an action of `G`. A
resolution of `M` is a sequence of distinguished triangles
`M (n + 1) ⟶ X n ⟶ M n ⟶ (M (n + 1))⟦1⟧` with `M 0 = M`, with equivariant morphisms. If `g` acts
trivially on `X j`, then the endomorphism `ρ g - 1` of `M j` vanishes on `X j`, and so it factors
through the connecting morphism. By induction, if `g` acts trivially on `X j` for all `j < n`, then
the `n`-th power of the endomorphism `ρ g - 1` of `M` factors through `(M n)⟦n⟧`. If moreover there
are no nonzero morphisms from `M` to `(M n)⟦n⟧`, then `g` acts on `M` by a unipotent automorphism.
If this automorphism also has a finite order which is invertible in the endomorphisms of `M`, then
`g` acts trivially on `M`. The terms `X j` with `j ≥ n` play no role.

The condition on the morphisms to `(M n)⟦n⟧` replaces the convergence of the resolution. If the
`M n` are bounded above, uniformly in `n`, for a t-structure, and `M` has no nonzero morphisms to
sufficiently negative objects, then the condition holds for all sufficiently large `n`. So `g` then
has to act trivially on the terms `X j` with `j < n` for one such `n`. The resolution can be
infinite.

The condition cannot be omitted. Let `k` be a field of odd characteristic `ℓ`, let
`Q = ℤ/ℓ × ℤ/2`, and let `C` be the stable category of the `k`-linear representations of `Q`. The
endomorphisms of a representation given by the elements of the central subgroup `ℤ/2` make it an
object of `C` with an action of `ℤ/2`. All terms of a free resolution of the sign character of
`ℤ/2` are zero in `C`, but `ℤ/2` acts on the sign character by `-1 ≠ 1`.

## Main results

* `Action.exists_ρ_sub_one_pow_eq_comp`: the factorization of the powers of `ρ g - 1`.
* `Action.trivialOnSet_of_resolution`: a set which acts trivially on the first `n` terms of a
  resolution acts trivially on the resolved object, under the above conditions.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Section IX.5](https://arxiv.org/abs/2102.13459)
-/

public section

open CategoryTheory Limits Pretriangulated TauCeti

namespace Action

variable {C : Type*} [Category* C] {G : Type*} [Monoid G] {S : Set G} [Preadditive C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]

/-- Let `δ j : M j ⟶ (M (j + 1))⟦1⟧` be a sequence of equivariant morphisms, such that for `j < n`
the endomorphism `ρ g - 1` of `M j` factors through `δ j`. Then the `n`-th power of the endomorphism
`ρ g - 1` of `M 0` factors through `(M n)⟦n⟧`. The factors need not be equivariant. -/
theorem exists_ρ_sub_one_pow_eq_comp {g : G} {M : ℕ → Action C G}
    (δ : ∀ n, M n ⟶ ((shiftFunctor C (1 : ℤ)).mapAction G).obj (M (n + 1)))
    (n : ℕ) (h : ∀ j < n, ∃ a, ((M j).ρ g - 1).asHom = (δ j).hom ≫ a) :
    ∃ (b : (M 0).V ⟶ (M n).V⟦(n : ℤ)⟧) (c : (M n).V⟦(n : ℤ)⟧ ⟶ (M 0).V),
      (((M 0).ρ g - 1) ^ n).asHom = b ≫ c := by
  induction n generalizing M with
  | zero => exact ⟨(shiftFunctorZero C ℤ).inv.app _, (shiftFunctorZero C ℤ).hom.app _, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := h 0 n.succ_pos
    obtain ⟨b, c, hbc⟩ := ih (fun j ↦ δ (j + 1)) fun j hj ↦ h (j + 1) (Nat.succ_lt_succ hj)
    -- The equivariant morphism `δ 0` intertwines `ρ g - 1`, and so it intertwines the powers.
    let F := (shiftFunctor C (1 : ℤ)).mapEndRingHom (M 1).V
    have hδ := End.pow_asHom_comm_of_comp_eq (F ((M 1).ρ g - 1)) ((M 0).ρ g - 1) (h := (δ 0).hom)
      (by simpa [F, Preadditive.comp_sub, Preadditive.sub_comp, Functor.mapAction_obj_ρ_apply_asHom,
        sub_left_inj] using ((δ 0).comm g).symm) n
    rw [← map_pow, Functor.mapEndRingHom_apply_asHom] at hδ
    let e : (M (n + 1)).V⟦((n + 1 : ℕ) : ℤ)⟧ ≅ (M (n + 1)).V⟦(n : ℤ)⟧⟦(1 : ℤ)⟧ :=
      (shiftFunctorAdd' C (n : ℤ) 1 _ (by simp)).app _
    refine ⟨(δ 0).hom ≫ b⟦(1 : ℤ)⟧' ≫ e.inv, e.hom ≫ c⟦(1 : ℤ)⟧' ≫ a, ?_⟩
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Functor.map_comp_assoc, ← hbc, pow_succ', End.mul_asHom, ha, reassoc_of% hδ]

variable [HasZeroObject C] [Pretriangulated C]

/-- **Triviality from a resolution.** Let `M (j + 1) ⟶ X j ⟶ M j ⟶ (M (j + 1))⟦1⟧`, for `j < n`, be
distinguished triangles, in which the second and the third morphism are equivariant. For example,
`X` can be the values of an exact functor on a resolution of an object, and `M (j + 1)` its values
on the successive kernels. Suppose that

* `S` acts trivially on `X j` for all `j < n`,
* each element of `S` acts on `M 0` with a finite order dividing an integer which is invertible in
  the endomorphisms, and
* there are no nonzero morphisms from `M 0` to `(M n)⟦n⟧`.

Then `S` acts trivially on `M 0`. No condition on the actions on the other `M j` is needed. -/
theorem trivialOnSet_of_resolution {M X : ℕ → Action C G} {i : ∀ n, (M (n + 1)).V ⟶ (X n).V}
    (q : ∀ n, X n ⟶ M n) (δ : ∀ n, M n ⟶ ((shiftFunctor C (1 : ℤ)).mapAction G).obj (M (n + 1)))
    (n : ℕ) (hT : ∀ j < n, Triangle.mk (i j) (q j).hom (δ j).hom ∈ distTriang C)
    (hX : ∀ j < n, trivialOnSet C S (X j))
    (hfin : ∀ g ∈ S, ∃ n : ℕ, IsUnit (n : End (M 0).V) ∧ (M 0).ρ g ^ n = 1)
    (hM : ∀ f : (M 0).V ⟶ (M n).V⟦(n : ℤ)⟧, f = 0) : trivialOnSet C S (M 0) :=
  trivialOnSet_iff.mpr fun g hg ↦ by
    obtain ⟨m, hm, hpow⟩ := hfin g hg
    have hu (j : ℕ) (hj : j < n) : ∃ a, ((M j).ρ g - 1).asHom = (δ j).hom ≫ a := by
      refine Triangle.yoneda_exact₃ _ (hT j hj) _ ?_
      rw [Triangle.mk_mor₂]
      simp [Preadditive.comp_sub, ← (q j).comm, trivialOnSet_iff.mp (hX j hj) g hg]
    obtain ⟨b, c, h⟩ := exists_ρ_sub_one_pow_eq_comp δ n hu
    refine IsNilpotent.eq_one_of_pow_eq_one ⟨n, ?_⟩ hm hpow
    ext
    rw [h, hM b, zero_comp, End.zero_asHom]

end Action
