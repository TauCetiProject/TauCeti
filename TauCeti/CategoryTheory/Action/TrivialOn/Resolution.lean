/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Action.TrivialOn.Extension
import TauCeti.Algebra.Ring.SquareZero

/-!
# Trivial actions and resolutions

Let `C` be a triangulated category and let `M` be an object of `C` with an action of `G`. A
resolution of `M` is a sequence of distinguished triangles
`M (n + 1) ⟶ X n ⟶ M n ⟶ (M (n + 1))⟦1⟧` with `M 0 = M`, with equivariant morphisms. Suppose that
`g` acts trivially on all `X n`. Then the endomorphism `ρ g - 1` of `M n` vanishes on `X n`, and so
it factors through the connecting morphism. By induction the `n`-th power of the endomorphism
`ρ g - 1` of `M` factors through `(M n)⟦n⟧`. If there are no nonzero morphisms from `M` to
`(M n)⟦n⟧` for some `n`, then `g` acts on `M` by a unipotent automorphism. If moreover it has a
finite order which is invertible in the endomorphisms of `M`, then `g` acts trivially on `M`.

The condition on the morphisms to `(M n)⟦n⟧` replaces the convergence of the resolution. It holds
for example if the `M n` are bounded above, uniformly in `n`, for a t-structure, and `M` has no
nonzero morphisms to sufficiently negative objects. The resolution can be infinite.

The condition cannot be omitted. Let `k` be a field of odd characteristic `ℓ`, let
`Q = ℤ/ℓ × ℤ/2`, and let `C` be the stable category of the `k`-linear representations of `Q`. The
endomorphisms of a representation given by the elements of the central subgroup `ℤ/2` make it an
object of `C` with an action of `ℤ/2`. All terms of a free resolution of the sign character of
`ℤ/2` are zero in `C`, but `ℤ/2` acts on the sign character by `-1 ≠ 1`.

## Main results

* `Action.exists_ρ_sub_one_pow_eq_comp`: the factorization of the powers of `ρ g - 1`.
* `Action.trivialOnSet_of_resolution`: a set which acts trivially on the terms of a resolution acts
  trivially on the resolved object, under the above conditions.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Section IX.5](https://arxiv.org/abs/2102.13459)
-/

public section

open CategoryTheory Limits Pretriangulated TauCeti

namespace Action

variable {C : Type*} [Category* C] {G : Type*} [Monoid G] {S : Set G} [Preadditive C]

/-- An equivariant morphism to a value of an additive functor `F` intertwines the powers of
`ρ g - 1` on the source with the images of these powers under `F`. -/
theorem hom_comp_map_ρ_sub_one_pow {D : Type*} [Category* D] [Preadditive D] (F : D ⥤ C)
    [F.Additive] {M : Action C G} {N : Action D G} (f : M ⟶ (F.mapAction G).obj N) (g : G) (n : ℕ) :
    f.hom ≫ F.map ((N.ρ g - 1) ^ n).asHom = ((M.ρ g - 1) ^ n).asHom ≫ f.hom := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : f.hom ≫ F.map (N.ρ g - 1).asHom = (M.ρ g - 1).asHom ≫ f.hom := by
      simpa [Preadditive.comp_sub, Preadditive.sub_comp, Functor.mapAction_obj_ρ_apply_asHom,
        sub_left_inj] using (f.comm g).symm
    rw [pow_succ, pow_succ, End.mul_asHom, End.mul_asHom, F.map_comp, reassoc_of% h, ih,
      Category.assoc]

variable [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]

/-- Let `δ n : M n ⟶ (M (n + 1))⟦1⟧` be a sequence of equivariant morphisms, such that the
endomorphism `ρ g - 1` of `M n` factors through `δ n`. Then the `n`-th power of the endomorphism
`ρ g - 1` of `M 0` factors through `(M n)⟦n⟧`. The factors need not be equivariant. -/
theorem exists_ρ_sub_one_pow_eq_comp {g : G} {M : ℕ → Action C G}
    (δ : ∀ n, M n ⟶ ((shiftFunctor C (1 : ℤ)).mapAction G).obj (M (n + 1)))
    (h : ∀ n, ∃ a, ((M n).ρ g - 1).asHom = (δ n).hom ≫ a) (n : ℕ) :
    ∃ (b : (M 0).V ⟶ (M n).V⟦(n : ℤ)⟧) (c : (M n).V⟦(n : ℤ)⟧ ⟶ (M 0).V),
      (((M 0).ρ g - 1) ^ n).asHom = b ≫ c := by
  induction n generalizing M with
  | zero => exact ⟨(shiftFunctorZero C ℤ).inv.app _, (shiftFunctorZero C ℤ).hom.app _, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := h 0
    obtain ⟨b, c, hbc⟩ := ih (fun n ↦ δ (n + 1)) (fun n ↦ h (n + 1))
    let e : (M (n + 1)).V⟦((n + 1 : ℕ) : ℤ)⟧ ≅ (M (n + 1)).V⟦(n : ℤ)⟧⟦(1 : ℤ)⟧ :=
      (shiftFunctorAdd' C (n : ℤ) 1 _ (by simp)).app _
    refine ⟨(δ 0).hom ≫ b⟦(1 : ℤ)⟧' ≫ e.inv, e.hom ≫ c⟦(1 : ℤ)⟧' ≫ a, ?_⟩
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Functor.map_comp_assoc, ← hbc, pow_succ', End.mul_asHom, ha,
      reassoc_of% hom_comp_map_ρ_sub_one_pow _ (δ 0) g n]

variable [HasZeroObject C] [Pretriangulated C]

/-- **Triviality from a resolution.** Let `M (n + 1) ⟶ X n ⟶ M n ⟶ (M (n + 1))⟦1⟧` be distinguished
triangles, in which the second and the third morphism are equivariant. For example, `X` can be the
values of an exact functor on a resolution of an object, and `M (n + 1)` its values on the
successive kernels. Suppose that

* `S` acts trivially on all `X n`,
* each element of `S` acts on `M 0` with a finite order dividing an integer which is invertible in
  the endomorphisms, and
* for some `n` there are no nonzero morphisms from `M 0` to `(M n)⟦n⟧`.

Then `S` acts trivially on `M 0`. No condition on the actions on the other `M n` is needed. -/
theorem trivialOnSet_of_resolution {M X : ℕ → Action C G} {i : ∀ n, (M (n + 1)).V ⟶ (X n).V}
    (q : ∀ n, X n ⟶ M n) (δ : ∀ n, M n ⟶ ((shiftFunctor C (1 : ℤ)).mapAction G).obj (M (n + 1)))
    (hT : ∀ n, Triangle.mk (i n) (q n).hom (δ n).hom ∈ distTriang C)
    (hX : ∀ n, trivialOnSet C S (X n))
    (hfin : ∀ g ∈ S, ∃ n : ℕ, IsUnit (n : End (M 0).V) ∧ (M 0).ρ g ^ n = 1)
    (hM : ∃ n : ℕ, ∀ f : (M 0).V ⟶ (M n).V⟦(n : ℤ)⟧, f = 0) : trivialOnSet C S (M 0) :=
  trivialOnSet_iff.mpr fun g hg ↦ by
    obtain ⟨n, hn, hpow⟩ := hfin g hg
    obtain ⟨m, hm⟩ := hM
    have hu (n : ℕ) : ∃ a, ((M n).ρ g - 1).asHom = (δ n).hom ≫ a := by
      refine Triangle.yoneda_exact₃ _ (hT n) _ ?_
      rw [Triangle.mk_mor₂]
      simp [Preadditive.comp_sub, ← (q n).comm, trivialOnSet_iff.mp (hX n) g hg]
    obtain ⟨b, c, h⟩ := exists_ρ_sub_one_pow_eq_comp δ hu m
    refine sub_eq_zero.mp <| eq_zero_of_one_add_pow_eq_one_of_isNilpotent ⟨m, ?_⟩ hn
      (by rwa [add_sub_cancel])
    ext
    rw [h, hm b, zero_comp, End.zero_asHom]
end Action
