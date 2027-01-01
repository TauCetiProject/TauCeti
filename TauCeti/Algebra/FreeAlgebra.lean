/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Data.Finsupp.SMul

/-!
# Left induction on words in the free algebra

Every element of `FreeAlgebra R X` is a linear combination of words, and every word is built from
`1` by multiplying on the left by generators. Hence a property of elements that holds at `1` and
is preserved by scalar multiplication, addition and left multiplication by a generator holds
everywhere (`FreeAlgebra.induction_ι_mul`). Compared with Mathlib's `FreeAlgebra.induction`, the
multiplication step only has to handle a generator on the left. This is the form needed for
statements about an operator defined by its action on a generator times an arbitrary element, such
as a bilinear form `B` determined by `B (ι x * y) z = B y (D z)` for some operator `D`.

Consequently every element is its constant term plus a combination `∑ x, ι x * g x` of the
generators with coefficients on the right (`FreeAlgebra.exists_eq_algebraMap_add_sum_ι_mul`).

This file also records that the constant term `FreeAlgebra.algebraMapInv` vanishes on generators
and is unchanged by relabelling the generators, and that an algebra map composed with
`FreeAlgebra.lift R f` is the lift of the composite (`FreeAlgebra.comp_lift`,
`FreeAlgebra.hom_map_lift`), as for free monoids: evaluating a noncommutative polynomial and then
applying an algebra map is evaluating it at the images. Hence a relation that holds after an
injective algebra map holds after every algebra map
(`FreeAlgebra.lift_comp_eq_zero_of_injective`). The values of `FreeAlgebra.lift R f` at a
pairwise commuting family `f` commute (`FreeAlgebra.commute_lift_apply`), and a linear map
intertwining two families of endomorphisms intertwines the actions of the free algebra
(`FreeAlgebra.map_lift_apply`).

## References

`FreeAlgebra.exists_eq_algebraMap_add_sum_ι_mul` generalizes a lemma of
`EnumerativeCombinatorics/Permutation/CDIndex/BetaDescent.lean` in
[AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache 2.0, by Colin Defant).
-/

public section

namespace FreeAlgebra

variable {R X : Type*} [CommSemiring R]

/-- An induction principle for the free algebra by left multiplication with generators: a property
holding at `1` and preserved by scalar multiplication, addition and left multiplication by any
`ι R x` holds for every element. -/
@[elab_as_elim]
theorem induction_ι_mul {motive : FreeAlgebra R X → Prop} (one : motive 1)
    (smul : ∀ (r : R) a, motive a → motive (r • a))
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (ι_mul : ∀ x a, motive a → motive (ι R x * a)) (a : FreeAlgebra R X) : motive a := by
  -- Every element `a` maps elements satisfying the property, by left multiplication, to elements
  -- satisfying it; apply this to `1`.
  suffices h : ∀ b, motive b → motive (a * b) by simpa using h 1 one
  induction a using FreeAlgebra.induction with
  | grade0 r => exact fun b hb => by simpa [Algebra.smul_def] using smul r b hb
  | grade1 x => exact ι_mul x
  | mul a a' ha ha' => exact fun b hb => by simpa [mul_assoc] using ha _ (ha' b hb)
  | add a a' ha ha' => exact fun b hb => by simpa [add_mul] using add _ _ (ha b hb) (ha' b hb)

/-- The constant term of a generator is zero. -/
@[simp]
theorem algebraMapInv_ι (x : X) : algebraMapInv (ι R x) = 0 :=
  lift_ι_apply _ _

/-- Relabelling the generators along a map `f : X → Y` does not change the constant term. -/
@[simp]
theorem algebraMapInv_lift_ι_comp {Y : Type*} (f : X → Y) (x : FreeAlgebra R X) :
    algebraMapInv (lift R (ι R ∘ f) x) = algebraMapInv x :=
  DFunLike.congr_fun (show algebraMapInv.comp (lift R (ι R ∘ f)) = algebraMapInv by ext; simp) x

/-- Every element of a free algebra is its constant term plus a combination of the generators with
coefficients on the right. -/
theorem exists_eq_algebraMap_add_sum_ι_mul (f : FreeAlgebra R X) :
    ∃ g : X →₀ FreeAlgebra R X,
      f = algebraMap R (FreeAlgebra R X) (algebraMapInv f) + g.sum fun x a => ι R x * a := by
  induction f using induction_ι_mul with
  | one => exact ⟨0, by simp⟩
  | smul r a ha =>
    obtain ⟨g, hg⟩ := ha
    refine ⟨r • g, ?_⟩
    conv_lhs => rw [hg]
    rw [Finsupp.sum_smul_index' (by simp), smul_add, Finsupp.smul_sum]
    simp only [mul_smul_comm, map_smul, smul_eq_mul, map_mul, Algebra.smul_def r (algebraMap _ _ _)]
  | add a b ha hb =>
    obtain ⟨g, hg⟩ := ha
    obtain ⟨h, hh⟩ := hb
    refine ⟨g + h, ?_⟩
    conv_lhs => rw [hg, hh]
    rw [Finsupp.sum_add_index' (by simp) (by simp [mul_add]), map_add, map_add, add_add_add_comm]
  | ι_mul x a _ => exact ⟨Finsupp.single x a, by simp⟩

variable {A B : Type*} [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]

/-- An algebra map composed with the lift of `f` is the lift of the composite. -/
theorem comp_lift (g : A →ₐ[R] B) (f : X → A) : g.comp (lift R f) = lift R (g ∘ f) := by
  ext
  simp

/-- Applying an algebra map to the evaluation of `x` at `f` is evaluating `x` at the composite. -/
theorem hom_map_lift (g : A →ₐ[R] B) (f : X → A) (x : FreeAlgebra R X) :
    g (lift R f x) = lift R (g ∘ f) x :=
  DFunLike.congr_fun (comp_lift g f) x

/-- A linear map that intertwines two families of endomorphisms intertwines the actions of the free
algebra that they define. -/
theorem map_lift_apply {M N : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    {f : X → Module.End R M} {g : X → Module.End R N} {T : M →ₗ[R] N}
    (h : ∀ x m, T (f x m) = g x (T m)) (a : FreeAlgebra R X) (m : M) :
    T (lift R f a m) = lift R g a (T m) := by
  induction a using FreeAlgebra.induction generalizing m with
  | grade0 r => simp
  | grade1 x => simpa using h x m
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- The values of `FreeAlgebra.lift R f` commute when the `f x` commute pairwise. -/
theorem commute_lift_apply {f : X → A} (hf : ∀ x y, Commute (f x) (f y)) (a b : FreeAlgebra R X) :
    Commute (lift R f a) (lift R f b) := by
  have hmem (c : FreeAlgebra R X) : lift R f c ∈ Algebra.adjoin R (Set.range f) := by
    rw [Algebra.adjoin_range_eq_range_freeAlgebra_lift]
    exact ⟨c, rfl⟩
  refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute (hmem b) ?_
  rintro _ ⟨y, rfl⟩
  exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (hmem a)
    (by rintro _ ⟨x, rfl⟩; exact hf y x)).symm

/-- A relation between elements `u i` of an algebra `S`, checked after an injective algebra map
`j : S → A`, holds after every algebra map `g : S → B`. For a subalgebra `S` of `A` let `j` be
`S.val`: then the relation is checked in `A`. -/
theorem lift_comp_eq_zero_of_injective {S : Type*} [Semiring S] [Algebra R S] {j : S →ₐ[R] A}
    (hj : Function.Injective j) (g : S →ₐ[R] B) {u : X → S} {x : FreeAlgebra R X}
    (h : lift R (j ∘ u) x = 0) : lift R (g ∘ u) x = 0 := by
  have hu : lift R u x = 0 := hj (by rw [hom_map_lift, h, map_zero])
  rw [← hom_map_lift, hu, map_zero]

end FreeAlgebra
