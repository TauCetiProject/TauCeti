/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Ring
import Mathlib.Algebra.BigOperators.Fin

/-!
# Dependent products over finite sets in graded commutative monoids

For a graded monoid `A : ι → Type*`, Mathlib's `List.dProd` multiplies a list of homogeneous
elements `fA a : A (fι a)` in the given order, landing in degree `l.dProdIndex fι`. When the
multiplication is commutative (`GradedMonoid.GCommMonoid A`), the order no longer matters, and
the product can be taken over a finite set: `Finset.dProd s fι fA : A (∑ a ∈ s, fι a)`. This is
the form in which a product over an unordered finite index type is stated, for instance the cup
product of a family of cohomology classes indexed by the double cosets `V \ G / U`.

The degree `∑ a ∈ s, fι a` is not definitionally the degree of the product computed in the
commutative monoid `GradedMonoid A`, so `Finset.dProd` is defined through a cast. It is
characterized by `GradedMonoid.mk_finset_dProd`, which identifies it with the product
`∏ a ∈ s, GradedMonoid.mk (fι a) (fA a)` in `GradedMonoid A`, and `Finset.eq_dProd_iff` lets an
element of `A (∑ a ∈ s, fι a)` be recognized as the product by that equation, so the cast never has
to be unfolded.

For a graded monoid given by a family of subobjects `𝒜 : ι → S`, Mathlib's
`SetLike.list_prod_ofFn_mem_graded` places an ordered product of homogeneous elements in the piece
of the total degree. Its form for the first `n` entries of a natural-indexed family, with the
total degree written as a sum over `Finset.range n`, is `SetLike.list_prod_ofFn_val_mem_graded`.
Its form for a family indexed by a multiplicative monoid, closed under multiplication and with `1`
in degree `1`, is `SetLike.list_prod_ofFn_mem_of_mul_mem`.
For a family indexed by a multiplicative monoid and closed under multiplication, but without `1`
in degree `1`, an ordered product of homogeneous elements behind a homogeneous first factor is
homogeneous of the product of the degrees (`SetLike.mul_list_prod_ofFn_mem_of_mul_mem`).

## Main definitions

* `Finset.dProd`: the dependent product over a finite set of homogeneous elements of a graded
  commutative monoid.

## Main results

* `GradedMonoid.fst_prod`: the degree of a finite product is the sum of the degrees.
* `GradedMonoid.mk_finset_dProd`: the characteristic equation of `Finset.dProd`.
* `Finset.eq_dProd_iff`: an element is the dependent product exactly when it satisfies that
  equation.
* `Finset.map_dProd`: degree-preserving maps respecting the unit and the multiplication commute
  with dependent products.
* `DirectSum.of_finset_dProd`: in the direct sum, the dependent product is the ordinary product.
* `SetLike.list_prod_ofFn_val_mem_graded`: for a graded monoid given by a family of subobjects, the
  ordered product of the first `n` entries of a natural-indexed family of homogeneous elements is
  homogeneous of the total degree.
* `SetLike.list_prod_ofFn_mem_of_mul_mem`: for a family of subobjects indexed by a multiplicative
  monoid, closed under multiplication and with `1` in degree `1`, the ordered product of
  homogeneous elements is homogeneous of the ordered product of their degrees.
* `SetLike.mul_list_prod_ofFn_mem_of_mul_mem`: for a family of subobjects indexed by a
  multiplicative monoid and closed under multiplication, `b₀ * b₁ ⋯ bₙ` is homogeneous of the
  product of the degrees.
* `SetLike.pow_mul_mem_graded` raises degree `p` to `q ≥ p` by a power without assuming `1 ∈ A 0`.
* `SetLike.GradedMonoid.mul_sub_mul_mem`: in a decreasing graded monoid of additively closed
  subsets of a ring, congruences modulo the next step can be multiplied.
* `SetLike.GradedMonoid.comp`: a graded monoid pulled back along a homomorphism of the index monoids
  is a graded monoid.
-/

public section

variable {ι α : Type*} {A : ι → Type*}

section GCommMonoid

variable [AddCommMonoid ι] [GradedMonoid.GCommMonoid A]

/-- The degree of a finite product of homogeneous elements is the sum of their degrees. -/
@[simp]
theorem GradedMonoid.fst_prod (s : Finset α) (f : α → GradedMonoid A) :
    (∏ a ∈ s, f a).fst = ∑ a ∈ s, (f a).fst := by
  induction s using Finset.cons_induction <;> simp [*]

/-- The **dependent product** over a finite set `s` of homogeneous elements `fA a : A (fι a)` of a
graded commutative monoid, an element of degree `∑ a ∈ s, fι a`. This is the unordered counterpart
of `List.dProd`; it is characterized by `GradedMonoid.mk_finset_dProd`. -/
def Finset.dProd (s : Finset α) (fι : α → ι) (fA : ∀ a, A (fι a)) : A (∑ a ∈ s, fι a) :=
  cast (congrArg A (GradedMonoid.fst_prod s fun a ↦ GradedMonoid.mk (fι a) (fA a)))
    (∏ a ∈ s, GradedMonoid.mk (fι a) (fA a)).snd

/-- **The characteristic equation of `Finset.dProd`**: as an element of `GradedMonoid A`, the
dependent product is the product of the homogeneous factors. -/
theorem GradedMonoid.mk_finset_dProd (s : Finset α) (fι : α → ι) (fA : ∀ a, A (fι a)) :
    mk _ (s.dProd fι fA) = ∏ a ∈ s, mk (fι a) (fA a) :=
  -- the one place the cast in the definition is unfolded
  Sigma.ext (fst_prod s fun a ↦ mk (fι a) (fA a)).symm
    (by unfold Finset.dProd; exact cast_heq _ _)

namespace Finset

/-- An element of degree `∑ a ∈ s, fι a` is the dependent product exactly when, as an element of
`GradedMonoid A`, it is the product of the homogeneous factors. -/
theorem eq_dProd_iff {s : Finset α} {fι : α → ι} {fA : ∀ a, A (fι a)}
    {x : A (∑ a ∈ s, fι a)} :
    x = s.dProd fι fA ↔ GradedMonoid.mk _ x = ∏ a ∈ s, GradedMonoid.mk (fι a) (fA a) := by
  rw [← GradedMonoid.mk_finset_dProd]
  exact sigma_mk_injective.eq_iff.symm

/-- A degree-preserving map between graded commutative monoids that respects the unit and the
multiplication commutes with dependent products over finite sets. -/
theorem map_dProd {B : ι → Type*} [GradedMonoid.GCommMonoid B] (F : ∀ {i}, A i → B i)
    (hone : F GradedMonoid.GOne.one = GradedMonoid.GOne.one)
    (hmul : ∀ {i j} (a : A i) (b : A j),
      F (GradedMonoid.GMul.mul a b) = GradedMonoid.GMul.mul (F a) (F b))
    (s : Finset α) (fι : α → ι) (fA : ∀ a, A (fι a)) :
    F (s.dProd fι fA) = s.dProd fι fun a ↦ F (fA a) := by
  -- `F` applied in every degree is a monoid homomorphism of the total graded monoids
  let Φ : GradedMonoid A →* GradedMonoid B :=
    { toFun := fun x ↦ ⟨x.fst, F x.snd⟩
      map_one' := congrArg (GradedMonoid.mk 0) hone
      map_mul' := fun x y ↦ congrArg (GradedMonoid.mk _) (hmul x.snd y.snd) }
  rw [eq_dProd_iff]
  exact (congrArg Φ (GradedMonoid.mk_finset_dProd s fι fA)).trans (map_prod Φ _ s)

end Finset

end GCommMonoid

/-- In the direct sum of a graded commutative semiring, the dependent product over a finite set is
the ordinary product of the homogeneous components. -/
theorem DirectSum.of_finset_dProd [DecidableEq ι] [AddCommMonoid ι] [∀ i, AddCommMonoid (A i)]
    [GCommSemiring A] (s : Finset α) (fι : α → ι) (fA : ∀ a, A (fι a)) :
    of A _ (s.dProd fι fA) = ∏ a ∈ s, of A (fι a) (fA a) := by
  -- `of` read on the total graded monoid is a monoid homomorphism into the direct sum
  let Φ : GradedMonoid A →* DirectSum ι A :=
    { toFun := fun x ↦ of A x.fst x.snd
      map_one' := rfl
      map_mul' := fun x y ↦ (of_mul_of x.snd y.snd).symm }
  exact (congrArg Φ (GradedMonoid.mk_finset_dProd s fι fA)).trans (map_prod Φ _ s)

/-- The product of the first `n` entries of a natural-indexed family of homogeneous elements is
homogeneous of the sum of their degrees. -/
theorem SetLike.list_prod_ofFn_val_mem_graded {S M : Type*} [AddCommMonoid ι] [Monoid M]
    [SetLike S M] (𝒜 : ι → S) [SetLike.GradedMonoid 𝒜] {n : ℕ} (b : ℕ → M) (e : ℕ → ι)
    (hb : ∀ i < n, b i ∈ 𝒜 (e i)) :
    (List.ofFn fun j : Fin n ↦ b j).prod ∈ 𝒜 (∑ i ∈ Finset.range n, e i) := by
  have h := SetLike.list_prod_ofFn_mem_graded (fun j : Fin n ↦ e j) (fun j : Fin n ↦ b j)
    fun j ↦ hb j j.isLt
  rwa [List.sum_ofFn, Fin.sum_univ_eq_sum_range (fun i ↦ e i)] at h

/-- For a family of subobjects `𝒜` indexed by a multiplicative monoid, closed under multiplication
and with `1 ∈ 𝒜 1`, the ordered product of elements `bᵢ ∈ 𝒜 kᵢ` lies in `𝒜 (k₀ ⋯ kₙ₋₁)`. This is
`SetLike.list_prod_ofFn_mem_graded` for the grading of `M` by `Additive ι`. -/
theorem SetLike.list_prod_ofFn_mem_of_mul_mem {S M : Type*} [Monoid ι] [Monoid M] [SetLike S M]
    (𝒜 : ι → S) (hone : 1 ∈ 𝒜 1)
    (hmul : ∀ {i j : ι} {a b : M}, a ∈ 𝒜 i → b ∈ 𝒜 j → a * b ∈ 𝒜 (i * j)) {n : ℕ}
    {k : Fin n → ι} {b : Fin n → M} (hb : ∀ i, b i ∈ 𝒜 (k i)) :
    (List.ofFn b).prod ∈ 𝒜 (List.ofFn k).prod := by
  -- `𝒜` is a graded monoid for the additive form of `ι`.
  let _ : SetLike.GradedMonoid fun i : Additive ι ↦ 𝒜 i.toMul :=
    { one_mem := hone
      mul_mem := fun _ _ _ _ ha hb ↦ hmul ha hb }
  have h := SetLike.list_prod_ofFn_mem_graded (A := fun i : Additive ι ↦ 𝒜 i.toMul)
    (fun i ↦ Additive.ofMul (k i)) b hb
  simpa only [toMul_list_sum, List.map_ofFn, Function.comp_def, toMul_ofMul] using h

/-- For a family of subobjects `𝒜` indexed by a multiplicative monoid and closed under
multiplication, `b₀ * b₁ ⋯ bₙ` lies in `𝒜 (h * k₁ ⋯ kₙ)` for `b₀ ∈ 𝒜 h` and `bᵢ ∈ 𝒜 kᵢ`. Unlike
`SetLike.list_prod_ofFn_mem_of_mul_mem`, this does not need `1 ∈ 𝒜 1`. -/
theorem SetLike.mul_list_prod_ofFn_mem_of_mul_mem {S M : Type*} [Monoid ι] [Monoid M]
    [SetLike S M] (𝒜 : ι → S)
    (hmul : ∀ {i j : ι} {a b : M}, a ∈ 𝒜 i → b ∈ 𝒜 j → a * b ∈ 𝒜 (i * j)) {n : ℕ}
    {k : Fin n → ι} {b : Fin n → M} (hb : ∀ i, b i ∈ 𝒜 (k i)) {h : ι} {b₀ : M} (hb₀ : b₀ ∈ 𝒜 h) :
    b₀ * (List.ofFn b).prod ∈ 𝒜 (h * (List.ofFn k).prod) := by
  induction n generalizing h b₀ with
  | zero => simpa using hb₀
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons, ← mul_assoc]
    exact ih (fun i ↦ hb i.succ) (hmul hb₀ (hb 0))

/-- For `a` of degree one and `p ≤ q`, left multiplication by `a ^ (q - p)` takes degree `p`
to degree `q`. -/
theorem SetLike.pow_mul_mem_graded {R S : Type*} [Monoid R] [SetLike S R] {A : ℕ → S}
    [SetLike.GradedMul A] {p q : ℕ} {a x : R} (ha : a ∈ A 1) (h : p ≤ q) (hx : x ∈ A p) :
    a ^ (q - p) * x ∈ A q := by
  induction q, h using Nat.le_induction with
  | base => simpa using hx
  | succ q h ih =>
    rw [Nat.succ_sub h, pow_succ', mul_assoc]
    have hm := SetLike.mul_mem_graded ha ih
    rwa [add_comm 1 q] at hm

/-- An integer-indexed multiplicative family containing one in degree one is increasing. -/
theorem SetLike.GradedMonoid.monotone_of_one_mem_one {S M : Type*} [Monoid M]
    [SetLike S M] [Preorder S] [IsMemLE S M] (F : ℤ → S) [SetLike.GradedMonoid F]
    (h1 : (1 : M) ∈ F 1) :
    Monotone F :=
  monotone_int_of_le_succ fun p ↦ le_iff_mem_imp_mem.mpr fun b hb ↦ by
    simpa only [mul_one] using SetLike.mul_mem_graded hb h1

/-- **Congruences modulo the next step of a filtration multiply**: for a decreasing multiplicative
family `F` of subsets of a ring closed under addition, `a ∈ F m` and `b ∈ F n`, if
`a' - a ∈ F (m + 1)` and `b' - b ∈ F (n + 1)`, then `a' b' - a b ∈ F (m + n + 1)`. So, for additive
subgroups, the multiplication passes to the quotients `F n / F (n + 1)`. -/
theorem SetLike.GradedMonoid.mul_sub_mul_mem {S R : Type*} [Ring R] [SetLike S R]
    [AddMemClass S R] [Preorder S] [IsMemLE S R] {F : ℕ → S} [SetLike.GradedMonoid F]
    (hF : Antitone F) {m n : ℕ} {a a' b b' : R} (ha : a ∈ F m) (hb : b ∈ F n)
    (ha' : a' - a ∈ F (m + 1)) (hb' : b' - b ∈ F (n + 1)) :
    a' * b' - a * b ∈ F (m + n + 1) := by
  have hbn : b' ∈ F n := by
    simpa using add_mem (mem_of_le_of_mem (hF n.le_succ) hb') hb
  have h₁ := SetLike.mul_mem_graded ha' hbn
  have h₂ := SetLike.mul_mem_graded ha hb'
  rw [add_right_comm] at h₁
  rw [← add_assoc] at h₂
  simpa [sub_mul, mul_sub] using add_mem h₁ h₂

/-- **A graded monoid pulled back along a homomorphism of the index monoids is a graded monoid**:
for an additive homomorphism `e` from `ι'` to `ι`, the family `𝒜 ∘ e` has `1` in degree `0` and
multiplies degrees `i` and `j` into degree `i + j`. -/
theorem SetLike.GradedMonoid.comp {ι' S M F : Type*} [AddMonoid ι] [AddMonoid ι'] [Monoid M]
    [SetLike S M] (𝒜 : ι → S) [SetLike.GradedMonoid 𝒜] [FunLike F ι' ι] [AddMonoidHomClass F ι' ι]
    (e : F) : SetLike.GradedMonoid (𝒜 ∘ e) where
  one_mem := by simpa only [Function.comp_apply, map_zero] using SetLike.one_mem_graded 𝒜
  mul_mem _ _ _ _ ha hb := by
    simpa only [Function.comp_apply, map_add] using SetLike.mul_mem_graded (A := 𝒜) ha hb
