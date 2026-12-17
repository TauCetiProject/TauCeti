/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import TauCeti.RingTheory.RootsOfUnity.Endomorphism

/-!
# Additive characters

## Main results

* `AddChar.map_sum_eq_prod`: an additive character turns finite sums into products.
* `AddChar.sum_range_nat_mul_mul_sub_one`: `(∑_{i < N} ψ(i x)) (ψ(x) - 1) = ψ(N x) - 1`.
* `AddChar.map_sum_apply_sum_eq_prod`: a bicharacter turns two finite sums into a double product.
* `AddChar.apply_eq_prod_single`: an additive character of a finite product of additive monoids is
  the product of its values on the components.
* `AddChar.map_mul_map_neg`, `AddChar.map_neg_mul_map`: `ψ a * ψ (-a) = 1` for a character of an
  additive group with values in any monoid, where Mathlib's `AddChar.map_neg_eq_inv` needs a
  division monoid.
* `AddChar.map_eq_one_of_add_eq_zero`: an additive character trivial at `x` is trivial at every
  additive left inverse of `x`, even over a monoid.
* `AddChar.map_neg_apply`: evaluating a character-valued character `χ : AddChar I (AddChar G M)` at
  `-i` and `x` yields `(χ i x)⁻¹`.
* `AddChar.apply_swap_mul_apply_eq_one_of_single`: two bicharacters on `I →₀ ℕ` whose values on
  simple degrees are mutually inverse after transposition are mutually inverse after transposition
  on all degrees.
* `AddChar.exists_ne_of_separates`: a family of characters on an additive group whose common kernel
  is trivial separates distinct points.
* `AddChar.pow_char_eq_one`: every additive character on a ring of characteristic `p`, such as
  `ZMod p`, takes values in the `p`-th roots of unity.
* `AddChar.pow_ringChar_eq_one`: the order of an additive character of a ring divides the
  characteristic.
* `AddChar.apply_mul_sum`: multiplying the sum of the values of a character by one value leaves
  it unchanged.
* `AddChar.sum_eq_zero_of_isLeftRegular_sub_one`: the values of an additive character of a finite
  group sum to zero once some `ψ b - 1` is left-regular, over any commutative ring.
* `AddChar.isIntegral_apply`: the values of an additive character of a finite group are algebraic
  integers.
* `AddChar.toIntegralClosure` restricts such a character to the algebraic integers.
* `MonoidHom.compAddChar_eq_pow`: if `ψ ^ n = 1` and `σ` sends a primitive `n`-th root of unity
  `ζ` to `ζ ^ c`, then `σ ∘ ψ = ψ ^ c`.
* `MonoidHom.orderOf_compAddChar`: composing with an injective monoid homomorphism preserves the
  order of an additive character.
-/

public section

/-- An additive character on a ring of characteristic `p` takes values in the `p`-th roots of
unity; for instance every additive character on `ZMod p` does. -/
@[simp]
theorem AddChar.pow_char_eq_one {R M : Type*} [NonAssocSemiring R] (p : ℕ) [CharP R p]
    [Monoid M] (ψ : AddChar R M) (x : R) : ψ x ^ p = 1 := by
  simp [← AddChar.map_nsmul_eq_pow]

/-- An additive character on a ring has order dividing the characteristic: `ψ ^ ringChar R = 1`. -/
theorem AddChar.pow_ringChar_eq_one {R M : Type*} [NonAssocSemiring R] [CommMonoid M]
    (ψ : AddChar R M) : ψ ^ ringChar R = 1 := by
  ext x
  rw [_root_.pow_apply, _root_.one_apply, AddChar.pow_char_eq_one]

/-- An additive character turns a finite sum into the product of its values. -/
theorem AddChar.map_sum_eq_prod {ι A M : Type*} [AddCommMonoid A] [CommMonoid M]
    (ψ : AddChar A M) (s : Finset ι) (f : ι → A) : ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, map_add_eq_mul, ih, Finset.prod_cons]

/-- **The geometric-sum identity for character sums.** For an additive character `ψ` of a
semiring, `(∑_{i < N} ψ(i x)) (ψ(x) - 1) = ψ(N x) - 1`. -/
theorem AddChar.sum_range_nat_mul_mul_sub_one {R M : Type*} [NonAssocSemiring R] [Ring M]
    (ψ : AddChar R M) (x : R) (N : ℕ) :
    (∑ i ∈ Finset.range N, ψ ((i : R) * x)) * (ψ x - 1) = ψ ((N : R) * x) - 1 := by
  simp_rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, geom_sum_mul]

/-- Evaluating a bicharacter on two finite sums gives the product of its values over all
pairs of summands. -/
theorem AddChar.map_sum_apply_sum_eq_prod {ι κ A B M : Type*}
    [AddCommMonoid A] [AddCommMonoid B] [CommMonoid M] (ψ : AddChar A (AddChar B M))
    (s : Finset ι) (t : Finset κ) (f : ι → A) (g : κ → B) :
    ψ (∑ i ∈ s, f i) (∑ j ∈ t, g j) = ∏ i ∈ s, ∏ j ∈ t, ψ (f i) (g j) := by
  simp only [AddChar.map_sum_eq_prod, prod_apply]

/-- An additive character of a finite product of additive monoids is the product of its values on
the components: `φ b = ∏ i, φ (Pi.single i (b i))`. -/
theorem AddChar.apply_eq_prod_single {ι : Type*} [DecidableEq ι] [Fintype ι] {A : ι → Type*}
    [∀ i, AddCommMonoid (A i)] {M : Type*} [CommMonoid M] (φ : AddChar (∀ i, A i) M)
    (b : ∀ i, A i) : φ b = ∏ i, φ (Pi.single i (b i)) := by
  have h : φ (∑ i, Pi.single i (b i)) = ∏ i, φ (Pi.single i (b i)) :=
    AddChar.map_sum_eq_prod φ Finset.univ _
  rwa [Finset.univ_sum_single b] at h

/-- Multiplying the sum of the values of an additive character of a finite group by one of its
values leaves the sum unchanged: translation permutes the group. -/
theorem AddChar.apply_mul_sum {A R : Type*} [AddGroup A] [Fintype A] [CommSemiring R]
    (ψ : AddChar A R) (b : A) : ψ b * ∑ a, ψ a = ∑ a, ψ a := by
  rw [Finset.mul_sum]
  exact Fintype.sum_equiv (Equiv.addLeft b) _ _ fun y ↦ (map_add_eq_mul ..).symm

/-- The values of an additive character of a finite group sum to zero as soon as `ψ b - 1` is
left-regular for some `b`, for instance a unit. This is `AddChar.sum_eq_zero_of_ne_one` without
the assumption that the target ring is a domain. -/
theorem AddChar.sum_eq_zero_of_isLeftRegular_sub_one {A R : Type*} [AddGroup A] [Fintype A]
    [CommRing R] {ψ : AddChar A R} {b : A} (hb : IsLeftRegular (ψ b - 1)) : ∑ a, ψ a = 0 :=
  hb (by simp only [sub_mul, ψ.apply_mul_sum, one_mul, sub_self, mul_zero])

/-- The values of an additive character of a finite additive group are algebraic integers: each
is a root of unity of order dividing the order of the group. -/
theorem AddChar.isIntegral_apply {A R : Type*} [AddGroup A] [Finite A] [CommRing R]
    (ψ : AddChar A R) (a : A) : IsIntegral ℤ (ψ a) :=
  IsIntegral.of_pow Nat.card_pos <| by
    rw [← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero', AddChar.map_zero_eq_one]
    exact isIntegral_one

/-- Restrict an additive character of a finite group to its algebraic integer values. -/
def AddChar.toIntegralClosure {A R : Type*} [AddGroup A] [Finite A] [CommRing R]
    (ψ : AddChar A R) : AddChar A (integralClosure ℤ R) where
  toFun a := ⟨ψ a, ψ.isIntegral_apply a⟩
  map_zero_eq_one' := Subtype.ext ψ.map_zero_eq_one
  map_add_eq_mul' a b := Subtype.ext (ψ.map_add_eq_mul a b)

/-- Coercing the restricted character back recovers its original value. -/
@[simp]
theorem AddChar.coe_toIntegralClosure_apply {A R : Type*} [AddGroup A] [Finite A] [CommRing R]
    (ψ : AddChar A R) (a : A) : (ψ.toIntegralClosure a : R) = ψ a := by
  simp [AddChar.toIntegralClosure]

/-- An additive character trivial at `x` is trivial at every `y` with `y + x = 0`. Over an
additive group this says `ψ (-x) = 1`; the statement needs neither negation in the domain nor
inverses in the codomain, so it also applies to characters of semirings with values in a
monoid. -/
theorem AddChar.map_eq_one_of_add_eq_zero {A M : Type*} [AddMonoid A] [Monoid M]
    (ψ : AddChar A M) {x y : A} (hx : ψ x = 1) (hxy : y + x = 0) : ψ y = 1 :=
  calc ψ y = ψ y * ψ x := by rw [hx, mul_one]
    _ = 1 := by rw [← AddChar.map_add_eq_mul, hxy, AddChar.map_zero_eq_one]

/-- The values of an additive character at `a` and `-a` multiply to `1`, in any monoid. -/
@[simp]
theorem AddChar.map_mul_map_neg {A M : Type*} [AddGroup A] [Monoid M] (ψ : AddChar A M) (a : A) :
    ψ a * ψ (-a) = 1 := by
  rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

/-- The values of an additive character at `-a` and `a` multiply to `1`, in any monoid. -/
@[simp]
theorem AddChar.map_neg_mul_map {A M : Type*} [AddGroup A] [Monoid M] (ψ : AddChar A M) (a : A) :
    ψ (-a) * ψ a = 1 := by
  rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]

/-- Evaluating a character-valued additive character `χ : AddChar I (AddChar G M)` at `-i` and `x`
yields `(χ i x)⁻¹`. -/
@[simp]
theorem AddChar.map_neg_apply {I G M : Type*} [AddGroup I] [AddMonoid G] [DivisionCommMonoid M]
    (χ : AddChar I (AddChar G M)) (i : I) (x : G) : χ (-i) x = (χ i x)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by
    simpa only [_root_.mul_apply, _root_.one_apply] using
      congrArg (fun f : AddChar G M ↦ f x) (χ.map_neg_mul_map i)

/-- A family of additive characters with trivial common kernel induces an injective evaluation
homomorphism. -/
theorem AddChar.injective_pi_toAddMonoidHom_of_separates {I G M : Type*} [AddGroup G] [Monoid M]
    {χ : I → AddChar G M} (hsep : ∀ x : G, (∀ i : I, χ i x = 1) → x = 0) :
    Function.Injective (AddMonoidHom.pi fun i ↦ (χ i).toAddMonoidHom) :=
  (injective_iff_map_eq_zero _).mpr fun x hx ↦
    hsep x fun i ↦ Additive.ofMul.injective (congrFun hx i)

/-- A family of additive characters on an additive group whose common kernel is trivial separates
distinct points. -/
theorem AddChar.exists_ne_of_separates {I G M : Type*} [AddGroup G] [Monoid M]
    {χ : I → AddChar G M} (hsep : ∀ x : G, (∀ i : I, χ i x = 1) → x = 0) {x y : G}
    (hxy : x ≠ y) : ∃ i : I, χ i x ≠ χ i y := by
  simpa [Function.ne_iff] using (injective_pi_toAddMonoidHom_of_separates hsep).ne hxy

/-- **The Galois action on an additive character.** If `ψ ^ n = 1` and a monoid endomorphism `σ`
of a domain sends a primitive `n`-th root of unity `ζ` to `ζ ^ c`, then `σ ∘ ψ = ψ ^ c`: every
value of `ψ` is a power of `ζ`. -/
theorem MonoidHom.compAddChar_eq_pow {A S : Type*} [AddMonoid A] [CommRing S] [IsDomain S]
    {ψ : AddChar A S} {n : ℕ} [NeZero n] (hψ : ψ ^ n = 1) {ζ : S} (hζ : IsPrimitiveRoot ζ n)
    {σ : S →* S} {c : ℕ} (hσ : σ ζ = ζ ^ c) : σ.compAddChar ψ = ψ ^ c := by
  ext x
  rw [MonoidHom.coe_compAddChar, Function.comp_apply, _root_.pow_apply]
  exact hζ.map_eq_pow σ hσ <| by rw [← _root_.pow_apply, hψ, _root_.one_apply]

/-- Composing an additive character with an injective monoid homomorphism preserves its order. -/
theorem MonoidHom.orderOf_compAddChar {A M N : Type*} [AddMonoid A] [CommMonoid M] [CommMonoid N]
    {f : M →* N} (hf : Function.Injective f) (ψ : AddChar A M) :
    orderOf (f.compAddChar ψ) = orderOf ψ := by
  refine orderOf_eq_orderOf_iff.2 fun n ↦ ?_
  simp only [AddChar.ext_iff, _root_.pow_apply, _root_.one_apply, MonoidHom.coe_compAddChar,
    Function.comp_apply, ← map_pow]
  exact forall_congr' fun x ↦ map_eq_one_iff f hf

/-- Two bicharacters on multidegrees whose values on simple degrees are mutually inverse, after
transposition, are mutually inverse on all multidegrees: `ψ' n m * ψ m n = 1`. -/
theorem AddChar.apply_swap_mul_apply_eq_one_of_single {I R : Type*} [CommMonoid R]
    {ψ ψ' : AddChar (I →₀ ℕ) (AddChar (I →₀ ℕ) R)}
    (h : ∀ i j, ψ' (Finsupp.single j 1) (Finsupp.single i 1) *
      ψ (Finsupp.single i 1) (Finsupp.single j 1) = 1) (m n : I →₀ ℕ) :
    ψ' n m * ψ m n = 1 := by
  have hs (i : I) (k : ℕ) : Finsupp.single i k = k • Finsupp.single i 1 := by simp
  induction m using Finsupp.induction_linear with
  | zero => simp [AddChar.map_zero_eq_one]
  | add m m' hm hm' =>
    rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, _root_.mul_apply, mul_mul_mul_comm, hm,
      hm', one_mul]
  | single i k =>
    induction n using Finsupp.induction_linear with
    | zero => simp [AddChar.map_zero_eq_one]
    | add n n' hn hn' =>
      rw [AddChar.map_add_eq_mul, _root_.mul_apply, AddChar.map_add_eq_mul, mul_mul_mul_comm, hn,
        hn', one_mul]
    | single j l =>
      rw [hs i k, hs j l]
      simp only [AddChar.map_nsmul_eq_pow, _root_.pow_apply, ← pow_mul, mul_comm l k, ← mul_pow,
        h i j, one_pow]
