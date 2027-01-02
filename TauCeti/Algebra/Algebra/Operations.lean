/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Span.Basic

/-!
# Products and powers of submodules of an algebra

Facts about the powers of a submodule of an algebra, and how left multiplication by an element
interacts with products of submodules.

Once the powers of a submodule `M` repeat once, `M ^ (n + 1) = M ^ n`, they are constant from `n`
on. This is `TauCeti.pow_eq_pow_of_pow_succ_eq_pow` for submodules, which Mathlib makes a monoid
only over a commutative base (`Submodule.idemSemiring`). Only the recursion
`M ^ (k + 1) = M ^ k * M` is used, so it holds without that assumption, in particular for left
ideals (`Ideal R`) of a noncommutative ring.

To bound `span R s ^ (t + 1)` by the span of a set `W t` of words (for instance the words left
irreducible by a rewriting system), it suffices that `s ⊆ span R (W 0)` and that each product
`b * c` of a word `b ∈ W t` with a generator `c ∈ s` lies in `span R (W (t + 1))`; the induction on
`t` is `Submodule.span_pow_succ_le_span_of_forall_mul_mem`. Likewise, an algebra homomorphism
mapping `M` into `N` maps `M ^ n` into `N ^ n` (`Submodule.map_pow_le_pow`,
`AlgHom.apply_mem_pow_of_mem_pow`).

For submodules `X` and `Y` of a commutative algebra, write `V = X ⊔ Y`. A product of `i + j + 1`
elements of `V` is a sum of products with at least `i + 1` factors from `X` or at least `j + 1`
factors from `Y`, so

  `V ^ (i + j + 1) ≤ X ^ (i + 1) * V ^ j ⊔ Y ^ (j + 1) * V ^ i`.

For `X = R ∙ x₀` and `Y = R ∙ x₁` this says that a form of degree `i + j + 1` in two variables is
`x₀ ^ (i + 1) * a + x₁ ^ (j + 1) * b` with `a` and `b` forms of degrees `j` and `i`, the input to
the computation of the cohomology of the twisting sheaves on the projective line. Mathlib's
`Ideal.sup_pow_add_le_pow_sup_pow` is the analogous bound for ideals, where the cofactors
`V ^ j` and `V ^ i` are absorbed.

The image of a submodule `P` under left multiplication by `c` is the product `span R {c} * P`
(`Submodule.map_mulLeft_eq_span_singleton_mul`), so in a commutative algebra left multiplication by
`c` commutes with products of submodules (`Submodule.mul_map_mulLeft`). The spans of a unit and of
its inverse are mutually inverse submodules.

When `algebraMap R A` is injective, the submodule `1 = R · 1` of `A` is a copy of `R`
(`Submodule.oneEquivOfInjective`), with basis the single vector `1`
(`Submodule.basisOneOfInjective`); for instance `ℤ` inside `ℚ`, or `ℤ_p` inside `ℚ_p`. For a
subring `R` of `K`, the submodule `1` of `K` is `R` itself (`Subring.mem_one_submodule_iff`).

The span `R ∙ algebraMap R A t` consists of the images of the multiples of `t`; along an
injective `algebraMap`, membership of `algebraMap R A x` in it is divisibility `t ∣ x`.
For a nonzero nonunit `a` of a subring `O` of a field `E`, the integer powers of `a` span a
strictly decreasing chain of `O`-lattices, so `aⁿ` lies in `O` exactly when `n` is nonnegative.

## Main results

* `Submodule.pow_eq_pow_of_pow_succ_eq_pow`: `M ^ (n + 1) = M ^ n` propagates to all `k ≥ n`.
* `Submodule.span_pow_succ_le_span_of_forall_mul_mem`: `span R s ^ (t + 1) ≤ span R (W t)` if
  `s ⊆ span R (W 0)` and right multiplication by `s` maps each `W t` into `span R (W (t + 1))`.
* `Submodule.map_pow_le_pow` and `AlgHom.apply_mem_pow_of_mem_pow`: an algebra homomorphism
  mapping `M` into `N` maps `M ^ n` into `N ^ n`.
* `Submodule.sup_pow_add_add_one_le`: `(X ⊔ Y) ^ (i + j + 1)` is contained in
  `X ^ (i + 1) * (X ⊔ Y) ^ j ⊔ Y ^ (j + 1) * (X ⊔ Y) ^ i`.
* `Submodule.map_mulLeft_eq_span_singleton_mul`, `Submodule.mul_map_mulLeft`: left multiplication
  by `c` maps `P` to `span R {c} * P`, and commutes with products of submodules.
* `Submodule.one_eq_top_iff`: the submodule `1` is everything exactly when `algebraMap R A` is
  surjective.
* `Submodule.oneEquivOfInjective`, `Submodule.basisOneOfInjective`: for injective `algebraMap`,
  the submodule `(1 : Submodule R A)` is isomorphic to `R`, with basis `1`.
* `Submodule.span_singleton_mul_span_singleton_inv` and
  `Submodule.span_singleton_inv_mul_span_singleton`: the spans of a unit `u` and of `u⁻¹` multiply
  to `1` in either order.
* `Submodule.algebraMap_mem_span_singleton_algebraMap_iff`: along an injective `algebraMap`,
  `algebraMap R A x ∈ R ∙ algebraMap R A t ↔ t ∣ x`.
* `Subring.mem_one_submodule_iff`: for a subring `R` of `K`, the submodule `(1 : Submodule R K)`
  consists of the elements of `R`.
* `Submodule.algebraMap_zpow_mem_span_singleton_zpow_iff`, `Submodule.algebraMap_zpow_mem_one_iff`:
  for a nonzero nonunit `a` of `O ⊆ E`, `aᵐ ∈ O ∙ aⁿ` exactly when `n ≤ m`, and `aⁿ` lies in `O`
  exactly when `0 ≤ n`.
* `TauCeti.algebraMap_zpow_mul_algebraMap_eq_iff`: for such `a` and units `u`, `v` of `O`,
  `aᵐ u = aⁿ v` exactly when `m = n` and `u = v`.
* `Submodule.mul_mul_map_mem_of_mem_mul`, `Submodule.prod_mul_map_mem_of_forall_mem`: if
  multiplying by `x i` carries the image of each `M i` under a ring homomorphism `f` into a
  subsemiring `O`, then multiplying by `∏ x i` carries the image of `∏ M i` into `O`, for a
  nonempty finite set of indices.
-/

public section

namespace Submodule

section Semiring

variable {R A : Type*} [Semiring R] [Semiring A] [Module R A] [IsScalarTower R A A]

/-- Once the powers of a submodule repeat once, they are constant from that point on.

Over a commutative base this is `TauCeti.pow_eq_pow_of_pow_succ_eq_pow`; here neither `R` nor
`A` need be commutative. -/
theorem pow_eq_pow_of_pow_succ_eq_pow {M : Submodule R A} {n : ℕ} (h : M ^ (n + 1) = M ^ n)
    {k : ℕ} (hk : n ≤ k) : M ^ k = M ^ n := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ m _ ih => rw [Submodule.pow_succ, ih, ← Submodule.pow_succ, h]

end Semiring

section Algebra

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- **Bounding powers of a span by words.** Let `W t` be sets of words with
`s ⊆ span R (W 0)`, such that each product of a word in `W t` with an element of `s` is an
`R`-linear combination of words in `W (t + 1)`. Then every product of `t + 1` elements of
`span R s` is an `R`-linear combination of words in `W t`. -/
theorem span_pow_succ_le_span_of_forall_mul_mem {s : Set A} {W : ℕ → Set A}
    (h₀ : s ⊆ span R (W 0)) (hS : ∀ t, ∀ b ∈ W t, ∀ c ∈ s, b * c ∈ span R (W (t + 1)))
    (t : ℕ) : span R s ^ (t + 1) ≤ span R (W t) := by
  induction t with
  | zero => rwa [pow_one, span_le]
  | succ t ih =>
    rw [pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ?_
    rw [span_mul_span, span_le]
    rintro _ ⟨b, hb, c, hc, rfl⟩
    exact hS t b hb c hc

/-- An algebra homomorphism mapping a submodule `M` into `N` maps `M ^ n` into `N ^ n`. -/
protected theorem map_pow_le_pow {B : Type*} [Semiring B] [Algebra R B]
    {M : Submodule R A} {N : Submodule R B} (f : A →ₐ[R] B) (hf : M.map f.toLinearMap ≤ N)
    (n : ℕ) : (M ^ n).map f.toLinearMap ≤ N ^ n := by
  rw [Submodule.map_pow]
  exact pow_le_pow_left hf n

/-- Elementwise form of `Submodule.map_pow_le_pow`: if an algebra homomorphism maps `M` into `N`,
it maps every element of `M ^ n` into `N ^ n`. -/
theorem _root_.AlgHom.apply_mem_pow_of_mem_pow {B : Type*} [Semiring B] [Algebra R B]
    {M : Submodule R A} {N : Submodule R B} (f : A →ₐ[R] B) (hf : M.map f.toLinearMap ≤ N)
    {n : ℕ} {a : A} (ha : a ∈ M ^ n) : f a ∈ N ^ n := by
  simpa only [AlgHom.toLinearMap_apply] using Submodule.map_pow_le_pow f hf n (mem_map_of_mem ha)

/-- The image of a submodule `P` under left multiplication by `c` is `span R {c} * P`. -/
theorem map_mulLeft_eq_span_singleton_mul (P : Submodule R A) (c : A) :
    P.map (LinearMap.mulLeft R c) = span R {c} * P := by
  ext z
  simp [mem_span_singleton_mul]

/-- The submodule `1 = R · 1` is the whole algebra exactly when `algebraMap R A` is surjective. -/
theorem one_eq_top_iff :
    (1 : Submodule R A) = ⊤ ↔ Function.Surjective (algebraMap R A) := by
  rw [one_eq_range, LinearMap.range_eq_top, Algebra.coe_linearMap]

/-- For injective `algebraMap R A`, the submodule `(1 : Submodule R A)`, the image of `R`, is
isomorphic to `R`. -/
noncomputable def oneEquivOfInjective (h : Function.Injective (algebraMap R A)) :
    (1 : Submodule R A) ≃ₗ[R] R :=
  LinearEquiv.ofEq _ _ one_eq_range ≪≫ₗ (LinearEquiv.ofInjective (Algebra.linearMap R A) h).symm

/-- The inverse of `Submodule.oneEquivOfInjective` is the algebra map. -/
@[simp]
theorem coe_oneEquivOfInjective_symm_apply (h : Function.Injective (algebraMap R A)) (r : R) :
    ((oneEquivOfInjective h).symm r : A) = algebraMap R A r :=
  (rfl)

/-- `Submodule.oneEquivOfInjective` inverts the algebra map. -/
@[simp]
theorem algebraMap_oneEquivOfInjective (h : Function.Injective (algebraMap R A))
    (x : (1 : Submodule R A)) : algebraMap R A (oneEquivOfInjective h x) = x := by
  rw [← coe_oneEquivOfInjective_symm_apply h, LinearEquiv.symm_apply_apply]

/-- For injective `algebraMap R A`, the submodule `(1 : Submodule R A)` has the basis `1`, indexed
by any type `ι` with exactly one element. -/
noncomputable def basisOneOfInjective (ι : Type*) [Unique ι]
    (h : Function.Injective (algebraMap R A)) : Module.Basis ι R (1 : Submodule R A) :=
  (Module.Basis.singleton ι R).map (oneEquivOfInjective h).symm

/-- The vector of `Submodule.basisOneOfInjective` is `1`. -/
@[simp]
theorem coe_basisOneOfInjective (ι : Type*) [Unique ι] (h : Function.Injective (algebraMap R A))
    (i : ι) : (basisOneOfInjective ι h i : A) = 1 := by
  simp [basisOneOfInjective]

/-- The spans of a unit and of its inverse multiply to `1`. -/
@[simp]
theorem span_singleton_mul_span_singleton_inv (u : Aˣ) :
    span R {(u : A)} * span R {((u⁻¹ : Aˣ) : A)} = 1 := by
  rw [span_mul_span, Set.singleton_mul_singleton, Units.mul_inv, one_eq_span]

/-- The spans of the inverse of a unit and of the unit multiply to `1`. -/
@[simp]
theorem span_singleton_inv_mul_span_singleton (u : Aˣ) :
    span R {((u⁻¹ : Aˣ) : A)} * span R {(u : A)} = 1 := by
  rw [span_mul_span, Set.singleton_mul_singleton, Units.inv_mul, one_eq_span]

/-- Along an injective `algebraMap`, `algebraMap R A x ∈ R ∙ algebraMap R A t` is divisibility
`t ∣ x`. -/
theorem algebraMap_mem_span_singleton_algebraMap_iff
    (hinj : Function.Injective (algebraMap R A)) {t x : R} :
    algebraMap R A x ∈ R ∙ algebraMap R A t ↔ t ∣ x := by
  rw [mem_span_singleton]
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨r, hinj ?_⟩, fun ⟨r, hr⟩ ↦ ⟨r, ?_⟩⟩
  · rw [← hr, Algebra.smul_def, ← map_mul, mul_comm]
  · rw [hr, Algebra.smul_def, ← map_mul, mul_comm]

/-- Let `f : A →+* B` and `O` a subsemiring of `B`. If `x * f a ∈ O` for every `a ∈ M` and
`y * f b ∈ O` for every `b ∈ N`, then `x * y * f c ∈ O` for every `c ∈ M * N`. -/
theorem mul_mul_map_mem_of_mem_mul {B : Type*} [CommSemiring B] {f : A →+* B}
    {O : Subsemiring B} {M N : Submodule R A} {x y : B} (hM : ∀ a ∈ M, x * f a ∈ O)
    (hN : ∀ b ∈ N, y * f b ∈ O) {c : A} (hc : c ∈ M * N) : x * y * f c ∈ O := by
  refine Submodule.mul_induction_on hc (fun a ha b hb ↦ ?_) (fun c c' hc hc' ↦ ?_)
  · rw [map_mul, mul_mul_mul_comm]
    exact mul_mem (hM a ha) (hN b hb)
  · rw [map_add, mul_add]
    exact add_mem hc hc'

end Algebra

section Ring

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The multiples `r • algebraMap R A t` lie in the image of `algebraMap R A`. -/
theorem mem_range_of_mem_span_singleton_algebraMap {t : R} {x : A}
    (hx : x ∈ R ∙ algebraMap R A t) : x ∈ (algebraMap R A).range := by
  obtain ⟨r, rfl⟩ := mem_span_singleton.1 hx
  exact ⟨r * t, by simp [Algebra.smul_def]⟩

/-- `algebraMap R A t` times an element of the image of `algebraMap R A` is a multiple of
`algebraMap R A t`. -/
theorem algebraMap_mul_mem_span_singleton_algebraMap {t : R} {x : A}
    (hx : x ∈ (algebraMap R A).range) : algebraMap R A t * x ∈ R ∙ algebraMap R A t := by
  obtain ⟨r, rfl⟩ := hx
  exact mem_span_singleton.2 ⟨r, by rw [Algebra.smul_def, Algebra.commutes]⟩

end Ring

end Submodule

/-- An element of `K` lies in the submodule `1` of `K` over a subring `R` exactly when it lies
in `R`. -/
@[simp high]
theorem Subring.mem_one_submodule_iff {K : Type*} [CommRing K] {R : Subring K} {a : K} :
    a ∈ (1 : Submodule R K) ↔ a ∈ R :=
  Submodule.mem_one.trans
    ⟨fun ⟨y, hy⟩ ↦ by rw [← hy, Algebra.algebraMap_ofSubsemiring_apply]; exact y.property,
      fun h ↦ ⟨⟨a, h⟩, Algebra.algebraMap_ofSubsemiring_apply _ _⟩⟩

namespace Submodule

section CommSemiring

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- The case `i = 0` of `Submodule.sup_pow_add_add_one_le`. -/
private theorem sup_pow_succ_le_mul_sup_pow_mul_sup (X Y : Submodule R A) (j : ℕ) :
    (X ⊔ Y) ^ (j + 1) ≤ X * (X ⊔ Y) ^ j ⊔ Y ^ (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', sup_mul]
    refine sup_le le_sup_left ?_
    calc Y * (X ⊔ Y) ^ (j + 1) ≤ Y * (X * (X ⊔ Y) ^ j ⊔ Y ^ (j + 1)) := by gcongr
      _ = X * (Y * (X ⊔ Y) ^ j) ⊔ Y ^ (j + 1 + 1) := by
        simp only [← add_eq_sup]; ring
      _ ≤ X * (X ⊔ Y) ^ (j + 1) ⊔ Y ^ (j + 1 + 1) := by
        rw [pow_succ' _ j]; gcongr; exact le_sup_right

/-- **Powers of a sum of two submodules.** A product of `i + j + 1` elements of `X ⊔ Y` has at
least `i + 1` factors from `X` or at least `j + 1` factors from `Y`:
`(X ⊔ Y) ^ (i + j + 1) ≤ X ^ (i + 1) * (X ⊔ Y) ^ j ⊔ Y ^ (j + 1) * (X ⊔ Y) ^ i`. -/
theorem sup_pow_add_add_one_le (X Y : Submodule R A) (i j : ℕ) :
    (X ⊔ Y) ^ (i + j + 1) ≤ X ^ (i + 1) * (X ⊔ Y) ^ j ⊔ Y ^ (j + 1) * (X ⊔ Y) ^ i := by
  induction i generalizing j with
  | zero => simpa using sup_pow_succ_le_mul_sup_pow_mul_sup X Y j
  | succ i ih =>
    induction j with
    | zero =>
      simpa [sup_comm, add_comm] using sup_pow_succ_le_mul_sup_pow_mul_sup Y X (i + 1)
    | succ j ihj =>
      -- split off one factor of `X ⊔ Y`: its `X`-part uses the bound for `(i, j + 1)`, its
      -- `Y`-part the bound for `(i + 1, j)`
      rw [show i + 1 + (j + 1) + 1 = (i + (j + 1) + 1) + 1 by omega, pow_succ', sup_mul]
      apply sup_le
      · calc X * (X ⊔ Y) ^ (i + (j + 1) + 1)
            ≤ X * (X ^ (i + 1) * (X ⊔ Y) ^ (j + 1) ⊔ Y ^ (j + 1 + 1) * (X ⊔ Y) ^ i) := by
              gcongr; exact ih (j + 1)
          _ = X ^ (i + 1 + 1) * (X ⊔ Y) ^ (j + 1) ⊔ Y ^ (j + 1 + 1) * (X * (X ⊔ Y) ^ i) := by
              simp only [← add_eq_sup]; ring
          _ ≤ X ^ (i + 1 + 1) * (X ⊔ Y) ^ (j + 1) ⊔ Y ^ (j + 1 + 1) * (X ⊔ Y) ^ (i + 1) := by
              rw [pow_succ' _ i]; gcongr; exact le_sup_left
      · calc Y * (X ⊔ Y) ^ (i + (j + 1) + 1)
            = Y * (X ⊔ Y) ^ (i + 1 + j + 1) := by rw [show i + (j + 1) = i + 1 + j by omega]
          _ ≤ Y * (X ^ (i + 1 + 1) * (X ⊔ Y) ^ j ⊔ Y ^ (j + 1) * (X ⊔ Y) ^ (i + 1)) := by
              gcongr
          _ = X ^ (i + 1 + 1) * (Y * (X ⊔ Y) ^ j) ⊔ Y ^ (j + 1 + 1) * (X ⊔ Y) ^ (i + 1) := by
              simp only [← add_eq_sup]; ring
          _ ≤ X ^ (i + 1 + 1) * (X ⊔ Y) ^ (j + 1) ⊔ Y ^ (j + 1 + 1) * (X ⊔ Y) ^ (i + 1) := by
              rw [pow_succ' _ j]; gcongr; exact le_sup_right

/-- In a commutative algebra, left multiplication by `c` commutes with products of submodules:
`M * c N = c (M * N)`. -/
theorem mul_map_mulLeft (M N : Submodule R A) (c : A) :
    M * N.map (LinearMap.mulLeft R c) = (M * N).map (LinearMap.mulLeft R c) := by
  rw [map_mulLeft_eq_span_singleton_mul, map_mulLeft_eq_span_singleton_mul, mul_left_comm]

/-- Let `f : A →+* B` and `O` a subsemiring of `B`. If `x i * f a ∈ O` for every `i` in a
nonempty finite set `s` and every `a ∈ M i`, then `(∏ i ∈ s, x i) * f c ∈ O` for every
`c ∈ ∏ i ∈ s, M i`. -/
theorem prod_mul_map_mem_of_forall_mem {ι B : Type*} [CommSemiring B] {f : A →+* B}
    {O : Subsemiring B} {s : Finset ι} (hs : s.Nonempty) {x : ι → B} {M : ι → Submodule R A}
    (h : ∀ i ∈ s, ∀ a ∈ M i, x i * f a ∈ O) {c : A} (hc : c ∈ ∏ i ∈ s, M i) :
    (∏ i ∈ s, x i) * f c ∈ O := by
  induction hs using Finset.Nonempty.cons_induction generalizing c with
  | singleton i => simpa using h i (Finset.mem_singleton_self i) c (by simpa using hc)
  | cons i s hi _ ih =>
    rw [Finset.prod_cons] at hc ⊢
    exact mul_mul_map_mem_of_mem_mul (h i (Finset.mem_cons_self i s))
      (fun a ha ↦ ih (fun j hj ↦ h j (Finset.mem_cons_of_mem hj)) ha) hc

end CommSemiring

variable {O E : Type*} [CommRing O] [Field E] [Algebra O E]

/-- The inverse of a nonzero nonunit lies outside the coefficient ring. -/
theorem inv_algebraMap_notMem_one [FaithfulSMul O E] {a : O} (ha : a ≠ 0) (hu : ¬ IsUnit a) :
    (algebraMap O E a)⁻¹ ∉ (1 : Submodule O E) := by
  have h := (strictAnti_span_singleton_zpow (E := E) ha hu (show (-1 : ℤ) < 0 by decide)).not_ge
  simpa only [zpow_zero, zpow_neg_one, ← one_eq_span, span_singleton_le_iff_mem] using h

/-- If `a` is a nonzero nonunit of `O ⊆ E`, then `aᵐ` is a multiple of `aⁿ` by an element of `O`
exactly when `n ≤ m`. -/
theorem algebraMap_zpow_mem_span_singleton_zpow_iff [FaithfulSMul O E] {a : O} (ha : a ≠ 0)
    (hu : ¬ IsUnit a) {m n : ℤ} :
    algebraMap O E a ^ m ∈ O ∙ algebraMap O E a ^ n ↔ n ≤ m := by
  rw [← span_singleton_le_iff_mem]
  exact (strictAnti_span_singleton_zpow ha hu).le_iff_ge

/-- If `a` is a nonzero nonunit of `O ⊆ E`, then `aⁿ` lies in `O` exactly when `0 ≤ n`. -/
theorem algebraMap_zpow_mem_one_iff [FaithfulSMul O E] {a : O} (ha : a ≠ 0) (hu : ¬ IsUnit a)
    {n : ℤ} : algebraMap O E a ^ n ∈ (1 : Submodule O E) ↔ 0 ≤ n := by
  rw [one_eq_span, ← zpow_zero (algebraMap O E a)]
  exact algebraMap_zpow_mem_span_singleton_zpow_iff ha hu

end Submodule

namespace TauCeti

/-- If `a` is a nonzero nonunit of `O ⊆ E`, then the product `aᵐ u` with a unit `u` of `O`
determines the exponent `m` and the unit `u`. -/
theorem algebraMap_zpow_mul_algebraMap_eq_iff {O E : Type*} [CommRing O] [Field E]
    [Algebra O E] [FaithfulSMul O E] {a : O} (ha : a ≠ 0) (hu : ¬ IsUnit a) {m n : ℤ} {u v : Oˣ} :
    algebraMap O E a ^ m * algebraMap O E u = algebraMap O E a ^ n * algebraMap O E v ↔
      m = n ∧ u = v := by
  have hinj := FaithfulSMul.algebraMap_injective O E
  have key {m n : ℤ} {u v : Oˣ} (h : algebraMap O E a ^ m * algebraMap O E u =
      algebraMap O E a ^ n * algebraMap O E v) : n ≤ m := by
    rw [← Submodule.algebraMap_zpow_mem_span_singleton_zpow_iff (E := E) ha hu,
      Submodule.mem_span_singleton]
    refine ⟨(v * u⁻¹ : Oˣ), ?_⟩
    have huu : algebraMap O E u * algebraMap O E (u⁻¹ : Oˣ) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [Algebra.smul_def, Units.val_mul, map_mul]
    linear_combination algebraMap O E a ^ m * huu - algebraMap O E (u⁻¹ : Oˣ) * h
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  obtain rfl := le_antisymm (key h.symm) (key h)
  exact ⟨rfl, Units.ext (hinj (mul_left_cancel₀
    (zpow_ne_zero _ ((map_ne_zero_iff _ hinj).mpr ha)) h))⟩

end TauCeti
