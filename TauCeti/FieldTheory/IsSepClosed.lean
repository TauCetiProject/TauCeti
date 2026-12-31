/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.IsSepClosed
-- Proof-only: the quadratic formula, which solves the equation once the discriminant is a square.
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.Algebra.Algebra.Hom

/-!
# Separably closed fields

Supplements to Mathlib's `IsSepClosed` and `IsSepClosure` for domain algebras, quadratics,
towers of field extensions, and transport along ring isomorphisms.

## Separable elements in domain algebras

A separable element of an algebra over a separably closed field belongs to the image of that
field when the ambient algebra is a domain. The algebra can be noncommutative, and no algebraicity
or separability assumption is needed on its other elements.

## Quadratics over a separably closed field

Over a separably closed field, every quadratic `a X² + b X + c` with `a ≠ 0` and nonzero derivative
has a root in the field itself. The derivative is `2a X + b`, which is the zero polynomial exactly
when `2 = 0` and `b = 0`; a quadratic with zero derivative need not have a root. A nonzero
derivative is weaker than separability of the quadratic, which also excludes a double root: where
`2 ≠ 0`, the polynomial `X²` has a nonzero derivative and is not separable.

Both halves are already available. Where `2 ≠ 0` the quadratic formula applies as soon as the
discriminant is a square, and a separably closed field supplies square roots
(`IsSepClosed.isSquare`). Where `2 = 0` the polynomial `a X² + b X + c` with `b ≠ 0` is
separable, and `IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C` is exactly that case.

The hypothesis on the derivative cannot simply be dropped: over an imperfect separably closed field
of characteristic `2`, such as the separable closure of `𝔽₂(t)`, the equation `X² = t` has no
solution.

## Separable elements and embeddings of separably closed fields

The elements of a field `Ω` over `k` separable over `k` lie in the image of every embedding over
`k` of a separably closed field (`AlgHom.separableClosure_le_fieldRange`). So such an embedding is
bijective when `Ω` is separable over `k` (`AlgHom.bijective_of_isSepClosed_of_isSeparable`), and
every homomorphism to `Ω` from a separable algebra over `k` factors through it
(`AlgHom.exists_comp_eq_of_isSepClosed_of_isSeparable`).

## Separable closures in a tower

A separable closure of `K` is a separable closure of every intermediate extension `L` of the
tower `K ⊆ L ⊆ E`: separable closedness is a property of the field `E` alone, and an element
separable over `K` is separable over `L`. Mathlib records `IsSepClosure` only for the base of a
tower, so this file supplies the step up the tower.

The statement is a theorem rather than an instance because the base field `K` does not appear in
its conclusion, so instance search could not find it.

## Main results

* `algebraicClosure.isSepClosed`: the relative algebraic closure of a field in a separably closed
  field is separably closed.
* `IsSeparable.mem_bot_of_isSepClosed`: a separable element of a domain algebra belongs to the
  bottom subalgebra.
* `TauCeti.exists_quadratic_eq_zero_of_isSepClosed`: a quadratic `a X² + b X + c` with `a ≠ 0`
  and `2 ≠ 0 ∨ b ≠ 0` has a root in a separably closed field.
* `IsSepClosed.exists_sq_add_add_one_eq_zero`: in particular `T² + T + 1` has a root in every
  separably closed field.
* `TauCeti.isSepClosure_tower_top`: `IsSepClosure K E` implies `IsSepClosure L E` for every
  intermediate extension `L`.
* `TauCeti.isGalois_of_isSepClosed`: a separably closed algebraic extension of a perfect field is
  Galois.
* `SeparableClosure.neZero_two`: `2` stays nonzero in `SeparableClosure K`.
* `IsSepClosed.prod_units_pow_eq_sub`: `∏ (c - x) = c ^ n - a` over the `n`-th roots `x` of a unit
  `a`, for `n` invertible in a separably closed field.
* `IsSepClosed.of_ringEquiv`: separable closedness transfers along ring isomorphisms.
* `IsSepClosed.exists_comp_eq_of_isSeparable`: a homomorphism into a separably closed field extends
  along an embedding of its source in a separable extension.
* `IsSepClosed.exists_apply_eq_apply_algebraMap_of_isSeparable`: the restriction to `L` of an
  embedding of an extension of `L` extends along an embedding of `L` in a separable extension.
* `IsSepClosed.pow_sub_self_surjective`: the Artin–Schreier map `x ↦ x ^ p - x` is onto a
  separably closed field of characteristic `p`.
-/

public section

/-- A separably closed field is infinite: over a finite field, the separable polynomial
`X ^ q - X - 1` would have no root. -/
instance IsSepClosed.infinite (K : Type*) [Field K] [IsSepClosed K] : Infinite K := by
  refine Infinite.of_not_fintype fun _ ↦ ?_
  obtain ⟨root, root_eq⟩ := IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C
    (1 : K) (-1) (-1) (Nat.cast_card_eq_zero K)
    (Fintype.one_lt_card (α := K)) (by simp)
  simp [FiniteField.pow_card] at root_eq

/-- The relative algebraic closure of a field in a separably closed field is separably closed. -/
instance algebraicClosure.isSepClosed (F E : Type*) [Field F] [Field E] [Algebra F E]
    [IsSepClosed E] : IsSepClosed (algebraicClosure F E) :=
  (IsSepClosed.separableClosure_eq_bot_iff _ E).1 <| eq_bot_iff.2 <|
    (le_algebraicClosure _ E _).trans (algebraicClosure.algebraicClosure_eq_bot F E).le

/-- A separable element of a domain algebra over a separably closed field belongs to the image
of the base field. -/
theorem IsSeparable.mem_bot_of_isSepClosed {K A : Type*} [Field K] [IsSepClosed K]
    [Ring A] [IsDomain A] [Algebra K A] {x : A} (hx : IsSeparable K x) :
    x ∈ (⊥ : Subalgebra K A) := by
  rw [Algebra.mem_bot]
  exact minpoly.mem_range_of_degree_eq_one K x <|
    IsSepClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hx.isIntegral) hx

/-- `2` stays nonzero in the separable closure of a field in which it is nonzero, since the
algebra map is injective. -/
instance SeparableClosure.neZero_two {K : Type*} [Field K] [NeZero (2 : K)] :
    NeZero (2 : SeparableClosure K) := by
  simpa using NeZero.of_faithfulSMul K (SeparableClosure K) 2

/-- Separable closedness transfers along a ring isomorphism of fields. -/
theorem IsSepClosed.of_ringEquiv {k K : Type*} [Field k] [Field K] [IsSepClosed k]
    (e : k ≃+* K) : IsSepClosed K where
  splits_of_separable p hp := by
    simpa [Polynomial.map_map] using
      IsSepClosed.splits_domain (f := (e : k →+* K)) _ (hp.map (f := (e.symm : K →+* k)))

/-- **Extension along an embedding**: a `K`-homomorphism `f : L → M` into a separably closed field
extends along a `K`-embedding `ι : L → E` if `E` is separable over the image of `L`. -/
theorem IsSepClosed.exists_comp_eq_of_isSeparable {K L E M : Type*} [Field K] [Field L] [Field E]
    [Field M] [Algebra K L] [Algebra K E] [Algebra K M] [IsSepClosed M] (ι : L →ₐ[K] E)
    [Algebra.IsSeparable ι.fieldRange E] (f : L →ₐ[K] M) : ∃ τ : E →ₐ[K] M, τ.comp ι = f := by
  obtain ⟨τ, hτ⟩ := IsSepClosed.surjective_domRestrict_of_isSeparable (E := E) ι.fieldRange
    (f.comp (ι.equivFieldRange.symm : ι.fieldRange →ₐ[K] L))
  refine ⟨τ, AlgHom.ext fun x ↦ ?_⟩
  simpa [AlgHom.domRestrict] using DFunLike.congr_fun hτ (ι.equivFieldRange x)

/-- **Extension of an embedding of a larger field**: let `ι : L → E` be a `K`-embedding with `E`
separable over the image of `L`, and let `τ'` be an embedding of an extension `M` of `L` into a
separably closed field, over an extension `F` of `K`. Then the restriction of `τ'` to `L` extends
along `ι` to `E`. For the completions `F = K_v` and `M = L_w`, this extends an embedding of `L_w` to
the separable closure of `K`. -/
theorem IsSepClosed.exists_apply_eq_apply_algebraMap_of_isSeparable {K L E F M Ω : Type*} [Field K]
    [Field L] [Field E] [Field F] [Field M] [Field Ω] [Algebra K L] [Algebra K E] [Algebra K F]
    [Algebra K M] [Algebra F M] [IsScalarTower K F M] [Algebra L M] [IsScalarTower K L M]
    [Algebra K Ω] [Algebra F Ω] [IsScalarTower K F Ω] [IsSepClosed Ω] (ι : L →ₐ[K] E)
    [Algebra.IsSeparable ι.fieldRange E] (τ' : M →ₐ[F] Ω) :
    ∃ τ : E →ₐ[K] Ω, ∀ x, τ (ι x) = τ' (algebraMap L M x) := by
  obtain ⟨τ, hτ⟩ := IsSepClosed.exists_comp_eq_of_isSeparable ι
    ((τ'.restrictScalars K).comp (IsScalarTower.toAlgHom K L M))
  exact ⟨τ, fun x ↦ by simpa using DFunLike.congr_fun hτ x⟩

/-- **The product over the `n`-th roots of a unit `a`**: if `n` is invertible in a separably closed
field, then `∏ (c - x) = c ^ n - a`, where `x` runs through the units with `x ^ n = a`. -/
theorem IsSepClosed.prod_units_pow_eq_sub {K : Type*} [Field K] [IsSepClosed K] {n : ℕ}
    (hn : (n : K) ≠ 0) (a : Kˣ) [Fintype {x : Kˣ // x ^ n = a}] (c : K) :
    ∏ x : {x : Kˣ // x ^ n = a}, (c - (x : Kˣ)) = c ^ n - a := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have hroots : Polynomial.nthRoots n (a : K) =
      Finset.univ.val.map fun x : {x : Kˣ // x ^ n = a} ↦ ((x : Kˣ) : K) := by
    refine (Multiset.Nodup.ext (s := Polynomial.nthRoots n _)
      (Polynomial.nodup_roots (Polynomial.separable_X_pow_sub_C _ hn a.ne_zero))
      ((Finset.nodup _).map (Units.val_injective.comp Subtype.val_injective))).2 fun r ↦ ?_
    simp only [Polynomial.mem_nthRoots hn0, Multiset.mem_map, Finset.mem_val, Finset.mem_univ,
      true_and]
    constructor
    · intro h
      exact ⟨⟨Units.mk0 r fun h0 ↦ a.ne_zero (by rw [← h, h0, zero_pow hn0.ne']),
        Units.ext (by simpa using h)⟩, rfl⟩
    · rintro ⟨⟨x, rfl⟩, rfl⟩
      simp
  have heval := (IsSepClosed.splits_of_separable _
    (Polynomial.separable_X_pow_sub_C _ hn a.ne_zero)).eval_eq_prod_roots_of_monic
    (Polynomial.monic_X_pow_sub_C (a : K) hn0.ne') c
  rw [← Polynomial.nthRoots, hroots, Multiset.map_map] at heval
  simpa using heval.symm

/-- **The Artin–Schreier map `x ↦ x ^ p - x` is onto** a separably closed field of characteristic
`p`, perfect or not: for `p` prime, `X ^ p - X - a` has derivative `-1`, so it is separable and
has a root; for `p = 0` the map is `x ↦ 1 - x`. -/
theorem IsSepClosed.pow_sub_self_surjective (p : ℕ) (K : Type*) [Field K] [IsSepClosed K]
    [CharP K p] : Function.Surjective fun x : K ↦ x ^ p - x := fun a ↦ by
  rcases CharP.char_is_prime_or_zero K p with hp | rfl
  · obtain ⟨x, hx⟩ := IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C' p p (1 : K) (-1)
      (-a) dvd_rfl hp.two_le (neg_ne_zero.mpr one_ne_zero)
    exact ⟨x, by linear_combination hx⟩
  · exact ⟨1 - a, by simp⟩

/-- **Separable elements come from any separably closed field.** In a field `Ω` over `k`, the
elements separable over `k` lie in the image of any embedding over `k` of a separably closed
field: the minimal polynomial of such an element is separable, so it splits in that field. -/
theorem AlgHom.separableClosure_le_fieldRange {k Ω Kbar : Type*} [Field k] [Field Ω]
    [Algebra k Ω] [Field Kbar] [Algebra k Kbar] [IsSepClosed Kbar] (ι : Kbar →ₐ[k] Ω) :
    separableClosure k Ω ≤ ι.fieldRange := fun y hy ↦
  have hy : IsSeparable k y := mem_separableClosure_iff.mp hy
  AlgHom.mem_fieldRange.mpr <| (AlgHom.mem_range ι).mp <|
    hy.isIntegral.mem_range_algHom_of_minpoly_splits (IsSepClosed.splits_codomain _ hy) ι

/-- An embedding over `k` of a separably closed field in a separable extension of `k` is bijective.
Without separability this can fail: the separable closure of an imperfect field `k` is not all of
the algebraic closure of `k`. -/
theorem AlgHom.bijective_of_isSepClosed_of_isSeparable {k Ω Kbar : Type*} [Field k] [Field Ω]
    [Algebra k Ω] [Field Kbar] [Algebra k Kbar] [IsSepClosed Kbar] [Algebra.IsSeparable k Ω]
    (ι : Kbar →ₐ[k] Ω) : Function.Bijective ι :=
  ⟨ι.injective, fun y ↦ ι.separableClosure_le_fieldRange <|
    mem_separableClosure_iff.2 (Algebra.IsSeparable.isSeparable k y)⟩

/-- **Homomorphisms from a separable algebra factor through any separably closed field.** If `M` is
separable over `k`, every homomorphism over `k` from `M` to a field `Ω` factors through any
embedding over `k` of a separably closed field in `Ω`. -/
theorem AlgHom.exists_comp_eq_of_isSepClosed_of_isSeparable {k Ω Kbar M : Type*} [Field k]
    [Field Ω] [Algebra k Ω] [Field Kbar] [Algebra k Kbar] [IsSepClosed Kbar] [Ring M] [Algebra k M]
    [Algebra.IsSeparable k M] (ι : Kbar →ₐ[k] Ω) (κ : M →ₐ[k] Ω) :
    ∃ j : M →ₐ[k] Kbar, ι.comp j = κ :=
  (AlgHom.range_comp_left_of_injective ι ι.injective).ge fun x ↦
    ι.separableClosure_le_fieldRange <| mem_separableClosure_iff.2 <|
      (Algebra.IsSeparable.isSeparable k x).of_dvd <| minpoly.dvd k _ <| by
        rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]

namespace TauCeti

/-- **A quadratic whose derivative is not the zero polynomial has a root in a separably closed
field.** The derivative of `a X² + b X + c` is `2a X + b`, so for `a ≠ 0` the hypothesis
`2 ≠ 0 ∨ b ≠ 0` says exactly that it is a nonzero polynomial. The quadratic may still have a double
root and so fail to be separable, as `X²` does where `2 ≠ 0`. Without the hypothesis the equation
can be `X² = t` for a non-square `t`, which has no solution, over an imperfect separably closed
field of characteristic `2`. -/
theorem exists_quadratic_eq_zero_of_isSepClosed {K : Type*} [Field K] [IsSepClosed K] {a : K}
    (ha : a ≠ 0) (b c : K) (h : (2 : K) ≠ 0 ∨ b ≠ 0) :
    ∃ x : K, a * (x * x) + b * x + c = 0 := by
  rcases ne_or_eq (2 : K) 0 with h2 | h2
  · have : NeZero (2 : K) := ⟨h2⟩
    exact exists_quadratic_eq_zero ha (IsSepClosed.isSquare _)
  · obtain ⟨x, hx⟩ := IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C (n := 2) a b c
      (mod_cast h2) le_rfl (h.resolve_left (· h2))
    exact ⟨x, by linear_combination hx⟩

/-- **A separable closure of `K` is a separable closure of every intermediate extension `L`**:
separable closedness is a property of the field alone, and separability over `K` implies
separability over `L`. -/
theorem isSepClosure_tower_top (K L E : Type*) [Field K] [Field L] [Field E] [Algebra K L]
    [Algebra K E] [Algebra L E] [IsScalarTower K L E] [IsSepClosure K E] : IsSepClosure L E :=
  ⟨IsSepClosure.sep_closed K, Algebra.isSeparable_tower_top_of_isSeparable K L E⟩

/-- **A separably closed algebraic extension of a perfect field is Galois**: it is separable, so
it is a separable closure. -/
instance (priority := 100) isGalois_of_isSepClosed (k L : Type*) [Field k] [PerfectField k]
    [Field L] [Algebra k L] [Algebra.IsAlgebraic k L] [IsSepClosed L] : IsGalois k L := by
  have : Algebra.IsSeparable k L := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : IsSepClosure k L := ⟨inferInstance, inferInstance⟩
  infer_instance

end TauCeti

/-- A separably closed field contains a root `ω` of `T² + T + 1`, a primitive cube root of unity
away from characteristic `3`: the quadratic `T² + T + 1` has derivative `2T + 1 ≠ 0`. -/
theorem IsSepClosed.exists_sq_add_add_one_eq_zero (K : Type*) [Field K] [IsSepClosed K] :
    ∃ ω : K, ω ^ 2 + ω + 1 = 0 := by
  obtain ⟨ω, hω⟩ := TauCeti.exists_quadratic_eq_zero_of_isSepClosed one_ne_zero (1 : K) 1
    (.inr one_ne_zero)
  exact ⟨ω, by linear_combination hω⟩

end
