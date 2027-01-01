/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Associated
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Ring.Hom.Defs
-- `MulAut.conj`, for `MonoidHom.iterate_conj_comp_apply`.
public import Mathlib.Algebra.Group.End
-- `SubmonoidClass`, for `MonoidHom.twistedNorm_mem`.
public import Mathlib.Algebra.Group.Submonoid.Defs
-- `Subgroup`, for `MonoidHom.exists_twistedNorm_mul_eq`.
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Range
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Twisted norms

For an endomorphism `τ : M →* M` of a (possibly noncommutative) monoid `M`, the `p`-th **twisted
norm** `MonoidHom.twistedNorm τ p δ` is the ordered product
`δ * τ δ * τ² δ * ... * τ^(p - 1) δ`.

## Main definitions and results

* `MonoidHom.twistedNorm`: the `p`-th twisted norm of `δ` under `τ : M →* M`.
* `MonoidHom.twistedNorm_zero` and `MonoidHom.twistedNorm_succ`: defining recurrence.
* `MonoidHom.twistedNorm_one`: every twisted norm of `1` is `1`.
* `MonoidHom.twistedNorm_eq_pow_of_apply_eq_self`: `N_n(δ) = δ ^ n` when `τ` fixes `δ`.
* `MonoidHom.twistedNorm_mem`: twisted norms of elements of a `τ`-stable submonoid lie in it.
* `MonoidHom.iterate_smul_apply_eq_twistedNorm_smul`: the iterates of `c • φ`, for a function `φ`
  that is equivariant along `τ`.
* `MonoidHom.iterate_apply_eq_twistedNorm_smul`: if moreover `M` is commutative and `φ v = c • v`,
  then `φ^[n] v = twistedNorm τ n c • v`.
* `MonoidHom.iterate_mul_map_eq_twistedNorm_mul`: the iterates of `x ↦ c * τ x` are
  `v ↦ twistedNorm τ i c * τ^[i] v`.
* `MonoidHom.map_twistedNorm`: a monoid homomorphism intertwining `τ` and `τ'` carries
  `twistedNorm τ` to `twistedNorm τ'`.
* `MonoidHom.map_mul_pow_eq_map_twistedNorm_mul_pow`: `(f x * d) ^ n = f (N_n(x)) * d ^ n` when
  `d * f x = f (τ x) * d` for all `x`.
* `MonoidHom.map_twistedNorm_eq_pow`: a monoid homomorphism `f` with `f ∘ τ = f` takes
  `twistedNorm τ r x` to `f x ^ r`.
* `MonoidHom.twistedNorm_eq_list_prod_iterate`: the ordered product of iterates.
* `MonoidHom.twistedNorm_succ'`: the recurrence `N_{p+1}(δ) = N_p(δ) * τ^p δ` at the last factor.
* `MonoidHom.twistedNorm_add`: `N_{m+n}(δ) = N_m(δ) * τ^m (N_n(δ))`.
* `MonoidHom.twistedNorm_mul`: `N_{m * n}` for `τ` is `N_n` for `τ ^ m` after `N_m` for `τ`.
* `MonoidHom.iterate_twistedNorm`: the iterates of `τ` commute with its twisted norms.
* `MonoidHom.twistedNorm_mul_eq_pow_of_iterate_twistedNorm_eq`: `N_{m * r}(δ) = N_m(δ) ^ r` when
  `τ^m` fixes `N_m(δ)`, in particular (`MonoidHom.twistedNorm_mul_eq_pow`) when `τ^m` fixes `δ`.
* `MonoidHom.semiconjBy_twistedNorm`: if `τ^n` fixes `δ`, then `δ * τ (N_n δ) = N_n δ * δ`, that is,
  `δ` semiconjugates `τ (N_n δ)` to `N_n δ`.
* `MonoidHom.iterate_eq_of_twistedNorm_eq_one`: `τ^n` fixes the elements with `N_n(δ) = 1`.
* `MonoidHom.twistedNorm_mul_iterate_of_mul_apply_eq`: if `δ' * τ y = y * δ`, then
  `N_n(δ') * τ^n y = y * N_n(δ)`.
* `MonoidHom.twistedNorm_mul_mul_inv_apply`: covariance under twisted conjugation.
* `MonoidHom.twistedNorm_mul_mul_inv_of_apply_eq_self`: conjugation by an element fixed by `τ`
  commutes with the twisted norm.
* `MonoidHom.twistedNorm_inv_mul_mul_apply_of_iterate_eq`: if `τ^n` fixes `x`, the norm of
  `x⁻¹ * δ * τ x` is `x⁻¹ * N_n(δ) * x`.
* `MonoidHom.twistedNorm_inv_mul_apply`: the twisted norm telescopes on a Lang defect.
* `MonoidHom.exists_twistedNorm_mul_eq`: if `v ↦ x * τ v * x⁻¹` maps a finite subgroup `H` into
  itself and `τ` is injective on `H`, then `u * x`, for `u ∈ H`, and `x` have a common twisted norm.
* `MonoidHom.iterate_conj_comp_apply`: the iterates of the inner twist `v ↦ c * τ v * c⁻¹` are
  `v ↦ twistedNorm τ n c * τ^[n] v * (twistedNorm τ n c)⁻¹`.
* `MonoidHom.iterate_conj_comp_eq_iterate`: that inner twist and `τ` have the same `m * r`-th
  iterate when `τ^m` fixes `c` and `twistedNorm τ m c ^ r = 1`.
* `MonoidHom.twistedNorm_eq_prod_iterate`: in a commutative monoid, `twistedNorm τ p δ` equals
  `∏ i ∈ Finset.range p, τ^[i] δ`.
* `MonoidHom.exists_mul_pow_mul_inv_apply_eq_twistedNorm`: in a commutative group, `δ ^ n` and
  `N_n(δ)` are `τ`-conjugate.
* `MonoidHom.twistedNorm_ringHom_eq_prod_pow`: for a ring endomorphism `σ : R →+* R` of a
  commutative semiring, `twistedNorm (σ : R →* R) p x` equals `∏ i ∈ Finset.range p, (σ ^ i) x`.
* `MonoidHom.isCoprime_of_isCoprime_twistedNorm`: coprimality with a twisted norm of positive
  length descends to the initial factor.
* `MonoidHom.associated_iterate_mul_prod`: iterated multiplicative telescoping for `Associated`
  under an endomorphism of a commutative monoid.
-/

public section

open Finset

namespace MonoidHom

variable {M N : Type*} [Monoid M] [Monoid N]

/-- The **twisted norm** `δ * τ δ * τ² δ * ... * τ^(p - 1) δ` of an element `δ` of a monoid `M`
under an endomorphism `τ : M →* M`. -/
def twistedNorm (τ : M →* M) : ℕ → M → M
  | 0, _ => 1
  | p + 1, δ => δ * τ (twistedNorm τ p δ)

/-- The `0`-th twisted norm is `1`. -/
@[simp]
theorem twistedNorm_zero (τ : M →* M) (δ : M) : twistedNorm τ 0 δ = 1 :=
  (rfl)

/-- The `(p + 1)`-st twisted norm satisfies `N_{p+1}(δ) = δ * τ (N_p(δ))`. -/
@[simp]
theorem twistedNorm_succ (τ : M →* M) (p : ℕ) (δ : M) :
    twistedNorm τ (p + 1) δ = δ * τ (twistedNorm τ p δ) :=
  (rfl)

/-- Every twisted norm of `1` is `1`. -/
@[simp]
theorem twistedNorm_one (τ : M →* M) (p : ℕ) : twistedNorm τ p 1 = 1 := by
  induction p with
  | zero => rfl
  | succ p ih => rw [twistedNorm_succ, ih, map_one, one_mul]

/-- If a submonoid `H` is stable under the endomorphism `τ`, then every twisted norm
`twistedNorm τ p δ` of an element `δ ∈ H` lies in `H`. -/
theorem twistedNorm_mem (τ : M →* M) {S : Type*} [SetLike S M] [SubmonoidClass S M] {H : S}
    (hτ : ∀ x ∈ H, τ x ∈ H) {δ : M} (hδ : δ ∈ H) (p : ℕ) : twistedNorm τ p δ ∈ H := by
  induction p with
  | zero => rw [twistedNorm_zero]; exact one_mem H
  | succ p ih => rw [twistedNorm_succ]; exact mul_mem hδ (hτ _ ih)

/-- Let `φ` be a function on a set with an action of a monoid `M`, with `φ (a • v) = τ a • φ v` for
an endomorphism `τ` of `M`. The `n`-th iterate of `c • φ` is the `n`-th iterate of `φ` scaled by the
twisted norm `c * τ c * ⋯ * τ^(n - 1) c`. The monoid need not be commutative. -/
theorem iterate_smul_apply_eq_twistedNorm_smul {V : Type*} [MulAction M V]
    (τ : M →* M) {φ : V → V} (hφ : ∀ (a : M) (v : V), φ (a • v) = τ a • φ v) (c : M) (n : ℕ)
    (v : V) : (c • φ)^[n] v = τ.twistedNorm n c • φ^[n] v := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih, Pi.smul_apply, hφ, smul_smul,
      twistedNorm_succ]

/-- Let `φ` be a function on a set with an action of a commutative monoid `M`, with
`φ (a • v) = τ a • φ v` for an endomorphism `τ` of `M`. If `φ` acts on `v` as the scalar `c`, then
`φ^[n]` acts on `v` as the twisted norm `c * τ c * ⋯ * τ^(n - 1) c`. -/
theorem iterate_apply_eq_twistedNorm_smul {C V : Type*} [CommMonoid C] [MulAction C V]
    (τ : C →* C) {φ : V → V} (hφ : ∀ (a : C) (v : V), φ (a • v) = τ a • φ v) {c : C} {v : V}
    (hv : φ v = c • v) (n : ℕ) : φ^[n] v = τ.twistedNorm n c • v := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, hφ, hv, smul_smul, twistedNorm_succ,
      mul_comm c]

/-- The iterates of the twisted multiplication `x ↦ c * τ x` are given by the twisted norms of
`c`: `(x ↦ c * τ x)^[i] v = twistedNorm τ i c * τ^[i] v`. -/
theorem iterate_mul_map_eq_twistedNorm_mul (τ : M →* M) (c : M) (i : ℕ) (v : M) :
    (fun x ↦ c * τ x)^[i] v = twistedNorm τ i c * τ^[i] v := by
  simpa only [smul_eq_mul, Pi.smul_def] using
    τ.iterate_smul_apply_eq_twistedNorm_smul (φ := τ)
      (fun a b ↦ by rw [smul_eq_mul, smul_eq_mul, map_mul]) c i v

/-- A monoid homomorphism `f : M →* N` intertwining `τ : M →* M` and `τ' : N →* N` carries
`twistedNorm τ` to `twistedNorm τ'`. -/
theorem map_twistedNorm (f : M →* N) {τ : M →* M} {τ' : N →* N}
    (h : ∀ x : M, f (τ x) = τ' (f x)) (p : ℕ) (δ : M) :
    f (twistedNorm τ p δ) = twistedNorm τ' p (f δ) := by
  induction p with
  | zero => simp
  | succ p ih => rw [twistedNorm_succ, twistedNorm_succ, map_mul, h, ih]

/-- If `d` implements `τ`, that is `d * f x = f (τ x) * d` for a homomorphism `f`, then the powers
of `f x * d` are given by the twisted norms: `(f x * d) ^ n = f (N_n(x)) * d ^ n`. -/
theorem map_mul_pow_eq_map_twistedNorm_mul_pow {τ : M →* M} {f : M →* N} {d : N}
    (hd : ∀ x, d * f x = f (τ x) * d) (x : M) (n : ℕ) :
    (f x * d) ^ n = f (τ.twistedNorm n x) * d ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, twistedNorm_succ, map_mul, pow_succ']
    simp only [mul_assoc]
    rw [← mul_assoc d, hd, mul_assoc]

/-- A monoid homomorphism `f` with `f (τ x) = f x` for all `x` takes the `r`-th twisted norm of `x`
under `τ` to `f x ^ r`. -/
theorem map_twistedNorm_eq_pow {F : Type*} [FunLike F M N] [MonoidHomClass F M N] (f : F)
    {τ : M →* M} (h : ∀ x, f (τ x) = f x) (r : ℕ) (x : M) :
    f (twistedNorm τ r x) = f x ^ r := by
  simpa using (map_mul_pow_eq_map_twistedNorm_mul_pow (f := (f : M →* N)) (d := 1)
    (fun y ↦ by simp [h]) x r).symm

/-- The twisted norm is the ordered product of the first `n` iterates. -/
theorem twistedNorm_eq_list_prod_iterate (τ : M →* M) (n : ℕ) (δ : M) :
    τ.twistedNorm n δ = ((List.range n).map fun k ↦ (⇑τ)^[k] δ).prod := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [twistedNorm_succ, ih, map_list_prod, List.prod_range_succ', List.map_map]
    simp only [Function.iterate_zero_apply, Function.iterate_succ_apply']
    rfl

/-- The `(p + 1)`-st twisted norm satisfies the recurrence `N_{p+1}(δ) = N_p(δ) * τ^p δ` at its
last factor. -/
theorem twistedNorm_succ' (τ : M →* M) (p : ℕ) (δ : M) :
    τ.twistedNorm (p + 1) δ = τ.twistedNorm p δ * (⇑τ)^[p] δ := by
  simp only [twistedNorm_eq_list_prod_iterate, List.prod_range_succ]

/-- The twisted norm of length `m + n` is the norm of length `m` times the `m`-th iterate of the
norm of length `n`: `N_{m+n}(δ) = N_m(δ) * τ^m (N_n(δ))`. -/
theorem twistedNorm_add (τ : M →* M) (m n : ℕ) (δ : M) :
    τ.twistedNorm (m + n) δ = τ.twistedNorm m δ * (⇑τ)^[m] (τ.twistedNorm n δ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, twistedNorm_succ, ih, map_mul, twistedNorm_succ, mul_assoc,
      Function.iterate_succ_apply']

/-- **The twisted norm of a twisted norm.** The twisted norm of length `m * n` under `τ` is the
twisted norm of length `n`, under the iterate `τ ^ m`, of the twisted norm of length `m` under `τ`.
So the multiplier of an iterated twisted endomorphism can be computed in two stages. -/
theorem twistedNorm_mul (τ : Monoid.End M) (m n : ℕ) (δ : M) :
    twistedNorm τ (m * n) δ = twistedNorm (τ ^ m : Monoid.End M) n (twistedNorm τ m δ) := by
  induction n with
  | zero => exact (twistedNorm_zero _ _).trans (twistedNorm_zero _ _).symm
  | succ n ih =>
    -- `Monoid.End M` is `M →* M` by definition, with the same coercion to functions. The first step
    -- uses this, because `twistedNorm_add` has the iterates of `τ` as a map of type `M →* M`.
    calc twistedNorm τ (m * (n + 1)) δ
        = twistedNorm τ m δ * (⇑τ)^[m] (twistedNorm τ (m * n) δ) := by
          rw [Nat.mul_succ, Nat.add_comm]
          exact twistedNorm_add τ m (m * n) δ
      _ = twistedNorm τ m δ *
            (τ ^ m : Monoid.End M) (twistedNorm (τ ^ m : Monoid.End M) n (twistedNorm τ m δ)) := by
          rw [ih, Monoid.End.coe_pow]
      _ = twistedNorm (τ ^ m : Monoid.End M) (n + 1) (twistedNorm τ m δ) :=
          (twistedNorm_succ _ n _).symm

/-- The iterates of `τ` commute with the twisted norms of `τ`. -/
theorem iterate_twistedNorm (τ : M →* M) (m n : ℕ) (δ : M) :
    (⇑τ)^[m] (τ.twistedNorm n δ) = τ.twistedNorm n ((⇑τ)^[m] δ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, map_twistedNorm τ fun _ ↦ rfl,
      Function.iterate_succ_apply']

/-- If `τ^m` fixes the twisted norm of `δ` of length `m`, the twisted norm of `δ` of length `m * r`
is the `r`-th power of the one of length `m`. -/
theorem twistedNorm_mul_eq_pow_of_iterate_twistedNorm_eq (τ : M →* M) {m : ℕ} {δ : M}
    (hδ : (⇑τ)^[m] (τ.twistedNorm m δ) = τ.twistedNorm m δ) (r : ℕ) :
    τ.twistedNorm (m * r) δ = τ.twistedNorm m δ ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ, add_comm, twistedNorm_add, ih, iterate_map_pow, hδ, pow_succ']

/-- If `τ^m` fixes `δ`, the twisted norm of `δ` of length `m * r` is the `r`-th power of its
twisted norm of length `m`. -/
theorem twistedNorm_mul_eq_pow (τ : M →* M) {m : ℕ} {δ : M} (hδ : (⇑τ)^[m] δ = δ) (r : ℕ) :
    τ.twistedNorm (m * r) δ = τ.twistedNorm m δ ^ r :=
  τ.twistedNorm_mul_eq_pow_of_iterate_twistedNorm_eq (by rw [iterate_twistedNorm, hδ]) r

/-- The twisted norm of an element fixed by the endomorphism is its ordinary power. -/
theorem twistedNorm_eq_pow_of_apply_eq_self (τ : M →* M) {δ : M} (hδ : τ δ = δ) (n : ℕ) :
    τ.twistedNorm n δ = δ ^ n := by
  simpa only [one_mul, twistedNorm_succ, twistedNorm_zero, map_one, mul_one] using
    τ.twistedNorm_mul_eq_pow (m := 1) (by rwa [Function.iterate_one]) n

/-- If `τ^n` fixes `δ`, then `δ * τ (N_n δ) = N_n δ * δ` for the twisted norm `N_n` of length `n`:
`δ` semiconjugates `τ (N_n δ)` to `N_n δ`. -/
theorem semiconjBy_twistedNorm (τ : M →* M) {n : ℕ} {δ : M} (hδ : (⇑τ)^[n] δ = δ) :
    SemiconjBy δ (τ (τ.twistedNorm n δ)) (τ.twistedNorm n δ) := by
  rw [SemiconjBy, ← twistedNorm_succ, twistedNorm_succ', hδ]

/-- An element of twisted norm `1` of length `n` is fixed by `τ^n`. -/
theorem iterate_eq_of_twistedNorm_eq_one (τ : M →* M) {n : ℕ} {δ : M}
    (hδ : τ.twistedNorm n δ = 1) : (⇑τ)^[n] δ = δ := by
  have h := τ.twistedNorm_succ' n δ
  rw [twistedNorm_succ, hδ, map_one, mul_one, one_mul] at h
  exact h.symm

/-- If `y` intertwines `δ` and `δ'` up to the twist by `τ`, that is `δ' * τ y = y * δ`, then `y`
intertwines their twisted norms of length `n` up to the twist by `τ^n`. -/
theorem twistedNorm_mul_iterate_of_mul_apply_eq (τ : M →* M) {y δ δ' : M} (h : δ' * τ y = y * δ)
    (n : ℕ) : τ.twistedNorm n δ' * (⇑τ)^[n] y = y * τ.twistedNorm n δ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [twistedNorm_succ, twistedNorm_succ, Function.iterate_succ_apply', mul_assoc, ← map_mul, ih,
      map_mul, ← mul_assoc, h, mul_assoc]

/-- The norm carries a twist by `y` for `τ` to a twist by `y` for the `n`-th iterate of `τ`. -/
theorem twistedNorm_mul_mul_inv_apply {G : Type*} [Group G] (τ : G →* G) (n : ℕ) (y δ : G) :
    τ.twistedNorm n (y * δ * (τ y)⁻¹) = y * τ.twistedNorm n δ * ((⇑τ)^[n] y)⁻¹ :=
  eq_mul_inv_of_mul_eq (τ.twistedNorm_mul_iterate_of_mul_apply_eq (inv_mul_cancel_right _ _) n)

/-- Conjugation by an element fixed by `τ` commutes with the twisted norm for `τ`. -/
theorem twistedNorm_mul_mul_inv_of_apply_eq_self {G : Type*} [Group G] (τ : G →* G) {y : G}
    (hy : τ y = y) (n : ℕ) (δ : G) :
    τ.twistedNorm n (y * δ * y⁻¹) = y * τ.twistedNorm n δ * y⁻¹ := by
  simpa only [hy, Function.iterate_fixed hy] using twistedNorm_mul_mul_inv_apply τ n y δ

/-- If `τ^n` fixes `x`, the twisted norm of the twisted conjugate `x⁻¹ * δ * τ x` is the conjugate
of the twisted norm of `δ` by `x`. -/
theorem twistedNorm_inv_mul_mul_apply_of_iterate_eq {G : Type*} [Group G] (τ : G →* G) {n : ℕ}
    {x : G} (hx : (⇑τ)^[n] x = x) (δ : G) :
    τ.twistedNorm n (x⁻¹ * δ * τ x) = x⁻¹ * τ.twistedNorm n δ * x := by
  simpa [hx] using τ.twistedNorm_mul_mul_inv_apply n x⁻¹ δ

/-- The twisted norm of the left Lang defect `x⁻¹ * τ x` telescopes to the defect for `τ^[n]`. -/
@[simp] theorem twistedNorm_inv_mul_apply {G : Type*} [Group G] (τ : G →* G) (n : ℕ) (x : G) :
    τ.twistedNorm n (x⁻¹ * τ x) = x⁻¹ * (⇑τ)^[n] x := by
  rw [twistedNorm_eq_list_prod_iterate]
  simpa only [div_eq_mul_inv, inv_inv, Function.iterate_zero_apply, Function.iterate_succ_apply,
    iterate_map_mul, iterate_map_inv] using List.prod_range_div' n (fun k ↦ ((⇑τ)^[k] x)⁻¹)

/-- The iterates of the inner twist `v ↦ c * τ v * c⁻¹` of an endomorphism `τ` of a group are
its iterates conjugated by the twisted norms of `c`:
`(v ↦ c * τ v * c⁻¹)^[n] v = N_n(c) * τ^n v * N_n(c)⁻¹`. -/
theorem iterate_conj_comp_apply {G : Type*} [Group G] (τ : G →* G) (c : G) (n : ℕ) (v : G) :
    (⇑((MulAut.conj c : G →* G).comp τ))^[n] v =
      τ.twistedNorm n c * (⇑τ)^[n] v * (τ.twistedNorm n c)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    simp [twistedNorm_succ, mul_assoc]

/-- **Multiplication by an element of a finite normalized subgroup does not change some twisted
norm.** Let `H` be a finite subgroup which `v ↦ x * τ v * x⁻¹` maps into itself, and on which `τ` is
injective. For `u ∈ H` there is `n ≠ 0` with `N_n(u * x) = N_n(x)`. -/
theorem exists_twistedNorm_mul_eq {G : Type*} [Group G] {τ : G →* G} {H : Subgroup G} [Finite H]
    (hτ : Set.InjOn τ H) {x : G} (hx : ∀ v ∈ H, x * τ v * x⁻¹ ∈ H) {u : G} (hu : u ∈ H) :
    ∃ n ≠ 0, τ.twistedNorm n (u * x) = τ.twistedNorm n x := by
  -- The quotients `N_n(u * x) * N_n(x)⁻¹` are the orbit of `1` under a permutation `φ` of `H`.
  let φ : H → H := fun v ↦ ⟨u * (x * τ v * x⁻¹), H.mul_mem hu (hx v v.property)⟩
  have hφ : Function.Injective φ := fun v w h ↦ Subtype.ext <| hτ v.property w.property <| by
    simpa [φ] using congrArg Subtype.val h
  have key (n : ℕ) : τ.twistedNorm n (u * x) = φ^[n] 1 * τ.twistedNorm n x := by
    induction n with
    | zero => simp
    | succ n ih => simp [Function.iterate_succ_apply', φ, twistedNorm_succ, ih, mul_assoc]
  obtain ⟨n, hn, h⟩ := hφ.mem_periodicPts 1
  exact ⟨n, hn.ne', by rw [key, h.eq, OneMemClass.coe_one, one_mul]⟩

/-- If `τ^m` fixes `c` and the twisted norm `N_m(c)` has `r`-th power `1`, the inner twist
`v ↦ c * τ v * c⁻¹` of `τ` has the same `m * r`-th iterate as `τ`. -/
theorem iterate_conj_comp_eq_iterate {G : Type*} [Group G] (τ : G →* G) {c : G} {m r : ℕ}
    (hc : (⇑τ)^[m] c = c) (hr : τ.twistedNorm m c ^ r = 1) :
    (⇑((MulAut.conj c : G →* G).comp τ))^[m * r] = (⇑τ)^[m * r] :=
  funext fun v ↦ by
    rw [iterate_conj_comp_apply, twistedNorm_mul_eq_pow τ hc, hr, one_mul, inv_one, mul_one]

/-- In a commutative monoid, the twisted norm equals `∏ i ∈ range p, τ^[i] δ`. -/
theorem twistedNorm_eq_prod_iterate {C : Type*} [CommMonoid C] (τ : C →* C) (p : ℕ) (δ : C) :
    twistedNorm τ p δ = ∏ i ∈ range p, τ^[i] δ := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [twistedNorm_succ]
    simp [ih, map_prod, prod_range_succ', mul_comm, Function.iterate_succ_apply']

/-- In a commutative group the power `δ ^ n` and the twisted norm `N_n(δ)` are `τ`-conjugate: they
differ by an element of the form `y * (τ y)⁻¹`. -/
theorem exists_mul_pow_mul_inv_apply_eq_twistedNorm {G : Type*} [CommGroup G] (τ : G →* G) (n : ℕ)
    (δ : G) : ∃ y, y * δ ^ n * (τ y)⁻¹ = τ.twistedNorm n δ := by
  induction n with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih
    refine ⟨y * (τ.twistedNorm n δ)⁻¹, ?_⟩
    rw [twistedNorm_succ, pow_succ, map_mul, map_inv, mul_inv, inv_inv]
    calc _ = y * δ ^ n * (τ y)⁻¹ * (τ.twistedNorm n δ)⁻¹ * (δ * τ (τ.twistedNorm n δ)) := by
          simp only [mul_assoc, mul_comm, mul_left_comm]
      _ = _ := by rw [hy, mul_inv_cancel, one_mul]

/-- For a ring endomorphism `σ` of a commutative semiring, the twisted norm equals
`∏ i ∈ range p, (σ ^ i) x`. -/
theorem twistedNorm_ringHom_eq_prod_pow {R : Type*} [CommSemiring R] (σ : R →+* R) (p : ℕ)
    (x : R) :
    twistedNorm (σ : R →* R) p x = ∏ i ∈ range p, (σ ^ i) x := by
  rw [twistedNorm_eq_prod_iterate]
  refine prod_congr rfl fun i _ ↦ ?_
  simp [RingHom.coe_pow]

/-- Coprimality of `a` with a twisted norm of positive length descends to `z`. -/
theorem isCoprime_of_isCoprime_twistedNorm {R : Type*} [CommSemiring R] {τ : R →* R} {p : ℕ}
    (hp : 0 < p) {a z : R} (h : IsCoprime a (τ.twistedNorm p z)) : IsCoprime a z := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [twistedNorm_succ] at h
  exact h.of_mul_right_left

/-- Iterated multiplicative telescoping: if an endomorphism `φ` of a commutative monoid sends
`τ` to `μ` and `μ` is associated to `τ * e`, then `φ^[a] μ` is associated to
`τ * ∏ b ∈ Finset.range (a + 1), φ^[b] e` for every `a : ℕ`. -/
theorem associated_iterate_mul_prod {R : Type*} [CommMonoid R] (φ : R →* R) {μ τ e : R}
    (hφτ : φ τ = μ) (hassoc : Associated μ (τ * e)) (a : ℕ) :
    Associated (φ^[a] μ) (τ * ∏ b ∈ Finset.range (a + 1), φ^[b] e) := by
  let ψ : Associates R →* Associates R := Associates.map φ
  have hmk : ∀ k (r : R), ψ^[k] (Associates.mk r) = Associates.mk (φ^[k] r) := fun k r ↦
    (Function.Semiconj.iterate_right (fun x ↦ Associates.map_mk φ x) k r).symm
  have hτ : ψ (Associates.mk τ) = Associates.mk τ * Associates.mk e := by
    rw [Associates.map_mk, hφτ, Associates.mk_mul_mk]
    exact Associates.mk_eq_mk_iff_associated.mpr hassoc
  have hsc : Function.Semiconj (Associates.mk τ * ·) (fun y ↦ Associates.mk e * ψ y) ψ :=
    fun y ↦ by simp only [map_mul, hτ]; ac_rfl
  have hiter := hsc.iterate_right (a + 1) 1
  rw [mul_one, ψ.iterate_mul_map_eq_twistedNorm_mul, ψ.twistedNorm_eq_prod_iterate,
    iterate_map_one, mul_one, hmk, Function.iterate_succ_apply, hφτ] at hiter
  simp_rw [hmk, Associates.finsetProd_mk] at hiter
  rw [Associates.mk_mul_mk] at hiter
  exact Associates.mk_eq_mk_iff_associated.mp hiter.symm

end MonoidHom
