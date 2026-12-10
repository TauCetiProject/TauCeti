/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Free
public import TauCeti.RingTheory.GradedAlgebra.Rescale
public import TauCeti.Algebra.OreExtension.Triangular
public import TauCeti.Algebra.BigOperators.Fin

import TauCeti.Algebra.FreeAlgebra
import TauCeti.Algebra.Star.Free
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Skew derivatives of the free algebra on the simple generators

Let `T = R⟨θᵢ : i ∈ I⟩` be the free algebra on the simple generators of a quantum group and let
`χ : I → I → R` record a bicharacter on the simple roots, `χ i j = χ(αᵢ, αⱼ)`. For a word `x` of
multidegree `β = αᵢ₁ + ⋯ + αᵢₙ` put `χ(αᵢ, β) = χ i i₁ ⋯ χ i iₙ`. Lusztig's skew derivatives are the
linear maps `Lᵢ`, `Rᵢ` of `T` with `Lᵢ θⱼ = Rᵢ θⱼ = δᵢⱼ` and, for homogeneous `x` and `y`,

`Lᵢ (x y) = Lᵢ x · y + χ(αᵢ, |x|) x · Lᵢ y`,
`Rᵢ (x y) = χ(αᵢ, |y|) Rᵢ x · y + x · Rᵢ y`.

The factor `χ(αᵢ, |x|)` is the action on `x` of the diagonal scaling `θⱼ ↦ χ i j θⱼ`, so `Lᵢ` is a
skew derivation of `T` twisted by an algebra endomorphism, and `Rᵢ` is its mirror image under word
reversal. They are the components of the braided coproduct `r(x)` along `θᵢ ⊗ T` and `T ⊗ θᵢ`,
and they compute the bilinear form whose radical defines the positive part `f` of the quantum
group.

## Main definitions

* `TauCeti.freeHalfScale c`: the diagonal scaling `θⱼ ↦ cⱼ θⱼ` of the free algebra, through which
  the torus acts.
* `TauCeti.freeRemove χ i`: the left skew derivative `Lᵢ`, a `TauCeti.SigmaDerivation` for the
  scaling `freeHalfScale (χ i)`.
* `TauCeti.freeRemoveRight χ i`: the right skew derivative `Rᵢ`, the conjugate of `Lᵢ` by word
  reversal.

## Main results

* `TauCeti.freeRemove_ι_mul`: `Lᵢ (θⱼ x) = δᵢⱼ x + χ i j θⱼ Lᵢ x`, the recursion on words.
* `TauCeti.freeRemoveRight_mul`: the twisted Leibniz rule of `Rᵢ`.
* `TauCeti.lift_mul_sub_mul_lift`: in an algebra where `eᵢ`, `f`, `κ`, `κ'` satisfy the torus and
  mixed relations, `[x(e), f] = c (Rₖ(x)(e) κ - κ' Lₖ(x)(e))` for every `x` in the free algebra.
* `TauCeti.freeRemove_freeHalfScale`, `TauCeti.freeRemoveRight_freeHalfScale`: the skew
  derivatives are homogeneous of degree `-αᵢ` for every diagonal scaling.
* `TauCeti.algebraMapInv_freeRemoveRight`: `Lᵢ` and `Rᵢ` have the same constant term.
* `TauCeti.freeRemove_freeRemoveRight`: `Lᵢ Rⱼ = Rⱼ Lᵢ` when `χ i j = χ j i`.
* `TauCeti.freeRemove_ι_pow_succ`: in rank one, `Lᵢ θᵢⁿ⁺¹ = (1 + χ i i + ⋯ + χ i iⁿ) θᵢⁿ`.
* `TauCeti.freeRemove_ι_pow_of_ne`: `Lₖ θᵢⁿ = 0` for `k ≠ i`.
* `TauCeti.freeRemove_prod_ofFn`: on a word,
  `Lₖ θ_𝐣 = ∑_(p, j_p = k) (∏_(c < p) χ(k, j_c)) θ_(𝐣 ∖ p)`.

## Implementation notes

The left skew derivative is the upper-right entry of the algebra map
`x ↦ !![freeHalfScale (χ i) x, Lᵢ x; 0, x]` into `2 × 2` matrices, produced by the universal
property of the free algebra (`TauCeti.SigmaDerivation.ofMatrix`), so its Leibniz rule holds by
construction. The right skew derivative is defined as `x ↦ star (Lᵢ (star x))`, where `star` is
Mathlib's word reversal on the free algebra.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §1.2.
* I. Heckenberger, *Lusztig isomorphisms for Drinfel'd doubles of bosonizations of Nichols
  algebras of diagonal type*, J. Algebra 323 (2010), Lemmas 4.15 and 4.16.
-/

public section

noncomputable section

namespace TauCeti

open FreeAlgebra

variable {R I : Type*} [CommSemiring R]

/-! ### Diagonal scalings -/

/-- The diagonal scaling `θⱼ ↦ cⱼ θⱼ` of the free algebra on the simple generators. On a word of
multidegree `β` it acts by the scalar `c^β`. -/
def freeHalfScale (c : I → R) : FreeAlgebra R I →ₐ[R] FreeAlgebra R I :=
  lift R fun j => c j • ι R j

@[simp]
theorem freeHalfScale_ι (c : I → R) (j : I) : freeHalfScale c (ι R j) = c j • ι R j :=
  lift_ι_apply _ _

/-- When the free generators are homogeneous, rescaling by a character of the degrees
agrees with diagonal scaling by its values on the generator degrees. -/
theorem rescale_toAlgHom_eq_freeHalfScale {G : Type*} [AddMonoid G] [DecidableEq G]
    (𝒯 : G → Submodule R (FreeAlgebra R I)) [GradedAlgebra 𝒯]
    {deg : I → G} (hι : ∀ i, ι R i ∈ 𝒯 (deg i)) (φ : AddChar G R) :
    (GradedAlgebra.rescale 𝒯 φ).toAlgHom = freeHalfScale (fun j => φ (deg j)) := by
  ext j
  simp only [Function.comp_apply, freeHalfScale_ι, GradedAlgHom.coe_toAlgHom,
    GradedAlgebra.rescale_of_mem _ _ (hι j)]

@[simp]
theorem freeHalfScale_one : freeHalfScale (1 : I → R) = AlgHom.id R (FreeAlgebra R I) := by
  ext; simp

theorem freeHalfScale_comp_freeHalfScale (c d : I → R) :
    (freeHalfScale c).comp (freeHalfScale d) = freeHalfScale (c * d) := by
  ext; simp [smul_smul, mul_comm]

@[simp]
theorem freeHalfScale_freeHalfScale (c d : I → R) (x : FreeAlgebra R I) :
    freeHalfScale c (freeHalfScale d x) = freeHalfScale (c * d) x :=
  DFunLike.congr_fun (freeHalfScale_comp_freeHalfScale c d) x

/-- Two diagonal scalings commute. -/
theorem freeHalfScale_comm (c d : I → R) (x : FreeAlgebra R I) :
    freeHalfScale c (freeHalfScale d x) = freeHalfScale d (freeHalfScale c x) := by
  rw [freeHalfScale_freeHalfScale, freeHalfScale_freeHalfScale, mul_comm]

/-- A diagonal scaling does not change the constant term. -/
@[simp]
theorem algebraMapInv_freeHalfScale (c : I → R) (x : FreeAlgebra R I) :
    algebraMapInv (freeHalfScale c x) = algebraMapInv x :=
  DFunLike.congr_fun (show algebraMapInv.comp (freeHalfScale c) = algebraMapInv by ext; simp) x

/-- A diagonal scaling multiplies a word by the product of the scalars of its letters. -/
theorem freeHalfScale_list_prod (c : I → R) (u : List I) :
    freeHalfScale c (u.map (ι R)).prod = (u.map c).prod • (u.map (ι R)).prod := by
  induction u with
  | nil => simp
  | cons j u ih => simp [ih, smul_smul, mul_comm]

/-- Diagonal scalings commute with word reversal. -/
theorem star_freeHalfScale (c : I → R) (x : FreeAlgebra R I) :
    star (freeHalfScale c x) = freeHalfScale c (star x) := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 j => simp [Algebra.smul_def, Algebra.commutes]
  | mul x y hx hy => simp [hx, hy]
  | add x y hx hy => simp [hx, hy]

/-! ### The left skew derivative -/

variable [DecidableEq I]

/-- The algebra map `x ↦ !![freeHalfScale (χ i) x, Lᵢ x; 0, x]` whose upper-right entry is the left
skew derivative `Lᵢ`. -/
private def removeMatrix (χ : I → I → R) (i : I) :
    FreeAlgebra R I →ₐ[R] Matrix (Fin 2) (Fin 2) (FreeAlgebra R I) :=
  lift R fun j => !![χ i j • ι R j, if i = j then 1 else 0; 0, ι R j]

private theorem removeMatrix_shape (χ : I → I → R) (i : I) (x : FreeAlgebra R I) :
    removeMatrix χ i x 0 0 = freeHalfScale (χ i) x ∧ removeMatrix χ i x 1 0 = 0 ∧
      removeMatrix χ i x 1 1 = x := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp [Matrix.algebraMap_matrix_apply]
  | grade1 j => simp [removeMatrix]
  | mul x y hx hy =>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2]
  | add x y hx hy => simp [hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2]

/-- The left skew derivative `Lᵢ` of the free algebra: the skew derivation for the scaling
`θⱼ ↦ χ i j θⱼ` with `Lᵢ θⱼ = δᵢⱼ`. On homogeneous elements its Leibniz rule reads
`Lᵢ (x y) = Lᵢ x · y + χ(αᵢ, |x|) x · Lᵢ y`. -/
def freeRemove (χ : I → I → R) (i : I) : SigmaDerivation (freeHalfScale (χ i)) :=
  SigmaDerivation.ofMatrix (removeMatrix χ i) (fun x => (removeMatrix_shape χ i x).1)
    (fun x => (removeMatrix_shape χ i x).2.2)

variable (χ : I → I → R)

@[simp]
theorem freeRemove_ι (i j : I) : freeRemove χ i (ι R j) = if i = j then 1 else 0 := by
  simp [freeRemove, removeMatrix]

@[simp]
theorem freeRemove_algebraMap (i : I) (r : R) :
    freeRemove χ i (algebraMap R (FreeAlgebra R I) r) = 0 := by
  simp [freeRemove, Matrix.algebraMap_matrix_apply]

/-- The recursion of the left skew derivative on words:
`Lᵢ (θⱼ x) = δᵢⱼ x + χ i j θⱼ Lᵢ x`. -/
theorem freeRemove_ι_mul (i j : I) (x : FreeAlgebra R I) :
    freeRemove χ i (ι R j * x) =
      (if i = j then x else 0) + χ i j • (ι R j * freeRemove χ i x) := by
  rw [SigmaDerivation.leibniz, freeHalfScale_ι, freeRemove_ι, smul_mul_assoc, add_comm]
  split_ifs <;> simp

/-- The left skew derivatives are homogeneous of degree `-αᵢ`: for every diagonal scaling,
`Lᵢ (c · x) = cᵢ (c · Lᵢ x)`. -/
theorem freeRemove_freeHalfScale (i : I) (c : I → R) (x : FreeAlgebra R I) :
    freeRemove χ i (freeHalfScale c x) = c i • freeHalfScale c (freeRemove χ i x) := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 j =>
    simp only [freeHalfScale_ι, map_smul, freeRemove_ι]
    split_ifs with h
    · simp [h]
    · simp
  | mul x y hx hy =>
    simp only [map_mul, SigmaDerivation.leibniz, hx, hy, map_add, smul_add, mul_smul_comm,
      smul_mul_assoc, freeHalfScale_comm c (χ i)]
  | add x y hx hy => simp [hx, hy]

/-- The left skew derivatives commute with relabelling the generators along an injective map
`f : J → I`, for the bicharacter pulled back along `f`: `L_(f j) (f x) = f (L_j x)`. -/
theorem freeRemove_lift_ι_comp {J : Type*} [DecidableEq J] {f : J → I}
    (hf : Function.Injective f) (j : J) (x : FreeAlgebra R J) :
    freeRemove χ (f j) (lift R (ι R ∘ f) x) =
      lift R (ι R ∘ f) (freeRemove (fun a b ↦ χ (f a) (f b)) j x) := by
  induction x using FreeAlgebra.induction_ι_mul with
  | one => simp
  | smul r x hx => simp [hx]
  | add x y hx hy => simp [hx, hy]
  | ι_mul k x hx => simp [freeRemove_ι_mul, hx, hf.eq_iff, apply_ite]

/-- In rank one, `Lᵢ θᵢⁿ⁺¹ = (1 + χ i i + ⋯ + χ i iⁿ) θᵢⁿ`. -/
theorem freeRemove_ι_pow_succ (i : I) (n : ℕ) :
    freeRemove χ i (ι R i ^ (n + 1)) = (∑ m ∈ Finset.range (n + 1), χ i i ^ m) • ι R i ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', freeRemove_ι_mul, ih, Finset.sum_range_succ' _ (n + 1)]
    simp [smul_smul, Finset.mul_sum, add_smul, ← pow_succ', add_comm]

/-- A left skew derivative kills every power of a different generator: `Lₖ θᵢⁿ = 0` for `k ≠ i`. -/
theorem freeRemove_ι_pow_of_ne {k i : I} (hki : k ≠ i) (n : ℕ) :
    freeRemove χ k (ι R i ^ n) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', freeRemove_ι_mul, ih]; simp [hki]

/-- The left skew derivative of a word removes one occurrence of its letter, weighted by `χ`
against the letters before it: `Lₖ θ_𝐣 = ∑_(p, j_p = k) (∏_(c < p) χ(k, j_c)) θ_(𝐣 ∖ p)`. -/
theorem freeRemove_prod_ofFn (k : I) {n : ℕ} (j : Fin (n + 1) → I) :
    freeRemove χ k (List.ofFn fun a ↦ ι R (j a)).prod =
      ∑ p, (if k = j p then ∏ c ∈ Finset.Iio p, χ k (j c) else 0) •
        (List.ofFn fun a ↦ ι R (p.removeNth j a)).prod := by
  induction n with
  | zero =>
    have h0 : Finset.Iio (0 : Fin 1) = ∅ := by ext c; simp
    simp [h0]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, freeRemove_ι_mul, ih, Finset.mul_sum, Finset.smul_sum]
    conv_rhs => rw [Fin.sum_univ_succ]
    congr 1
    · have h0 : Finset.Iio (0 : Fin (n + 2)) = ∅ := by ext c; simp
      simp only [h0, Finset.prod_empty, Fin.removeNth_zero]
      split_ifs <;> simp [Fin.tail]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Fin.prod_Iio_succ, List.ofFn_succ, List.prod_cons, mul_smul_comm, smul_smul]
      simp only [Fin.removeNth_apply, Fin.succ_succAbove_zero, Fin.succ_succAbove_succ]
      split_ifs <;> simp [mul_comm]

/-! ### The right skew derivative -/

/-- The right skew derivative `Rᵢ` of the free algebra, the conjugate of the left skew derivative
by word reversal: `Rᵢ θⱼ = δᵢⱼ` and, on homogeneous elements,
`Rᵢ (x y) = χ(αᵢ, |y|) Rᵢ x · y + x · Rᵢ y`. -/
def freeRemoveRight (i : I) : FreeAlgebra R I →ₗ[R] FreeAlgebra R I where
  toFun x := star (freeRemove χ i (star x))
  map_add' x y := by simp
  map_smul' r x := by simp

theorem freeRemoveRight_eq_star (i : I) (x : FreeAlgebra R I) :
    freeRemoveRight χ i x = star (freeRemove χ i (star x)) :=
  (rfl)

/-- Word reversal exchanges the two skew derivatives. -/
theorem freeRemove_star (i : I) (x : FreeAlgebra R I) :
    freeRemove χ i (star x) = star (freeRemoveRight χ i x) := by
  rw [freeRemoveRight_eq_star, star_star]

/-- The mirror of `freeRemove_star`: `Rᵢ (star x) = star (Lᵢ x)`. -/
theorem freeRemoveRight_star (i : I) (x : FreeAlgebra R I) :
    freeRemoveRight χ i (star x) = star (freeRemove χ i x) := by
  rw [freeRemoveRight_eq_star, star_star]

@[simp]
theorem freeRemoveRight_ι (i j : I) : freeRemoveRight χ i (ι R j) = if i = j then 1 else 0 := by
  rw [freeRemoveRight_eq_star, star_ι, freeRemove_ι]
  split_ifs <;> simp

@[simp]
theorem freeRemoveRight_algebraMap (i : I) (r : R) :
    freeRemoveRight χ i (algebraMap R (FreeAlgebra R I) r) = 0 := by
  simp [freeRemoveRight_eq_star]

@[simp]
theorem freeRemoveRight_one (i : I) : freeRemoveRight χ i 1 = 0 := by
  simp [freeRemoveRight_eq_star]

/-- The twisted Leibniz rule of the right skew derivative:
`Rᵢ (x y) = x Rᵢ y + Rᵢ x · (χ i) · y`, where `(χ i) · y` is the scaling `θⱼ ↦ χ i j θⱼ`. -/
theorem freeRemoveRight_mul (i : I) (x y : FreeAlgebra R I) :
    freeRemoveRight χ i (x * y) =
      x * freeRemoveRight χ i y + freeRemoveRight χ i x * freeHalfScale (χ i) y := by
  simp [freeRemoveRight_eq_star, SigmaDerivation.leibniz, star_freeHalfScale, add_comm]

/-! ### Commutators of words with skew-derivation targets -/

omit [DecidableEq I] in
/-- If `κ eᵢ = cᵢ eᵢ κ` for every `i`, then `κ x(e) = (c · x)(e) κ` for every `x` in the free
algebra, where `c · x` is the diagonal scaling `θⱼ ↦ cⱼ θⱼ`. -/
theorem mul_lift_eq_lift_freeHalfScale_mul {A : Type*} [Semiring A] [Algebra R A] {e : I → A}
    {κ : A} (c : I → R) (hκ : ∀ i, κ * e i = c i • (e i * κ)) (x : FreeAlgebra R I) :
    κ * lift R e x = lift R e (freeHalfScale c x) * κ := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp [Algebra.commutes]
  | grade1 i => simp [hκ i]
  | mul x y hx hy => rw [map_mul, ← mul_assoc, hx, mul_assoc, hy, map_mul, map_mul, mul_assoc]
  | add x y hx hy => rw [map_add, mul_add, hx, hy, map_add, map_add, add_mul]

omit [DecidableEq I] in
/-- If `eᵢ κ' = cᵢ κ' eᵢ` for every `i`, then `x(e) κ' = κ' (c · x)(e)` for every `x` in the free
algebra. -/
theorem lift_mul_eq_mul_lift_freeHalfScale {A : Type*} [Semiring A] [Algebra R A] {e : I → A}
    {κ' : A} (c : I → R) (hκ' : ∀ i, e i * κ' = c i • (κ' * e i)) (x : FreeAlgebra R I) :
    lift R e x * κ' = κ' * lift R e (freeHalfScale c x) := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp [Algebra.commutes]
  | grade1 i => simp [hκ' i]
  | mul x y hx hy => rw [map_mul, mul_assoc, hy, ← mul_assoc, hx, map_mul, map_mul, mul_assoc]
  | add x y hx hy => rw [map_add, add_mul, hx, hy, map_add, map_add, mul_add]

/-- **The commutator of a word in the `eᵢ` with a lowering generator.** Let `κ`, `κ'` be elements
of an algebra `A` with `κ eᵢ = χ k i eᵢ κ` and `eᵢ κ' = χ k i κ' eᵢ`, and let
`eᵢ f - f eᵢ = δₖᵢ c (κ - κ')`. Then for every `x` in the free algebra,
`x(e) f - f x(e) = c (Rₖ(x)(e) κ - κ' Lₖ(x)(e))`, with `Lₖ`, `Rₖ` the left and right skew
derivatives for `χ`. -/
theorem lift_mul_sub_mul_lift {A : Type*} [Ring A] [Algebra R A] {e : I → A} {k : I} {κ κ' f : A}
    {c : R} (hκ : ∀ i, κ * e i = χ k i • (e i * κ)) (hκ' : ∀ i, e i * κ' = χ k i • (κ' * e i))
    (hcomm : ∀ i, e i * f - f * e i = if k = i then c • (κ - κ') else 0) (x : FreeAlgebra R I) :
    lift R e x * f - f * lift R e x =
      c • (lift R e (freeRemoveRight χ k x) * κ - κ' * lift R e (freeRemove χ k x)) := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp [Algebra.commutes]
  | grade1 i =>
    rw [lift_ι_apply, hcomm i, freeRemoveRight_ι, freeRemove_ι]
    split_ifs <;> simp
  | mul x y hx hy =>
    have hxy : lift R e (x * y) * f - f * lift R e (x * y) =
        lift R e x * (lift R e y * f - f * lift R e y) +
          (lift R e x * f - f * lift R e x) * lift R e y := by
      simp only [map_mul, mul_sub, sub_mul, mul_assoc]; abel
    rw [hxy, hx, hy, freeRemoveRight_mul, SigmaDerivation.leibniz]
    simp only [map_add, map_mul, mul_smul_comm, smul_mul_assoc, ← smul_add, mul_sub, sub_mul,
      mul_assoc, mul_lift_eq_lift_freeHalfScale_mul (χ k) hκ y, ← mul_assoc (lift R e x) κ',
      lift_mul_eq_mul_lift_freeHalfScale (χ k) hκ', add_mul, mul_add]
    congr 1
    abel
  | add x y hx hy =>
    have hxy : lift R e (x + y) * f - f * lift R e (x + y) =
        (lift R e x * f - f * lift R e x) + (lift R e y * f - f * lift R e y) := by
      simp only [map_add, add_mul, mul_add]; abel
    rw [hxy, hx, hy, ← smul_add, map_add, map_add, map_add, map_add, add_mul, mul_add]
    congr 1
    abel

/-- The recursion of the right skew derivative on words:
`Rᵢ (x θⱼ) = δᵢⱼ x + χ i j Rᵢ x θⱼ`. -/
theorem freeRemoveRight_mul_ι (i j : I) (x : FreeAlgebra R I) :
    freeRemoveRight χ i (x * ι R j) =
      (if i = j then x else 0) + χ i j • (freeRemoveRight χ i x * ι R j) := by
  rw [freeRemoveRight_mul, freeRemoveRight_ι, freeHalfScale_ι, mul_smul_comm]
  split_ifs <;> simp

/-- The right skew derivatives are homogeneous of degree `-αᵢ`: for every diagonal scaling,
`Rᵢ (c · x) = cᵢ (c · Rᵢ x)`. -/
theorem freeRemoveRight_freeHalfScale (i : I) (c : I → R) (x : FreeAlgebra R I) :
    freeRemoveRight χ i (freeHalfScale c x) = c i • freeHalfScale c (freeRemoveRight χ i x) := by
  rw [freeRemoveRight_eq_star, freeRemoveRight_eq_star, star_freeHalfScale,
    freeRemove_freeHalfScale, FreeAlgebra.star_smul, star_freeHalfScale]

/-- The two skew derivatives have the same constant term: both read off the coefficient of `θᵢ`. -/
theorem algebraMapInv_freeRemoveRight (i : I) (x : FreeAlgebra R I) :
    algebraMapInv (freeRemoveRight χ i x) = algebraMapInv (freeRemove χ i x) := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 j =>
    simp only [freeRemoveRight_ι, freeRemove_ι]
  | mul x y hx hy =>
    simp [freeRemoveRight_mul, SigmaDerivation.leibniz, hx, hy, mul_comm]
  | add x y hx hy => simp [hx, hy]

/-! ### Commutation of the two skew derivatives -/

/-- **The left and right skew derivatives commute**: `Lᵢ Rⱼ = Rⱼ Lᵢ` whenever
`χ i j = χ j i`. -/
theorem freeRemove_freeRemoveRight {i j : I} (h : χ i j = χ j i) (x : FreeAlgebra R I) :
    freeRemove χ i (freeRemoveRight χ j x) = freeRemoveRight χ j (freeRemove χ i x) := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 k =>
    simp only [freeRemoveRight_ι, freeRemove_ι]
    split_ifs <;> simp
  | mul x y hx hy =>
    simp only [freeRemoveRight_mul, SigmaDerivation.leibniz, map_add, freeRemove_freeHalfScale,
      freeRemoveRight_freeHalfScale, hx, hy, h, mul_smul_comm, smul_mul_assoc]
    abel
  | add x y hx hy => simp [hx, hy]

end TauCeti
