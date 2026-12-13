/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Combinatorics.Expanders.RotationMap.Spectral

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Convex.DoublyStochasticMatrix
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic

/-!
# The tensor product of rotation maps

For rotation maps `R : V × P → V × P` and `S : W × Q → W × Q`, the tensor product
`TauCeti.rotationTensor R S` is the rotation map on `V × W` with ports `P × Q` that moves both
coordinates at once: along the port `(i, j)` it follows `R` from the first coordinate along `i`
and `S` from the second along `j`. It is involutive when `R` and `S` are
(`TauCeti.rotationTensor_involutive`). Its adjacency counts and its normalized adjacency matrix
are the Kronecker products of those of `R` and `S` (`TauCeti.adjCount_rotationTensor`,
`TauCeti.normAdj_rotationTensor`).

The spectral parameter of the product is the larger of the two parameters: for involutive `R`
and `S` with nonempty vertex and port types, `λ(R ⊗ S) = max (λ(R), λ(S))`
(`TauCeti.secondEigenvalue_rotationTensor`). The upper bound
`TauCeti.secondEigenvalue_rotationTensor_le` needs no nonemptiness. The lower bounds
`TauCeti.secondEigenvalue_le_secondEigenvalue_rotationTensor_left` and
`TauCeti.secondEigenvalue_le_secondEigenvalue_rotationTensor_right` need neither map to be
involutive: a zero-sum vector on one factor, tensored with the normalized constant vector on the
other, has the same quadratic form for the product.

## Implementation notes

Instead of the tensor eigenbasis of Reingold–Vadhan–Wigderson, the upper bound splits a zero-sum
vector `x` on `V × W` as `x = u + r`, where `u (v, w) = g w` with `g w` the average of `x` over
the first coordinate, and `r` has sum zero along the first coordinate for each second coordinate.
The Kronecker product `normAdj R ⊗ₖ normAdj S` maps `u` to a vector constant along the first
coordinate and `r` to one with sums zero along it, so the cross terms vanish. On `u` the quadratic
form is `|V|` times that of `normAdj S` at `g`, which has sum zero, so it is bounded by `λ(S)`. On
`r`, `normAdj S` acting on the second coordinate does not increase the sum of squares, since it is
doubly stochastic, and `normAdj R` acting on the first shrinks it by `λ(R)`.

## References

* O. Reingold, S. Vadhan and A. Wigderson, *Entropy waves, the zig-zag graph product, and new
  constant-degree expanders*, Annals of Mathematics 155 (2002), §2.3 and Proposition 2.4.
  [arXiv:math/0406038](https://arxiv.org/abs/math/0406038)
-/

public section

open scoped BigOperators Matrix Kronecker

namespace TauCeti

variable {V W P Q : Type*}

/-- The tensor product of `R` (vertices `V`, ports `P`) and `S` (vertices `W`, ports `Q`): from
`(v, w)` along the port `(i, j)`, it moves `v` along `i` by `R` and `w` along `j` by `S`, and
returns the two arrival ports. -/
def rotationTensor (R : V × P → V × P) (S : W × Q → W × Q) :
    (V × W) × (P × Q) → (V × W) × (P × Q) :=
  fun x ↦
    let a := R (x.1.1, x.2.1)
    let b := S (x.1.2, x.2.2)
    ((a.1, b.1), (a.2, b.2))

/-- The tensor product follows `R` in the first coordinate and `S` in the second. -/
@[simp] theorem rotationTensor_apply (R : V × P → V × P) (S : W × Q → W × Q) (v : V) (w : W)
    (i : P) (j : Q) :
    rotationTensor R S ((v, w), (i, j)) =
      (((R (v, i)).1, (S (w, j)).1), ((R (v, i)).2, (S (w, j)).2)) := (rfl)

/-- The tensor product of two involutive rotation maps is involutive. -/
theorem rotationTensor_involutive {R : V × P → V × P} {S : W × Q → W × Q}
    (hR : Function.Involutive R) (hS : Function.Involutive S) :
    Function.Involutive (rotationTensor R S) := by
  rintro ⟨⟨v, w⟩, i, j⟩
  simp only [rotationTensor_apply, Prod.mk.eta, hR _, hS _]

variable [Fintype P] [Fintype Q]

/-- The adjacency counts of the tensor product are the Kronecker product of the adjacency counts
of the factors. -/
theorem adjCount_rotationTensor [DecidableEq V] [DecidableEq W] (R : V × P → V × P)
    (S : W × Q → W × Q) : adjCount (rotationTensor R S) = adjCount R ⊗ₖ adjCount S := by
  ext ⟨v, w⟩ ⟨v', w'⟩
  rw [adjCount_apply, Matrix.kroneckerMap_apply, adjCount_apply, adjCount_apply,
    ← Finset.card_product, ← Finset.filter_product, Finset.univ_product_univ]
  refine congrArg Finset.card (Finset.filter_congr fun ⟨i, j⟩ _ ↦ ?_)
  rw [rotationTensor_apply, Prod.mk.injEq]

/-- The normalized adjacency matrix of the tensor product is the Kronecker product of the
normalized adjacency matrices of the factors (Reingold–Vadhan–Wigderson, §2.3). -/
theorem normAdj_rotationTensor [DecidableEq V] [DecidableEq W] (R : V × P → V × P)
    (S : W × Q → W × Q) : normAdj (rotationTensor R S) = normAdj R ⊗ₖ normAdj S := by
  ext ⟨v, w⟩ ⟨v', w'⟩
  rw [normAdj_apply, adjCount_rotationTensor, Matrix.kroneckerMap_apply,
    Matrix.kroneckerMap_apply, normAdj_apply, normAdj_apply, Fintype.card_prod]
  push_cast
  rw [div_mul_div_comm]

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The quadratic form of the tensor product at a product vector `(v, w) ↦ u v * y w` is the
product of the quadratic forms of the factors, so it is bounded by the spectral parameter of the
tensor product when the product vector has sum zero and sum of squares at most one. -/
private theorem abs_mul_le_secondEigenvalue_rotationTensor (R : V × P → V × P)
    (S : W × Q → W × Q) {u : V → ℝ} {y : W → ℝ} (h0 : (∑ v, u v) * ∑ w, y w = 0)
    (h1 : (∑ v, u v ^ 2) * ∑ w, y w ^ 2 ≤ 1) :
    |(u ⬝ᵥ (normAdj R *ᵥ u)) * (y ⬝ᵥ (normAdj S *ᵥ y))| ≤
      secondEigenvalue (rotationTensor R S) := by
  rw [← Matrix.mul_dotProduct_kronecker_mulVec_mul, ← normAdj_rotationTensor]
  refine abs_dotProduct_normAdj_mulVec_le_secondEigenvalue _ ?_ ?_
  · simpa [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul] using h0
  · simpa [Fintype.sum_prod_type, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul] using h1

omit [DecidableEq V] [Fintype V] in
/-- The normalized constant vector `w ↦ 1 / √|W|` has sum of squares one, and is fixed by the
normalized adjacency matrix when there is a port, so its quadratic form is one. -/
private theorem sum_sq_and_dotProduct_normAdj_mulVec_const [Nonempty W] [Nonempty Q]
    (S : W × Q → W × Q) :
    (∑ _w : W, ((√(Fintype.card W : ℝ))⁻¹) ^ 2 = 1) ∧
      (fun _ : W ↦ (√(Fintype.card W : ℝ))⁻¹) ⬝ᵥ
        (normAdj S *ᵥ fun _ ↦ (√(Fintype.card W : ℝ))⁻¹) = 1 := by
  have hW : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  have hsum : ∑ _w : W, ((√(Fintype.card W : ℝ))⁻¹) ^ 2 = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_pow, Real.sq_sqrt hW.le,
      mul_inv_cancel₀ hW.ne']
  have hconst : (fun _ : W ↦ (√(Fintype.card W : ℝ))⁻¹) = (√(Fintype.card W : ℝ))⁻¹ • 1 := by
    funext
    simp
  refine ⟨hsum, ?_⟩
  rw [hconst, Matrix.mulVec_smul, normAdj_mulVec_one, ← hconst, ← hsum]
  simp [dotProduct, sq]

/-- With a vertex and a port in the second factor, the spectral parameter of the tensor product is
at least that of the first factor. No involutivity is needed. -/
theorem secondEigenvalue_le_secondEigenvalue_rotationTensor_left [Nonempty W] [Nonempty Q]
    (R : V × P → V × P) (S : W × Q → W × Q) :
    secondEigenvalue R ≤ secondEigenvalue (rotationTensor R S) := by
  rw [secondEigenvalue_le_iff]
  intro x hx hx1
  obtain ⟨hsum, hquad⟩ := sum_sq_and_dotProduct_normAdj_mulVec_const S
  simpa [hquad] using abs_mul_le_secondEigenvalue_rotationTensor R S (u := x)
    (y := fun _ ↦ (√(Fintype.card W : ℝ))⁻¹) (by rw [hx, zero_mul]) (by rwa [hsum, mul_one])

/-- With a vertex and a port in the first factor, the spectral parameter of the tensor product is
at least that of the second factor. No involutivity is needed. -/
theorem secondEigenvalue_le_secondEigenvalue_rotationTensor_right [Nonempty V] [Nonempty P]
    (R : V × P → V × P) (S : W × Q → W × Q) :
    secondEigenvalue S ≤ secondEigenvalue (rotationTensor R S) := by
  rw [secondEigenvalue_le_iff]
  intro y hy hy1
  obtain ⟨hsum, hquad⟩ := sum_sq_and_dotProduct_normAdj_mulVec_const R
  simpa [hquad] using abs_mul_le_secondEigenvalue_rotationTensor R S
    (u := fun _ ↦ (√(Fintype.card V : ℝ))⁻¹) (y := y) (by rw [hy, mul_zero])
    (by rwa [hsum, one_mul])

/-- The Kronecker product `normAdj R ⊗ₖ normAdj S` of involutions maps a vector with sum zero along
the first coordinate to such a vector, and its quadratic form there is bounded by
`secondEigenvalue R`: `normAdj S` acts along the second coordinate without increasing the sum of
squares, and `normAdj R` acts along the first on vectors of sum zero. -/
private theorem kronecker_normAdj_mulVec_of_sum_fst_eq_zero [Nonempty Q] {R : V × P → V × P}
    {S : W × Q → W × Q} (hR : Function.Involutive R) (hS : Function.Involutive S)
    {h : V × W → ℝ} (hh : ∀ w, ∑ v, h (v, w) = 0) :
    (∀ w, ∑ v, ((normAdj R ⊗ₖ normAdj S) *ᵥ h) (v, w) = 0) ∧
      |h ⬝ᵥ ((normAdj R ⊗ₖ normAdj S) *ᵥ h)| ≤ secondEigenvalue R * (h ⬝ᵥ h) := by
  set K := normAdj R ⊗ₖ normAdj S
  -- `y w` is the slice at `w` of `normAdj S` applied along the second coordinate
  set y : W → V → ℝ := fun w v ↦ (normAdj S *ᵥ fun l ↦ h (v, l)) w with hydef
  have hK (v : V) (w : W) : (K *ᵥ h) (v, w) = (normAdj R *ᵥ y w) v :=
    Matrix.kronecker_mulVec_apply _ _ _ _ _
  have hy (w : W) : ∑ v, y w v = 0 := by
    simp only [hydef, Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hh]
  refine ⟨fun w ↦ by simpa only [hK] using sum_normAdj_mulVec_eq_zero hR (hy w), ?_⟩
  have hKK : (K *ᵥ h) ⬝ᵥ (K *ᵥ h) ≤ secondEigenvalue R ^ 2 * (h ⬝ᵥ h) := calc
    (K *ᵥ h) ⬝ᵥ (K *ᵥ h) = ∑ w, (normAdj R *ᵥ y w) ⬝ᵥ (normAdj R *ᵥ y w) := by
        simp only [dotProduct, Fintype.sum_prod_type_right, hK]
    _ ≤ ∑ w, secondEigenvalue R ^ 2 * (y w ⬝ᵥ y w) := by
        gcongr with w
        exact normAdj_mulVec_dotProduct_normAdj_mulVec_le hR (hy w)
    _ = secondEigenvalue R ^ 2 * ∑ v, (normAdj S *ᵥ fun l ↦ h (v, l)) ⬝ᵥ
          (normAdj S *ᵥ fun l ↦ h (v, l)) := by
        rw [← Finset.mul_sum]
        simp only [hydef, dotProduct]
        rw [Finset.sum_comm]
    _ ≤ secondEigenvalue R ^ 2 * ∑ v, (fun l ↦ h (v, l)) ⬝ᵥ fun l ↦ h (v, l) := by
        gcongr with v
        exact Matrix.mulVec_dotProduct_mulVec_le_of_mem_doublyStochastic
          (normAdj_mem_doublyStochastic hS) _
    _ = secondEigenvalue R ^ 2 * (h ⬝ᵥ h) := by
        simp only [dotProduct, Fintype.sum_prod_type]
  -- Cauchy–Schwarz
  have hhh : 0 ≤ h ⬝ᵥ h := by simpa using dotProduct_self_star_nonneg h
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (secondEigenvalue_nonneg R) hhh)
  calc (h ⬝ᵥ (K *ᵥ h)) ^ 2 ≤ (h ⬝ᵥ h) * ((K *ᵥ h) ⬝ᵥ (K *ᵥ h)) := by
        simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ h (K *ᵥ h)
    _ ≤ (h ⬝ᵥ h) * (secondEigenvalue R ^ 2 * (h ⬝ᵥ h)) := by gcongr
    _ = (secondEigenvalue R * (h ⬝ᵥ h)) ^ 2 := by ring

/-- With a port in the first factor, the Kronecker product `normAdj R ⊗ₖ normAdj S` acts on a
vector constant along the first coordinate by `normAdj S` along the second. -/
private theorem kronecker_normAdj_mulVec_comp_snd [Nonempty P] (R : V × P → V × P)
    (S : W × Q → W × Q) (g : W → ℝ) :
    (normAdj R ⊗ₖ normAdj S) *ᵥ (fun p ↦ g p.2) = fun p ↦ (normAdj S *ᵥ g) p.2 := by
  funext ⟨v, w⟩
  have hconst : (fun _ : V ↦ (normAdj S *ᵥ g) w) = (normAdj S *ᵥ g) w • (1 : V → ℝ) := by
    funext
    simp
  rw [Matrix.kronecker_mulVec_apply, hconst, Matrix.mulVec_smul, normAdj_mulVec_one]
  simp

/-- With a vertex and a port in the first factor, the quadratic form of
`normAdj R ⊗ₖ normAdj S` at a vector constant along the first coordinate, with values of sum
zero, is bounded by `secondEigenvalue S`. -/
private theorem abs_dotProduct_kronecker_normAdj_mulVec_comp_snd_le [Nonempty V] [Nonempty P]
    (R : V × P → V × P) (S : W × Q → W × Q) {g : W → ℝ} (hg : ∑ w, g w = 0) :
    |(fun p : V × W ↦ g p.2) ⬝ᵥ ((normAdj R ⊗ₖ normAdj S) *ᵥ fun p ↦ g p.2)| ≤
      secondEigenvalue S * ((fun p : V × W ↦ g p.2) ⬝ᵥ fun p ↦ g p.2) := by
  have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have e₁ : (fun p : V × W ↦ g p.2) ⬝ᵥ ((normAdj R ⊗ₖ normAdj S) *ᵥ fun p ↦ g p.2) =
      Fintype.card V * (g ⬝ᵥ (normAdj S *ᵥ g)) := by
    rw [kronecker_normAdj_mulVec_comp_snd]
    simp [dotProduct, Fintype.sum_prod_type]
  have e₂ : (fun p : V × W ↦ g p.2) ⬝ᵥ (fun p ↦ g p.2) = Fintype.card V * (g ⬝ᵥ g) := by
    simp [dotProduct, Fintype.sum_prod_type]
  rw [e₁, e₂, abs_mul, abs_of_pos hV, mul_left_comm]
  gcongr
  exact abs_dotProduct_normAdj_mulVec_le_secondEigenvalue_mul S hg

/-- The quadratic form of `normAdj R ⊗ₖ normAdj S` for involutions, at a vector with sum zero, is
at most `max (secondEigenvalue R) (secondEigenvalue S)` times its sum of squares. The vector is
split into its average `u` over the first coordinate and the remainder `r`; the cross terms
vanish, `u` is controlled by `secondEigenvalue S` and `r` by `secondEigenvalue R`. -/
private theorem abs_dotProduct_kronecker_normAdj_mulVec_le [Nonempty V] [Nonempty P] [Nonempty Q]
    {R : V × P → V × P} {S : W × Q → W × Q} (hR : Function.Involutive R)
    (hS : Function.Involutive S) {x : V × W → ℝ} (hx : ∑ p, x p = 0) :
    |x ⬝ᵥ ((normAdj R ⊗ₖ normAdj S) *ᵥ x)| ≤
      max (secondEigenvalue R) (secondEigenvalue S) * (x ⬝ᵥ x) := by
  set K := normAdj R ⊗ₖ normAdj S
  have hV : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  -- the averages `g` of `x` along the first coordinate, and the remainder `r`
  set g : W → ℝ := fun w ↦ (Fintype.card V : ℝ)⁻¹ * ∑ v, x (v, w) with hg
  set r : V × W → ℝ := x - fun p ↦ g p.2 with hr
  have hr0 (w : W) : ∑ v, r (v, w) = 0 := by
    simp [hr, hg, Finset.sum_sub_distrib, hV]
  have hg0 : ∑ w, g w = 0 := by
    rw [hg, ← Finset.mul_sum, ← Fintype.sum_prod_type_right, hx, mul_zero]
  obtain ⟨hKr0, hKr⟩ := kronecker_normAdj_mulVec_of_sum_fst_eq_zero hR hS hr0
  -- vectors constant along the first coordinate are orthogonal to those of sum zero along it
  have horth (f : W → ℝ) {h : V × W → ℝ} (hh : ∀ w, ∑ v, h (v, w) = 0) :
      (fun p ↦ f p.2) ⬝ᵥ h = 0 := by
    simp [dotProduct, Fintype.sum_prod_type_right, ← Finset.mul_sum, hh]
  have hx' : x = (fun p : V × W ↦ g p.2) + r := by simp [hr]
  have hxx : x ⬝ᵥ x = (fun p : V × W ↦ g p.2) ⬝ᵥ (fun p ↦ g p.2) + r ⬝ᵥ r := by
    rw [hx', add_dotProduct, dotProduct_add, dotProduct_add, horth g hr0, dotProduct_comm r,
      horth g hr0]
    ring
  have hsplit : x ⬝ᵥ (K *ᵥ x) =
      (fun p : V × W ↦ g p.2) ⬝ᵥ (K *ᵥ fun p ↦ g p.2) + r ⬝ᵥ (K *ᵥ r) := by
    rw [hx', Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, horth g hKr0,
      dotProduct_comm r, kronecker_normAdj_mulVec_comp_snd, horth _ hr0]
    ring
  have hgg : 0 ≤ (fun p : V × W ↦ g p.2) ⬝ᵥ (fun p ↦ g p.2) := by
    simpa using dotProduct_self_star_nonneg (fun p : V × W ↦ g p.2)
  have hrr : 0 ≤ r ⬝ᵥ r := by simpa using dotProduct_self_star_nonneg r
  rw [hsplit, hxx]
  refine (abs_add_le _ _).trans ?_
  calc _ ≤ secondEigenvalue S * ((fun p : V × W ↦ g p.2) ⬝ᵥ (fun p ↦ g p.2)) +
        secondEigenvalue R * (r ⬝ᵥ r) :=
        add_le_add (abs_dotProduct_kronecker_normAdj_mulVec_comp_snd_le R S hg0) hKr
    _ ≤ _ := by
        rw [mul_add]
        gcongr
        exacts [le_max_right _ _, le_max_left _ _]

/-- The spectral parameter of the tensor product of two involutive rotation maps is at most the
larger of the two parameters (Reingold–Vadhan–Wigderson, Proposition 2.4). No nonemptiness is
needed: without vertices or ports the product has parameter zero. -/
theorem secondEigenvalue_rotationTensor_le {R : V × P → V × P} {S : W × Q → W × Q}
    (hR : Function.Involutive R) (hS : Function.Involutive S) :
    secondEigenvalue (rotationTensor R S) ≤ max (secondEigenvalue R) (secondEigenvalue S) := by
  have hmax : 0 ≤ max (secondEigenvalue R) (secondEigenvalue S) :=
    le_max_of_le_left (secondEigenvalue_nonneg R)
  rw [secondEigenvalue_le_iff]
  intro x hx hx1
  cases isEmpty_or_nonempty P
  · simp
  cases isEmpty_or_nonempty Q
  · simp
  cases isEmpty_or_nonempty V
  · simp [dotProduct]
  have hxx : x ⬝ᵥ x ≤ 1 := by simpa only [dotProduct, sq] using hx1
  rw [normAdj_rotationTensor]
  exact (abs_dotProduct_kronecker_normAdj_mulVec_le hR hS hx).trans
    (mul_le_of_le_one_right hmax hxx)

/-- The spectral parameter of the tensor product of two involutive rotation maps with nonempty
vertex and port types is the larger of the two parameters (Reingold–Vadhan–Wigderson,
Proposition 2.4, which states the upper bound). -/
theorem secondEigenvalue_rotationTensor [Nonempty V] [Nonempty W] [Nonempty P] [Nonempty Q]
    {R : V × P → V × P} {S : W × Q → W × Q} (hR : Function.Involutive R)
    (hS : Function.Involutive S) :
    secondEigenvalue (rotationTensor R S) = max (secondEigenvalue R) (secondEigenvalue S) :=
  le_antisymm (secondEigenvalue_rotationTensor_le hR hS)
    (max_le (secondEigenvalue_le_secondEigenvalue_rotationTensor_left R S)
      (secondEigenvalue_le_secondEigenvalue_rotationTensor_right R S))

end TauCeti
