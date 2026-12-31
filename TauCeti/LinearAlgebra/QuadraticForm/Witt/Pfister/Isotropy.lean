/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Witt.Pfister.Quadratic
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Pfister.Round

/-!
# Isotropy of quadratic Pfister forms and the values of the pure subform

Let `β = ⟨⟨a₁, …, aₘ⟩⟩_b` be a bilinear Pfister form over a field `K`, with diagonal weights
`TauCeti.pfisterForm a`, so that `β(x, x) = presentedForm ⟨2 ^ m, pfisterForm a⟩ x`. Its *pure
part* `β'` is the restriction to the vectors whose coordinate at the first weight `1` vanishes, so
that `β = ⟨1⟩_b ⊥ β'`. This file proves that the quadratic Pfister form
`β ⊗ [1, d] = TauCeti.quadraticPfister a d` is isotropic exactly when
`x ^ 2 + x + β'(v, v) = -d` for a scalar `x` and a vector `v` of the pure part, that is, exactly
when `-d ∈ ℘(K) + V(β')`, where `℘(K) = {x ^ 2 + x}` and `V(β') = {β'(v, v)}` is the set of all
values of `β'`, `0` included (Elman--Karpenko--Merkurjev write it as `D` with a tilde). When
`1 - 4 d ≠ 0`, so that `β ⊗ [1, d]` is nonsingular, this is also the criterion for `β ⊗ [1, d]` to
be hyperbolic.

In characteristic two, where `-d = d`, this is Elman--Karpenko--Merkurjev, Lemma 9.11: for an
anisotropic bilinear Pfister form `β`, the form `β ⊗ [1, d]` is hyperbolic exactly when
`d ∈ ℘(K) + V(β')`. For `m = 0` it is then `TauCeti.not_anisotropic_binaryQuadraticForm_one_iff`:
`[1, d]` is isotropic exactly when `d ∈ ℘(K)`. Here `β` may be isotropic, in which case both sides
hold for every `d`. When `2` is invertible and `1 - 4 d ≠ 0`, `β ⊗ [1, d]` is the diagonal Pfister
form `⟨⟨a₁, …, aₘ, 1 - 4 d⟩⟩` (`TauCeti.quadraticPfister_equivalent_presentedForm`), and completing
the square turns the criterion into the statement that `β` represents `1 - 4 d`.

## Main results

* `TauCeti.not_anisotropic_quadraticPfister_iff`: `β ⊗ [1, d]` is isotropic exactly when
  `-d ∈ ℘(K) + V(β')`.
* `TauCeti.quadraticPfister_equivalent_dualProd_iff`: if `1 - 4 d ≠ 0`, for instance in
  characteristic two, `β ⊗ [1, d]` is hyperbolic exactly when `-d ∈ ℘(K) + V(β')`.

## Implementation notes

If `x ^ 2 + x + β'(v, v) = -d`, then `β ⊗ [1, d]` vanishes at `(x e₀ + v, e₀)`. Conversely, write
an isotropic vector of `β ⊗ [1, d]` as a pair `(x, y)` of vectors of `β`, so that
`β(x, x) + β(x, y) + d β(y, y) = 0`. If `β` is anisotropic, then `β(y, y) ≠ 0`.

In characteristic two, the coordinates of `β` are those of the commutative algebra
`A = K[t₁, …, tₘ]/(t₁² + a₁, …, tₘ² + aₘ)`, the weight of a set of slots being the square of the
corresponding monomial. In `A` every square `z ^ 2 = β(z, z)` lies in `K`, so `β(z, z)` is
multiplicative, and `β(y, z)` is the coefficient of `1` in `y z`. Then `z = y⁻¹ x` satisfies
`β(z, z) + β(z, 1) = -d`. Only these two identities of the multiplication of `A` are needed, and
they are proved by induction on the fold. If `β` is isotropic, a nonzero `z` with `z ^ 2 = 0`
gives an element `u` of the pure part with `u ^ 2 = 1`, so `β'` represents every square.

When `2` is invertible, completing the square gives `β(u, u) = (1 / 4 - d) β(y, y)` for
`u = x + y / 2`, and roundness of `β` turns `β(u, u) / β(y, y)` into a value of `β`. If `β` is
isotropic, it is universal.

## References

* R. Elman, N. Karpenko, and A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  American Mathematical Society Colloquium Publications 56 (2008), Chapter II, §9, Lemma 9.11
  (p. 54).
-/

public section

open QuadraticMap

namespace TauCeti

variable {K : Type*} [Field K]

/-! ### The pure part and the bilinear form of a Pfister form -/

section Coordinates

variable {n : ℕ}

/-- The value of `β ⊗ [1, d]` at `x` is `β(x₀, x₀) + β(x₀, x₁) + d β(x₁, x₁)`, for the vectors
`x₀` and `x₁` of the coordinates `(k, 0)` and `(k, 1)` of `x`. -/
private theorem quadraticPfister_apply_eq_add (a : Fin n → Kˣ) (d : K)
    (x : Fin (2 ^ n) × Fin 2 → K) :
    quadraticPfister a d x =
      presentedForm ⟨2 ^ n, pfisterForm a⟩ (fun k ↦ x (k, 0)) +
        ∑ k, (pfisterForm a k : K) * x (k, 0) * x (k, 1) +
          d * presentedForm ⟨2 ^ n, pfisterForm a⟩ (fun k ↦ x (k, 1)) := by
  rw [quadraticPfister_apply, presentedForm_apply, presentedForm_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- The polar form of `β(x, x)` is twice the bilinear form `β(u, v) = ∑ₖ wₖ uₖ vₖ`. -/
private theorem polar_presentedForm_pfisterForm (a : Fin n → Kˣ) (u v : Fin (2 ^ n) → K) :
    polar (presentedForm ⟨2 ^ n, pfisterForm a⟩) u v =
      2 * ∑ k, (pfisterForm a k : K) * u k * v k := by
  rw [polar_presentedForm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- The value of `β(x, x)` at the first coordinate vector `e₀` is the first weight `1`. -/
private theorem presentedForm_pfisterForm_single_zero (a : Fin n → Kˣ) :
    presentedForm ⟨2 ^ n, pfisterForm a⟩ (Pi.single 0 1) = 1 := by
  rw [presentedForm_eq_weightedSumSquares_coe, weightedSumSquares_apply_single, smul_eq_mul,
    pfisterForm_apply_zero, Units.val_one, one_mul, one_mul]

/-- Splitting off the coordinate at the first weight `1`: `x ^ 2 + x + β'(v, v)` is
`β(z, z) + z₀` at the vector `z` with first coordinate `x` and pure part `v`. -/
private theorem exists_sq_add_add_eq_of_apply_add_apply_zero (a : Fin n → Kˣ)
    {z : Fin (2 ^ n) → K} {e : K} (h : presentedForm ⟨2 ^ n, pfisterForm a⟩ z + z 0 = e) :
    ∃ (x : K) (v : Fin (2 ^ n) → K),
      v 0 = 0 ∧ x ^ 2 + x + presentedForm ⟨2 ^ n, pfisterForm a⟩ v = e := by
  refine ⟨z 0, Function.update z 0 0, Function.update_self _ _ _, ?_⟩
  rw [← h, presentedForm_pfisterForm_apply_eq_sq_add a z]
  ring

end Coordinates

/-! ### The multiplication of the coordinate algebra in characteristic two -/

section CharTwo

/-- The product of two coordinate vectors of `⟨⟨a₁, …, aₙ⟩⟩_b`, read as elements of
`K[t₁, …, tₙ]/(t₁² + a₁, …, tₙ² + aₙ)` along the indexing of `TauCeti.pfisterForm a`: splitting
off the first slot `t = t₁`, `(x₀ + x₁ t)(y₀ + y₁ t) = (x₀ y₀ - a₁ x₁ y₁) + (x₀ y₁ + x₁ y₀) t`. -/
private def pfisterMul : {n : ℕ} → (Fin n → Kˣ) → (Fin (2 ^ n) → K) → (Fin (2 ^ n) → K) →
    Fin (2 ^ n) → K
  | 0, _, x, y => x * y
  | n + 1, a, x, y => fun i ↦
      ![pfisterMul (Fin.tail a) (fun k ↦ x (finProdFinTwoEquiv n (k, 0)))
            (fun k ↦ y (finProdFinTwoEquiv n (k, 0))) -
          (a 0 : K) • pfisterMul (Fin.tail a) (fun k ↦ x (finProdFinTwoEquiv n (k, 1)))
            (fun k ↦ y (finProdFinTwoEquiv n (k, 1))),
        pfisterMul (Fin.tail a) (fun k ↦ x (finProdFinTwoEquiv n (k, 0)))
            (fun k ↦ y (finProdFinTwoEquiv n (k, 1))) +
          pfisterMul (Fin.tail a) (fun k ↦ x (finProdFinTwoEquiv n (k, 1)))
            (fun k ↦ y (finProdFinTwoEquiv n (k, 0)))]
        ((finProdFinTwoEquiv n).symm i).2 ((finProdFinTwoEquiv n).symm i).1

variable {n : ℕ}

private theorem pfisterMul_cons_fst (b : Kˣ) (a : Fin n → Kˣ) (x y : Fin (2 ^ (n + 1)) → K) :
    (fun k ↦ pfisterMul (Fin.cons b a) x y (finProdFinTwoEquiv n (k, 0))) =
      pfisterMul a (fun k ↦ x (finProdFinTwoEquiv n (k, 0)))
          (fun k ↦ y (finProdFinTwoEquiv n (k, 0))) -
        (b : K) • pfisterMul a (fun k ↦ x (finProdFinTwoEquiv n (k, 1)))
          (fun k ↦ y (finProdFinTwoEquiv n (k, 1))) := by
  funext k
  simp [pfisterMul]

private theorem pfisterMul_cons_snd (b : Kˣ) (a : Fin n → Kˣ) (x y : Fin (2 ^ (n + 1)) → K) :
    (fun k ↦ pfisterMul (Fin.cons b a) x y (finProdFinTwoEquiv n (k, 1))) =
      pfisterMul a (fun k ↦ x (finProdFinTwoEquiv n (k, 0)))
          (fun k ↦ y (finProdFinTwoEquiv n (k, 1))) +
        pfisterMul a (fun k ↦ x (finProdFinTwoEquiv n (k, 1)))
          (fun k ↦ y (finProdFinTwoEquiv n (k, 0))) := by
  funext k
  simp [pfisterMul]

/-- The coefficient of `1` in `x y` is `β(x, y)`. -/
private theorem pfisterMul_apply_zero (a : Fin n → Kˣ) (x y : Fin (2 ^ n) → K) :
    pfisterMul a x y 0 = ∑ k, (pfisterForm a k : K) * x k * y k := by
  induction n with
  | zero =>
    have : Unique (Fin (2 ^ 0)) := (finCongr (pow_zero 2)).unique
    rw [Fintype.sum_subsingleton _ 0]
    simp [pfisterMul]
  | succ n ih =>
    cases a using Fin.consCases with
    | cons b a =>
      have h00 : (0 : Fin (2 ^ (n + 1))) = finProdFinTwoEquiv n (0, 0) := Fin.ext (by simp)
      rw [h00, ← (finProdFinTwoEquiv n).sum_comp, Fintype.sum_prod_type,
        congrFun (pfisterMul_cons_fst b a x y) 0, Pi.sub_apply, Pi.smul_apply, ih, ih,
        smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Fin.sum_univ_two]
      ring

/-- In characteristic two, `β(x, x)` is additive. -/
private theorem presentedForm_pfisterForm_add (h2 : (2 : K) = 0) (a : Fin n → Kˣ)
    (u v : Fin (2 ^ n) → K) :
    presentedForm ⟨2 ^ n, pfisterForm a⟩ (u + v) =
      presentedForm ⟨2 ^ n, pfisterForm a⟩ u + presentedForm ⟨2 ^ n, pfisterForm a⟩ v := by
  rw [QuadraticMap.map_add (presentedForm ⟨2 ^ n, pfisterForm a⟩), polar_presentedForm_pfisterForm,
    h2, zero_mul, add_zero]

/-- In characteristic two, `β(x - y, x - y) = β(x, x) + β(y, y)`. -/
private theorem presentedForm_pfisterForm_sub (h2 : (2 : K) = 0) (a : Fin n → Kˣ)
    (u v : Fin (2 ^ n) → K) :
    presentedForm ⟨2 ^ n, pfisterForm a⟩ (u - v) =
      presentedForm ⟨2 ^ n, pfisterForm a⟩ u + presentedForm ⟨2 ^ n, pfisterForm a⟩ v := by
  rw [sub_eq_add_neg, presentedForm_pfisterForm_add h2, QuadraticMap.map_neg]

/-- In characteristic two, `β(x y, x y) = β(x, x) β(y, y)`: `β(z, z)` is the square `z ^ 2` in the
coordinate algebra. -/
private theorem presentedForm_pfisterMul (h2 : (2 : K) = 0) (a : Fin n → Kˣ)
    (x y : Fin (2 ^ n) → K) :
    presentedForm ⟨2 ^ n, pfisterForm a⟩ (pfisterMul a x y) =
      presentedForm ⟨2 ^ n, pfisterForm a⟩ x * presentedForm ⟨2 ^ n, pfisterForm a⟩ y := by
  induction n with
  | zero =>
    have : Unique (Fin (2 ^ 0)) := (finCongr (pow_zero 2)).unique
    rw [presentedForm_apply, presentedForm_apply, presentedForm_apply,
      Fintype.sum_subsingleton _ 0, Fintype.sum_subsingleton _ 0, Fintype.sum_subsingleton _ 0]
    simp only [pfisterMul, Pi.mul_apply, pfisterForm_apply_zero, Units.val_one]
    ring
  | succ n ih =>
    cases a using Fin.consCases with
    | cons b a =>
      rw [Units.presentedForm_pfisterForm_cons_apply, Units.presentedForm_pfisterForm_cons_apply,
        Units.presentedForm_pfisterForm_cons_apply, pfisterMul_cons_fst, pfisterMul_cons_snd,
        presentedForm_pfisterForm_sub h2, presentedForm_pfisterForm_add h2,
        QuadraticMap.map_smul, smul_eq_mul]
      simp only [ih]
      ring

/-- In characteristic two, an isotropic vector `(x, y)` of `β ⊗ [1, d]` with `β(y, y) ≠ 0` gives
`z = y⁻¹ x` with `β(z, z) + z₀ = -d`, so that `z₀ ^ 2 + z₀ + β'(z', z') = -d` for the pure part
`z'` of `z`. -/
private theorem exists_sq_add_add_eq_neg_of_two_eq_zero (h2 : (2 : K) = 0)
    (a : Fin n → Kˣ) {d : K} {x y : Fin (2 ^ n) → K}
    (hq : presentedForm ⟨2 ^ n, pfisterForm a⟩ x + ∑ k, (pfisterForm a k : K) * x k * y k +
      d * presentedForm ⟨2 ^ n, pfisterForm a⟩ y = 0)
    (hy : presentedForm ⟨2 ^ n, pfisterForm a⟩ y ≠ 0) :
    ∃ (x : K) (v : Fin (2 ^ n) → K),
      v 0 = 0 ∧ x ^ 2 + x + presentedForm ⟨2 ^ n, pfisterForm a⟩ v = -d := by
  refine exists_sq_add_add_eq_of_apply_add_apply_zero a
    (z := (presentedForm ⟨2 ^ n, pfisterForm a⟩ y)⁻¹ • pfisterMul a y x) ?_
  rw [QuadraticMap.map_smul, presentedForm_pfisterMul h2, Pi.smul_apply, pfisterMul_apply_zero,
    smul_eq_mul, smul_eq_mul]
  have hP : ∑ k, (pfisterForm a k : K) * y k * x k = ∑ k, (pfisterForm a k : K) * x k * y k :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hP]
  field_simp
  linear_combination hq

/-- In characteristic two, if `β(z, z) = 0` for some `z ≠ 0`, then `β'` represents `1`, so every
scalar lies in `℘(K) + V(β')`. For `z k ≠ 0`, the vector `y = (wₖ zₖ)⁻¹ eₖ z` of the coordinate
algebra has `y₀ = 1` and `y ^ 2 = 0`, so that `u = 1 + y` has `u₀ = 0` and `u ^ 2 = 1`. -/
private theorem exists_sq_add_add_eq_neg_of_two_eq_zero_of_not_anisotropic (h2 : (2 : K) = 0)
    (a : Fin n → Kˣ) (ha : ¬(presentedForm ⟨2 ^ n, pfisterForm a⟩).Anisotropic) (d : K) :
    ∃ (x : K) (v : Fin (2 ^ n) → K),
      v 0 = 0 ∧ x ^ 2 + x + presentedForm ⟨2 ^ n, pfisterForm a⟩ v = -d := by
  set B := presentedForm ⟨2 ^ n, pfisterForm a⟩
  obtain ⟨z, hz, hBz⟩ := (not_anisotropic_iff_exists _).mp ha
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hz
  have hc : (pfisterForm a k : K) * z k ≠ 0 := mul_ne_zero (Units.ne_zero _) hk
  set y := ((pfisterForm a k : K) * z k)⁻¹ • pfisterMul a (Pi.single k 1) z with hy
  have hy0 : y 0 = 1 := by
    rw [hy, Pi.smul_apply, pfisterMul_apply_zero, Fintype.sum_eq_single k fun l hl ↦ by simp [hl],
      smul_eq_mul, Pi.single_eq_same, mul_one, inv_mul_cancel₀ hc]
  have hBy : B y = 0 := by
    rw [hy, QuadraticMap.map_smul, presentedForm_pfisterMul h2, hBz, mul_zero, smul_zero]
  refine ⟨d, d • (Pi.single 0 1 + y), ?_, ?_⟩
  · rw [Pi.smul_apply, Pi.add_apply, Pi.single_eq_same, hy0, smul_eq_mul, ← two_mul, h2,
      zero_mul, mul_zero]
  · rw [QuadraticMap.map_smul, presentedForm_pfisterForm_add h2, hBy,
      presentedForm_pfisterForm_single_zero, smul_eq_mul]
    linear_combination (d ^ 2 + d) * h2

end CharTwo

/-! ### Completing the square when `2` is invertible -/

/-- When `2` is invertible, a vector `w` with `β(w, w) = 1 / 4 - d` gives
`(w₀ - 1 / 2) ^ 2 + (w₀ - 1 / 2) + β'(w', w') = -d` for the pure part `w'` of `w`. -/
private theorem exists_sq_add_add_eq_neg_of_apply_eq (h2 : (2 : K) ≠ 0) {n : ℕ} (a : Fin n → Kˣ)
    {d : K} {w : Fin (2 ^ n) → K} (hw : presentedForm ⟨2 ^ n, pfisterForm a⟩ w = 4⁻¹ - d) :
    ∃ (x : K) (v : Fin (2 ^ n) → K),
      v 0 = 0 ∧ x ^ 2 + x + presentedForm ⟨2 ^ n, pfisterForm a⟩ v = -d := by
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  refine ⟨w 0 - 2⁻¹, Function.update w 0 0, Function.update_self _ _ _, ?_⟩
  have hsplit := presentedForm_pfisterForm_apply_eq_sq_add a w
  rw [hw] at hsplit
  field_simp
  linear_combination (-4 : K) * hsplit + mul_inv_cancel₀ h4

/-- When `2` is invertible, an isotropic vector `(x, y)` of `β ⊗ [1, d]` with `β(y, y) ≠ 0` gives,
through roundness of `β`, a vector `w` with `β(w, w) = 1 / 4 - d`: complete the square
`β(x + y / 2, x + y / 2) = (1 / 4 - d) β(y, y)` and divide by the similarity factor `β(y, y)`. -/
private theorem exists_sq_add_add_eq_neg_of_two_ne_zero (h2 : (2 : K) ≠ 0) {n : ℕ}
    (a : Fin n → Kˣ) {d : K} {x y : Fin (2 ^ n) → K}
    (hq : presentedForm ⟨2 ^ n, pfisterForm a⟩ x + ∑ k, (pfisterForm a k : K) * x k * y k +
      d * presentedForm ⟨2 ^ n, pfisterForm a⟩ y = 0)
    (hy : presentedForm ⟨2 ^ n, pfisterForm a⟩ y ≠ 0) :
    ∃ (x : K) (v : Fin (2 ^ n) → K),
      v 0 = 0 ∧ x ^ 2 + x + presentedForm ⟨2 ^ n, pfisterForm a⟩ v = -d := by
  set B := presentedForm ⟨2 ^ n, pfisterForm a⟩
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  -- completing the square: `β(u, u) = (1 / 4 - d) β(y, y)` at `u = x + y / 2`
  have hu : B (x + (2 : K)⁻¹ • y) = (4⁻¹ - d) * B y := by
    rw [QuadraticMap.map_add (⇑B), QuadraticMap.map_smul, polar_smul_right,
      polar_presentedForm_pfisterForm, smul_eq_mul, smul_eq_mul]
    field_simp
    linear_combination 16 * hq
  -- `β(y, y)⁻¹` is a value of `β`, hence a similarity factor of `β`
  have hc : B.Represents ((Units.mk0 _ (inv_ne_zero hy) : Kˣ) : K) :=
    (represents_iff _ _).mpr ⟨(B y)⁻¹ • y, by
      rw [Units.val_mk0, QuadraticMap.map_smul, smul_eq_mul]
      field_simp⟩
  obtain ⟨g⟩ := presentedForm_pfisterForm_smul_equivalent_of_represents a hc
  refine exists_sq_add_add_eq_neg_of_apply_eq h2 a (w := g (x + (2 : K)⁻¹ • y)) ?_
  rw [g.map_app, smul_apply, hu, Units.val_mk0, smul_eq_mul]
  field_simp

/-! ### The isotropy criterion -/

variable {m : ℕ}

/-- If `x ^ 2 + x + β'(v, v) = -d` for a vector `v` of the pure part of `β`, then `β ⊗ [1, d]` is
isotropic, at the vector `(x e₀ + v, e₀)`. -/
private theorem not_anisotropic_quadraticPfister_of_sq_add_add_eq_neg (a : Fin m → Kˣ) {d x : K}
    {v : Fin (2 ^ m) → K} (hv : v 0 = 0)
    (h : x ^ 2 + x + presentedForm ⟨2 ^ m, pfisterForm a⟩ v = -d) :
    ¬(quadraticPfister a d).Anisotropic := by
  refine (not_anisotropic_iff_exists _).mpr
    ⟨fun p ↦ ![Function.update v 0 x, Pi.single 0 1] p.2 p.1,
      Function.ne_iff.mpr ⟨(0, 1), by simp⟩, ?_⟩
  rw [quadraticPfister_apply_eq_add]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [presentedForm_pfisterForm_apply_eq_sq_add a (Function.update v 0 x), Function.update_idem,
    (Function.update_eq_self_iff.mpr hv.symm : Function.update v 0 (0 : K) = v),
    Fintype.sum_eq_single 0 fun k hk ↦ by simp [hk], presentedForm_pfisterForm_single_zero]
  simp only [Function.update_self, Pi.single_eq_same, pfisterForm_apply_zero, Units.val_one]
  linear_combination h

/-- An isotropic vector `(x, y)` of `β ⊗ [1, d]` with `β` anisotropic has `β(y, y) ≠ 0`. -/
private theorem presentedForm_pfisterForm_snd_ne_zero {a : Fin m → Kˣ}
    (ha : (presentedForm ⟨2 ^ m, pfisterForm a⟩).Anisotropic) {d : K}
    {z : Fin (2 ^ m) × Fin 2 → K} (hz : z ≠ 0) (hq : quadraticPfister a d z = 0) :
    presentedForm ⟨2 ^ m, pfisterForm a⟩ (fun k ↦ z (k, 1)) ≠ 0 := by
  intro hy
  have hy0 := ha _ hy
  have hP : ∑ k, (pfisterForm a k : K) * z (k, 0) * z (k, 1) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by simp [show z (k, 1) = 0 from congrFun hy0 k]
  rw [quadraticPfister_apply_eq_add, hy0, QuadraticMap.map_zero, mul_zero, add_zero, hP,
    add_zero] at hq
  have hx0 := ha _ hq
  refine hz (funext fun p ↦ ?_)
  obtain ⟨k, j⟩ := p
  fin_cases j
  · exact congrFun hx0 k
  · exact congrFun hy0 k

/-- **Isotropy of quadratic Pfister forms** (Elman--Karpenko--Merkurjev, Lemma 9.11, there in
characteristic two and for anisotropic `β`). For every bilinear Pfister form
`β = ⟨⟨a₁, …, aₘ⟩⟩_b`, the quadratic Pfister form `β ⊗ [1, d] = TauCeti.quadraticPfister a d` is
isotropic exactly when `-d ∈ ℘(K) + V(β')`: `x ^ 2 + x + β'(v, v) = -d` for a scalar `x` and a
vector `v` of the pure part `β'` of `β`, the vectors with vanishing coordinate at the first
weight `1`. In characteristic two `-d = d`. When `β` is isotropic, both sides always hold. -/
theorem not_anisotropic_quadraticPfister_iff (a : Fin m → Kˣ) (d : K) :
    ¬(quadraticPfister a d).Anisotropic ↔
      ∃ (x : K) (v : Fin (2 ^ m) → K),
        v 0 = 0 ∧ x ^ 2 + x + presentedForm ⟨2 ^ m, pfisterForm a⟩ v = -d := by
  refine ⟨fun h ↦ ?_, fun ⟨x, v, hv, h⟩ ↦ not_anisotropic_quadraticPfister_of_sq_add_add_eq_neg
    a hv h⟩
  by_cases ha : (presentedForm ⟨2 ^ m, pfisterForm a⟩).Anisotropic
  · obtain ⟨z, hz, hq⟩ := (not_anisotropic_iff_exists _).mp h
    have hy := presentedForm_pfisterForm_snd_ne_zero ha hz hq
    rw [quadraticPfister_apply_eq_add] at hq
    by_cases h2 : (2 : K) = 0
    · exact exists_sq_add_add_eq_neg_of_two_eq_zero h2 a hq hy
    · exact exists_sq_add_add_eq_neg_of_two_ne_zero h2 a hq hy
  · by_cases h2 : (2 : K) = 0
    · exact exists_sq_add_add_eq_neg_of_two_eq_zero_of_not_anisotropic h2 a ha d
    -- with `2` invertible, the isotropic nondegenerate form `β` represents `1 / 4 - d`
    have : Invertible (2 : K) := invertibleOfNonzero h2
    obtain ⟨w, hw⟩ := (represents_iff _ _).mp
      (represents_of_nondegenerate_of_not_anisotropic _ (nondegenerate_presentedForm _) ha
        (4⁻¹ - d))
    exact exists_sq_add_add_eq_neg_of_apply_eq h2 a hw

/-- **Hyperbolicity of quadratic Pfister forms** (Elman--Karpenko--Merkurjev, Lemma 9.11, there in
characteristic two and for anisotropic `β`). If `1 - 4 d ≠ 0`, which always holds in
characteristic two, the quadratic Pfister form `β ⊗ [1, d] = TauCeti.quadraticPfister a d` is
hyperbolic exactly when `-d ∈ ℘(K) + V(β')`, for the pure part `β'` of `β = ⟨⟨a₁, …, aₘ⟩⟩_b`. -/
theorem quadraticPfister_equivalent_dualProd_iff (a : Fin m → Kˣ) {d : K} (hd : 1 - 4 * d ≠ 0) :
    (quadraticPfister a d).Equivalent (QuadraticForm.dualProd K (Fin (2 ^ m) → K)) ↔
      ∃ (x : K) (v : Fin (2 ^ m) → K),
        v 0 = 0 ∧ x ^ 2 + x + presentedForm ⟨2 ^ m, pfisterForm a⟩ v = -d := by
  rw [← not_anisotropic_quadraticPfister_iff_equivalent_dualProd a hd,
    not_anisotropic_quadraticPfister_iff a d]

end TauCeti
