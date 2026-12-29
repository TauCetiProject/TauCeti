/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic.Linarith

/-!
# Villani's twisted norm for hypocoercive operators

Let `E` be a real inner product space, not assumed complete, and let `L = ∑ j, Aⱼ* Aⱼ + B`, where
`A₁, …, Aₘ` are endomorphisms of `E` with formal adjoints `Aⱼ*` and `B` is antisymmetric. Then
`⟪h, L h⟫ = ∑ j, ‖Aⱼ h‖²`, which vanishes on the common kernel of the `Aⱼ`, so `L` is in general not
coercive for the norm of `E`. Villani's remedy is to use the commutators `Cᵢ = [Aᵢ, B]` and
the bilinear form

`((h, k)) = ⟪h, k⟫ + a ∑ᵢ ⟪Aᵢ h, Aᵢ k⟫ + b ∑ᵢ (⟪Aᵢ h, Cᵢ k⟫ + ⟪Cᵢ h, Aᵢ k⟫) + c ∑ᵢ ⟪Cᵢ h, Cᵢ k⟫`,

whose mixed term makes `((h, L h))` control `∑ᵢ ‖Cᵢ h‖²` too. For the kinetic Fokker-Planck operator
`-Δ_v + v · ∇_v + v · ∇_x - ∇V(x) · ∇_v`, one has `A = ∇_v`, `B = v · ∇_x - ∇V(x) · ∇_v` and
`C = ∇_x`, and `E` is a space of functions preserved by these operators.

The norm of a finite family `v` of vectors is `‖WithLp.toLp 2 v‖`, that is, `(∑ᵢ ‖vᵢ‖²)^(1/2)`.

## Main definitions

* `TauCeti.twistedForm`: the bilinear form `((h, k))` with weights `a`, `b` and `c`.

## Main results

* `TauCeti.twistedForm_generator_eq`: the expansion of `((h, L h))` into squares and commutator
  terms.
* `TauCeti.twistedForm_generator_ge`: `((h, L h)) ≥ (s⁶ / 2) ∑ᵢ (‖Aᵢ h‖² + ‖Cᵢ h‖²)` for the weights
  `s⁴`, `s⁶` and `s⁷`, if `s` is small enough in terms of the constants bounding the commutators
  `[Aᵢ, Aⱼ*]` and `[Cᵢ, B]`.
* `TauCeti.mul_le_twistedForm_self` and `TauCeti.twistedForm_self_le_mul`: for these weights,
  `((h, h))` is comparable to `‖h‖² + ∑ᵢ (‖Aᵢ h‖² + ‖Cᵢ h‖²)`.
* `TauCeti.twistedForm_generator_ge_coercive`: `((h, L h)) ≥ lam ((h, h))` with an explicit `lam`,
  if moreover `κ ‖h‖² ≤ ∑ᵢ (‖Aᵢ h‖² + ‖Cᵢ h‖²)`.

## References

* C. Villani, *Hypocoercivity*, Mem. Amer. Math. Soc. 202 (2009), no. 950, Theorem 18 and §4.2.
  The weights and the constants are left implicit there.
-/

public section

open scoped RealInnerProductSpace

open WithLp (toLp)

namespace TauCeti

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Cauchy-Schwarz inequality for finite families of vectors. -/
private theorem abs_sum_inner_le_norm_toLp (u v : ι → E) :
    |∑ i, ⟪u i, v i⟫| ≤ ‖toLp 2 u‖ * ‖toLp 2 v‖ := by
  simpa only [PiLp.inner_apply] using abs_real_inner_le_norm (toLp 2 u) (toLp 2 v)

/-- The twisted bilinear form
`⟪h, k⟫ + a ∑ᵢ ⟪Aᵢ h, Aᵢ k⟫ + b ∑ᵢ (⟪Aᵢ h, Cᵢ k⟫ + ⟪Cᵢ h, Aᵢ k⟫) + c ∑ᵢ ⟪Cᵢ h, Cᵢ k⟫`
of a family `A` of endomorphisms and an endomorphism `B`, where `Cᵢ = ⁅Aᵢ, B⁆`. -/
noncomputable def twistedForm (A : ι → Module.End ℝ E) (B : Module.End ℝ E) (a b c : ℝ) :
    LinearMap.BilinForm ℝ E :=
  innerₗ E + a • ∑ i, (innerₗ E).compl₁₂ (A i) (A i) +
    b • ∑ i, ((innerₗ E).compl₁₂ (A i) ⁅A i, B⁆ + (innerₗ E).compl₁₂ ⁅A i, B⁆ (A i)) +
    c • ∑ i, (innerₗ E).compl₁₂ ⁅A i, B⁆ ⁅A i, B⁆

variable (A : ι → Module.End ℝ E) (B : Module.End ℝ E) (a b c : ℝ)

@[simp]
theorem twistedForm_apply (h k : E) :
    twistedForm A B a b c h k = ⟪h, k⟫ + a * ∑ i, ⟪A i h, A i k⟫ +
      b * ∑ i, (⟪A i h, ⁅A i, B⁆ k⟫ + ⟪⁅A i, B⁆ h, A i k⟫) +
      c * ∑ i, ⟪⁅A i, B⁆ h, ⁅A i, B⁆ k⟫ := by
  simp [twistedForm, LinearMap.sum_apply]

/-- The quadratic form of the twisted form. -/
theorem twistedForm_apply_self (h : E) :
    twistedForm A B a b c h h = ‖h‖ ^ 2 + a * ∑ i, ‖A i h‖ ^ 2 +
      2 * b * ∑ i, ⟪A i h, ⁅A i, B⁆ h⟫ + c * ∑ i, ‖⁅A i, B⁆ h‖ ^ 2 := by
  simp only [twistedForm_apply, real_inner_self_eq_norm_sq, real_inner_comm (A _ h),
    ← two_mul, ← Finset.mul_sum]
  ring

/-- The twisted form is symmetric. -/
theorem isSymm_twistedForm : (twistedForm A B a b c).IsSymm := by
  refine LinearMap.BilinForm.isSymm_def.2 fun h k ↦ ?_
  simp only [twistedForm_apply, real_inner_comm k, real_inner_comm (A _ k),
    real_inner_comm (⁅A _, B⁆ k), add_comm]

variable {A B a b c}

/-- If `b² ≤ θ² a c`, the mixed term of the twisted form is at most `θ` times the other two terms
that involve `A` and `B`. -/
theorem abs_twistedForm_self_sub_le {θ : ℝ} (hθ : 0 ≤ θ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hb : b ^ 2 ≤ θ ^ 2 * (a * c)) (h : E) :
    |twistedForm A B a b c h h -
        (‖h‖ ^ 2 + a * ∑ i, ‖A i h‖ ^ 2 + c * ∑ i, ‖⁅A i, B⁆ h‖ ^ 2)| ≤
      θ * (a * ∑ i, ‖A i h‖ ^ 2 + c * ∑ i, ‖⁅A i, B⁆ h‖ ^ 2) := by
  have hcs := pow_le_pow_left₀ (abs_nonneg _)
    (abs_sum_inner_le_norm_toLp (fun i ↦ A i h) fun i ↦ ⁅A i, B⁆ h) 2
  simp only [mul_pow, PiLp.norm_sq_eq_of_L2, sq_abs] at hcs
  rw [twistedForm_apply_self]
  have hP : 0 ≤ ∑ i, ‖A i h‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hQ : 0 ≤ ∑ i, ‖⁅A i, B⁆ h‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  generalize ∑ i, ‖A i h‖ ^ 2 = P at *
  generalize ∑ i, ‖⁅A i, B⁆ h‖ ^ 2 = Q at *
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  calc _ = 4 * b ^ 2 * (∑ i, ⟪A i h, ⁅A i, B⁆ h⟫) ^ 2 := by ring
    _ ≤ 4 * (θ ^ 2 * (a * c)) * (P * Q) := by gcongr
    _ = θ ^ 2 * (4 * (a * P) * (c * Q)) := by ring
    _ ≤ θ ^ 2 * (a * P + c * Q) ^ 2 := by gcongr; exact four_mul_le_pow_two_add _ _
    _ = _ := by ring

section Generator

variable {A' : ι → Module.End ℝ E}

/-- `Aᵢ L h = ∑ⱼ Aⱼ* Aᵢ Aⱼ h + ∑ⱼ [Aᵢ, Aⱼ*] Aⱼ h + B Aᵢ h + [Aᵢ, B] h`. -/
private theorem apply_generator (i : ι) (h : E) :
    A i ((∑ j, A' j * A j + B) h) = ∑ j, A' j (A i (A j h)) + ∑ j, ⁅A i, A' j⁆ (A j h) +
      B (A i h) + ⁅A i, B⁆ h := by
  simp only [Ring.lie_def, LinearMap.add_apply, LinearMap.sum_apply, mul_apply_eq_comp, map_add,
    map_sum, LinearMap.sub_apply, Finset.sum_sub_distrib]
  abel

/-- `C L h = ∑ⱼ Aⱼ* C Aⱼ h + B C h + [C, B] h` if `C` commutes with every `Aⱼ*`. -/
private theorem apply_generator_of_commute {C : Module.End ℝ E} (hC : ∀ j, Commute (A' j) C)
    (h : E) :
    C ((∑ j, A' j * A j + B) h) = ∑ j, A' j (C (A j h)) + B (C h) + ⁅C, B⁆ h := by
  have hC' (j : ι) (x : E) : C (A' j x) = A' j (C x) := (LinearMap.congr_fun (hC j) x).symm
  simp [Ring.lie_def, LinearMap.sum_apply, hC', add_assoc]

/-- The expansion of `((h, L h))` for `L = ∑ⱼ Aⱼ* Aⱼ + B`, with `Cᵢ = [Aᵢ, B]`: the weights `a`, `b`
and `c` multiply `∑ᵢⱼ ‖Aᵢ Aⱼ h‖²`, `∑ᵢ ‖Cᵢ h‖²` and `∑ᵢⱼ ‖Cᵢ Aⱼ h‖²`, each plus inner products of
`Aᵢ h`, `Cᵢ h`, `Aᵢ Aⱼ h`, `Cᵢ Aⱼ h` with each other, with `∑ⱼ [Aᵢ, Aⱼ*] Aⱼ h` and with `[Cᵢ, B] h`.
-/
theorem twistedForm_generator_eq (hadj : ∀ i x y, ⟪A i x, y⟫ = ⟪x, A' i y⟫)
    (hanti : ∀ x y, ⟪B x, y⟫ = -⟪x, B y⟫) (hAA : ∀ i j, Commute (A i) (A j))
    (hAC : ∀ i j, Commute (A i) ⁅A j, B⁆) (hA'C : ∀ i j, Commute (A' i) ⁅A j, B⁆) (h : E) :
    twistedForm A B a b c h ((∑ j, A' j * A j + B) h) = ∑ i, ‖A i h‖ ^ 2 +
      a * (∑ p : ι × ι, ‖A p.1 (A p.2 h)‖ ^ 2 + ∑ i, ⟪A i h, ∑ j, ⁅A i, A' j⁆ (A j h)⟫ +
        ∑ i, ⟪A i h, ⁅A i, B⁆ h⟫) +
      b * (∑ i, ‖⁅A i, B⁆ h‖ ^ 2 +
        2 * ∑ p : ι × ι, ⟪A p.1 (A p.2 h), ⁅A p.1, B⁆ (A p.2 h)⟫ +
        ∑ i, ⟪⁅A i, B⁆ h, ∑ j, ⁅A i, A' j⁆ (A j h)⟫ + ∑ i, ⟪A i h, ⁅⁅A i, B⁆, B⁆ h⟫) +
      c * (∑ p : ι × ι, ‖⁅A p.1, B⁆ (A p.2 h)‖ ^ 2 + ∑ i, ⟪⁅A i, B⁆ h, ⁅⁅A i, B⁆, B⁆ h⟫) := by
  have hB (x : E) : ⟪x, B x⟫ = 0 := by linarith [hanti x x, real_inner_comm x (B x)]
  have hAA' (i j : ι) (x : E) : A j (A i x) = A i (A j x) := LinearMap.congr_fun (hAA j i) x
  have hAC' (i j : ι) (x : E) : A j (⁅A i, B⁆ x) = ⁅A i, B⁆ (A j x) :=
    LinearMap.congr_fun (hAC j i) x
  have e₀ : ⟪h, (∑ j, A' j * A j + B) h⟫ = ∑ i, ‖A i h‖ ^ 2 := by
    simp [LinearMap.sum_apply, inner_add_right, inner_sum, ← hadj, hB]
  have e₁ (i : ι) : ⟪A i h, A i ((∑ j, A' j * A j + B) h)⟫ = ∑ j, ‖A i (A j h)‖ ^ 2 +
      ⟪A i h, ∑ j, ⁅A i, A' j⁆ (A j h)⟫ + ⟪A i h, ⁅A i, B⁆ h⟫ := by
    rw [apply_generator]
    simp only [inner_add_right, inner_sum, ← hadj, hB, hAA', real_inner_self_eq_norm_sq, add_zero]
  have e₂ (i : ι) : ⟪A i h, ⁅A i, B⁆ ((∑ j, A' j * A j + B) h)⟫ +
      ⟪⁅A i, B⁆ h, A i ((∑ j, A' j * A j + B) h)⟫ = ‖⁅A i, B⁆ h‖ ^ 2 +
        2 * ∑ j, ⟪A i (A j h), ⁅A i, B⁆ (A j h)⟫ + ⟪⁅A i, B⁆ h, ∑ j, ⁅A i, A' j⁆ (A j h)⟫ +
        ⟪A i h, ⁅⁅A i, B⁆, B⁆ h⟫ := by
    rw [apply_generator, apply_generator_of_commute fun j ↦ hA'C j i]
    have hcancel : ⟪⁅A i, B⁆ h, B (A i h)⟫ = -⟪A i h, B (⁅A i, B⁆ h)⟫ := by
      rw [← hanti, real_inner_comm]
    simp only [inner_add_right, inner_sum (𝕜 := ℝ) _ (fun j ↦ A' j _), ← hadj, hcancel, hAA', hAC',
      real_inner_self_eq_norm_sq, real_inner_comm (A i (A _ h))]
    ring
  have e₃ (i : ι) : ⟪⁅A i, B⁆ h, ⁅A i, B⁆ ((∑ j, A' j * A j + B) h)⟫ =
      ∑ j, ‖⁅A i, B⁆ (A j h)‖ ^ 2 + ⟪⁅A i, B⁆ h, ⁅⁅A i, B⁆, B⁆ h⟫ := by
    rw [apply_generator_of_commute fun j ↦ hA'C j i]
    simp only [inner_add_right, inner_sum, ← hadj, hB, hAC', real_inner_self_eq_norm_sq, add_zero]
  simp only [twistedForm_apply, e₀, e₁, e₂, e₃, Finset.sum_add_distrib, Fintype.sum_prod_type,
    Finset.mul_sum]

/-- The quadratic form in `(‖A h‖, ‖A A h‖, ‖C h‖, ‖C A h‖)` that bounds `((h, L h))` from below
dominates `s⁶ / 2` times the sum of the first and third squares, once `18 M² s ≤ 1`. -/
private theorem twisted_quadratic_ge {M s x₁ x₂ x₃ x₄ : ℝ} (hM : 1 ≤ M) (hs0 : 0 ≤ s)
    (hs : 18 * M ^ 2 * s ≤ 1) (h₁ : 0 ≤ x₁) (h₂ : 0 ≤ x₂) (h₃ : 0 ≤ x₃) (h₄ : 0 ≤ x₄) :
    s ^ 6 / 2 * (x₁ ^ 2 + x₃ ^ 2) ≤
      x₁ ^ 2 + s ^ 4 * (x₂ ^ 2 - M * (x₁ + x₂) * x₁ - x₁ * x₃) +
        s ^ 6 * (x₃ ^ 2 - 2 * (x₂ * x₄) - M * (x₁ + x₂) * x₃ - M * (x₁ + x₂ + x₃ + x₄) * x₁) +
        s ^ 7 * (x₄ ^ 2 - M * (x₁ + x₂ + x₃ + x₄) * x₃) := by
  obtain ⟨y₂, hy₂⟩ : ∃ y, y = s ^ 2 * x₂ := ⟨_, rfl⟩
  obtain ⟨y₃, hy₃⟩ : ∃ y, y = s ^ 3 * x₃ := ⟨_, rfl⟩
  obtain ⟨y₄, hy₄⟩ : ∃ y, y = s ^ 3 * x₄ := ⟨_, rfl⟩
  have h2 : 0 ≤ y₂ := hy₂ ▸ by positivity
  have h3 : 0 ≤ y₃ := hy₃ ▸ by positivity
  have h4 : 0 ≤ y₄ := hy₄ ▸ by positivity
  have hsM : 18 * (M * s) ≤ 1 := by nlinarith
  have hs1 : 18 * s ≤ 1 := by nlinarith
  have hMs : 0 ≤ M * s := by positivity
  have hp (n : ℕ) : s ^ n ≤ 1 := pow_le_one₀ hs0 (by linarith)
  -- a coefficient `M * s ^ (n + 1)` is at most `1 / 18`
  have key (n : ℕ) {p : ℝ} (h : 0 ≤ p) : M * s * s ^ n * p ≤ p / 18 := by
    have : M * s * s ^ n ≤ 1 / 18 := by nlinarith [hp n, pow_nonneg hs0 n]
    nlinarith
  -- so a cross term with such a coefficient costs `1 / 36` of each of the two squares
  have cross (n : ℕ) {p q : ℝ} (h : 0 ≤ p) (h' : 0 ≤ q) :
      M * s * s ^ n * (p * q) ≤ p ^ 2 / 36 + q ^ 2 / 36 := by
    linarith [key n (mul_nonneg h h'), two_mul_le_add_sq p q]
  have e : x₁ ^ 2 + s ^ 4 * (x₂ ^ 2 - M * (x₁ + x₂) * x₁ - x₁ * x₃) +
        s ^ 6 * (x₃ ^ 2 - 2 * (x₂ * x₄) - M * (x₁ + x₂) * x₃ - M * (x₁ + x₂ + x₃ + x₄) * x₁) +
        s ^ 7 * (x₄ ^ 2 - M * (x₁ + x₂ + x₃ + x₄) * x₃) =
      x₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 + s * y₄ ^ 2 - (M * s ^ 4 * x₁ ^ 2 + M * s ^ 6 * x₁ ^ 2 +
        M * s * y₃ ^ 2 + M * s ^ 2 * (x₁ * y₂) + M * s ^ 4 * (x₁ * y₂) + s * (x₁ * y₃) +
        2 * (M * s ^ 3 * (x₁ * y₃)) + M * s ^ 4 * (x₁ * y₃) + M * s * (y₂ * y₃) +
        M * s ^ 2 * (y₂ * y₃) + 2 * s * (y₂ * y₄) + M * s * (y₃ * y₄) +
        M * s ^ 3 * (x₁ * y₄)) := by
    subst hy₂ hy₃ hy₄; ring
  have e' : s ^ 6 / 2 * (x₁ ^ 2 + x₃ ^ 2) = s ^ 6 / 2 * x₁ ^ 2 + y₃ ^ 2 / 2 := by
    subst hy₃; ring
  -- the terms with `y₄` are absorbed by `s * y₄ ^ 2`, not by `y₄ ^ 2`
  have t₁ : 2 * s * (y₂ * y₄) ≤ y₂ ^ 2 / 4 + s * y₄ ^ 2 / 4 := by
    nlinarith [mul_nonneg hs0 (sq_nonneg (4 * y₂ - y₄)), sq_nonneg y₂]
  have t₂ : M * s * (y₃ * y₄) ≤ y₃ ^ 2 / 9 + s * y₄ ^ 2 / 8 := by
    nlinarith [mul_nonneg hs0 (sq_nonneg (4 * M * y₃ - y₄)),
      mul_le_mul_of_nonneg_right hs (sq_nonneg y₃)]
  have t₃ : M * s ^ 3 * (x₁ * y₄) ≤ x₁ ^ 2 / 18 + s * y₄ ^ 2 / 18 := by
    have : M * s ^ 3 * (x₁ * y₄) = M * s * s ^ 1 * (x₁ * (s * y₄)) := by ring
    rw [this]
    refine (key 1 (by positivity)).trans ?_
    nlinarith [sq_nonneg (x₁ - s * y₄), sq_nonneg x₁, mul_nonneg hs0 (sq_nonneg y₄)]
  have t₄ : s * (x₁ * y₃) ≤ x₁ ^ 2 / 36 + y₃ ^ 2 / 36 := by
    linarith [mul_le_mul_of_nonneg_right hs1 (mul_nonneg h₁ h3), two_mul_le_add_sq x₁ y₃]
  rw [e, e']
  -- The subtracted terms cost at most `x₁ ^ 2 / 3`, `13 * y₂ ^ 2 / 36`, `y₃ ^ 2 / 3` and
  -- `31 * (s * y₄ ^ 2) / 72`, and the left side costs at most `x₁ ^ 2 / 2` and `y₃ ^ 2 / 2`.
  linarith [key 3 (sq_nonneg x₁), key 5 (sq_nonneg x₁), key 0 (sq_nonneg y₃), cross 1 h₁ h2,
    cross 3 h₁ h2, cross 2 h₁ h3, cross 3 h₁ h3, cross 0 h2 h3, cross 1 h2 h3,
    mul_le_mul_of_nonneg_right (hp 6) (sq_nonneg x₁), mul_nonneg hs0 (sq_nonneg y₄),
    sq_nonneg x₁, sq_nonneg y₂, sq_nonneg y₃]

/-- **Villani's twisted norm inequality.** Let `L = ∑ⱼ Aⱼ* Aⱼ + B` with `Aⱼ*` a formal adjoint of
`Aⱼ` and `B` antisymmetric, and let `Cᵢ = [Aᵢ, B]`. Assume that the `Aᵢ` commute with each other,
and that the `Aᵢ` and the `Aᵢ*` commute with the `Cⱼ`. Let `h` be a vector at which, in the norms of
the families,

* `‖[A, A*] A h‖ ≤ α (‖A h‖ + ‖A A h‖)`,
* `‖[C, B] h‖ ≤ β (‖A h‖ + ‖A A h‖ + ‖C h‖ + ‖C A h‖)`.

If `0 ≤ s ≤ 1 / (18 max(1, α, β)²)`, then the twisted form with weights `s⁴`, `s⁶`, `s⁷` satisfies
`((h, L h)) ≥ (s⁶ / 2) ∑ᵢ (‖Aᵢ h‖² + ‖Cᵢ h‖²)`. -/
theorem twistedForm_generator_ge {α β s : ℝ} (hadj : ∀ i x y, ⟪A i x, y⟫ = ⟪x, A' i y⟫)
    (hanti : ∀ x y, ⟪B x, y⟫ = -⟪x, B y⟫) (hAA : ∀ i j, Commute (A i) (A j))
    (hAC : ∀ i j, Commute (A i) ⁅A j, B⁆) (hA'C : ∀ i j, Commute (A' i) ⁅A j, B⁆) {h : E}
    (hα : ‖toLp 2 fun i ↦ ∑ j, ⁅A i, A' j⁆ (A j h)‖ ≤
      α * (‖toLp 2 fun i ↦ A i h‖ + ‖toLp 2 fun p : ι × ι ↦ A p.1 (A p.2 h)‖))
    (hβ : ‖toLp 2 fun i ↦ ⁅⁅A i, B⁆, B⁆ h‖ ≤
      β * (‖toLp 2 fun i ↦ A i h‖ + ‖toLp 2 fun p : ι × ι ↦ A p.1 (A p.2 h)‖ +
        ‖toLp 2 fun i ↦ ⁅A i, B⁆ h‖ + ‖toLp 2 fun p : ι × ι ↦ ⁅A p.1, B⁆ (A p.2 h)‖))
    (hs0 : 0 ≤ s) (hs : 18 * max 1 (max α β) ^ 2 * s ≤ 1) :
    s ^ 6 / 2 * (∑ i, ‖A i h‖ ^ 2 + ∑ i, ‖⁅A i, B⁆ h‖ ^ 2) ≤
      twistedForm A B (s ^ 4) (s ^ 6) (s ^ 7) h ((∑ j, A' j * A j + B) h) := by
  rw [twistedForm_generator_eq hadj hanti hAA hAC hA'C]
  have hαM : α ≤ max 1 (max α β) := (le_max_left _ _).trans (le_max_right _ _)
  have hβM : β ≤ max 1 (max α β) := (le_max_right _ _).trans (le_max_right _ _)
  have hM : 1 ≤ max 1 (max α β) := le_max_left _ _
  generalize max 1 (max α β) = M at hαM hβM hM hs
  have cs {κ : Type _} [Fintype κ] (u v : κ → E) :
      -(‖toLp 2 u‖ * ‖toLp 2 v‖) ≤ ∑ i, ⟪u i, v i⟫ :=
    neg_le_of_abs_le (abs_sum_inner_le_norm_toLp u v)
  have hsq {κ : Type _} [Fintype κ] (u : κ → E) : ∑ i, ‖u i‖ ^ 2 = ‖toLp 2 u‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2]
  have c₁ := cs (fun i ↦ A i h) fun i ↦ ∑ j, ⁅A i, A' j⁆ (A j h)
  have c₂ := cs (fun i ↦ A i h) fun i ↦ ⁅A i, B⁆ h
  have c₃ := cs (fun p : ι × ι ↦ A p.1 (A p.2 h)) fun p ↦ ⁅A p.1, B⁆ (A p.2 h)
  have c₄ := cs (fun i ↦ ⁅A i, B⁆ h) fun i ↦ ∑ j, ⁅A i, A' j⁆ (A j h)
  have c₅ := cs (fun i ↦ A i h) fun i ↦ ⁅⁅A i, B⁆, B⁆ h
  have c₆ := cs (fun i ↦ ⁅A i, B⁆ h) fun i ↦ ⁅⁅A i, B⁆, B⁆ h
  have h₁ : 0 ≤ ‖toLp 2 fun i ↦ A i h‖ := norm_nonneg _
  have h₂ : 0 ≤ ‖toLp 2 fun p : ι × ι ↦ A p.1 (A p.2 h)‖ := norm_nonneg _
  have h₃ : 0 ≤ ‖toLp 2 fun i ↦ ⁅A i, B⁆ h‖ := norm_nonneg _
  have h₄ : 0 ≤ ‖toLp 2 fun p : ι × ι ↦ ⁅A p.1, B⁆ (A p.2 h)‖ := norm_nonneg _
  rw [hsq fun i ↦ A i h, hsq fun p : ι × ι ↦ A p.1 (A p.2 h), hsq fun i ↦ ⁅A i, B⁆ h,
    hsq fun p : ι × ι ↦ ⁅A p.1, B⁆ (A p.2 h)]
  replace hα := hα.trans (mul_le_mul_of_nonneg_right hαM (add_nonneg h₁ h₂))
  replace hβ := hβ.trans (mul_le_mul_of_nonneg_right hβM (by positivity))
  refine (twisted_quadratic_ge hM hs0 hs h₁ h₂ h₃ h₄).trans ?_
  gcongr ?_ + s ^ 4 * ?_ + s ^ 6 * ?_ + s ^ 7 * ?_
  · exact le_rfl
  · linarith [mul_le_mul_of_nonneg_left hα h₁]
  · linarith [mul_le_mul_of_nonneg_left hα h₃, mul_le_mul_of_nonneg_left hβ h₁]
  · linarith [mul_le_mul_of_nonneg_left hβ h₃]

end Generator

/-- For the weights `s⁴`, `s⁶`, `s⁷` with `0 ≤ s ≤ 1`, the twisted form satisfies
`((h, h)) ≥ s⁷ (1 - √s) (‖h‖² + ∑ᵢ (‖Aᵢ h‖² + ‖Cᵢ h‖²))`, where `Cᵢ = [Aᵢ, B]`. -/
theorem mul_le_twistedForm_self {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (h : E) :
    s ^ 7 * (1 - √s) * (‖h‖ ^ 2 + (∑ i, ‖A i h‖ ^ 2 + ∑ i, ‖⁅A i, B⁆ h‖ ^ 2)) ≤
      twistedForm A B (s ^ 4) (s ^ 6) (s ^ 7) h h := by
  have key := neg_le_of_abs_le <| abs_twistedForm_self_sub_le (A := A) (B := B) (b := s ^ 6)
    s.sqrt_nonneg (pow_nonneg hs0 4) (pow_nonneg hs0 7)
    (le_of_eq (by rw [Real.sq_sqrt hs0]; ring)) h
  have hP : 0 ≤ ∑ i, ‖A i h‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hr : 0 ≤ 1 - √s := sub_nonneg.2 (Real.sqrt_le_one.2 hs1)
  have h7 : s ^ 7 ≤ 1 := pow_le_one₀ hs0 hs1
  have h74 : s ^ 7 ≤ s ^ 4 := pow_le_pow_of_le_one hs0 hs1 (by norm_num)
  calc _ = (1 - √s) * (s ^ 7 * ‖h‖ ^ 2 +
        (s ^ 7 * ∑ i, ‖A i h‖ ^ 2 + s ^ 7 * ∑ i, ‖⁅A i, B⁆ h‖ ^ 2)) := by ring
    _ ≤ (1 - √s) * (1 * ‖h‖ ^ 2 +
        (s ^ 4 * ∑ i, ‖A i h‖ ^ 2 + s ^ 7 * ∑ i, ‖⁅A i, B⁆ h‖ ^ 2)) := by gcongr
    _ ≤ _ := by linarith [mul_nonneg s.sqrt_nonneg (sq_nonneg ‖h‖)]

/-- For the weights `s⁴`, `s⁶`, `s⁷` with `0 ≤ s ≤ 1`, the twisted form satisfies
`((h, h)) ≤ (1 + √s) (‖h‖² + ∑ᵢ (‖Aᵢ h‖² + ‖Cᵢ h‖²))`, where `Cᵢ = [Aᵢ, B]`. -/
theorem twistedForm_self_le_mul {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (h : E) :
    twistedForm A B (s ^ 4) (s ^ 6) (s ^ 7) h h ≤
      (1 + √s) * (‖h‖ ^ 2 + (∑ i, ‖A i h‖ ^ 2 + ∑ i, ‖⁅A i, B⁆ h‖ ^ 2)) := by
  have key := le_of_abs_le <| abs_twistedForm_self_sub_le (A := A) (B := B) (b := s ^ 6)
    s.sqrt_nonneg (pow_nonneg hs0 4) (pow_nonneg hs0 7)
    (le_of_eq (by rw [Real.sq_sqrt hs0]; ring)) h
  have hP : 0 ≤ ∑ i, ‖A i h‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hQ : 0 ≤ ∑ i, ‖⁅A i, B⁆ h‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h4 : s ^ 4 ≤ 1 := pow_le_one₀ hs0 hs1
  have h7 : s ^ 7 ≤ 1 := pow_le_one₀ hs0 hs1
  calc _ ≤ (1 + √s) * (‖h‖ ^ 2 +
        (s ^ 4 * ∑ i, ‖A i h‖ ^ 2 + s ^ 7 * ∑ i, ‖⁅A i, B⁆ h‖ ^ 2)) := by
        linarith [mul_nonneg s.sqrt_nonneg (sq_nonneg ‖h‖)]
    _ ≤ (1 + √s) * (‖h‖ ^ 2 + (1 * ∑ i, ‖A i h‖ ^ 2 + 1 * ∑ i, ‖⁅A i, B⁆ h‖ ^ 2)) := by gcongr
    _ = _ := by simp only [one_mul]

/-- **Coercivity for Villani's twisted norm.** In the setting of `twistedForm_generator_ge`, assume
moreover that `κ ‖h‖² ≤ ∑ᵢ (‖Aᵢ h‖² + ‖Cᵢ h‖²)`. Then
`((h, L h)) ≥ s⁶ min(1, κ) / (4 (1 + √s)) ((h, h))`. -/
theorem twistedForm_generator_ge_coercive {A' : ι → Module.End ℝ E} {α β s κ : ℝ}
    (hadj : ∀ i x y, ⟪A i x, y⟫ = ⟪x, A' i y⟫)
    (hanti : ∀ x y, ⟪B x, y⟫ = -⟪x, B y⟫) (hAA : ∀ i j, Commute (A i) (A j))
    (hAC : ∀ i j, Commute (A i) ⁅A j, B⁆) (hA'C : ∀ i j, Commute (A' i) ⁅A j, B⁆) {h : E}
    (hα : ‖toLp 2 fun i ↦ ∑ j, ⁅A i, A' j⁆ (A j h)‖ ≤
      α * (‖toLp 2 fun i ↦ A i h‖ + ‖toLp 2 fun p : ι × ι ↦ A p.1 (A p.2 h)‖))
    (hβ : ‖toLp 2 fun i ↦ ⁅⁅A i, B⁆, B⁆ h‖ ≤
      β * (‖toLp 2 fun i ↦ A i h‖ + ‖toLp 2 fun p : ι × ι ↦ A p.1 (A p.2 h)‖ +
        ‖toLp 2 fun i ↦ ⁅A i, B⁆ h‖ + ‖toLp 2 fun p : ι × ι ↦ ⁅A p.1, B⁆ (A p.2 h)‖))
    (hs0 : 0 ≤ s) (hs : 18 * max 1 (max α β) ^ 2 * s ≤ 1)
    (hκ : κ * ‖h‖ ^ 2 ≤ ∑ i, ‖A i h‖ ^ 2 + ∑ i, ‖⁅A i, B⁆ h‖ ^ 2) :
    s ^ 6 * min 1 κ / (4 * (1 + √s)) * twistedForm A B (s ^ 4) (s ^ 6) (s ^ 7) h h ≤
      twistedForm A B (s ^ 4) (s ^ 6) (s ^ 7) h ((∑ j, A' j * A j + B) h) := by
  refine le_trans ?_ (twistedForm_generator_ge hadj hanti hAA hAC hA'C hα hβ hs0 hs)
  have hM : 1 ≤ max 1 (max α β) ^ 2 := one_le_pow₀ (le_max_left _ _)
  have hs1 : s ≤ 1 := by nlinarith
  have hlow := mul_le_twistedForm_self (A := A) (B := B) hs0 hs1 h
  have hupp := twistedForm_self_le_mul (A := A) (B := B) hs0 hs1 h
  have hr : 0 ≤ 1 - √s := sub_nonneg.2 (Real.sqrt_le_one.2 hs1)
  have hX : 0 ≤ ∑ i, ‖A i h‖ ^ 2 + ∑ i, ‖⁅A i, B⁆ h‖ ^ 2 :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  generalize ∑ i, ‖A i h‖ ^ 2 + ∑ i, ‖⁅A i, B⁆ h‖ ^ 2 = X at *
  generalize twistedForm A B (s ^ 4) (s ^ 6) (s ^ 7) h h = T at *
  have hT : 0 ≤ T := le_trans (by positivity) hlow
  have : 0 < 1 + √s := by positivity
  -- `min 1 κ * T ≤ 2 * (1 + √s) * X`, by the upper bound on `T` if `0 ≤ κ`
  have key : min 1 κ * T ≤ 2 * (1 + √s) * X := by
    rcases le_total 0 κ with hκ0 | hκ0
    · have : 0 ≤ min 1 κ := le_min zero_le_one hκ0
      calc min 1 κ * T ≤ min 1 κ * ((1 + √s) * (‖h‖ ^ 2 + X)) := by gcongr
        _ = (1 + √s) * (min 1 κ * ‖h‖ ^ 2 + min 1 κ * X) := by ring
        _ ≤ (1 + √s) * (κ * ‖h‖ ^ 2 + 1 * X) := by
          gcongr
          exacts [min_le_right _ _, min_le_left _ _]
        _ ≤ (1 + √s) * (X + 1 * X) := by gcongr
        _ = 2 * (1 + √s) * X := by ring
    · exact (mul_nonpos_of_nonpos_of_nonneg ((min_le_right _ _).trans hκ0) hT).trans
        (by positivity)
  calc s ^ 6 * min 1 κ / (4 * (1 + √s)) * T = s ^ 6 / (4 * (1 + √s)) * (min 1 κ * T) := by ring
    _ ≤ s ^ 6 / (4 * (1 + √s)) * (2 * (1 + √s) * X) := by gcongr
    _ = s ^ 6 / 2 * X := by field_simp; ring

end TauCeti
