/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Heun.Orthogonality
public import TauCeti.Analysis.SpecialFunctions.Heun.Polynomial
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Iterated

/-!
# Double orthogonality of Heun polynomials

Fix real `a > 1` and `γ, δ, ε > 0`, and put
`ρ(x) = x ^ (γ - 1) |1 - x| ^ (δ - 1) |a - x| ^ (ε - 1)`.
Heun's operator `D` depends on `α, β` only through `αβ` once `ε = α + β + 1 - γ - δ` is fixed, so
two solutions `f`, `g` of Heun's equations with the same `γ, δ, ε` and with `(q₁, α₁β₁)`,
`(q₂, α₂β₂)` satisfy `g D₁ f - f D₁ g = ((q₁ - q₂) - (α₁β₁ - α₂β₂) x) f g`. Green's identity for
`D₁` on a segment between two singular points, where the bracket of the Lagrange identity
vanishes at both ends, then gives

`(q₁ - q₂) ∫ ρ f g = (α₁β₁ - α₂β₂) ∫ x ρ f g`,

on `[0, 1]` and on `[1, a]`: these are `TauCeti.heun_sub_mul_integral_zero_one` and
`TauCeti.heun_sub_mul_integral_one_a`.

For `n ∈ ℕ` put `βₙ = γ + δ + ε + n - 1`, so that `Hl(a, q; -n, βₙ, γ, δ; ·)` belongs to the
equation with these `γ, δ, ε`. When `q` is an eigenvalue of `Mₙ` it is a Heun polynomial, analytic
at both ends of both segments. For two such polynomials `w₁`, `w₂` with `(n₁, q₁) ≠ (n₂, q₂)`, the
vectors `(∫₀¹ ρ w₁ w₂, ∫₀¹ s ρ w₁ w₂)` and `(∫₁ᵃ ρ w₁ w₂, ∫₁ᵃ t ρ w₁ w₂)` are both orthogonal to
the nonzero vector `(q₁ - q₂, -(α₁β₁ - α₂β₂))` (`α₁β₁ - α₂β₂ = -(n₁ - n₂)(n₁ + n₂ + γ + δ + ε - 1)`
vanishes only for `n₁ = n₂`), so they are parallel. Their determinant is the double integral
`∫₀¹ ∫₁ᵃ (t - s) ρ(s) ρ(t) w₁(s) w₁(t) w₂(s) w₂(t) dt ds`, which therefore vanishes: the products
`w(s) w(t)` are orthogonal on `(0, 1) × (1, a)` for the weight `(t - s) ρ(s) ρ(t)`.

## Main results

* `TauCeti.heunPoly_double_orthogonal`: double orthogonality of Heun polynomials.

## References

* A. Ronveaux (ed.), *Heun's Differential Equations*, Oxford University Press, 1995, Part A,
  §5.3, (5.3.1)–(5.3.7), pp. 63–64.
* *NIST Digital Library of Mathematical Functions*, 31.9.5–31.9.6.
-/

public section

open Complex MeasureTheory Set
open scoped Interval

namespace TauCeti

variable {a γ δ ε : ℝ} {q₁ q₂ : ℂ}

/-- For `γ, δ, ε > 0` and `(n₁, q₁) ≠ (n₂, q₂)`, the vector `(q₁ - q₂, α₁β₁ - α₂β₂)` with
`α_k β_k = -n_k (γ + δ + ε + n_k - 1)` is nonzero:
`α₁β₁ - α₂β₂ = -(n₁ - n₂)(n₁ + n₂ + γ + δ + ε - 1)` vanishes only for `n₁ = n₂`. -/
private theorem sub_ne_zero_or_neg_mul_sub_neg_mul_ne_zero (hγ : 0 < γ) (hδ : 0 < δ) (hε : 0 < ε)
    {n₁ n₂ : ℕ} (hne : (n₁, q₁) ≠ (n₂, q₂)) :
    q₁ - q₂ ≠ 0 ∨ -(n₁ : ℂ) * (γ + δ + ε + n₁ - 1) - -(n₂ : ℂ) * (γ + δ + ε + n₂ - 1) ≠ 0 := by
  by_cases hn : n₁ = n₂
  · subst hn
    exact Or.inl (sub_ne_zero.2 fun h ↦ hne (h ▸ rfl))
  refine Or.inr ?_
  rw [show -(n₁ : ℂ) * (γ + δ + ε + n₁ - 1) - -(n₂ : ℂ) * (γ + δ + ε + n₂ - 1) =
    ((-((n₁ : ℝ) - n₂) * (n₁ + n₂ + γ + δ + ε - 1) : ℝ) : ℂ) by push_cast; ring, ofReal_ne_zero]
  refine mul_ne_zero (neg_ne_zero.2 (sub_ne_zero.2 (Nat.cast_injective.ne hn))) ?_
  have : (1 : ℝ) ≤ n₁ + n₂ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by omega)
  linarith

/-- **Double orthogonality of Heun polynomials** (DLMF 31.9.5–31.9.6; Ronveaux Part A, §5.3,
(5.3.1)–(5.3.7)). Fix real `a > 1` and `γ, δ, ε > 0`, and for `n ∈ ℕ` put
`βₙ = γ + δ + ε + n - 1`, so that `Hl(a, q; -n, βₙ, γ, δ; ·)` belongs to the equation with these
`γ, δ, ε`. If `q₁`, `q₂` are eigenvalues of `M_{n₁}`, `M_{n₂}` and `(n₁, q₁) ≠ (n₂, q₂)`, the
products `w_k(s) w_k(t)` of the Heun polynomials `w_k = Hl(a, q_k; -n_k, β_{n_k}, γ, δ; ·)` are
orthogonal on `(0, 1) × (1, a)` with the weight `(t - s) ρ(s) ρ(t)`, where
`ρ(x) = x ^ (γ - 1) |1 - x| ^ (δ - 1) |a - x| ^ (ε - 1)`. -/
theorem heunPoly_double_orthogonal (ha : 1 < a) (hγ : 0 < γ) (hδ : 0 < δ) (hε : 0 < ε)
    {n₁ n₂ : ℕ}
    (h₁ : (heunPolyMatrix a (-n₁) (γ + δ + ε + n₁ - 1) γ δ n₁).charpoly.eval q₁ = 0)
    (h₂ : (heunPolyMatrix a (-n₂) (γ + δ + ε + n₂ - 1) γ δ n₂).charpoly.eval q₂ = 0)
    (hne : (n₁, q₁) ≠ (n₂, q₂)) :
    let ρ : ℝ → ℝ := fun x => x ^ (γ - 1) * |1 - x| ^ (δ - 1) * |a - x| ^ (ε - 1)
    let w₁ := heunLocal a q₁ (-n₁) (γ + δ + ε + n₁ - 1) γ δ
    let w₂ := heunLocal a q₂ (-n₂) (γ + δ + ε + n₂ - 1) γ δ
    ∫ s in (0 : ℝ)..1, ∫ t in (1 : ℝ)..a,
      ((t - s) * ρ s * ρ t : ℝ) * (w₁ s * w₁ t * w₂ s * w₂ t) = 0 := by
  intro ρ w₁ w₂
  have hγn (n : ℕ) : ∀ j ≤ n, (γ : ℂ) ≠ -(j : ℂ) := fun j _ ↦
    ne_neg_natCast_of_re_pos (by simpa using hγ) j
  have hεn (n : ℕ) : heunEps (-n) (γ + δ + ε + n - 1) γ δ = ε := by rw [heunEps]; ring
  -- Both Heun polynomials are entire and solve their equations off `0`, `1` and `a`.
  have hw₁ := differentiable_heunLocal_of_eval_charpoly_eq_zero (hγn n₁) (Or.inl rfl) h₁
  have hw₂ := differentiable_heunLocal_of_eval_charpoly_eq_zero (hγn n₂) (Or.inl rfl) h₂
  have hsol {U : Set ℂ} (hU : U ⊆ ({0, 1, (a : ℂ)}ᶜ : Set ℂ)) {n : ℕ} {q : ℂ}
      (h : (heunPolyMatrix a (-n) (γ + δ + ε + n - 1) γ δ n).charpoly.eval q = 0) :=
    isHeunSolutionOn_heunLocal_of_eval_charpoly_eq_zero (ofReal_ne_zero.2 (by linarith)) (hγn n)
      (Or.inl rfl) h (fun h ↦ hU h (by simp)) (fun h ↦ hU h (by simp)) (fun h ↦ hU h (by simp))
  have ha₀₁ : a ∉ Icc (0 : ℝ) 1 := fun h ↦ by linarith [h.2]
  have hs₀ := ofReal_image_Ioo_zero_one_subset_compl (a := a) fun t ht h ↦
    ha₀₁ (ofReal_injective h ▸ ht)
  have hs₁ := ofReal_image_Ioo_one_subset_compl (a := a)
  -- The relations `c I₀ = d I₁` on `[0, 1]` and `c J₀ = d J₁` on `[1, a]`.
  have hI := heun_sub_mul_integral_zero_one ha₀₁ hγ hδ (hεn n₁) (hεn n₂)
    (fun t _ ↦ hw₁.analyticAt _) (fun t _ ↦ hw₂.analyticAt _) (hsol hs₀ h₁) (hsol hs₀ h₂)
  have hJ := heun_sub_mul_integral_one_a ha hδ hε (hεn n₁) (hεn n₂)
    (fun t _ ↦ hw₁.analyticAt _) (fun t _ ↦ hw₂.analyticAt _) (hsol hs₁ h₁) (hsol hs₁ h₂)
  -- The double integral is the determinant `I₀ J₁ - I₁ J₀`.
  have hint {x y : ℝ} (hρ : IntervalIntegrable ρ volume x y) {k : ℝ → ℂ} (hk : Continuous k) :
      IntervalIntegrable (fun t ↦ (ρ t : ℂ) * k t) volume x y :=
    IntervalIntegrable.mul_continuousOn ⟨hρ.1.ofReal, hρ.2.ofReal⟩ hk.continuousOn
  have hw : Continuous fun t : ℝ ↦ w₁ t * w₂ t := (hw₁.mul hw₂).continuous.comp continuous_ofReal
  have hρ₀ : IntervalIntegrable ρ volume 0 1 :=
    intervalIntegrable_rpow_mul_abs_one_sub_rpow_mul_abs_sub_rpow_zero_one ha₀₁ hγ hδ
  have hρ₁ : IntervalIntegrable ρ volume 1 a :=
    intervalIntegrable_rpow_mul_abs_one_sub_rpow_mul_abs_sub_rpow_one_a ha hδ hε
  have hdet := integral_integral_sub_mul_mul (hint hρ₀ hw)
    ((hint hρ₀ (continuous_ofReal.mul hw)).congr fun _ _ ↦ mul_left_comm _ _ _) (hint hρ₁ hw)
    ((hint hρ₁ (continuous_ofReal.mul hw)).congr fun _ _ ↦ mul_left_comm _ _ _)
  simp_rw [RCLike.ofReal_eq_complex_ofReal] at hdet
  simp_rw [show ∀ s t : ℝ, (((t - s) * ρ s * ρ t : ℝ) : ℂ) * (w₁ s * w₁ t * w₂ s * w₂ t) =
    ((t : ℂ) - s) * ((ρ s : ℂ) * (w₁ s * w₂ s)) * ((ρ t : ℂ) * (w₁ t * w₂ t)) from
    fun _ _ ↦ by push_cast; ring, hdet]
  simp_rw [← mul_assoc]
  -- `(I₀, I₁)`, `(J₀, J₁)` are orthogonal to `(c, -d) ≠ 0`, so `I₀ J₁ - I₁ J₀ = 0`.
  rw [← Matrix.det_fin_two_of]
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨![q₁ - q₂, -(-(n₁ : ℂ) * (γ + δ + ε + n₁ - 1) -
    -(n₂ : ℂ) * (γ + δ + ε + n₂ - 1))], fun h0 ↦ ?_, ?_⟩
  · simp only [funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.zero_apply, neg_eq_zero] at h0
    exact (sub_ne_zero_or_neg_mul_sub_neg_mul_ne_zero hγ hδ hε hne).elim (· h0.1) (· h0.2)
  · ext i
    fin_cases i <;> simp only [Matrix.mulVec, dotProduct, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.sum_univ_two, Pi.zero_apply]
    · linear_combination hI
    · linear_combination hJ

end TauCeti
