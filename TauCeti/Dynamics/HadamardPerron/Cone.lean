/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Cone estimates for the Hadamard–Perron graph transform

On the unstable cone, bounds on the nonlinear increments give a lower factor
`μ - (1 + γ) * δ` for the unstable component and preserve the cone. This factor gives
expansion when it exceeds one. On the complementary cone, the norm of the new stable component
is at most `λ + (1 + γ⁻¹) * δ` times the original one. On a convex subset of `U × S`,
derivative bounds imply the required nonlinear increment bounds.

## References

* V. Climenhaga and Ya. Pesin, *Hadamard–Perron theorems and effective hyperbolicity*,
  Theorem 11.1, *Ergodic Theory and Dynamical Systems*, 2016.
  [arXiv:1303.2375](https://arxiv.org/abs/1303.2375).
* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Theorem 6.2.8, Cambridge University Press, 1995.
-/

public section

open Set

namespace TauCeti

/-- If a nonnegative quantity is at most `δ * (x + y)` with `x` and `y` nonnegative, then
either `δ` is nonnegative or `x` and `y` both vanish. -/
private theorem nonneg_or_eq_zero_of_le_mul_add {c δ x y : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (h : c ≤ δ * (x + y)) : 0 ≤ δ ∨ x = 0 ∧ y = 0 := by
  rcases le_or_gt 0 δ with hδ | hδ
  · exact Or.inl hδ
  · have h0 : x + y ≤ 0 := nonpos_of_mul_nonneg_right (hc.trans h) hδ
    exact Or.inr ⟨by linarith, by linarith⟩

/-- Let `a` and `b` be vectors with `μ * ‖u‖ ≤ ‖a‖` and `‖b‖ ≤ λ * ‖v‖`, typically the images of
`u` and `v` under the linear parts, and let `e` and `d` be increments bounded by
`δ * (‖u‖ + ‖v‖)`. Under the Hadamard–Perron smallness inequality, if `(u, v)` lies in the
unstable cone then so does `(a + e, b + d)`, and `‖a + e‖` is at least `μ - (1 + γ) * δ` times
`‖u‖`. -/
theorem hadamardPerron_cone_step {U S : Type*} [SeminormedAddCommGroup U]
    [SeminormedAddCommGroup S] {μ lam δ γ : ℝ} (hγ : 0 ≤ γ) (hlam : 0 ≤ lam)
    (hsmall : δ * (1 + γ) ^ 2 ≤ γ * (μ - lam))
    {u a e : U} {v b d : S} (ha : μ * ‖u‖ ≤ ‖a‖) (hb : ‖b‖ ≤ lam * ‖v‖)
    (hcone : ‖v‖ ≤ γ * ‖u‖)
    (he : ‖e‖ ≤ δ * (‖u‖ + ‖v‖)) (hd : ‖d‖ ≤ δ * (‖u‖ + ‖v‖)) :
    ‖b + d‖ ≤ γ * ‖a + e‖ ∧
      (μ - (1 + γ) * δ) * ‖u‖ ≤ ‖a + e‖ := by
  have hinc : δ * (‖u‖ + ‖v‖) ≤ (1 + γ) * δ * ‖u‖ := by
    rcases nonneg_or_eq_zero_of_le_mul_add (norm_nonneg e) (norm_nonneg u) (norm_nonneg v) he
      with hδ | ⟨hu0, hv0⟩
    · nlinarith [mul_le_mul_of_nonneg_left hcone hδ]
    · simp [hu0, hv0]
  have hu : (μ - (1 + γ) * δ) * ‖u‖ ≤ ‖a + e‖ := by
    nlinarith [he.trans hinc, norm_le_add_norm_add a e]
  have hcoef : lam * γ + (1 + γ) * δ ≤ γ * (μ - (1 + γ) * δ) := by
    nlinarith only [hsmall]
  refine ⟨?_, hu⟩
  calc
    ‖b + d‖ ≤ ‖b‖ + ‖d‖ := norm_add_le _ _
    _ ≤ lam * (γ * ‖u‖) + (1 + γ) * δ * ‖u‖ :=
      add_le_add (hb.trans (mul_le_mul_of_nonneg_left hcone hlam)) (hd.trans hinc)
    _ = (lam * γ + (1 + γ) * δ) * ‖u‖ := by ring
    _ ≤ (γ * (μ - (1 + γ) * δ)) * ‖u‖ :=
      mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
    _ ≤ γ * ‖a + e‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hu hγ

/-- Let `b` be a vector with `‖b‖ ≤ λ * ‖v‖`, typically the image of `v` under the stable linear
part, and let `d` be an increment bounded by `δ * (‖u‖ + ‖v‖)`. In the complementary cone, the
norm of `b + d` is at most `λ + (1 + γ⁻¹) * δ` times `‖v‖`; this is the factor λ′ of Climenhaga
and Pesin (2016), Theorem 11.1. -/
theorem hadamardPerron_stable_increment_le {U S : Type*} [SeminormedAddCommGroup U]
    [SeminormedAddCommGroup S] {lam δ γ : ℝ} (hγ : 0 < γ)
    {u : U} {v b d : S} (hb : ‖b‖ ≤ lam * ‖v‖) (hcone : γ * ‖u‖ ≤ ‖v‖)
    (hd : ‖d‖ ≤ δ * (‖u‖ + ‖v‖)) :
    ‖b + d‖ ≤ (lam + (1 + γ⁻¹) * δ) * ‖v‖ := by
  have hu : ‖u‖ ≤ γ⁻¹ * ‖v‖ := (le_inv_mul_iff₀ hγ).2 hcone
  have hinc : δ * (‖u‖ + ‖v‖) ≤ δ * (γ⁻¹ * ‖v‖ + ‖v‖) := by
    rcases nonneg_or_eq_zero_of_le_mul_add (norm_nonneg d) (norm_nonneg u) (norm_nonneg v) hd
      with hδ | ⟨hu0, hv0⟩
    · exact mul_le_mul_of_nonneg_left (add_le_add hu le_rfl) hδ
    · simp [hu0, hv0]
  calc
    _ ≤ ‖b‖ + ‖d‖ := norm_add_le _ _
    _ ≤ lam * ‖v‖ + δ * (γ⁻¹ * ‖v‖ + ‖v‖) := add_le_add hb (hd.trans hinc)
    _ = _ := by ring

/-- For the map `(u, v) ↦ (A u + r (u, v), B v + s (u, v))` on a convex subset of
`U × S`, derivative bounds on `r` and `s` preserve the unstable-cone condition on differences.
The norm of the new unstable difference is at least `μ - (1 + γ) * δ` times the original norm
`‖x.1 - y.1‖`. -/
theorem hadamardPerron_map_cone_step {U S : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    (A : U →L[ℝ] U) (B : S →L[ℝ] S) {μ lam δ γ : ℝ}
    (hA : ∀ u, μ * ‖u‖ ≤ ‖A u‖) (hB : ∀ v, ‖B v‖ ≤ lam * ‖v‖)
    (hγ : 0 ≤ γ) (hlam : 0 ≤ lam)
    (hsmall : δ * (1 + γ) ^ 2 ≤ γ * (μ - lam)) {D : Set (U × S)} (hD : Convex ℝ D)
    {r : U × S → U} {s : U × S → S} (hr : DifferentiableOn ℝ r D)
    (hs : DifferentiableOn ℝ s D) (hr' : ∀ z ∈ D, ‖fderivWithin ℝ r D z‖ ≤ δ)
    (hs' : ∀ z ∈ D, ‖fderivWithin ℝ s D z‖ ≤ δ) {x y : U × S}
    (hx : x ∈ D) (hy : y ∈ D) (hcone : ‖x.2 - y.2‖ ≤ γ * ‖x.1 - y.1‖) :
    ‖(B x.2 + s x) - (B y.2 + s y)‖ ≤ γ * ‖(A x.1 + r x) - (A y.1 + r y)‖ ∧
      (μ - (1 + γ) * δ) * ‖x.1 - y.1‖ ≤ ‖(A x.1 + r x) - (A y.1 + r y)‖ := by
  have hu : (A x.1 + r x) - (A y.1 + r y) = A (x.1 - y.1) + (r x - r y) := by
    rw [map_sub]
    abel
  have hv : (B x.2 + s x) - (B y.2 + s y) = B (x.2 - y.2) + (s x - s y) := by
    rw [map_sub]
    abel
  rw [hu, hv]
  exact hadamardPerron_cone_step hγ hlam hsmall (hA _) (hB _) hcone
    (hD.norm_image_sub_le_of_norm_fderivWithin_le_prod hr hr' hx hy)
    (hD.norm_image_sub_le_of_norm_fderivWithin_le_prod hs hs' hx hy)

end TauCeti
