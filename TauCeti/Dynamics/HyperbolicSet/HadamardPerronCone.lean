/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Cone estimates for the Hadamard–Perron graph transform

The coordinates are the unstable and stable summands. Bounds on the nonlinear increments
yield expansion in the unstable coordinate and forward invariance of the unstable cone.
On a convex box, derivative bounds imply the required increment bounds.
-/

public section

open Set

namespace TauCeti

variable {U S : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- Under the Hadamard–Perron smallness inequality, the unstable cone is preserved and its
unstable coordinate expands by at least `μ - (1 + γ) * δ`. -/
theorem hadamardPerron_cone_step
    (A : U →L[ℝ] U) (B : S →L[ℝ] S) {μ lam δ γ : ℝ}
    (hA : ∀ u, μ * ‖u‖ ≤ ‖A u‖) (hB : ∀ v, ‖B v‖ ≤ lam * ‖v‖)
    (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hlam : 0 ≤ lam)
    (hsmall : δ * (1 + γ) ^ 2 ≤ γ * (μ - lam))
    {u e : U} {v d : S} (hcone : ‖v‖ ≤ γ * ‖u‖)
    (he : ‖e‖ ≤ δ * (‖u‖ + ‖v‖)) (hd : ‖d‖ ≤ δ * (‖u‖ + ‖v‖)) :
    ‖B v + d‖ ≤ γ * ‖A u + e‖ ∧
      (μ - (1 + γ) * δ) * ‖u‖ ≤ ‖A u + e‖ := by
  have hinc : δ * (‖u‖ + ‖v‖) ≤ (1 + γ) * δ * ‖u‖ := calc
    _ ≤ δ * (‖u‖ + γ * ‖u‖) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hcone) hδ
    _ = _ := by ring
  have hu : (μ - (1 + γ) * δ) * ‖u‖ ≤ ‖A u + e‖ := by
    have htri : ‖A u‖ ≤ ‖A u + e‖ + ‖e‖ := by
      simpa only [add_sub_cancel_right] using norm_sub_le (A u + e) e
    nlinarith [hA u, he.trans hinc]
  have hcoef : lam * γ + (1 + γ) * δ ≤ γ * (μ - (1 + γ) * δ) := by
    nlinarith only [hsmall]
  refine ⟨?_, hu⟩
  calc
    ‖B v + d‖ ≤ ‖B v‖ + ‖d‖ := norm_add_le _ _
    _ ≤ lam * (γ * ‖u‖) + (1 + γ) * δ * ‖u‖ :=
      add_le_add ((hB v).trans (mul_le_mul_of_nonneg_left hcone hlam)) (hd.trans hinc)
    _ = (lam * γ + (1 + γ) * δ) * ‖u‖ := by ring
    _ ≤ (γ * (μ - (1 + γ) * δ)) * ‖u‖ :=
      mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
    _ ≤ γ * ‖A u + e‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hu hγ

/-- A derivative bound on a convex coordinate box gives the required increment bound in the
sum of the coordinate distances. -/
theorem hadamardPerron_increment_le
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Set (U × S)} (hD : Convex ℝ D) {r : U × S → V}
    (hr : DifferentiableOn ℝ r D) {δ : ℝ} (hδ : 0 ≤ δ)
    (hderiv : ∀ z ∈ D, ‖fderivWithin ℝ r D z‖ ≤ δ) {x y : U × S}
    (hx : x ∈ D) (hy : y ∈ D) :
    ‖r x - r y‖ ≤ δ * (‖x.1 - y.1‖ + ‖x.2 - y.2‖) := by
  have h := hD.norm_image_sub_le_of_norm_fderivWithin_le hr hderiv hy hx
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hδ)
  rw [Prod.norm_def]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

omit [NormedSpace ℝ U] in
/-- Outside the unstable cone, the stable-coordinate increment grows by at most
the effective stable factor. This bound is used when comparing a backward orbit with
one in the invariant graph. -/
theorem hadamardPerron_stable_increment_le
    (B : S →L[ℝ] S) {lam δ γ : ℝ} (hB : ∀ v, ‖B v‖ ≤ lam * ‖v‖)
    (hδ : 0 ≤ δ) (hγ : 0 < γ)
    {u : U} {v d : S} (hcone : γ * ‖u‖ ≤ ‖v‖)
    (hd : ‖d‖ ≤ δ * (‖u‖ + ‖v‖)) :
    ‖B v + d‖ ≤ (lam + (1 + γ⁻¹) * δ) * ‖v‖ := by
  have hu : ‖u‖ ≤ γ⁻¹ * ‖v‖ := (le_inv_mul_iff₀ hγ).2 hcone
  calc
    _ ≤ ‖B v‖ + ‖d‖ := norm_add_le _ _
    _ ≤ lam * ‖v‖ + δ * (‖u‖ + ‖v‖) := add_le_add (hB v) hd
    _ ≤ lam * ‖v‖ + δ * (γ⁻¹ * ‖v‖ + ‖v‖) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hu le_rfl) hδ)
    _ = _ := by ring

/-- The cone step for two points of a convex box and the corresponding nonlinear coordinate map. -/
theorem hadamardPerron_map_cone_step
    (A : U →L[ℝ] U) (B : S →L[ℝ] S) {μ lam δ γ : ℝ}
    (hA : ∀ u, μ * ‖u‖ ≤ ‖A u‖) (hB : ∀ v, ‖B v‖ ≤ lam * ‖v‖)
    (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hlam : 0 ≤ lam)
    (hsmall : δ * (1 + γ) ^ 2 ≤ γ * (μ - lam)) {D : Set (U × S)} (hD : Convex ℝ D)
    {r : U × S → U} {s : U × S → S} (hr : DifferentiableOn ℝ r D)
    (hs : DifferentiableOn ℝ s D) (hr' : ∀ z ∈ D, ‖fderivWithin ℝ r D z‖ ≤ δ)
    (hs' : ∀ z ∈ D, ‖fderivWithin ℝ s D z‖ ≤ δ) {x y : U × S}
    (hx : x ∈ D) (hy : y ∈ D) (hcone : ‖x.2 - y.2‖ ≤ γ * ‖x.1 - y.1‖) :
    let F := fun p : U × S ↦ (A p.1 + r p, B p.2 + s p)
    ‖(F x).2 - (F y).2‖ ≤ γ * ‖(F x).1 - (F y).1‖ ∧
      (μ - (1 + γ) * δ) * ‖x.1 - y.1‖ ≤ ‖(F x).1 - (F y).1‖ := by
  dsimp only
  have hu : (A x.1 + r x) - (A y.1 + r y) = A (x.1 - y.1) + (r x - r y) := by
    rw [map_sub]
    abel
  have hv : (B x.2 + s x) - (B y.2 + s y) = B (x.2 - y.2) + (s x - s y) := by
    rw [map_sub]
    abel
  rw [hu, hv]
  exact hadamardPerron_cone_step A B hA hB hδ hγ hlam hsmall hcone
    (hadamardPerron_increment_le hD hr hδ hr' hx hy)
    (hadamardPerron_increment_le hD hs hδ hs' hx hy)

end TauCeti
