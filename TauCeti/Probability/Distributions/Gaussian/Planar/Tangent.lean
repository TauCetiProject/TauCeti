/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Analysis.Convex.Strong
import TauCeti.Probability.HasLaw

/-!
# Gaussian mass bounds from a supporting tangent

A planar set symmetric about the vertical axis and contained below the line
`k * x + y = s` has standard Gaussian mass at most
`2 * Φ(s / √(1 + k²)) - Φ(s)`. Reflecting the supporting half-plane gives two
half-planes of equal Gaussian mass, whose union contains the horizontal half-plane
`y ≤ s`. Inclusion-exclusion gives the estimate, without a measurability assumption
on the original set.

For the hypograph of an even concave function, every tangent supplies such a bound.
The tangent intercept and its signed Euclidean distance from the origin give the two CDF
arguments. This is the geometric mass estimate used in the exceptional case of
the planar Gaussian width–perimeter comparison.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric
  sets*, Ann. Probab. 27 (1999), 1922–1938, proof of Theorem 2, the claim preceding
  equation (16).
-/

public section

open Set MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

private theorem measureReal_prod_gaussianReal_halfplane (b s : ℝ) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
        {z : ℝ × ℝ | b * z.1 + z.2 ≤ s} =
      cdf (gaussianReal 0 1) (s / √(1 + b ^ 2)) := by
  have hX := gaussianReal_const_mul (measurePreserving_fst (μ := gaussianReal 0 1)
    (ν := gaussianReal 0 1)).hasLaw b
  have hY := (measurePreserving_snd (μ := gaussianReal 0 1)
    (ν := gaussianReal 0 1)).hasLaw
  have hi := indepFun_prod (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
    (X := fun x : ℝ ↦ b * x) (Y := id) (by fun_prop) measurable_id
  have hZ : HasLaw (fun z : ℝ × ℝ ↦ b * z.1 + z.2)
      (gaussianReal 0 (NNReal.mk (b ^ 2) (sq_nonneg b) + 1))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    refine ⟨by fun_prop, ?_⟩
    simpa only [mul_zero, mul_one, zero_add, Pi.add_def, id_eq] using
      gaussianReal_add_gaussianReal_of_indepFun hi hX hY
  rw [hZ.measureReal_le_eq_cdf, cdf_gaussianReal_eq_cdf_zero_one 0 (by positivity)]
  simp only [sub_zero, NNReal.coe_add, NNReal.coe_mk, NNReal.coe_one, add_comm]

/-- A set symmetric about the vertical axis and lying in a supporting half-plane has
Gaussian mass at most `2 * Φ(u) - Φ(s)`, where `s` is the vertical intercept and
`u = s / √(1 + k²)` is the signed Euclidean distance of its boundary from the origin.
The set need not be measurable, convex, or closed. -/
theorem measureReal_prod_gaussianReal_le_of_reflection_and_halfplane
    {A : Set (ℝ × ℝ)} (hA : ∀ z ∈ A, (-z.1, z.2) ∈ A) {k s : ℝ}
    (hline : ∀ z ∈ A, k * z.1 + z.2 ≤ s) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).real A ≤
      2 * cdf (gaussianReal 0 1) (s / √(1 + k ^ 2)) - cdf (gaussianReal 0 1) s := by
  let μ := (gaussianReal 0 1).prod (gaussianReal 0 1)
  let H : Set (ℝ × ℝ) := {z | k * z.1 + z.2 ≤ s}
  let H' : Set (ℝ × ℝ) := {z | -k * z.1 + z.2 ≤ s}
  have hmass := measureReal_union_add_inter (μ := μ) (s := H)
    (t := H') (by measurability)
  have hsub : {z : ℝ × ℝ | z.2 ≤ s} ⊆ H ∪ H' := by
    intro z hz
    have hz' : z.2 ≤ s := hz
    rcases le_total (k * z.1) 0 with hk | hk
    · exact Or.inl (by dsimp only [H, mem_ofPred_eq]; linarith)
    · exact Or.inr (by dsimp only [H', mem_ofPred_eq]; nlinarith)
  have hlow := measureReal_mono (μ := μ) hsub
  have hsnd := (measurePreserving_snd (μ := gaussianReal 0 1)
    (ν := gaussianReal 0 1)).hasLaw.measureReal_le_eq_cdf s
  rw [hsnd] at hlow
  have hupper : μ.real A ≤ μ.real (H ∩ H') := measureReal_mono fun z hz ↦
    ⟨hline z hz, by simpa only [H', mem_ofPred_eq, neg_mul, mul_neg] using hline _ (hA z hz)⟩
  simp only [H, H', μ, measureReal_prod_gaussianReal_halfplane, neg_sq] at hmass
  linarith

end TauCeti.Probability

namespace ConcaveOn

open TauCeti.Probability

/-- The Gaussian mass of an even concave hypograph is bounded by the vertical
intercept and signed Euclidean distance of any supporting tangent. Only differentiability
within the domain at the contact point is needed. The domain may be any symmetric
convex set, including an open interval. -/
theorem measureReal_prod_gaussianReal_hypograph_le
    {D : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ D f)
    (hD : ∀ t ∈ D, -t ∈ D) (heven : ∀ t ∈ D, f (-t) = f t)
    {x m : ℝ} (hx : x ∈ D) (hd : HasDerivWithinAt f m D x) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
        {z : ℝ × ℝ | z.1 ∈ D ∧ z.2 ≤ f z.1} ≤
      2 * cdf (gaussianReal 0 1) ((f x - m * x) / √(1 + m ^ 2)) -
        cdf (gaussianReal 0 1) (f x - m * x) := by
  have ht (t : ℝ) (ht : t ∈ D) : f t ≤ f x + m * (t - x) := by
    simpa only [ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, mul_comm] using hf.le_add_of_hasFDerivWithinAt hx ht hd.hasFDerivWithinAt
  simpa only [neg_sq] using
    (measureReal_prod_gaussianReal_le_of_reflection_and_halfplane
      (A := {z : ℝ × ℝ | z.1 ∈ D ∧ z.2 ≤ f z.1})
      (k := -m) (s := f x - m * x)
      (fun z hz ↦ ⟨hD z.1 hz.1, by simpa only [heven z.1 hz.1] using hz.2⟩)
      (fun z hz ↦ by have := ht z.1 hz.1; nlinarith [hz.2]))

end ConcaveOn
