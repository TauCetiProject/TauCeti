/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Basic.ENNReal.Inv
import Mathlib.Analysis.Convex.Combination
import TauCeti.Data.ENNReal.Inv

/-!
# The regions of admissible Strichartz exponents

Let `σ ≥ 0` be the decay rate of a dispersive estimate `‖U(s) U(t)*‖_{L¹ → L^∞} ≲ |s - t| ^ (-σ)`.
Following Keel and Tao, a pair of exponents `(q, r)` is `σ`-admissible
(`TauCeti.strichartzAdmissiblePairs σ`) when `2 ≤ q, r ≤ ∞`,

`1 / q + σ / r ≤ σ / 2`,

and `(q, r) ≠ (2, ∞)` when `σ = 1`. It is sharp `σ`-admissible
(`TauCeti.sharpStrichartzAdmissiblePairs σ`) when moreover equality holds. With `d` the dimension,
the Schrödinger equation has `σ = d / 2`, and its admissible pairs, `2 / q + d / r = d / 2` with
`(q, r, d) ≠ (2, ∞, 2)`, are the sharp `d / 2`-admissible ones. The wave equation has
`σ = (d - 1) / 2`, and its admissible pairs, `1 / q + (d - 1) / (2 r) ≤ (d - 1) / 4` with
`(q, r, d) ≠ (2, ∞, 3)`, are the `(d - 1) / 2`-admissible ones.

This file describes both sets in the `(1 / q, 1 / r)` plane, through the map
`(q, r) ↦ (1 / q, 1 / r)`, which is injective on them
(`TauCeti.injOn_toReal_inv_strichartzAdmissiblePairs`).
They lie in the square `[0, 1/2]²`, and in it they are cut out by the line `x + σ y = σ / 2` through
`(0, 1/2)`, the image of `(∞, 2)`:

* the sharp `σ`-admissible pairs form the segment of that line from `(0, 1/2)` to the endpoint where
  the line leaves the square, which is `(σ / 2, 0)` for `σ < 1`, that is `(q, r) = (2 / σ, ∞)`
  (`TauCeti.image_sharpStrichartzAdmissiblePairs_of_lt_one`), and `(1/2, 1/2 - 1 / (2σ))` for
  `σ > 1`, that is the Keel–Tao endpoint `(2, 2σ / (σ - 1))`
  (`TauCeti.image_sharpStrichartzAdmissiblePairs_of_one_lt`).
  The segment is closed, except for `σ = 1`, when the endpoint `(1/2, 0)`, that is `(2, ∞)`, is
  excluded (`TauCeti.image_sharpStrichartzAdmissiblePairs_one`);
* the `σ`-admissible pairs form the part of the square on or below that line: the triangle with
  vertices `(0, 0)`, `(σ / 2, 0)` and `(0, 1/2)` for `σ < 1`
  (`TauCeti.image_strichartzAdmissiblePairs_of_lt_one`), the same triangle without its vertex
  `(1/2, 0)` for `σ = 1` (`TauCeti.image_strichartzAdmissiblePairs_one`), and for `σ > 1` the
  quadrilateral with vertices `(0, 0)`, `(1/2, 0)`, `(1/2, 1/2 - 1 / (2σ))` and `(0, 1/2)`
  (`TauCeti.image_strichartzAdmissiblePairs_of_one_lt`).

For the Schrödinger equation in dimension `d` the endpoints are `(4, ∞)` for `d = 1`, the excluded
`(2, ∞)` for `d = 2`, and `(2, 2d / (d - 2))` for `d ≥ 3`. For the wave equation the region is a
triangle in dimensions `2` and `3`, the vertex `(2, ∞)` missing in dimension `3`, and in dimension
`d ≥ 4` a quadrilateral, whose fourth vertex is the endpoint `(2, 2 (d - 1) / (d - 3))`.

The general descriptions, valid for every real `σ`, are
`TauCeti.image_strichartzAdmissiblePairs` and `TauCeti.image_sharpStrichartzAdmissiblePairs`. The
Strichartz estimates are stated at these pairs: at the sharp pairs for an abstract dispersive family
(`TauCeti.exists_enorm_integral_adjoint_le_of_dispersive`) and for the Schrödinger group
(`TauCeti.exists_eLpNorm_eLpNorm_schrodingerPropagator_le`), and at the `(d - 1) / 2`-admissible
pairs with `r < ∞` for the wave equation, in
`TauCeti.exists_eLpNorm_eLpNorm_waveCosPropagator_add_waveSinPropagator_le_eHomogeneousSobolevNorm`.
Those theorems take admissibility as separate hypotheses on `q` and `r`.

## References

* M. Keel and T. Tao, *Endpoint Strichartz estimates*, Amer. J. Math. 120 (1998), 955–980,
  Section 1 (the definition of `σ`-admissible pairs, before Theorem 1.2).
* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Section 2.3.
-/

public section

open Set
open scoped ENNReal

namespace TauCeti

/-- The `σ`-admissible exponent pairs of Keel and Tao: the pairs `(q, r)` with `2 ≤ q, r ≤ ∞`
and `1 / q + σ / r ≤ σ / 2`, except `(2, ∞)` when `σ = 1`. With `σ = (d - 1) / 2` these are the
admissible pairs of the wave equation in dimension `d`. -/
def strichartzAdmissiblePairs (σ : ℝ) : Set (ℝ≥0∞ × ℝ≥0∞) :=
  {p | 2 ≤ p.1 ∧ 2 ≤ p.2 ∧ (p.1⁻¹).toReal + σ * (p.2⁻¹).toReal ≤ σ / 2 ∧
    (p = (2, ∞) → σ ≠ 1)}

/-- The sharp `σ`-admissible exponent pairs of Keel and Tao: the `σ`-admissible pairs with
`1 / q + σ / r = σ / 2`. With `σ = d / 2` these are the admissible pairs of the Schrödinger
equation in dimension `d`. -/
def sharpStrichartzAdmissiblePairs (σ : ℝ) : Set (ℝ≥0∞ × ℝ≥0∞) :=
  {p | p ∈ strichartzAdmissiblePairs σ ∧ (p.1⁻¹).toReal + σ * (p.2⁻¹).toReal = σ / 2}

variable {σ : ℝ} {p : ℝ≥0∞ × ℝ≥0∞}

@[simp]
theorem mem_strichartzAdmissiblePairs : p ∈ strichartzAdmissiblePairs σ ↔
    2 ≤ p.1 ∧ 2 ≤ p.2 ∧ (p.1⁻¹).toReal + σ * (p.2⁻¹).toReal ≤ σ / 2 ∧
      (p = (2, ∞) → σ ≠ 1) :=
  Iff.rfl

@[simp]
theorem mem_sharpStrichartzAdmissiblePairs : p ∈ sharpStrichartzAdmissiblePairs σ ↔
    p ∈ strichartzAdmissiblePairs σ ∧ (p.1⁻¹).toReal + σ * (p.2⁻¹).toReal = σ / 2 :=
  Iff.rfl

theorem sharpStrichartzAdmissiblePairs_subset_strichartzAdmissiblePairs :
    sharpStrichartzAdmissiblePairs σ ⊆ strichartzAdmissiblePairs σ :=
  fun _ hp ↦ hp.1

/-- The map `(q, r) ↦ (1 / q, 1 / r)` is injective on the `σ`-admissible pairs, so they are
determined by their reciprocals. -/
theorem injOn_toReal_inv_strichartzAdmissiblePairs :
    InjOn (Prod.map (fun q : ℝ≥0∞ ↦ (q⁻¹).toReal) (fun r : ℝ≥0∞ ↦ (r⁻¹).toReal))
      (strichartzAdmissiblePairs σ) := by
  rintro ⟨q, r⟩ ⟨hq, hr, -⟩ ⟨q', r'⟩ ⟨hq', hr', -⟩ h
  simp only [Prod.map_apply, Prod.mk.injEq] at h ⊢
  have key : ∀ {s t : ℝ≥0∞}, 2 ≤ s → 2 ≤ t → (s⁻¹).toReal = (t⁻¹).toReal → s = t :=
    fun hs ht hst ↦ inv_inj.1 <| (ENNReal.toReal_eq_toReal_iff'
      (ENNReal.inv_ne_top.2 (two_pos.trans_le hs).ne')
      (ENNReal.inv_ne_top.2 (two_pos.trans_le ht).ne')).1 hst
  exact ⟨key hq hq' h.1, key hr hr' h.2⟩

/-- The reciprocals `(1 / q, 1 / r)` of the pairs with `2 ≤ q, r` satisfying a condition `R` on
them are the points of the square `[0, 1/2]²` satisfying `R`. -/
private theorem image_setOf_two_le_and (R : ℝ × ℝ → Prop) :
    Prod.map (fun q : ℝ≥0∞ ↦ (q⁻¹).toReal) (fun r : ℝ≥0∞ ↦ (r⁻¹).toReal) ''
        {p | 2 ≤ p.1 ∧ 2 ≤ p.2 ∧ R ((p.1⁻¹).toReal, (p.2⁻¹).toReal)} =
      {z | z ∈ Icc (0 : ℝ) 2⁻¹ ×ˢ Icc (0 : ℝ) 2⁻¹ ∧ R z} := by
  ext ⟨x, y⟩
  simp only [mem_image, mem_ofPred_eq, Prod.exists, Prod.map_apply, Prod.mk.injEq, mem_prod,
    ← ENNReal.image_toReal_inv_Ici_two]
  constructor
  · rintro ⟨q, r, ⟨hq, hr, hR⟩, rfl, rfl⟩
    exact ⟨⟨mem_image_of_mem _ hq, mem_image_of_mem _ hr⟩, hR⟩
  · rintro ⟨⟨⟨q, hq, rfl⟩, r, hr, rfl⟩, hR⟩
    exact ⟨q, r, ⟨hq, hr, hR⟩, rfl, rfl⟩

/-- Among the pairs with `2 ≤ q, r`, the pair `(2, ∞)` is the one with reciprocals `(1/2, 0)`. -/
private theorem eq_two_top_iff {q r : ℝ≥0∞} (hq : 2 ≤ q) (hr : 2 ≤ r) :
    (q, r) = (2, ∞) ↔ ((q⁻¹).toReal, (r⁻¹).toReal) = ((2 : ℝ)⁻¹, 0) := by
  simp only [Prod.mk.injEq]
  refine and_congr ⟨by rintro rfl; simp, fun h ↦ ?_⟩
    (ENNReal.toReal_inv_eq_zero_iff (two_pos.trans_le hr).ne').symm
  have h' : (q⁻¹).toReal = ((2 : ℝ≥0∞)⁻¹).toReal := by simpa using h
  rwa [ENNReal.toReal_eq_toReal_iff' (ENNReal.inv_ne_top.2 (two_pos.trans_le hq).ne') (by simp),
    inv_inj] at h'

/-- **The `σ`-admissible region.** For every real `σ`, the reciprocals `(1 / q, 1 / r)` of the
`σ`-admissible pairs are the points of the square `[0, 1/2]²` on or below the line
`x + σ y = σ / 2`, except the point `(1/2, 0)` when `σ = 1`. -/
theorem image_strichartzAdmissiblePairs (σ : ℝ) :
    Prod.map (fun q : ℝ≥0∞ ↦ (q⁻¹).toReal) (fun r : ℝ≥0∞ ↦ (r⁻¹).toReal) ''
        strichartzAdmissiblePairs σ =
      {z | z ∈ Icc (0 : ℝ) 2⁻¹ ×ˢ Icc (0 : ℝ) 2⁻¹ ∧ z.1 + σ * z.2 ≤ σ / 2 ∧
        (z = (2⁻¹, 0) → σ ≠ 1)} := by
  rw [← image_setOf_two_le_and]
  congr 1
  ext ⟨q, r⟩
  simp only [mem_strichartzAdmissiblePairs, mem_ofPred_eq]
  refine and_congr_right fun hq ↦ and_congr_right fun hr ↦ ?_
  rw [eq_two_top_iff hq hr]

/-- **The sharp `σ`-admissible line.** For every real `σ`, the reciprocals `(1 / q, 1 / r)` of the
sharp `σ`-admissible pairs are the points of the square `[0, 1/2]²` on the line
`x + σ y = σ / 2`, except the point `(1/2, 0)` when `σ = 1`. -/
theorem image_sharpStrichartzAdmissiblePairs (σ : ℝ) :
    Prod.map (fun q : ℝ≥0∞ ↦ (q⁻¹).toReal) (fun r : ℝ≥0∞ ↦ (r⁻¹).toReal) ''
        sharpStrichartzAdmissiblePairs σ =
      {z | z ∈ Icc (0 : ℝ) 2⁻¹ ×ˢ Icc (0 : ℝ) 2⁻¹ ∧ z.1 + σ * z.2 = σ / 2 ∧
        (z = (2⁻¹, 0) → σ ≠ 1)} := by
  rw [← image_setOf_two_le_and]
  congr 1
  ext ⟨q, r⟩
  simp only [mem_sharpStrichartzAdmissiblePairs, mem_strichartzAdmissiblePairs, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hq, hr, -, hne⟩, heq⟩
    exact ⟨hq, hr, heq, by rwa [← eq_two_top_iff hq hr]⟩
  · rintro ⟨hq, hr, heq, hne⟩
    exact ⟨⟨hq, hr, heq.le, by rwa [eq_two_top_iff hq hr]⟩, heq⟩

/-! ### The geometry of the square cut by the line -/

/-- The part of the square `[0, 1/2]²` on or below the line `x + σ y = σ / 2` is convex. -/
private theorem convex_setOf_le (σ : ℝ) :
    Convex ℝ {z : ℝ × ℝ | z ∈ Icc (0 : ℝ) 2⁻¹ ×ˢ Icc (0 : ℝ) 2⁻¹ ∧ z.1 + σ * z.2 ≤ σ / 2} :=
  ((convex_Icc _ _).prod (convex_Icc _ _)).inter <|
    convex_halfSpace_le (LinearMap.fst ℝ ℝ ℝ + σ • LinearMap.snd ℝ ℝ ℝ).isLinear _

/-- The part of the square `[0, 1/2]²` on the line `x + σ y = σ / 2` is convex. -/
private theorem convex_setOf_eq (σ : ℝ) :
    Convex ℝ {z : ℝ × ℝ | z ∈ Icc (0 : ℝ) 2⁻¹ ×ˢ Icc (0 : ℝ) 2⁻¹ ∧ z.1 + σ * z.2 = σ / 2} :=
  ((convex_Icc _ _).prod (convex_Icc _ _)).inter <|
    convex_hyperplane (LinearMap.fst ℝ ℝ ℝ + σ • LinearMap.snd ℝ ℝ ℝ).isLinear _

/-- The point `(0, 1/2)`, the reciprocal of `(∞, 2)`, lies in the square `[0, 1/2]²` on the line
`x + σ y = σ / 2`. -/
private theorem zero_inv_two_mem_setOf_eq (σ : ℝ) :
    ((0 : ℝ), (2⁻¹ : ℝ)) ∈
      {z : ℝ × ℝ | z ∈ Icc (0 : ℝ) 2⁻¹ ×ˢ Icc (0 : ℝ) 2⁻¹ ∧ z.1 + σ * z.2 = σ / 2} :=
  ⟨⟨⟨le_rfl, by norm_num⟩, by norm_num, le_rfl⟩, by ring⟩

/-- For `0 ≤ σ`, the origin lies in the square `[0, 1/2]²` on or below the line
`x + σ y = σ / 2`. -/
private theorem zero_mem_setOf_le (h0 : 0 ≤ σ) :
    (0 : ℝ × ℝ) ∈
      {z : ℝ × ℝ | z ∈ Icc (0 : ℝ) 2⁻¹ ×ˢ Icc (0 : ℝ) 2⁻¹ ∧ z.1 + σ * z.2 ≤ σ / 2} :=
  ⟨⟨⟨le_rfl, by norm_num⟩, le_rfl, by norm_num⟩,
    by simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero]; linarith⟩

/-- For `1 ≤ σ`, the point `(1/2, 1/2 - 1 / (2σ))` lies in the square `[0, 1/2]²` on the line
`x + σ y = σ / 2`. -/
private theorem endpoint_mem_setOf_eq (h1 : 1 ≤ σ) :
    ((2⁻¹ : ℝ), 2⁻¹ - (2 * σ)⁻¹) ∈
      {z : ℝ × ℝ | z ∈ Icc (0 : ℝ) 2⁻¹ ×ˢ Icc (0 : ℝ) 2⁻¹ ∧ z.1 + σ * z.2 = σ / 2} := by
  have hinv : (2 * σ)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos (by linarith)
  refine ⟨⟨⟨by norm_num, le_rfl⟩, by dsimp only; linarith,
    by dsimp only; linarith [inv_nonneg.2 (by linarith : (0 : ℝ) ≤ 2 * σ)]⟩, ?_⟩
  dsimp only
  field_simp
  ring

/-- For `0 ≤ σ ≤ 1`, the line `x + σ y = σ / 2` meets the square `[0, 1/2]²` in the segment from
`(0, 1/2)` to `(σ / 2, 0)`. -/
private theorem setOf_eq_eq_segment_of_le_one (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    {z : ℝ × ℝ | z ∈ Icc (0 : ℝ) 2⁻¹ ×ˢ Icc (0 : ℝ) 2⁻¹ ∧ z.1 + σ * z.2 = σ / 2} =
      segment ℝ (0, 2⁻¹) (σ / 2, 0) := by
  refine Subset.antisymm ?_ ((convex_setOf_eq σ).segment_subset ?_ ?_)
  · rintro ⟨x, y⟩ ⟨⟨-, hy0, hy⟩, hl⟩
    refine ⟨2 * y, 1 - 2 * y, by linarith, by linarith, by ring, ?_⟩
    ext <;>
      simp only [Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk_add_mk, zero_add, add_zero] <;>
      linarith
  · exact zero_inv_two_mem_setOf_eq σ
  · exact ⟨⟨⟨by linarith, by linarith⟩, le_rfl, by norm_num⟩, by ring⟩

/-- For `1 ≤ σ`, the line `x + σ y = σ / 2` meets the square `[0, 1/2]²` in the segment from
`(0, 1/2)` to `(1/2, 1/2 - 1 / (2σ))`. -/
private theorem setOf_eq_eq_segment_of_one_le (h1 : 1 ≤ σ) :
    {z : ℝ × ℝ | z ∈ Icc (0 : ℝ) 2⁻¹ ×ˢ Icc (0 : ℝ) 2⁻¹ ∧ z.1 + σ * z.2 = σ / 2} =
      segment ℝ (0, 2⁻¹) (2⁻¹, 2⁻¹ - (2 * σ)⁻¹) := by
  refine Subset.antisymm ?_
    ((convex_setOf_eq σ).segment_subset (zero_inv_two_mem_setOf_eq σ) (endpoint_mem_setOf_eq h1))
  rintro ⟨x, y⟩ ⟨⟨⟨hx0, hx⟩, -⟩, hl⟩
  refine ⟨1 - 2 * x, 2 * x, by linarith, by linarith, by ring, ?_⟩
  ext
  · simp only [Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk_add_mk, zero_add]; ring
  · simp only [Prod.smul_mk, smul_eq_mul, Prod.snd_add, mul_zero]
    field_simp
    linarith

/-- For `0 ≤ σ ≤ 1`, the part of the square `[0, 1/2]²` on or below the line
`x + σ y = σ / 2` is the triangle with vertices `(0, 0)`, `(σ / 2, 0)` and `(0, 1/2)`. -/
private theorem setOf_le_eq_convexHull_of_le_one (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    {z : ℝ × ℝ | z ∈ Icc (0 : ℝ) 2⁻¹ ×ˢ Icc (0 : ℝ) 2⁻¹ ∧ z.1 + σ * z.2 ≤ σ / 2} =
      convexHull ℝ {0, (σ / 2, 0), (0, 2⁻¹)} := by
  refine Subset.antisymm ?_ (convexHull_min ?_ (convex_setOf_le σ))
  · rintro ⟨x, y⟩ ⟨⟨⟨hx0, -⟩, hy0, hy⟩, hl⟩
    -- The weights of the vertices are `1 - 2x / σ - 2y`, `2x / σ` and `2y`; for `σ = 0` the
    -- point lies on the segment `x = 0`, where the junk value `2x / 0 = 0` is the right weight.
    have hxσ : σ * (2 * x / σ) = 2 * x := by
      rcases h0.eq_or_lt with rfl | hσ
      · simp only [zero_mul, add_zero, zero_div] at hl ⊢
        linarith
      · field_simp
    have hw : 2 * x / σ + 2 * y ≤ 1 := by
      have : 2 * x / σ ≤ 1 - 2 * y := div_le_of_le_mul₀ h0 (by linarith) (by linarith)
      linarith
    have hw0 : 0 ≤ 2 * x / σ := div_nonneg (by linarith) h0
    have h := (convex_convexHull ℝ ({0, (σ / 2, 0), (0, 2⁻¹)} : Set (ℝ × ℝ))).sum_mem
      (t := Finset.univ) (w := ![1 - 2 * x / σ - 2 * y, 2 * x / σ, 2 * y])
      (z := ![0, (σ / 2, 0), (0, 2⁻¹)])
      (fun i _ ↦ by
        fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val] <;>
          linarith)
      (by
        simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        ring)
      (fun i _ ↦ subset_convexHull ℝ _ (by fin_cases i <;> simp))
    convert h using 1
    ext
    · simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, smul_zero, Prod.smul_mk, smul_eq_mul, mul_zero, zero_add,
        Prod.mk_add_mk, add_zero]
      linarith
    · simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, smul_zero, Prod.smul_mk, smul_eq_mul, mul_zero, zero_add,
        Prod.mk_add_mk, add_zero]
      ring
  · rintro _ (rfl | rfl | rfl)
    · exact zero_mem_setOf_le h0
    · exact ⟨⟨⟨by linarith, by linarith⟩, le_rfl, by norm_num⟩, by simp⟩
    · exact And.imp_right le_of_eq (zero_inv_two_mem_setOf_eq σ)

/-- For `1 ≤ σ`, the part of the square `[0, 1/2]²` on or below the line `x + σ y = σ / 2` is the
quadrilateral with vertices `(0, 0)`, `(1/2, 0)`, `(1/2, 1/2 - 1 / (2σ))` and `(0, 1/2)`. -/
private theorem setOf_le_eq_convexHull_of_one_le (h1 : 1 ≤ σ) :
    {z : ℝ × ℝ | z ∈ Icc (0 : ℝ) 2⁻¹ ×ˢ Icc (0 : ℝ) 2⁻¹ ∧ z.1 + σ * z.2 ≤ σ / 2} =
      convexHull ℝ {0, (2⁻¹, 0), (2⁻¹, 2⁻¹ - (2 * σ)⁻¹), (0, 2⁻¹)} := by
  have hσ : 0 < σ := lt_of_lt_of_le one_pos h1
  refine Subset.antisymm ?_ (convexHull_min ?_ (convex_setOf_le σ))
  · rintro ⟨x, y⟩ ⟨⟨⟨hx0, hx⟩, hy0, -⟩, hl⟩
    -- With `θ = y / (1/2 - x / σ)`, the weights of the vertices are `(1 - 2x) (1 - θ)`,
    -- `2x (1 - θ)`, `2x θ` and `(1 - 2x) θ`. If `1/2 - x / σ = 0`, then `y = 0` and `θ = 0`.
    obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 2⁻¹ - x / σ := ⟨_, rfl⟩
    have hyD : y ≤ D := by
      have : x / σ ≤ 2⁻¹ - y := by rw [div_le_iff₀ hσ]; linarith
      linarith
    have hθ0 : 0 ≤ y / D := div_nonneg hy0 (hy0.trans hyD)
    have hθ1 : y / D ≤ 1 := div_le_one_of_le₀ hyD (hy0.trans hyD)
    have hθD : y / D * D = y := by
      rcases (hy0.trans hyD).eq_or_lt with h | h
      · rw [← h, mul_zero]; linarith
      · exact div_mul_cancel₀ _ h.ne'
    have h := (convex_convexHull ℝ
      ({0, (2⁻¹, 0), (2⁻¹, 2⁻¹ - (2 * σ)⁻¹), (0, 2⁻¹)} : Set (ℝ × ℝ))).sum_mem
      (t := Finset.univ) (w := ![(1 - 2 * x) * (1 - y / D), 2 * x * (1 - y / D),
        2 * x * (y / D), (1 - 2 * x) * (y / D)])
      (z := ![0, (2⁻¹, 0), (2⁻¹, 2⁻¹ - (2 * σ)⁻¹), (0, 2⁻¹)])
      (fun i _ ↦ by
        fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val] <;>
          apply mul_nonneg <;> linarith)
      (by
        simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        ring)
      (fun i _ ↦ subset_convexHull ℝ _ (by fin_cases i <;> simp))
    have h2 : y / D * (2 * x * (2⁻¹ - (2 * σ)⁻¹) + (1 - 2 * x) * 2⁻¹) = y := by
      conv_rhs => rw [← hθD]
      congr 1
      rw [hD]
      field_simp
      ring
    convert h using 1
    ext <;>
      simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, smul_zero, Prod.smul_mk, smul_eq_mul, mul_zero, zero_add,
        Prod.mk_add_mk, add_zero]
    · ring
    · linear_combination -h2
  · rintro _ (rfl | rfl | rfl | rfl)
    · exact zero_mem_setOf_le hσ.le
    · exact ⟨⟨⟨by norm_num, le_rfl⟩, le_rfl, by norm_num⟩,
        by simp only [mul_zero, add_zero]; linarith⟩
    · exact And.imp_right le_of_eq (endpoint_mem_setOf_eq h1)
    · exact And.imp_right le_of_eq (zero_inv_two_mem_setOf_eq σ)

/-! ### The admissible segments and regions -/

/-- **The sharp admissible segment, `σ < 1`.** For `0 ≤ σ < 1`, the reciprocals `(1 / q, 1 / r)`
of the sharp `σ`-admissible pairs form the closed segment from `(0, 1/2)` to `(σ / 2, 0)`, the
reciprocals of `(∞, 2)` and `(2 / σ, ∞)`. For the Schrödinger equation on the line, `σ = 1/2`,
the second endpoint is `(4, ∞)`. -/
theorem image_sharpStrichartzAdmissiblePairs_of_lt_one (h0 : 0 ≤ σ) (h1 : σ < 1) :
    Prod.map (fun q : ℝ≥0∞ ↦ (q⁻¹).toReal) (fun r : ℝ≥0∞ ↦ (r⁻¹).toReal) ''
        sharpStrichartzAdmissiblePairs σ =
      segment ℝ (0, 2⁻¹) (σ / 2, 0) := by
  rw [image_sharpStrichartzAdmissiblePairs, ← setOf_eq_eq_segment_of_le_one h0 h1.le]
  ext z
  exact and_congr_right fun _ ↦ and_iff_left fun _ ↦ h1.ne

/-- **The sharp admissible segment, `σ = 1`.** The reciprocals `(1 / q, 1 / r)` of the sharp
`1`-admissible pairs form the segment from `(0, 1/2)` to `(1/2, 0)` without its endpoint
`(1/2, 0)`, the reciprocal of the excluded pair `(2, ∞)`. This is the Schrödinger equation in the
plane. -/
theorem image_sharpStrichartzAdmissiblePairs_one :
    Prod.map (fun q : ℝ≥0∞ ↦ (q⁻¹).toReal) (fun r : ℝ≥0∞ ↦ (r⁻¹).toReal) ''
        sharpStrichartzAdmissiblePairs 1 =
      segment ℝ (0, 2⁻¹) (2⁻¹, 0) \ {(2⁻¹, 0)} := by
  have h := setOf_eq_eq_segment_of_le_one (σ := 1) zero_le_one le_rfl
  rw [one_div] at h
  rw [image_sharpStrichartzAdmissiblePairs, ← h, one_div]
  ext z
  simp [and_assoc]

/-- **The sharp admissible segment, `σ > 1`.** For `1 < σ`, the reciprocals `(1 / q, 1 / r)` of
the sharp `σ`-admissible pairs form the closed segment from `(0, 1/2)` to
`(1/2, 1/2 - 1 / (2σ))`, the reciprocals of `(∞, 2)` and of the Keel–Tao endpoint
`(2, 2σ / (σ - 1))`. For the Schrödinger equation in dimension `d ≥ 3`, `σ = d / 2`, the endpoint
is `(2, 2d / (d - 2))`. -/
theorem image_sharpStrichartzAdmissiblePairs_of_one_lt (h1 : 1 < σ) :
    Prod.map (fun q : ℝ≥0∞ ↦ (q⁻¹).toReal) (fun r : ℝ≥0∞ ↦ (r⁻¹).toReal) ''
        sharpStrichartzAdmissiblePairs σ =
      segment ℝ (0, 2⁻¹) (2⁻¹, 2⁻¹ - (2 * σ)⁻¹) := by
  rw [image_sharpStrichartzAdmissiblePairs, ← setOf_eq_eq_segment_of_one_le h1.le]
  ext z
  exact and_congr_right fun _ ↦ and_iff_left fun _ ↦ h1.ne'

/-- **The admissible triangle, `σ < 1`.** For `0 ≤ σ < 1`, the reciprocals `(1 / q, 1 / r)` of
the `σ`-admissible pairs form the closed triangle with vertices `(0, 0)`, `(σ / 2, 0)` and
`(0, 1/2)`. For the wave equation in the plane, `σ = 1/2`, the vertex `(1/4, 0)` is the reciprocal
of `(4, ∞)`. -/
theorem image_strichartzAdmissiblePairs_of_lt_one (h0 : 0 ≤ σ) (h1 : σ < 1) :
    Prod.map (fun q : ℝ≥0∞ ↦ (q⁻¹).toReal) (fun r : ℝ≥0∞ ↦ (r⁻¹).toReal) ''
        strichartzAdmissiblePairs σ =
      convexHull ℝ {0, (σ / 2, 0), (0, 2⁻¹)} := by
  rw [image_strichartzAdmissiblePairs, ← setOf_le_eq_convexHull_of_le_one h0 h1.le]
  ext z
  exact and_congr_right fun _ ↦ and_iff_left fun _ ↦ h1.ne

/-- **The admissible triangle, `σ = 1`.** The reciprocals `(1 / q, 1 / r)` of the `1`-admissible
pairs form the triangle with vertices `(0, 0)`, `(1/2, 0)` and `(0, 1/2)` without its vertex
`(1/2, 0)`, the reciprocal of the excluded pair `(2, ∞)`. This is the wave equation in dimension
`3`. -/
theorem image_strichartzAdmissiblePairs_one :
    Prod.map (fun q : ℝ≥0∞ ↦ (q⁻¹).toReal) (fun r : ℝ≥0∞ ↦ (r⁻¹).toReal) ''
        strichartzAdmissiblePairs 1 =
      convexHull ℝ {0, (2⁻¹, 0), (0, 2⁻¹)} \ {(2⁻¹, 0)} := by
  have h := setOf_le_eq_convexHull_of_le_one (σ := 1) zero_le_one le_rfl
  rw [one_div] at h
  rw [image_strichartzAdmissiblePairs, ← h, one_div]
  ext z
  simp [and_assoc]

/-- **The admissible quadrilateral, `σ > 1`.** For `1 < σ`, the reciprocals `(1 / q, 1 / r)` of
the `σ`-admissible pairs form the closed quadrilateral with vertices `(0, 0)`, `(1/2, 0)`,
`(1/2, 1/2 - 1 / (2σ))` and `(0, 1/2)`; the third vertex is the reciprocal of the Keel–Tao
endpoint `(2, 2σ / (σ - 1))`. For the wave equation in dimension `d ≥ 4`, `σ = (d - 1) / 2`, it is
`(2, 2 (d - 1) / (d - 3))`. -/
theorem image_strichartzAdmissiblePairs_of_one_lt (h1 : 1 < σ) :
    Prod.map (fun q : ℝ≥0∞ ↦ (q⁻¹).toReal) (fun r : ℝ≥0∞ ↦ (r⁻¹).toReal) ''
        strichartzAdmissiblePairs σ =
      convexHull ℝ {0, (2⁻¹, 0), (2⁻¹, 2⁻¹ - (2 * σ)⁻¹), (0, 2⁻¹)} := by
  rw [image_strichartzAdmissiblePairs, ← setOf_le_eq_convexHull_of_one_le h1.le]
  ext z
  exact and_congr_right fun _ ↦ and_iff_left fun _ ↦ h1.ne'

end TauCeti
