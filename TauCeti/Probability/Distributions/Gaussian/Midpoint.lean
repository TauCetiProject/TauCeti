/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Convex.Measure
import TauCeti.Analysis.Convex.Midpoint.Basic
import TauCeti.Analysis.Convex.Prod
import TauCeti.Probability.Distributions.Gaussian.NullSets
import TauCeti.Probability.Distributions.Gaussian.PrekopaLeindler
import TauCeti.Probability.Distributions.Gaussian.Quantile

/-!
# A midpoint criterion for Gaussian sections

Let `γ` be the standard Gaussian measure on a finite-dimensional real inner product space `E`,
let `Φ` be the standard normal distribution function, and let `S` be a convex subset of `X × E`
for a real vector space `X`. Call `a` an admissible level over `x` if `Φ(a)` is at most the
mass of the section `{y | (x, y) ∈ S}` under `γ`. The pairs of parameters and admissible levels
form a convex set if and only if they are closed under midpoints
(`Convex.convex_setOf_cdf_le_measureReal_stdGaussian_preimage_prodMk_iff_midpoint`).

When `E` is a nonzero subspace of a Euclidean space and `X` is its orthogonal complement, the
convexity of this set is equivalent to that of the closed Gaussian symmetral of `S` along `E`.
The criterion reduces it to weight one half. It does not prove the midpoint condition, which
follows from Ehrhard's inequality at that weight.

Prékopa–Leindler bounds the section masses from below on the segment between two parameters.
We can then apply Jensen's midpoint theorem to the quantiles of the masses. They are capped at a
finite height, because a section of full mass admits every level.

## References

* A. Ehrhard, *Symétrisation dans l'espace de Gauss*, Math. Scand. 53 (1983), 281–301,
  Theorems 3.1 and 3.2.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Pointwise

namespace Convex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {X : Type*} [AddCommGroup X] [Module ℝ X] {S : Set (X × E)}

/-- A common positive lower bound for the Gaussian masses of two sections of a convex set
holds for every section between them. The set need not be measurable. -/
private theorem le_measureReal_stdGaussian_preimage_prodMk_of_mem_segment (hs : Convex ℝ S)
    {x y z : X} {c : ℝ} (hc : 0 < c) (hx : c ≤ (stdGaussian E).real (Prod.mk x ⁻¹' S))
    (hy : c ≤ (stdGaussian E).real (Prod.mk y ⁻¹' S)) (hz : z ∈ segment ℝ x y) :
    c ≤ (stdGaussian E).real (Prod.mk z ⁻¹' S) := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hz
  obtain rfl : u = 1 - v := by linarith
  have hnull (p : X) : NullMeasurableSet (Prod.mk p ⁻¹' S) (stdGaussian E) :=
    (hs.preimage_prodMk p).nullMeasurableSet volume |>.mono_ac
      stdGaussian_absolutelyContinuous_volume
  have hne {p : X} (hp : c ≤ (stdGaussian E).real (Prod.mk p ⁻¹' S)) :
      (Prod.mk p ⁻¹' S).Nonempty := nonempty_of_measureReal_ne_zero (hc.trans_le hp).ne'
  have hv₁ : v ≤ 1 := sub_nonneg.mp hu
  have hPL := (hasPrekopaLeindler_stdGaussian E hv hv₁).measure_rpow_mul_measure_rpow_le hv hv₁
    (hnull x) (hnull y) (hne hx) (hne hy)
  simp only [measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)] at hx hy ⊢
  calc
    ENNReal.ofReal c = ENNReal.ofReal c ^ (1 - v) * ENNReal.ofReal c ^ v := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ hu hv, huv, ENNReal.rpow_one]
    _ ≤ _ := by gcongr
    _ ≤ _ := hPL
    _ ≤ _ := measure_mono (hs.smul_preimage_prodMk_add_smul_preimage_prodMk_subset x y hu hv huv)

/-- The admissible Gaussian levels of a convex family of sets form a convex set if and only if
they pass the midpoint test. A section of mass zero admits no levels, and one of mass one admits
every real level. Neither measurability of the family nor continuity of the section masses is
required. -/
theorem convex_setOf_cdf_le_measureReal_stdGaussian_preimage_prodMk_iff_midpoint
    (hs : Convex ℝ S) :
    Convex ℝ {p : X × ℝ | cdf (gaussianReal 0 1) p.2 ≤
      (stdGaussian E).real (Prod.mk p.1 ⁻¹' S)} ↔
    ∀ x y : X, ∀ a b : ℝ, cdf (gaussianReal 0 1) a ≤ (stdGaussian E).real (Prod.mk x ⁻¹' S) →
      cdf (gaussianReal 0 1) b ≤ (stdGaussian E).real (Prod.mk y ⁻¹' S) →
      cdf (gaussianReal 0 1) ((a + b) / 2) ≤
        (stdGaussian E).real (Prod.mk (midpoint ℝ x y) ⁻¹' S) := by
  constructor
  · intro h x y a b ha hb
    simpa [midpoint_eq_smul_add, Prod.mk_add_mk, Prod.smul_mk, invOf_eq_inv, inv_mul_eq_div] using
      h.midpoint_mem (x := (x, a)) (y := (y, b)) ha hb
  intro htest
  let F (x : X) := (stdGaussian E).real (Prod.mk x ⁻¹' S)
  let Φ := cdf (gaussianReal 0 1)
  have hΦ : StrictMono Φ := strictMono_cdf_gaussianReal 0 one_ne_zero
  rintro ⟨x, a⟩ (ha : Φ a ≤ F x) ⟨y, b⟩ (hb : Φ b ≤ F y) u v hu hv huv
  let D := segment ℝ x y
  have hD : Convex ℝ D := convex_segment x y
  have hx : x ∈ D := left_mem_segment ℝ x y
  have hy : y ∈ D := right_mem_segment ℝ x y
  have hmin (z) (hz : z ∈ D) : Φ (min a b) ≤ F z :=
    hs.le_measureReal_stdGaussian_preimage_prodMk_of_mem_segment
      (cdf_gaussianReal_pos 0 one_ne_zero _) ((hΦ.monotone (min_le_left _ _)).trans ha)
      ((hΦ.monotone (min_le_right _ _)).trans hb) hz
  let g (z : X) := (gaussianReal 0 1).quantile (min (F z) (Φ (max a b)))
  have hg (z) (hz : z ∈ D) : Φ (g z) = min (F z) (Φ (max a b)) :=
    cdf_quantile_gaussianReal 0 one_ne_zero
      ⟨lt_min ((cdf_gaussianReal_pos 0 one_ne_zero _).trans_le (hmin z hz))
        (cdf_gaussianReal_pos 0 one_ne_zero _),
        (min_le_right _ _).trans_lt (cdf_gaussianReal_lt_one 0 one_ne_zero _)⟩
  have hiff (z) (hz : z ∈ D) (t : ℝ) : t ≤ g z ↔ Φ t ≤ F z ∧ t ≤ max a b := by
    rw [← hΦ.le_iff_le, hg z hz, le_min_iff, hΦ.le_iff_le]
  have hcv : ConvexOn ℝ D (-g) := by
    refine hD.convexOn_of_bddAbove_of_midpoint (fun z hz t ht ↦ ⟨-min a b, ?_⟩) fun z hz t ht ↦ ?_
    · rintro _ ⟨p, hp, rfl⟩
      have hp' := hD.segment_subset hz ht hp
      exact neg_le_neg ((hiff p hp' _).mpr ⟨hmin p hp', min_le_max⟩)
    · have hz' := (hiff z hz _).mp le_rfl
      have ht' := (hiff t ht _).mp le_rfl
      simp only [Pi.neg_apply, ← neg_add, neg_div, neg_le_neg_iff]
      exact (hiff _ (hD.midpoint_mem hz ht) _).mpr
        ⟨htest z t _ _ hz'.1 ht'.1, by linarith [hz'.2, ht'.2]⟩
  have h := hcv.2 hx hy hu hv huv
  simp only [Pi.neg_apply, smul_neg, ← neg_add, neg_le_neg_iff] at h
  have hle : u • a + v • b ≤ g (u • x + v • y) := by
    refine le_trans ?_ h
    exact add_le_add (smul_le_smul_of_nonneg_left ((hiff _ hx _).2 ⟨ha, le_max_left _ _⟩) hu)
      (smul_le_smul_of_nonneg_left ((hiff _ hy _).2 ⟨hb, le_max_right _ _⟩) hv)
  exact ((hiff _ (hD hx hy hu hv huv) _).mp hle).1

end Convex
