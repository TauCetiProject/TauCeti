/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.MomentEstimate
public import TauCeti.NumericalAnalysis.FiniteElement.BrokenPolynomial.Approximation
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm.Basic
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# L² approximation from Raviart–Thomas moments

A Raviart–Thomas field of order `k` matching the moments of an `H^r` field approximates it
to order `r` for every integer `1 ≤ r ≤ k + 1`. The facet data use the Sobolev traces of
the components. The estimate is local and uniform on shape-regular simplices, so it
can be summed for the comparison flux of the mixed diffusion method.

Subtracting a Bramble–Hilbert polynomial from both fields preserves the moment equalities.
The scaled moment estimate then applies to the volume and trace errors of that polynomial.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*,
  Springer, 2021, Definition 14.10 and Proposition 14.15.
* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and
  Mixed PDEs*, Springer, 2021, Theorem 51.16.
-/

public section

open Affine Affine.Simplex MeasureTheory MvPolynomial
open scoped ENNReal RealInnerProductSpace

namespace TauCeti

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "P" => MvPolynomial (Fin d) ℝ
local notation "V" "(" v ")" => (fun x : E ↦
  (WithLp.toLp 2 fun l ↦ polynomialEvalₗ (Fin d) (v l) x : E))

private theorem facet_moment_sub {K : Simplex ℝ E d} (i : Fin (d + 1))
    {g : E → E} (hg : MemLp g 2 (μHE[d - 1].restrict (K.faceOpposite i).closedInterior))
    {v : Fin d → P} (p : Fin d → P) (r : P)
    (h : (∫ x in (K.faceOpposite i).closedInterior,
      normalComp v (K.facetNormal i) x * polynomialEvalₗ _ r x ∂μHE[d - 1]) =
      ∫ x in (K.faceOpposite i).closedInterior,
        ⟪g x, K.facetNormal i⟫ * polynomialEvalₗ _ r x ∂μHE[d - 1]) :
    (∫ x in (K.faceOpposite i).closedInterior,
      normalComp (v - p) (K.facetNormal i) x * polynomialEvalₗ _ r x ∂μHE[d - 1]) =
    ∫ x in (K.faceOpposite i).closedInterior,
      ⟪(g - V(p)) x, K.facetNormal i⟫ * polynomialEvalₗ _ r x ∂μHE[d - 1] := by
  have hi (w : Fin d → P) := (K.faceOpposite i)
    |>.integrableOn_euclideanHausdorffMeasure_of_continuousOn_closedInterior
      ((continuous_normalComp w (K.facetNormal i)).mul
        (r.contDiff_polynomialEvalₗ (n := 0)).continuous).continuousOn
  have hj := (hg.inner_const (𝕜 := ℝ) (K.facetNormal i)).integrable_mul
    ((K.faceOpposite i).memLp_euclideanHausdorffMeasure_polynomialEvalₗ r 2)
  simp only [normalComp_sub, Pi.sub_apply, inner_sub_left, ← normalComp_eq_inner, sub_mul]
  simp only [Pi.mul_def] at hi hj
  rw [integral_sub (hi v) (hi p), integral_sub hj (hi p), h]

omit [NeZero d] in
private theorem cell_moment_sub {K : Simplex ℝ E d}
    {f : E → E} (hf : MemLp f 2 (volume.restrict K.closedInterior))
    {v : Fin d → P} (p r : Fin d → P)
    (h : (∫ x in K.closedInterior, ∑ l, polynomialEvalₗ _ (v l) x * polynomialEvalₗ _ (r l) x) =
      ∫ x in K.closedInterior, ∑ l, f x l * polynomialEvalₗ _ (r l) x) :
    (∫ x in K.closedInterior,
      ∑ l, polynomialEvalₗ _ ((v - p) l) x * polynomialEvalₗ _ (r l) x) =
    ∫ x in K.closedInterior, ∑ l, (f - V(p)) x l * polynomialEvalₗ _ (r l) x := by
  have hi (w : Fin d → P) := integrable_finsetSum Finset.univ fun l _ ↦
    K.integrableOn_polynomialEvalₗ_mul (w l) (r l)
  have hr (l) := K.memLp_euclideanHausdorffMeasure_polynomialEvalₗ (r l) 2
  simp only [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at hi hr
  have hj := integrable_finsetSum Finset.univ fun l _ ↦ (hf.eval_piLp l).integrable_mul (hr l)
  simp only [Pi.sub_apply, map_sub, PiLp.sub_apply, sub_mul,
    Finset.sum_sub_distrib]
  simp only [Pi.mul_def] at hj
  rw [integral_sub (hi v) (hi p), integral_sub hj (hi p), h]

private theorem exists_integral_norm_sub_sq_le (σ : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Simplex ℝ E d, K.cellDiam ≤ σ * K.cellInball →
      ∀ (v p : Fin d → P), v ∈ raviartThomas (Fin d) ℝ k → p ∈ raviartThomas (Fin d) ℝ k →
      ∀ (f : E → E) (g : Fin (d + 1) → E → E) (B : ℝ),
      MemLp f 2 (volume.restrict K.closedInterior) →
      (∫ x in K.closedInterior, ‖(f - V(p)) x‖ ^ 2) ≤ B →
      (∀ i, MemLp (g i) 2 (μHE[d - 1].restrict (K.faceOpposite i).closedInterior)) →
      (∀ i, K.cellDiam * (∫ x in (K.faceOpposite i).closedInterior,
        ‖(g i - V(p)) x‖ ^ 2 ∂μHE[d - 1]) ≤ B) →
      (∀ i, ∀ q ∈ restrictTotalDegree (Fin d) ℝ k,
        (∫ x in (K.faceOpposite i).closedInterior,
          normalComp v (K.facetNormal i) x * polynomialEvalₗ _ q x ∂μHE[d - 1]) =
        ∫ x in (K.faceOpposite i).closedInterior,
          ⟪g i x, K.facetNormal i⟫ * polynomialEvalₗ _ q x ∂μHE[d - 1]) →
      (∀ w : Fin d → P, (∀ l, (w l).totalDegree < k) →
        (∫ x in K.closedInterior, ∑ l, polynomialEvalₗ _ (v l) x * polynomialEvalₗ _ (w l) x) =
        ∫ x in K.closedInterior, ∑ l, f x l * polynomialEvalₗ _ (w l) x) →
      (∫ x in K.closedInterior, ‖(f - V(v)) x‖ ^ 2) ≤ C * B := by
  obtain ⟨D, hD, hd⟩ := exists_integral_norm_sq_le_of_raviartThomas_moments (d := d) σ k
  refine ⟨(1 + √D) ^ 2, sq_nonneg _, fun K hK v p hv hp f g B hf hb hg hc hF hV ↦ ?_⟩
  have hm {m : ℕ} (S : Simplex ℝ E m) (w : Fin d → P) :
      MemLp V(w) 2 (μHE[m].restrict S.closedInterior) :=
    memLp_piLp_iff.mpr fun l ↦ S.memLp_euclideanHausdorffMeasure_polynomialEvalₗ (w l) 2
  have hm' := hm K
  simp only [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at hm'
  have hdiff (i) := (hg i).sub (hm _ p)
  have hn (i) := (hdiff i).inner_const (𝕜 := ℝ) (K.facetNormal i)
  have ht := hd K hK (v - p) (sub_mem hv hp) (f - V(p))
    (fun i x ↦ ⟪(g i - V(p)) x, K.facetNormal i⟫) B (hf.sub (hm' p)) hb hn (by
      intro i
      refine le_trans (mul_le_mul_of_nonneg_left (integral_mono
        ((hn i).norm.integrable_sq) ((hdiff i).norm.integrable_sq) ?_) K.cellDiam_nonneg) (hc i)
      intro x
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      simpa only [norm_facetNormal, mul_one] using
        norm_inner_le_norm (𝕜 := ℝ) ((g i - V(p)) x) (K.facetNormal i))
    (fun i q hq ↦ facet_moment_sub i (hg i) p q (hF i q hq))
    (fun w hw ↦ cell_moment_sub hf p w (hV w hw))
  have he : V(v - p) = V(v) - V(p) := by
    ext x l
    simp
  rw [he] at ht
  have hB := (integral_nonneg fun _ ↦ sq_nonneg _).trans hb
  have htri := (hf.sub (hm' p)).sqrt_integral_norm_add_sq_le ((hm' v).sub (hm' p)).neg
  simp only [← sub_eq_add_neg, sub_sub_sub_cancel_right, Pi.neg_apply, norm_neg] at htri
  refine (Real.sqrt_le_sqrt_iff (by positivity)).mp (htri.trans ?_)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), add_mul, one_mul,
    ← Real.sqrt_mul hD]
  exact add_le_add (Real.sqrt_le_sqrt hb) (Real.sqrt_le_sqrt ht)

local notation "tr₂(" K ")" =>
  Simplex.facetTrace (μ := volume) (p := 2) K finrank_euclideanSpace_fin ENNReal.ofNat_ne_top

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝒫" => MvPolynomial (Fin (n + 1)) ℝ

/-- On simplices with `h_K ≤ σ ρ_K`, any Raviart–Thomas field of order `k` matching the
cell and facet moments gives order-`m + 1` local L² approximation for `m ≤ k`. The bound
uses only the top Sobolev seminorms of the components. The constant depends only on the
dimension, `σ`, `k` and `m`. -/
theorem exists_integral_sum_sub_sq_le_of_raviartThomas_moments (σ : ℝ) (k m : ℕ) (hm : m ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Simplex ℝ 𝔼 (n + 1), K.cellDiam ≤ σ * K.cellInball →
      ∀ (u : Fin (n + 1) → Wkp volume K.cellOpen 2 (m + 1)) (v : Fin (n + 1) → 𝒫),
      v ∈ raviartThomas (Fin (n + 1)) ℝ k →
      (∀ i, ∀ q ∈ restrictTotalDegree (Fin (n + 1)) ℝ k,
        (∫ x in (K.faceOpposite i).closedInterior,
          normalComp v (K.facetNormal i) x * polynomialEvalₗ _ q x ∂μHE[n]) =
        ∫ x in (K.faceOpposite i).closedInterior,
          ⟪WithLp.toLp 2 (fun l ↦ tr₂(K) i (Wkp.firstOrder m (u l)) x), K.facetNormal i⟫ *
            polynomialEvalₗ _ q x ∂μHE[n]) →
      (∀ w : Fin (n + 1) → 𝒫, (∀ l, (w l).totalDegree < k) →
        (∫ x in K.closedInterior, ∑ l, polynomialEvalₗ _ (v l) x * polynomialEvalₗ _ (w l) x) =
        ∫ x in K.closedInterior, ∑ l, Wkp.value (m + 1) (u l) x * polynomialEvalₗ _ (w l) x) →
      (∫ x in K.closedInterior,
        ∑ l, (Wkp.value (m + 1) (u l) x - polynomialEvalₗ _ (v l) x) ^ 2) ≤
        C * (K.cellDiam ^ (m + 1)) ^ 2 *
          ∑ l, Wkp.seminorm (m + 1) (m + 1) le_rfl (u l) ^ 2 := by
  obtain ⟨D, hD, hd⟩ := exists_polynomial_approximation_facetTrace (n := n) σ m
  obtain ⟨A, hA, ha⟩ := exists_integral_norm_sub_sq_le (d := n + 1) σ k
  refine ⟨A * D, mul_nonneg hA hD, fun K hK u v hv hF hV ↦ ?_⟩
  choose p hp hb hc using fun l ↦ hd K hK (u l)
  have hp' : p ∈ raviartThomas (Fin (n + 1)) ℝ k := polyFieldsTotalDegreeLE_le_raviartThomas k
    (mem_polyFieldsTotalDegreeLE.mpr fun l ↦ (hp l).trans hm)
  let f (x : 𝔼) := (WithLp.toLp 2 fun l ↦ Wkp.value (m + 1) (u l) x : 𝔼)
  let g (i : Fin (n + 2)) (x : 𝔼) :=
    (WithLp.toLp 2 fun l ↦ tr₂(K) i (Wkp.firstOrder m (u l)) x : 𝔼)
  have hf : MemLp f 2 (volume.restrict K.closedInterior) := by
    rw [K.convex_closedInterior.restrict_eq_restrict_interior volume, ← K.coe_cellOpen]
    exact memLp_piLp_iff.mpr fun l ↦ Lp.memLp (Wkp.value (m + 1) (u l))
  have hg (i) : MemLp (g i) 2 (μHE[n].restrict (K.faceOpposite i).closedInterior) :=
    memLp_piLp_iff.mpr fun l ↦ Lp.memLp (tr₂(K) i (Wkp.firstOrder m (u l)))
  let B := ∑ l, D * (K.cellDiam ^ (m + 1) * Wkp.seminorm (m + 1) (m + 1) le_rfl (u l)) ^ 2
  -- Expand the vector norms to sum the componentwise approximation bounds.
  have h := ha K hK v p hv hp' f g B hf
  simp only [Pi.sub_apply, PiLp.norm_sq_eq_of_L2, PiLp.sub_apply, Real.norm_eq_abs,
    sq_abs, f, g] at h
  refine (h ?_ hg ?_ hF hV).trans_eq ?_
  · have hi (l) := K.memLp_euclideanHausdorffMeasure_polynomialEvalₗ (p l) 2
    simp only [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at hi
    have hi' (l) := ((hf.eval_piLp l).sub (hi l)).integrable_sq
    simp only [Pi.sub_apply, f] at hi'
    rw [integral_finsetSum _ fun l _ ↦ hi' l]
    exact Finset.sum_le_sum fun l _ ↦ hb l
  · intro i
    have hi (l) := ((hg i |>.eval_piLp l).sub
      ((K.faceOpposite i).memLp_euclideanHausdorffMeasure_polynomialEvalₗ (p l) 2)).integrable_sq
    simp only [Pi.sub_apply, g] at hi
    simp only [Nat.add_sub_cancel]
    rw [integral_finsetSum _ fun l _ ↦ hi l, Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ ↦ hc l i
  · simp only [B, mul_pow, ← Finset.mul_sum, mul_assoc]

end TauCeti
