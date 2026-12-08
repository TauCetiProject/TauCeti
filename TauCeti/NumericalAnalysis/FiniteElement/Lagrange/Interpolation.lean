/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Element
public import TauCeti.NumericalAnalysis.FiniteElement.Cell
public import TauCeti.Analysis.Sobolev.Wkp.Seminorm
import TauCeti.NumericalAnalysis.FiniteElement.InverseEstimate
import TauCeti.Analysis.Sobolev.Wkp.BrambleHilbert
import TauCeti.Analysis.Sobolev.Wkp.ContinuousRepresentative.Evaluation
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Topology
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import TauCeti.MeasureTheory.Function.PreciseRepresentative

/-!
# Local Lagrange interpolation error

Nodal interpolation is uniformly bounded in the supremum norm, independently of the cell.
Together with the inverse estimate this bounds its Sobolev seminorms, with the appropriate
powers of the cell diameter. Combining that bound with Bramble–Hilbert polynomial
approximation and the Sobolev pointwise estimate gives the local interpolation error, including
the critical endpoint `p = 1` when `d ≤ r`.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Theorem 11.13.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, §4.4.
-/

public section

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {d : ℕ}

/-- The supremum of a Lagrange interpolant on any full-dimensional cell is bounded by a
constant depending only on dimension and positive degree times any bound on the
absolute values of its nodal data. -/
theorem exists_norm_lagrangeInterpolant_le {k : ℕ} (hk : 0 < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      ∀ {f q : EuclideanSpace ℝ (Fin d) → ℝ}, K.IsLagrangeInterpolant k f q →
        ∀ {B : ℝ}, (∀ α : LatticeIndex d k, ‖f (K.node k α)‖ ≤ B) →
          ∀ x ∈ K.closedInterior, ‖q x‖ ≤ C * B := by
  classical
  let R := refSimplex d
  let hR := R.affineSpan_eq_top finrank_euclideanSpace_fin
  have hb (α : LatticeIndex d k) : ∃ b : ℝ, ∀ x ∈ R.closedInterior,
      ‖R.lagrangeBasis hR k α x‖ ≤ b :=
    R.isCompact_closedInterior.exists_bound_of_continuousOn
      (contDiff_of_mem_polynomialsDegLE (R.lagrangeBasis_mem_polynomialsDegLE hR α) :
        ContDiff ℝ 0 _).continuous.continuousOn
  choose b hb using hb
  refine ⟨∑ α, |b α|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  intro K f q hq B hf x hx
  have hmap := (R.isLagrangeInterpolant_map_iff hk K.cellMap K.cellMap_injective f q)
  rw [K.refSimplex_map_cellMap] at hmap
  have hqR := (hmap.mp hq).eq_sum_smul_lagrangeBasis hR
  have hx' : x ∈ K.cellMap '' R.closedInterior := by
    simpa [R, closedInterior_refSimplex, K.cellMap_image_fullSimplex] using hx
  obtain ⟨y, hy, rfl⟩ := hx'
  calc
    ‖q (K.cellMap y)‖ = ‖(q ∘ K.cellMap) y‖ := by simp
    _ = ‖∑ α, f (K.node k α) * R.lagrangeBasis hR k α y‖ := by
      rw [hqR, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply]
      congr 1
      apply Finset.sum_congr rfl
      intro α _
      rw [← R.node_map hk α K.cellMap K.cellMap_injective, K.refSimplex_map_cellMap]
    _ ≤ ∑ α, ‖f (K.node k α) * R.lagrangeBasis hR k α y‖ := norm_sum_le _ _
    _ ≤ (∑ α, |b α|) * B := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun α _ ↦ ?_
      rw [norm_mul, mul_comm]
      exact mul_le_mul ((hb α y hy).trans (le_abs_self _)) (hf α) (norm_nonneg _) (abs_nonneg _)

/-- On a shape-regular cell, the Sobolev seminorm of an interpolating polynomial of positive
degree is bounded by any bound on the absolute nodal data times a uniform constant and the
diameter to the power `d/p - m`. The dimension is positive and `m ≤ r`. -/
theorem exists_seminorm_lagrangeInterpolant_le [NeZero d] (σ : ℝ) {k : ℕ} (hk : 0 < k)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {m r : ℕ} (hm : m ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      K.cellDiam ≤ σ * K.cellInball →
      ∀ {f q : EuclideanSpace ℝ (Fin d) → ℝ}, K.IsLagrangeInterpolant k f q →
        ∀ (v : Wkp volume K.cellOpen p r),
          (Wkp.value r v : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict K.cellOpen] q →
          ∀ {B : ℝ}, (∀ α : LatticeIndex d k, ‖f (K.node k α)‖ ≤ B) →
            Wkp.seminorm r m hm v ≤ C * K.cellDiam ^ ((d : ℝ) / p.toReal - m) * B := by
  obtain ⟨C₀, hC₀, hsup⟩ := exists_norm_lagrangeInterpolant_le (d := d) hk
  obtain ⟨C₁, hC₁, hinv⟩ := exists_inverse_estimate (d := d) k (Nat.zero_le m)
    (p := ⊤) (q := p) (by simp) Fact.out σ
  refine ⟨C₁ * C₀, mul_nonneg hC₁ hC₀, fun K hK f q hq v hv B hf ↦ ?_⟩
  obtain ⟨α⟩ : Nonempty (LatticeIndex d k) := Fintype.card_pos_iff.mp (by
    rw [LatticeIndex.card]
    exact Nat.choose_pos (by omega))
  have hB := (norm_nonneg _).trans (hf α)
  have hqmem := (K.isLagrangeInterpolant_iff.mp hq).1
  have hqdiff : ContDiff ℝ m q := contDiff_of_mem_polynomialsDegLE hqmem
  have hsupq : eLpNorm q ⊤ (volume.restrict K.closedInterior) ≤ ENNReal.ofReal (C₀ * B) := by
    rw [eLpNorm_exponent_top hqdiff.continuous.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_bound
      ((ae_restrict_iff' K.isCompact_closedInterior.measurableSet).2 ?_)
    exact .of_forall fun x hx ↦ hsup K hq hf x hx
  have h := hinv K hK q hqmem
  rw [eLpNorm_iteratedFDeriv_zero] at h
  have hexp : (0 : ℝ) - m + d * (p⁻¹.toReal - (⊤ : ℝ≥0∞)⁻¹.toReal) =
      (d : ℝ) / p.toReal - m := by simp [ENNReal.toReal_inv, div_eq_mul_inv]; ring
  simp only [Nat.cast_zero, hexp] at h
  have hbound := h.trans (mul_le_mul_right hsupq _)
  rw [← ENNReal.ofReal_mul (mul_nonneg hC₁ (Real.rpow_nonneg K.cellDiam_nonneg _))] at hbound
  rw [Wkp.seminorm_eq_lpNorm_of_contDiffOn hm v hqdiff.contDiffOn hv]
  rw [← toReal_eLpNorm, Affine.Simplex.coe_cellOpen,
    ← K.convex_closedInterior.restrict_eq_restrict_interior volume]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq ?_
  rw [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hC₁ (Real.rpow_nonneg K.cellDiam_nonneg _))
    (mul_nonneg hC₀ hB))]
  ring

section Error

variable [NeZero d] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A continuous representative on a shape-regular closed cell satisfies the scaled
Sobolev pointwise estimate, including at the boundary, if the dimension `d > 0` satisfies
`d < r * p` or `p = 1` and `d ≤ r`. -/
theorem exists_norm_le_sum_seminorm_cell (σ : ℝ) (r : ℕ)
    (hsob : (d : ℝ≥0∞) < r * p ∨ (p = 1 ∧ d ≤ r)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      K.cellDiam ≤ σ * K.cellInball → ∀ (u : Wkp volume K.cellOpen p r)
        {f : EuclideanSpace ℝ (Fin d) → ℝ}, ContinuousOn f K.closedInterior →
        (Wkp.value r u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict K.cellOpen] f →
        ∀ x ∈ K.closedInterior, ‖f x‖ ≤ C * ∑ j : Fin (r + 1),
          K.cellDiam ^ ((j : ℝ) - d / p.toReal) * Wkp.seminorm r j j.is_le u := by
  obtain ⟨C, hC⟩ := Wkp.exists_abs_preciseRepresentative_le_sum_seminorm
    (ι := Fin d) volume r p (2 * σ) (by simpa using hsob)
  refine ⟨|C|, abs_nonneg _, fun K hK u f hf hu x hx ↦ ?_⟩
  have hb : (K.cellOpen : Set (EuclideanSpace ℝ (Fin d))).Nonempty := by
    simpa only [Affine.Simplex.coe_cellOpen] using
      K.interior_closedInterior_nonempty finrank_euclideanSpace_fin
  have hcl := K.closure_cellOpen hb
  have hd := K.diam_cellOpen hb
  have hs : ∀ y ∈ ball K.incenter K.inradius,
      StarConvex ℝ y (K.cellOpen : Set (EuclideanSpace ℝ (Fin d))) :=
    fun y hy ↦ K.starConvex_cellOpen (K.affineSpan_eq_top finrank_euclideanSpace_fin) hy
  have hdiam : diam (K.cellOpen : Set (EuclideanSpace ℝ (Fin d))) ≤ 2 * σ * K.inradius := by
    rw [hd]
    rw [K.cellInball_def] at hK
    linarith
  refine ContinuousWithinAt.closure_le (hcl.symm ▸ hx)
    ((hf.norm x hx).mono K.cellOpen_subset_closedInterior) continuousWithinAt_const fun y hy ↦ ?_
  have h := hC K.cellOpen K.incenter K.inradius
    K.isBounded_cellOpen K.inradius_pos hs hdiam u y hy
  rw [TauCeti.MeasureTheory.eqOn_preciseRepresentative_of_continuousOn K.cellOpen.isOpen
    (Lp.locallyIntegrableOn _ Fact.out) hu (hf.mono K.cellOpen_subset_closedInterior) hy, hd] at h
  simp only [Fintype.card_fin, Real.norm_eq_abs] at h ⊢
  exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
    (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (Real.rpow_nonneg K.cellDiam_nonneg _) (apply_nonneg _ _)))

/-- On a shape-regular simplex, Bramble–Hilbert approximation by degree-`s` polynomials
controls every Sobolev seminorm up to order `s + 1` simultaneously, with a uniform constant
for the shape bound `σ` and dimension `d > 0`. -/
theorem exists_bramble_hilbert_cell (σ : ℝ) (s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      K.cellDiam ≤ σ * K.cellInball → ∀ u : Wkp volume K.cellOpen p (s + 1),
        ∃ a ∈ polynomialsDegLE (Fin d) s, ∃ w : Wkp volume K.cellOpen p (s + 1),
          (Wkp.value (s + 1) w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict K.cellOpen]
            (fun x ↦ Wkp.value (s + 1) u x - a x) ∧
          ∀ j (hj : j ≤ s + 1), Wkp.seminorm (s + 1) j hj w ≤
            C * K.cellDiam ^ (s + 1 - j) * Wkp.seminorm (s + 1) (s + 1) le_rfl u := by
  obtain ⟨C, hC₀, hC⟩ := Wkp.exists_bramble_hilbert (ι := Fin d) (μ := volume) (p := p) s (2 * σ)
  refine ⟨C, hC₀, fun K hK u ↦ ?_⟩
  have hb : (K.cellOpen : Set (EuclideanSpace ℝ (Fin d))).Nonempty := by
    simpa only [Affine.Simplex.coe_cellOpen] using
      K.interior_closedInterior_nonempty finrank_euclideanSpace_fin
  have hd := K.diam_cellOpen hb
  have hs := fun y hy ↦ K.starConvex_cellOpen (K.affineSpan_eq_top finrank_euclideanSpace_fin)
    (y := y) hy
  have hdiam : diam (K.cellOpen : Set (EuclideanSpace ℝ (Fin d))) ≤ 2 * σ * K.inradius := by
    rw [hd]
    rw [K.cellInball_def] at hK
    linarith
  obtain ⟨a, ha, w, hw, hest⟩ := hC K.cellOpen K.incenter K.inradius K.isBounded_cellOpen
    K.inradius_pos
    hs hdiam u
  refine ⟨a, ha, w, hw, fun j hj ↦ ?_⟩
  simpa only [hd] using hest j hj

/-- Multiplying a diameter-scaled Sobolev bound by the pointwise-embedding weight gives
the same power of the diameter at every derivative order. -/
private theorem sum_weighted_seminorm_le {r : ℕ}
    {K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {w : Wkp volume K.cellOpen p r}
    {A : ℝ} (h : ∀ j (hj : j ≤ r), Wkp.seminorm r j hj w ≤ A * K.cellDiam ^ (r - j)) :
    ∑ j : Fin (r + 1), K.cellDiam ^ ((j : ℝ) - d / p.toReal) * Wkp.seminorm r j j.is_le w ≤
      (r + 1 : ℝ) * (A * K.cellDiam ^ ((r : ℝ) - d / p.toReal)) := by
  calc
    _ ≤ ∑ _j : Fin (r + 1), A * K.cellDiam ^ ((r : ℝ) - d / p.toReal) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      refine (mul_le_mul_of_nonneg_left (h j j.is_le)
        (Real.rpow_nonneg K.cellDiam_nonneg _)).trans_eq ?_
      rw [← Real.rpow_natCast K.cellDiam (r - (j : ℕ)), Nat.cast_sub j.is_le]
      rw [mul_left_comm, ← Real.rpow_add K.cellDiam_pos]
      congr 2
      ring
    _ = _ := by simp

/-- **Local Lagrange interpolation error.** At positive degree `k`, for `r ≤ k + 1`,
`m ≤ r` and positive dimension `d` with `d < r * p` or `p = 1` and `d ≤ r`, a continuous
representative and its nodal interpolant have a Sobolev error of order `m` bounded by
`C h_K^(r-m) |u|_{r,p}`. The error has a Sobolev representative of order `r`, and the
constant is uniform on cells with shape constant at most `σ`. -/
theorem exists_lagrangeInterpolation_error_le (σ : ℝ) {k r m : ℕ} (hk : 1 ≤ k)
    (hrk : r ≤ k + 1) (hm : m ≤ r)
    (hsob : (d : ℝ≥0∞) < r * p ∨ (p = 1 ∧ d ≤ r)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      K.cellDiam ≤ σ * K.cellInball → ∀ (u : Wkp volume K.cellOpen p r)
        (f q : EuclideanSpace ℝ (Fin d) → ℝ), ContinuousOn f K.closedInterior →
        (Wkp.value r u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict K.cellOpen] f →
        K.IsLagrangeInterpolant k f q → ∃ e : Wkp volume K.cellOpen p r,
          (Wkp.value r e : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict K.cellOpen] f - q ∧
          Wkp.seminorm r m hm e ≤ C * K.cellDiam ^ (r - m) * Wkp.seminorm r r le_rfl u := by
  have hr : r ≠ 0 := by
    intro hz
    subst r
    simp [NeZero.ne d] at hsob
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hr
  obtain ⟨A, hA, happrox⟩ := exists_bramble_hilbert_cell (d := d) (p := p) σ s
  obtain ⟨B, hB, hpoint⟩ := exists_norm_le_sum_seminorm_cell (d := d) (p := p) σ (s + 1) hsob
  obtain ⟨D, hD, hstab⟩ := exists_seminorm_lagrangeInterpolant_le (d := d) (p := p) σ hk hm
  refine ⟨A + D * B * (s + 2) * A, by positivity, fun K hK u f q hf hu hq ↦ ?_⟩
  obtain ⟨a, ha, w, hw, hwa⟩ := happrox K hK u
  have ham : a ∈ polynomialsDegLE (Fin d) k := polynomialsDegLE_mono _ (by omega) ha
  have hqa := hq.sub_polynomial ham
  have hqamem := (K.isLagrangeInterpolant_iff.mp hqa).1
  let v : Wkp volume K.cellOpen p (s + 1) :=
    Wkp.polynomialL K.isBounded_cellOpen (s + 1) k ⟨q - a, hqamem⟩
  have hv : (Wkp.value (s + 1) v : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict K.cellOpen]
      q - a := Wkp.value_polynomialL_ae K.isBounded_cellOpen (s + 1) k ⟨q - a, hqamem⟩
  have hwf : (Wkp.value (s + 1) w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict K.cellOpen]
      f - a := hw.trans (hu.sub Filter.EventuallyEq.rfl)
  have hfc : ContinuousOn (f - a) K.closedInterior :=
    hf.sub (contDiff_of_mem_polynomialsDegLE ha : ContDiff ℝ 0 a).continuous.continuousOn
  let T := Wkp.seminorm (s + 1) (s + 1) le_rfl u
  have hws := sum_weighted_seminorm_le (K := K) (w := w) (A := A * T) (fun j hj ↦ by
    rw [mul_right_comm]
    exact hwa j hj)
  have hnodal : ∀ i : LatticeIndex d k, ‖(f - a) (K.node k i)‖ ≤
      B * ((s + 2 : ℝ) * (A * T * K.cellDiam ^ ((↑(s + 1) : ℝ) - d / p.toReal))) := by
    intro i
    refine (hpoint K hK w hfc hwf _ (K.node_mem_closedInterior hk i)).trans ?_
    refine mul_le_mul_of_nonneg_left (hws.trans_eq ?_) hB
    push_cast
    ring
  have hve := hstab K hK hqa v hv hnodal
  refine ⟨w - v, ?_, (map_sub_le_add _ _ _).trans ?_⟩
  · filter_upwards [Wkp.value_sub_ae _ w v, hwf, hv] with x hx hxw hxv
    simp only [hx, hxw, hxv, Pi.sub_apply]
    ring
  · refine (add_le_add (hwa m hm) hve).trans_eq ?_
    rw [← Real.rpow_natCast K.cellDiam (s + 1 - m), Nat.cast_sub hm]
    rw [show (↑(s + 1) : ℝ) - ↑m = (d / p.toReal - m) + ((↑(s + 1) : ℝ) - d / p.toReal) by ring,
      Real.rpow_add K.cellDiam_pos]
    ring

end Error

end TauCeti
