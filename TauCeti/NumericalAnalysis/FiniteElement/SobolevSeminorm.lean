/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.Wkp.Seminorm
public import TauCeti.NumericalAnalysis.FiniteElement.Mesh
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Sobolev.W1p.IntegrationByParts
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.SumMeasure

/-!
# Summing Sobolev seminorms on simplicial meshes

For finite `p`, the `p`-th power of each Sobolev seminorm on the mesh domain is the sum of
the corresponding powers on the open cells. This lets us replace the cell diameters in a
summed interpolation estimate by the mesh size without losing a factor depending on the
number of cells.

`TauCeti.SimplicialMesh.norm_le_mul_of_norm_le_mul_of_sum_rpow_le` passes from bounds on the single
cells to a bound on the whole domain. `TauCeti.SimplicialMesh.norm_gradient_le_of_sum_rpow_le`
applies it to an approximation `w` of `u`: if the errors on the cells are bounded by `‖∇u‖` in `ℓᵖ`,
then `‖∇w‖ ≤ (C + 1) ‖∇u‖`.

`TauCeti.SimplicialMesh.norm_le_mul_meshSize_pow_of_sum_le` converts a summed local bound
into a global `Lᵖ` estimate. For the Scott–Zhang gradient estimate, apply it to
`W1p.gradient e` and use `W1p.gradient_restrictL_ae` to identify the cellwise gradients.
Only the function being approximated needs higher derivatives.

`TauCeti.SimplicialMesh.abs_setIntegral_div_mul_value_le` bounds `∫ (div e) q` for a velocity `e`
that is small relative to the cell diameters, such as a quasi-interpolation error, by the
mesh-weighted seminorm `(∑_K (h_K ‖∇q‖_{Lᵖ(K)})^p)^(1/p)` of `q`. It integrates by parts and uses
Hölder's inequality on each cell (`TauCeti.SimplicialMesh.abs_setIntegral_gradient_mul_value_le`)
and for the sum over the cells.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*,
  3rd ed., Springer, 2008, Sections 4.8 and 5.4.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.SimplicialMesh

variable {d : ℕ} [NeZero d] (M : SimplicialMesh d) {p : ℝ≥0∞}

/-- The `p`-th power of the norm of an `Lᵖ` function is the sum of the corresponding powers
for any family of local representatives agreeing with it almost everywhere on the open cells. -/
theorem norm_rpow_eq_sum_of_ae_eq {F : Type*} [NormedAddCommGroup F] (hp₀ : p ≠ 0) (hp : p ≠ ∞)
    (f : Lp F p (volume.restrict M.domainOpens))
    (g : ∀ i : Fin M.numCells, Lp F p (volume.restrict ((M.cell i).cellOpen : Set _)))
    (hg : ∀ i, g i =ᵐ[volume.restrict ((M.cell i).cellOpen : Set (EuclideanSpace ℝ (Fin d)))] f) :
    ‖f‖ ^ p.toReal = ∑ i, ‖g i‖ ^ p.toReal := by
  refine Lp.norm_rpow_eq_sum_of_ae_eq ?_ hp₀ hp f g hg
  rw [M.restrict_domainOpens, M.restrict_domain]
  refine congrArg Measure.sum (funext fun i ↦ ?_)
  rw [(M.cell i).convex_closedInterior.restrict_eq_restrict_interior volume,
    ← (M.cell i).coe_cellOpen]

omit [NeZero d] in
/-- Let `0 < p < ∞` and `C, B ≥ 0`. If the norm of an `Lᵖ` function over each open cell `K` is at
most `C b_K`, and `∑_K b_K ^ p ≤ B ^ p`, then its norm over the mesh domain is at most `C B`. -/
theorem norm_le_mul_of_norm_le_mul_of_sum_rpow_le {F : Type*} [NormedAddCommGroup F]
    (hp₀ : p ≠ 0) (hp : p ≠ ∞) {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) {b : Fin M.numCells → ℝ}
    (f : Lp F p (volume.restrict M.domainOpens))
    (g : ∀ i : Fin M.numCells, Lp F p (volume.restrict ((M.cell i).cellOpen : Set _)))
    (hg : ∀ i, g i =ᵐ[volume.restrict ((M.cell i).cellOpen : Set (EuclideanSpace ℝ (Fin d)))] f)
    (hgb : ∀ i, ‖g i‖ ≤ C * b i) (hbB : ∑ i, b i ^ p.toReal ≤ B ^ p.toReal) :
    ‖f‖ ≤ C * B := by
  refine Lp.norm_le_mul_of_norm_le_mul_of_sum_rpow_le ?_ hp₀ hp hC hB f g hg hgb hbB
  rw [M.restrict_domainOpens, M.domain_eq_iUnion]
  refine Measure.restrict_iUnion_le.trans_eq (congrArg Measure.sum (funext fun i ↦ ?_))
  rw [(M.cell i).convex_closedInterior.restrict_eq_restrict_interior volume,
    ← (M.cell i).coe_cellOpen]

variable [Fact (1 ≤ p)]

/-- Each Sobolev seminorm raised to the power `p` is additive over the cells, including
the order-zero seminorm of the value. -/
theorem seminorm_rpow_eq_sum_restrictL (hp : p ≠ ∞) {j k : ℕ} (hj : j ≤ k)
    (u : Wkp volume M.domainOpens p k) :
    Wkp.seminorm k j hj u ^ p.toReal =
      ∑ i, Wkp.seminorm k j hj (Wkp.restrictL (M.cellOpen_le_domainOpens i) k u) ^ p.toReal := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  cases j with
  | zero =>
    simp only [Wkp.seminorm_zero_apply]
    exact M.norm_rpow_eq_sum_of_ae_eq hp₀ hp _ _
      fun i ↦ Wkp.value_restrictL_ae (M.cellOpen_le_domainOpens i) k u
  | succ j =>
    simp only [Wkp.seminorm_succ_apply]
    exact M.norm_rpow_eq_sum_of_ae_eq hp₀ hp _ _
      fun i ↦ Wkp.iteratedGradient_toOrderL_restrictL_ae (M.cellOpen_le_domainOpens i) hj u

/-- A sum of local Sobolev seminorms weighted by powers of the cell diameters is bounded
by the corresponding power of the global seminorm weighted by the mesh size. -/
theorem sum_cellDiam_pow_mul_seminorm_rpow_le (hp : p ≠ ∞) (s : ℕ) {j k : ℕ} (hj : j ≤ k)
    (u : Wkp volume M.domainOpens p k) :
    ∑ i, ((M.cell i).cellDiam ^ s *
      Wkp.seminorm k j hj (Wkp.restrictL (M.cellOpen_le_domainOpens i) k u)) ^ p.toReal ≤
      (M.meshSize ^ s * Wkp.seminorm k j hj u) ^ p.toReal := by
  rw [Real.mul_rpow (pow_nonneg M.meshSize_nonneg _) (apply_nonneg _ _),
    M.seminorm_rpow_eq_sum_restrictL hp hj u, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Real.mul_rpow (pow_nonneg (M.cell i).cellDiam_nonneg _) (apply_nonneg _ _)]
  have hdiam : (M.cell i).cellDiam ≤ M.meshSize := by
    rw [Affine.Simplex.cellDiam_def]
    exact M.diam_le_meshSize i
  have hd := (M.cell i).cellDiam_nonneg
  gcongr

/-- A bound on the sum of the local `p`-th powers gives a global `Lᵖ` estimate of order `s`.
The constant in the sum enters the norm estimate through its `p`-th root. -/
theorem norm_le_mul_meshSize_pow_of_sum_le {F : Type*} [NormedAddCommGroup F]
    (hp : p ≠ ∞) {C : ℝ} (hC : 0 ≤ C) {s j k : ℕ} {hj : j ≤ k}
    (u : Wkp volume M.domainOpens p k) (f : Lp F p (volume.restrict M.domainOpens))
    (g : ∀ i : Fin M.numCells, Lp F p (volume.restrict ((M.cell i).cellOpen : Set _)))
    (hg : ∀ i, g i =ᵐ[volume.restrict ((M.cell i).cellOpen : Set (EuclideanSpace ℝ (Fin d)))] f)
    (he : ∑ i, ‖g i‖ ^ p.toReal ≤
      C * ∑ i, ((M.cell i).cellDiam ^ s *
        Wkp.seminorm k j hj (Wkp.restrictL (M.cellOpen_le_domainOpens i) k u)) ^ p.toReal) :
    ‖f‖ ≤ C ^ p.toReal⁻¹ * M.meshSize ^ s * Wkp.seminorm k j hj u := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hpos := ENNReal.toReal_pos hp₀ hp
  have hnonneg := mul_nonneg (pow_nonneg M.meshSize_nonneg s) (apply_nonneg (Wkp.seminorm k j hj) u)
  rw [mul_assoc, ← Real.rpow_le_rpow_iff (norm_nonneg _)
    (mul_nonneg (Real.rpow_nonneg hC _) hnonneg) hpos,
    Real.mul_rpow (Real.rpow_nonneg hC _) hnonneg, Real.rpow_inv_rpow hC hpos.ne']
  rw [M.norm_rpow_eq_sum_of_ae_eq hp₀ hp f g hg]
  exact he.trans (mul_le_mul_of_nonneg_left (M.sum_cellDiam_pow_mul_seminorm_rpow_le hp s hj u) hC)

omit [NeZero d] in
/-- Let `1 ≤ p < ∞`. If the errors of an approximation `w` of `u`, scaled as
`h_K⁻¹ ‖u - w‖_{Lᵖ(K)} + ‖∇(u - w)‖_{Lᵖ(K)}`, have `ℓᵖ` norm at most `C ‖∇u‖` over the cells `K`,
with `C ≥ 0`, then `‖∇w‖ ≤ (C + 1) ‖∇u‖`. -/
theorem norm_gradient_le_of_sum_rpow_le (hp : p ≠ ∞) {u w : W1p volume M.domainOpens p} {C : ℝ}
    (hC : 0 ≤ C) (h : ∑ i, ((M.cell i).cellDiam⁻¹ *
        ‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) (u - w))‖ +
      ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i) (u - w))‖) ^ p.toReal ≤
        (C * ‖W1p.gradient u‖) ^ p.toReal) :
    ‖W1p.gradient w‖ ≤ (C + 1) * ‖W1p.gradient u‖ := by
  have hi (i : Fin M.numCells) : 0 ≤ (M.cell i).cellDiam⁻¹ *
      ‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) (u - w))‖ :=
    mul_nonneg (inv_nonneg.2 (M.cell i).cellDiam_nonneg) (norm_nonneg _)
  have h := M.norm_le_mul_of_norm_le_mul_of_sum_rpow_le
    (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp zero_le_one
    (mul_nonneg hC (norm_nonneg _)) _ _
    (fun i ↦ W1p.gradient_restrictL_ae (M.cellOpen_le_domainOpens i) (u - w))
    (fun i ↦ (le_add_of_nonneg_left (hi i)).trans_eq (one_mul _).symm) h
  rw [map_sub, one_mul] at h
  calc _ ≤ ‖W1p.gradient u‖ + ‖W1p.gradient u - W1p.gradient w‖ := norm_le_norm_add_norm_sub _ _
    _ ≤ _ := by linarith

/-! ### Pairing a divergence with a pressure -/

section Pairing

variable {q : ℝ≥0∞} [Fact (1 ≤ q)] [p.HolderConjugate q]

omit [NeZero d] in
/-- Hölder's inequality on a cell `K` for a component of a gradient and a value:
`|∫_K ∂ₗr e| ≤ ‖∇r‖_{Lᵖ(K)} ‖e‖_{L^q(K)}` for Hölder conjugate exponents `p` and `q`. -/
theorem abs_setIntegral_gradient_mul_value_le (r : W1p volume M.domainOpens p)
    (e : W1p volume M.domainOpens q) (i : Fin M.numCells) (l : Fin d) :
    |∫ x in (M.cell i).closedInterior, W1p.gradient r x l * W1p.value e x| ≤
      ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i) r)‖ *
        ‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) e)‖ := by
  set r' := W1p.restrictL (M.cellOpen_le_domainOpens i) r
  set e' := W1p.restrictL (M.cellOpen_le_domainOpens i) e
  set D := W1p.directionalGradientL (EuclideanSpace.single l (1 : ℝ)) r'
  have hD : ∀ᵐ x ∂volume.restrict ((M.cell i).cellOpen : Set _), D x = W1p.gradient r' x l :=
    (W1p.coeFn_directionalGradientL (EuclideanSpace.single l (1 : ℝ)) r').mono fun x hx ↦ by
      rw [hx]
      simp [EuclideanSpace.inner_single_left]
  have hint : ∫ x in (M.cell i).closedInterior, W1p.gradient r x l * W1p.value e x =
      (ContinuousLinearMap.mul ℝ ℝ).lpPairing _ p q D (W1p.value e') := by
    rw [(M.cell i).convex_closedInterior.restrict_eq_restrict_interior volume,
      ← (M.cell i).coe_cellOpen, ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hD, W1p.gradient_restrictL_ae (M.cellOpen_le_domainOpens i) r,
      W1p.value_restrictL_ae (M.cellOpen_le_domainOpens i) e] with x h₁ h₂ h₃
    rw [ContinuousLinearMap.mul_apply', h₁, h₂, h₃]
  have hnorm : ‖D‖ ≤ ‖W1p.gradient r'‖ := Lp.norm_le_norm_of_ae_le <| hD.mono fun x hx ↦ by
    rw [hx]
    exact PiLp.norm_apply_le _ l
  rw [hint, ← Real.norm_eq_abs]
  refine ((ContinuousLinearMap.mul ℝ ℝ).norm_lpPairing_apply_apply_le _ _).trans ?_
  rw [ContinuousLinearMap.opNorm_mul, one_mul]
  gcongr

omit [NeZero d] in
/-- **The divergence of a velocity with small values.** Let `p` and `q` be finite Hölder conjugate
exponents, `r ∈ W^{1,p}` and `e` a velocity with components in `W^{1,q}_0` of the open mesh domain.
If `∑_K (h_K⁻¹ ‖eₗ‖_{L^q(K)})^q ≤ Bₗ^q` with `Bₗ ≥ 0` for every component, then
`|∫ (div e) r| ≤ (∑ₗ Bₗ) (∑_K (h_K ‖∇r‖_{Lᵖ(K)})^p)^(1/p)`. -/
theorem abs_setIntegral_div_mul_value_le (hp : p ≠ ∞) (hq : q ≠ ∞)
    (r : W1p volume M.domainOpens p) (e : Fin d → W1p0 volume M.domainOpens q) {B : Fin d → ℝ}
    (hB : ∀ l, 0 ≤ B l)
    (he : ∀ l, ∑ i, ((M.cell i).cellDiam⁻¹ * ‖W1p.value (W1p.restrictL
      (M.cellOpen_le_domainOpens i) (e l : W1p volume M.domainOpens q))‖) ^ q.toReal ≤
        B l ^ q.toReal) :
    |∫ x in M.domainOpens,
        (∑ l, W1p.gradient (e l : W1p volume M.domainOpens q) x l) * W1p.value r x| ≤
      (∑ l, B l) * (∑ i, ((M.cell i).cellDiam *
        ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i) r)‖) ^ p.toReal) ^
          (1 / p.toReal) := by
  obtain rfl | hd₀ := eq_or_ne d 0
  · simp
  have : NeZero d := ⟨hd₀⟩
  have hpq : p.toReal.HolderConjugate q.toReal := ENNReal.HolderConjugate.toReal_of_ne_top hp hq
  have hint (l : Fin d) : Integrable (fun x ↦ W1p.gradient r x l *
      W1p.value (e l : W1p volume M.domainOpens q) x) (volume.restrict M.domainOpens) := by
    simpa [EuclideanSpace.inner_single_right] using W1p.integrable_inner_gradient_mul_value r
      (e l : W1p volume M.domainOpens q) (EuclideanSpace.single l (1 : ℝ))
  rw [W1p.setIntegral_sum_gradient_mul_value_eq_neg, abs_neg,
    integral_finsetSum _ fun l _ ↦ hint l, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [M.setIntegral_domainOpens_eq_sum (hint l), mul_comm (B l)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hd (i : Fin M.numCells) := (M.cell i).cellDiam_nonneg
  calc _ ≤ ∑ i, (M.cell i).cellDiam *
          ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i) r)‖ *
        ((M.cell i).cellDiam⁻¹ * ‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i)
          (e l : W1p volume M.domainOpens q))‖) := Finset.sum_le_sum fun i _ ↦
        (M.abs_setIntegral_gradient_mul_value_le r _ i l).trans_eq <| by
          have := (M.cell i).cellDiam_pos.ne'
          field_simp
    _ ≤ _ := Real.inner_le_Lp_mul_Lq_of_nonneg _ hpq
        (fun i _ ↦ mul_nonneg (hd i) (norm_nonneg _))
        fun i _ ↦ mul_nonneg (inv_nonneg.2 (hd i)) (norm_nonneg _)
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦
          Real.rpow_nonneg (mul_nonneg (hd i) (norm_nonneg _)) _) _)
        refine (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg
          (mul_nonneg (inv_nonneg.2 (hd i)) (norm_nonneg _)) _) (he l)
          hpq.symm.one_div_nonneg).trans_eq ?_
        rw [one_div, Real.rpow_rpow_inv (hB l) hpq.symm.ne_zero]

end Pairing

end TauCeti.SimplicialMesh
