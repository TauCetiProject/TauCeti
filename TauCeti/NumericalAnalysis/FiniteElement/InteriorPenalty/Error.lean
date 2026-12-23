/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.InteriorPenalty.Basic
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Energy error of the symmetric interior penalty method

For the homogeneous Dirichlet problem, the exact solution has zero jump. Its contribution
to the interior penalty form is therefore determined by its volume gradient and the traces
of its outward normal derivatives. We keep these data separate so that the estimate works
with square-integrable weak gradients and facet traces, without evaluating a volume
representative on a null set.

`TauCeti.SimplicialMesh.sipgErrorSq_le` bounds the energy error by the error of any broken
polynomial comparison, augmented by the scaled normal flux error and a consistency residual.
The constants involve only the penalty, the dimension and the discrete trace constant.
For fluxes that change sign across interior facets, `TauCeti.SimplicialMesh.sipgAction_eq_sum`
reduces consistency to the cellwise Green identity.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021, Lemmas 27.15 and 38.2, (38.15) and Theorem 38.10.
-/

public section

noncomputable section

open MeasureTheory MvPolynomial

namespace TauCeti.SimplicialMesh

variable {d : ℕ} [NeZero d] (M : SimplicialMesh d)

local notation "𝔼" => EuclideanSpace ℝ (Fin d)
local notation "𝒫" => MvPolynomial (Fin d) ℝ

/-- The squared SIPG energy error against a volume gradient `g` of a function with zero
jump, including zero boundary trace. -/
def sipgErrorSq (g : 𝔼 → 𝔼) (v : Fin M.numCells → 𝒫) : ℝ :=
  (∑ i, ∫ x in (M.cell i).closedInterior, ∑ l,
    (g x l - polynomialEvalₗ (Fin d) (pderiv l (v i)) x) ^ 2) +
    ∑ i, ∑ a, M.faceWeight i a * ((M.cell i).faceOpposite a).cellDiam⁻¹ *
      ∫ x in ((M.cell i).faceOpposite a).closedInterior,
        polynomialEvalₗ (Fin d) (M.jumpPoly v i a) x ^ 2 ∂μHE[d - 1]

/-- The facet part of the augmented error, comparing outward normal fluxes `φ` to the
averages of the discrete normal derivatives with weight equal to the facet diameter. -/
def sipgFluxErrorSq (φ : Fin M.numCells → Fin (d + 1) → 𝔼 → ℝ)
    (v : Fin M.numCells → 𝒫) : ℝ :=
  ∑ i, ∑ a, M.faceWeight i a * ((M.cell i).faceOpposite a).cellDiam *
    ∫ x in ((M.cell i).faceOpposite a).closedInterior,
      (φ i a x - M.avgNormalDeriv v i a x) ^ 2 ∂μHE[d - 1]

/-- Action of a zero-jump trial function with gradient `g` and outward normal fluxes `φ`
against a broken polynomial. The fluxes pair with jumps of the test function. -/
def sipgAction (g : 𝔼 → 𝔼) (φ : Fin M.numCells → Fin (d + 1) → 𝔼 → ℝ)
    (z : Fin M.numCells → 𝒫) : ℝ :=
  (∑ i, ∫ x in (M.cell i).closedInterior, ∑ l,
    g x l * polynomialEvalₗ (Fin d) (pderiv l (z i)) x) -
    ∑ i, ∑ a, M.faceWeight i a * ∫ x in ((M.cell i).faceOpposite a).closedInterior,
      φ i a x * polynomialEvalₗ (Fin d) (M.jumpPoly z i a) x ∂μHE[d - 1]

theorem sipgErrorSq_def (g : 𝔼 → 𝔼) (v : Fin M.numCells → 𝒫) :
    M.sipgErrorSq g v =
      (∑ i, ∫ x in (M.cell i).closedInterior, ∑ l,
        (g x l - polynomialEvalₗ (Fin d) (pderiv l (v i)) x) ^ 2) +
      ∑ i, ∑ a, M.faceWeight i a * ((M.cell i).faceOpposite a).cellDiam⁻¹ *
        ∫ x in ((M.cell i).faceOpposite a).closedInterior,
          polynomialEvalₗ (Fin d) (M.jumpPoly v i a) x ^ 2 ∂μHE[d - 1] := (rfl)

theorem sipgFluxErrorSq_def (φ : Fin M.numCells → Fin (d + 1) → 𝔼 → ℝ)
    (v : Fin M.numCells → 𝒫) :
    M.sipgFluxErrorSq φ v =
      ∑ i, ∑ a, M.faceWeight i a * ((M.cell i).faceOpposite a).cellDiam *
        ∫ x in ((M.cell i).faceOpposite a).closedInterior,
          (φ i a x - M.avgNormalDeriv v i a x) ^ 2 ∂μHE[d - 1] := (rfl)

theorem sipgAction_def (g : 𝔼 → 𝔼) (φ : Fin M.numCells → Fin (d + 1) → 𝔼 → ℝ)
    (z : Fin M.numCells → 𝒫) :
    M.sipgAction g φ z =
      (∑ i, ∫ x in (M.cell i).closedInterior, ∑ l,
        g x l * polynomialEvalₗ (Fin d) (pderiv l (z i)) x) -
      ∑ i, ∑ a, M.faceWeight i a * ∫ x in ((M.cell i).faceOpposite a).closedInterior,
        φ i a x * polynomialEvalₗ (Fin d) (M.jumpPoly z i a) x ∂μHE[d - 1] := (rfl)

@[simp]
theorem sipgErrorSq_zero_left (v : Fin M.numCells → 𝒫) :
    M.sipgErrorSq 0 v = M.sipgNormSq v := by
  simp [sipgErrorSq, sipgNormSq_def]

theorem sipgErrorSq_nonneg (g : 𝔼 → 𝔼) (v : Fin M.numCells → 𝒫) :
    0 ≤ M.sipgErrorSq g v := by
  rw [sipgErrorSq]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun a _ ↦ mul_nonneg (mul_nonneg (M.faceWeight_pos i a).le
        (inv_nonneg.mpr (Affine.Simplex.cellDiam_nonneg _))) (integral_nonneg fun _ ↦ sq_nonneg _))

theorem sipgFluxErrorSq_nonneg (φ : Fin M.numCells → Fin (d + 1) → 𝔼 → ℝ)
    (v : Fin M.numCells → 𝒫) : 0 ≤ M.sipgFluxErrorSq φ v :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun a _ ↦ mul_nonneg
    (mul_nonneg (M.faceWeight_pos i a).le (Affine.Simplex.cellDiam_nonneg _))
    (integral_nonneg fun _ ↦ sq_nonneg _)

variable {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {φ : Fin M.numCells → Fin (d + 1) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- The action is homogeneous in the test polynomial. -/
theorem sipgAction_smul (g : 𝔼 → 𝔼) (φ : Fin M.numCells → Fin (d + 1) → 𝔼 → ℝ)
    (r : ℝ) (z : Fin M.numCells → 𝒫) :
    M.sipgAction g φ (r • z) = r * M.sipgAction g φ z := by
  simp only [sipgAction, Pi.smul_apply, jumpPoly_smul, Derivation.map_smul, map_smul,
    smul_eq_mul, mul_left_comm _ r, ← Finset.mul_sum, integral_const_mul, mul_sub]

@[simp]
theorem sipgAction_zero (g : 𝔼 → 𝔼) (φ : Fin M.numCells → Fin (d + 1) → 𝔼 → ℝ) :
    M.sipgAction g φ 0 = 0 := by
  simpa only [zero_smul, zero_mul] using M.sipgAction_smul g φ 0 0

/-- Integrable gradient components and normal fluxes give additivity in the test polynomial. -/
theorem sipgAction_add
    (hg : ∀ i l, IntegrableOn (fun x ↦ g x l) (M.cell i).closedInterior)
    (hφ : ∀ i a, IntegrableOn (φ i a) ((M.cell i).faceOpposite a).closedInterior μHE[d - 1])
    (z w : Fin M.numCells → 𝒫) :
    M.sipgAction g φ (z + w) = M.sipgAction g φ z + M.sipgAction g φ w := by
  rw [sipgAction, sipgAction, sipgAction, sub_add_sub_comm]
  congr 1
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hI (p : 𝒫) := integrable_finsetSum Finset.univ fun l _ ↦
      (hg i l).mul_continuousOn
        ((pderiv l p).contDiff_polynomialEvalₗ (n := 0)).continuous.continuousOn
        (M.cell i).isCompact_closedInterior
    simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib,
      integral_add (hI _) (hI _)]
  · simp only [← Finset.sum_add_distrib, ← mul_add]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    have hI (p : 𝒫) := (hφ i a).mul_continuousOn
      (p.contDiff_polynomialEvalₗ (n := 0)).continuous.continuousOn
      ((M.cell i).faceOpposite a).isCompact_closedInterior
    rw [jumpPoly_add, map_add, ← integral_add (hI _) (hI _)]
    simp only [Pi.add_apply, mul_add]

variable {M}

omit [NeZero d] in
private theorem memLp_cell (i : Fin M.numCells) (p : 𝒫) :
    MemLp (polynomialEvalₗ (Fin d) p) 2 (volume.restrict (M.cell i).closedInterior) :=
  (p.contDiff_polynomialEvalₗ (n := 0)).continuous.continuousOn.memLp_restrict_of_subset_isCompact
    (M.cell i).isCompact_closedInterior (M.cell i).isCompact_closedInterior.measurableSet
    Set.Subset.rfl 2

private theorem memLp_jump (v : Fin M.numCells → 𝒫) (i : Fin M.numCells) (a : Fin (d + 1)) :
    MemLp (polynomialEvalₗ (Fin d) (M.jumpPoly v i a)) 2
      (μHE[d - 1].restrict ((M.cell i).faceOpposite a).closedInterior) :=
  ((M.cell i).faceOpposite a).memLp_euclideanHausdorffMeasure_of_continuousOn_closedInterior
    ((M.jumpPoly v i a).contDiff_polynomialEvalₗ (n := 0)).continuous.continuousOn 2

/-- Splitting the energy error at a comparison polynomial costs a factor of two in
the squared norm. -/
theorem sipgErrorSq_le_add
    (hg : ∀ i l, MemLp (fun x ↦ g x l) 2 (volume.restrict (M.cell i).closedInterior))
    (u v : Fin M.numCells → 𝒫) :
    M.sipgErrorSq g u ≤ 2 * M.sipgErrorSq g v + 2 * M.sipgNormSq (u - v) := by
  rw [sipgErrorSq, sipgErrorSq, sipgNormSq_def, mul_add, mul_add, add_add_add_comm]
  apply add_le_add
  · simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hI (w : Fin M.numCells → 𝒫) := integrable_finsetSum Finset.univ fun l _ ↦
      ((hg i l).sub (memLp_cell (M := M) i (pderiv l (w i)))).integrable_sq
    have hD := integrable_finsetSum Finset.univ fun l _ ↦
      (memLp_cell (M := M) i (pderiv l ((u - v) i))).integrable_sq
    simp only [Pi.sub_apply] at hI
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hI v).const_mul _) (hD.const_mul _)]
    refine integral_mono (hI u) (((hI v).const_mul _).add (hD.const_mul _)) fun x ↦ ?_
    simp only [Pi.sub_apply, map_sub, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    nlinarith [sq_nonneg (g x l + polynomialEvalₗ (Fin d) (pderiv l (u i)) x -
      2 * polynomialEvalₗ (Fin d) (pderiv l (v i)) x)]
  · simp only [Finset.mul_sum, ← Finset.sum_add_distrib, mul_left_comm (2 : ℝ), ← mul_add]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun a _ ↦ ?_
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (M.faceWeight_pos i a).le
      (inv_nonneg.mpr (Affine.Simplex.cellDiam_nonneg _)))
    have hI (w : Fin M.numCells → 𝒫) := (memLp_jump (M := M) w i a).integrable_sq
    rw [mul_add, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hI v).const_mul _) ((hI (u - v)).const_mul _)]
    refine integral_mono (hI u) (((hI v).const_mul _).add ((hI (u - v)).const_mul _)) fun x ↦ ?_
    simp only [jumpPoly_sub, map_sub, Pi.sub_apply]
    nlinarith [sq_nonneg (polynomialEvalₗ (Fin d) (M.jumpPoly u i a) x -
      2 * polynomialEvalₗ (Fin d) (M.jumpPoly v i a) x)]

-- Three squares control flux times test jump, test flux times jump and the penalty.
private theorem facet_young {h : ℝ} (hh : 0 < h) (η t f a b j z : ℝ) :
    2 * t * (-(f * z) - (-(a * z) - b * j + η / h * j * z)) ≤
      (1 + η ^ 2) * (h⁻¹ * j ^ 2) + h * (f - a) ^ 2 +
        t ^ 2 * (2 * (h⁻¹ * z ^ 2) + h * b ^ 2) := by
  have hsq := add_nonneg (add_nonneg (sq_nonneg (h * (f - a) + t * z))
    (sq_nonneg (j - t * h * b))) (sq_nonneg (η * j + t * z))
  field_simp
  linarith only [hsq]

private theorem facet_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {h w : ℝ} (hh : 0 < h) (hw : 0 ≤ w) (η t : ℝ) {f a b j z : α → ℝ}
    (hf : MemLp f 2 μ) (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (hj : MemLp j 2 μ) (hz : MemLp z 2 μ) :
    2 * t * (-(w * ∫ x, f x * z x ∂μ) -
      w * ∫ x, (-(a x * z x) - b x * j x + η / h * j x * z x) ∂μ) ≤
      (1 + η ^ 2) * (w * h⁻¹ * ∫ x, j x ^ 2 ∂μ) + w * h * (∫ x, (f x - a x) ^ 2 ∂μ) +
        t ^ 2 * (2 * (w * h⁻¹ * ∫ x, z x ^ 2 ∂μ) + w * h * ∫ x, b x ^ 2 ∂μ) := by
  have h₁ : Integrable (fun x ↦ f x * z x) μ := hf.integrable_mul hz
  have h₂ : Integrable (fun x ↦ -(a x * z x) - b x * j x + η / h * j x * z x) μ := by
    simp_rw [mul_assoc (η / h)]
    exact (((ha.integrable_mul hz).neg.sub (hb.integrable_mul hj)).add
      ((hj.integrable_mul hz).const_mul _))
  have h₃ := (hj.integrable_sq.const_mul h⁻¹).const_mul (1 + η ^ 2)
  have h₄ := (hf.sub ha).integrable_sq.const_mul h
  have h₅ := (hz.integrable_sq.const_mul h⁻¹).const_mul 2
  have h₆ := hb.integrable_sq.const_mul h
  have hle := integral_mono ((h₁.neg.sub h₂).const_mul (2 * t))
    ((h₃.add h₄).add ((h₅.add h₆).const_mul (t ^ 2)))
    (fun x ↦ facet_young hh η t (f x) (a x) (b x) (j x) (z x))
  rw [integral_const_mul, integral_sub' h₁.neg h₂, integral_neg',
    integral_add' (h₃.add h₄) ((h₅.add h₆).const_mul _), integral_add' h₃ h₄,
    integral_const_mul (t ^ 2), integral_add' h₅ h₆] at hle
  simp only [integral_const_mul, Pi.sub_apply] at hle
  linarith only [mul_le_mul_of_nonneg_left hle hw]

omit [NeZero d] in
private theorem cell_bound
    (i : Fin M.numCells)
    (hg : ∀ l, MemLp (fun x ↦ g x l) 2 (volume.restrict (M.cell i).closedInterior))
    (η t : ℝ) (p q : 𝒫) :
    2 * t * ((∫ x in (M.cell i).closedInterior, ∑ l,
        g x l * polynomialEvalₗ (Fin d) (pderiv l q) x) -
      ∫ x in (M.cell i).closedInterior, ∑ l,
        polynomialEvalₗ (Fin d) (pderiv l p) x * polynomialEvalₗ (Fin d) (pderiv l q) x) ≤
      (1 + η ^ 2) * (∫ x in (M.cell i).closedInterior, ∑ l,
        (g x l - polynomialEvalₗ (Fin d) (pderiv l p) x) ^ 2) +
      t ^ 2 * ∫ x in (M.cell i).closedInterior, ∑ l,
        polynomialEvalₗ (Fin d) (pderiv l q) x ^ 2 := by
  have hp (r : 𝒫) (l : Fin d) := memLp_cell (M := M) i (pderiv l r)
  have h₁ := integrable_finsetSum Finset.univ fun l _ ↦ (hg l).integrable_mul (hp q l)
  have h₂ := integrable_finsetSum Finset.univ fun l _ ↦ (hp p l).integrable_mul (hp q l)
  have h₃ := integrable_finsetSum Finset.univ fun l _ ↦ ((hg l).sub (hp p l)).integrable_sq
  have h₄ := integrable_finsetSum Finset.univ fun l _ ↦ (hp q l).integrable_sq
  simp only [Pi.mul_apply, Pi.sub_apply] at h₁ h₂ h₃
  rw [← integral_sub h₁ h₂, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (h₃.const_mul _) (h₄.const_mul _)]
  refine integral_mono ((h₁.sub h₂).const_mul _) ((h₃.const_mul _).add (h₄.const_mul _)) fun x ↦ ?_
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  linarith only [sq_nonneg (g x l - polynomialEvalₗ (Fin d) (pderiv l p) x -
    t * polynomialEvalₗ (Fin d) (pderiv l q) x),
    sq_nonneg (η * (g x l - polynomialEvalₗ (Fin d) (pderiv l p) x))]

-- Sum the cell and facet bounds before using the discrete trace estimate.
private theorem combine_bounds {A B C D G J X V W Y β η t : ℝ}
    (hcell : 2 * t * (A - B) ≤ (1 + η ^ 2) * V + t ^ 2 * G)
    (hface : 2 * t * (-C - D) ≤ (1 + η ^ 2) * W + Y + t ^ 2 * (2 * J + X))
    (htr : X ≤ β * G) (hβ : 0 ≤ β) (hG : 0 ≤ G) (hJ : 0 ≤ J) :
    2 * t * (A - C - (B + D)) ≤
      (1 + η ^ 2) * (V + W) + Y + t ^ 2 * (2 + β) * (G + J) := by
  have h := mul_le_mul_of_nonneg_left htr (sq_nonneg t)
  linarith only [hcell, hface, h, mul_nonneg (sq_nonneg t) hG,
    mul_nonneg (mul_nonneg (sq_nonneg t) hβ) hJ]

/-- Weighted continuity estimate for the difference of the exact and comparison actions.
The comparison `v` has no degree restriction. Only the test polynomial `z` needs the
discrete trace estimate. The free scaling `t` allows absorption into the coercivity bound. -/
theorem mul_sipgAction_sub_sipgForm_le (hd : 2 ≤ d) {k : ℕ} {c : ℝ}
    (htr : M.HasGradTrace k c)
    (hg : ∀ i l, MemLp (fun x ↦ g x l) 2 (volume.restrict (M.cell i).closedInterior))
    (hφ : ∀ i a, MemLp (φ i a) 2
      (μHE[d - 1].restrict ((M.cell i).faceOpposite a).closedInterior))
    (η t : ℝ) (v : Fin M.numCells → 𝒫) {z : Fin M.numCells → 𝒫} (hz : z ∈ M.brokenPoly k) :
    2 * t * (M.sipgAction g φ z - M.sipgForm η v z) ≤
      (1 + η ^ 2) * M.sipgErrorSq g v + M.sipgFluxErrorSq φ v +
        t ^ 2 * (2 + (d + 1) * c ^ 2) * M.sipgNormSq z := by
  have : NeZero (d - 1) := ⟨by omega⟩
  have hcell := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    cell_bound i (hg i) η t (v i) (z i)
  have hA (u : Fin M.numCells → 𝒫) (i : Fin M.numCells) (a : Fin (d + 1)) :=
    ((M.cell i).faceOpposite a).memLp_euclideanHausdorffMeasure_of_continuousOn_closedInterior
      (M.continuous_avgNormalDeriv u i a).continuousOn 2
  have hface := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    Finset.sum_le_sum (s := Finset.univ) fun a _ ↦
      facet_bound ((M.cell i).faceOpposite a).cellDiam_pos (M.faceWeight_pos i a).le η t
        (hφ i a) (hA v i a) (hA z i a) (memLp_jump (M := M) v i a) (memLp_jump (M := M) z i a)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib] at hcell hface
  rw [sipgAction, sipgForm_def, sipgErrorSq, sipgFluxErrorSq, sipgNormSq_def]
  exact combine_bounds hcell hface (htr.sum_avgNormalDeriv_sq_le hz) (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun a _ ↦ mul_nonneg
      (mul_nonneg (M.faceWeight_pos i a).le (inv_nonneg.mpr (Affine.Simplex.cellDiam_nonneg _)))
      (integral_nonneg fun _ ↦ sq_nonneg _))

-- Choose the test scaling so the three quadratic test contributions (volume and facets,
-- the discrete trace, and the consistency residual) use half the coercivity bound.
private theorem discrete_error_bound {α β N A B L E R : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hN : 0 ≤ N) (hstab : α * N ≤ A - B) (hres : A - L ≤ R * √N)
    (hcont : ∀ t : ℝ, 2 * t * (L - B) ≤ E + t ^ 2 * (2 + β) * N) :
    N ≤ (3 + β) / α ^ 2 * (E + R ^ 2) := by
  let t := α / (3 + β)
  have ht : 0 < t := by unfold t; positivity
  have hscale : t * (3 + β) = α := div_mul_cancel₀ _ (by positivity)
  have hR : 2 * t * (A - L) ≤ R ^ 2 + t ^ 2 * N := by
    have hsq := sq_nonneg (R - t * √N)
    rw [sub_sq, mul_pow, Real.sq_sqrt hN] at hsq
    linarith only [hsq, mul_le_mul_of_nonneg_left hres ht.le]
  have h : t * α * N ≤ E + R ^ 2 := by
    linarith only [hR, hcont t, mul_le_mul_of_nonneg_left hstab ht.le,
      congrArg (fun x ↦ t * x * N) hscale]
  calc N = (3 + β) / α ^ 2 * (t * α * N) := by
        unfold t
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

/-- **Strang estimate for the symmetric interior penalty method.** Suppose `R` bounds the
residual of the discrete equations against the action of a volume gradient `g` and normal
fluxes `φ`, per unit of test energy norm. Above the trace threshold the energy error of
`u` is controlled by the augmented approximation error of any `v` in the discrete space
and the residual. For a consistent method one takes `R = 0`.

Here `β` is the penalty threshold and `α` is the coercivity constant. In particular the
bound is uniform over meshes with the same trace constant and penalty. -/
theorem sipgErrorSq_le (hd : 2 ≤ d) {k : ℕ} {c η R : ℝ}
    (htr : M.HasGradTrace k c) (hη : (d + 1) * c ^ 2 < η)
    (hg : ∀ i l, MemLp (fun x ↦ g x l) 2 (volume.restrict (M.cell i).closedInterior))
    (hφ : ∀ i a, MemLp (φ i a) 2
      (μHE[d - 1].restrict ((M.cell i).faceOpposite a).closedInterior))
    {u v : Fin M.numCells → 𝒫} (hu : u ∈ M.brokenPoly k)
    (hres : ∀ z ∈ M.brokenPoly k,
      M.sipgForm η u z - M.sipgAction g φ z ≤ R * √(M.sipgNormSq z))
    (hv : v ∈ M.brokenPoly k) :
    let β := (d + 1) * c ^ 2
    let α := (η - β) / (1 + η)
    M.sipgErrorSq g u ≤ 2 * M.sipgErrorSq g v + 2 * ((3 + β) / α ^ 2 *
      ((1 + η ^ 2) * M.sipgErrorSq g v + M.sipgFluxErrorSq φ v + R ^ 2)) := by
  let β := (d + 1) * c ^ 2
  have hβ : 0 ≤ β := by unfold β; positivity
  have hα : 0 < (η - β) / (1 + η) :=
    div_pos (sub_pos.mpr hη) (add_pos one_pos (hβ.trans_lt hη))
  have he := (M.brokenPoly k).sub_mem hu hv
  have hstab := sipgForm_coercive hd htr hη he
  have hsub : M.sipgForm η (u - v) (u - v) =
      M.sipgForm η u (u - v) - M.sipgForm η v (u - v) := by
    rw [eq_sub_iff_add_eq, ← sipgForm_add_left, sub_add_cancel]
  rw [hsub] at hstab
  have h := discrete_error_bound hα hβ (M.sipgNormSq_nonneg _) hstab (hres _ he)
    (fun t ↦ mul_sipgAction_sub_sipgForm_le hd htr hg hφ η t v he)
  exact (sipgErrorSq_le_add hg u v).trans (by gcongr)

-- The two views of an interior facet give the same mean. The boundary term is unchanged.
private theorem sum_paired_mean (T : Fin M.numCells × Fin (d + 1) → ℝ) :
    ∑ p, (M.neighborFacet p.1 p.2).elim (T p) (fun q ↦ (T p + T q) / 2) = ∑ p, T p := by
  have h := M.sum_elim_neighborFacet_comm fun _ q ↦ T q
  rw [← sub_eq_zero, ← mul_right_inj' (two_ne_zero : (2 : ℝ) ≠ 0), mul_zero,
    ← sub_eq_zero.mpr h, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  cases M.neighborFacet p.1 p.2 <;> simp
  ring

/-- Assembly of the consistency term. If the normal fluxes on each shared facet are opposite
almost everywhere, the weighted jump pairing recovers the sum of the cell boundary terms.
Thus the action can be evaluated by Green's identity separately on each cell. -/
theorem sipgAction_eq_sum
    (hφ : ∀ i a, IntegrableOn (φ i a) ((M.cell i).faceOpposite a).closedInterior μHE[d - 1])
    (hopp : ∀ {i a j b}, M.neighborFacet i a = some (j, b) →
      φ j b =ᵐ[μHE[d - 1].restrict ((M.cell i).faceOpposite a).closedInterior] -φ i a)
    (g : 𝔼 → 𝔼) (z : Fin M.numCells → 𝒫) :
    M.sipgAction g φ z = ∑ i,
      ((∫ x in (M.cell i).closedInterior, ∑ l, g x l * polynomialEvalₗ (Fin d) (pderiv l (z i)) x) -
        ∑ a, ∫ x in ((M.cell i).faceOpposite a).closedInterior,
          φ i a x * polynomialEvalₗ (Fin d) (z i) x ∂μHE[d - 1]) := by
  let T (p : Fin M.numCells × Fin (d + 1)) :=
    ∫ x in ((M.cell p.1).faceOpposite p.2).closedInterior,
      φ p.1 p.2 x * polynomialEvalₗ (Fin d) (z p.1) x ∂μHE[d - 1]
  have hsum := sum_paired_mean (M := M) T
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hsum
  rw [sipgAction, Finset.sum_sub_distrib]
  congr 1
  refine Eq.trans ?_ hsum
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  dsimp only
  cases hn : M.neighborFacet i a with
  | none =>
    have hb := M.neighborFacet_eq_none_iff.mp hn
    simp only [M.faceWeight_of_isBoundaryFacet hb, M.jumpPoly_of_isBoundaryFacet z hb,
      one_mul, Option.elim_none, T]
  | some q =>
    obtain ⟨j, b⟩ := q
    have hij := M.neighbor_eq_some_of_neighborFacet_eq_some hn
    have hI (p : 𝒫) := (hφ i a).mul_continuousOn
      (p.contDiff_polynomialEvalₗ (n := 0)).continuous.continuousOn
      ((M.cell i).faceOpposite a).isCompact_closedInterior
    have hT : T (j, b) = -(∫ x in ((M.cell i).faceOpposite a).closedInterior,
        φ i a x * polynomialEvalₗ (Fin d) (z j) x ∂μHE[d - 1]) := by
      simp only [T, M.closedInterior_faceOpposite_eq_of_neighborFacet_eq_some hn]
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [hopp hn] with x hx
      rw [hx, Pi.neg_apply, neg_mul]
    rw [Option.elim_some, hT, M.faceWeight_of_neighbor_eq_some hij,
      M.jumpPoly_of_neighbor_eq_some z hij, map_sub]
    simp only [Pi.sub_apply, mul_sub, integral_sub (hI _) (hI _), T]
    ring

end TauCeti.SimplicialMesh
