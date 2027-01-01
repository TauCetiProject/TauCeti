/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.InteriorPenalty.Basic
public import TauCeti.NumericalAnalysis.FiniteElement.BrokenPolynomial.Gradient
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.NumericalAnalysis.Galerkin.Strang

/-!
# Energy error of the symmetric interior penalty method

For the homogeneous Dirichlet problem, the exact solution has zero jump. Its contribution
to the interior penalty form is therefore determined by its volume gradient and the traces
of its outward normal derivatives. We keep these data separate so that the estimate works
with square-integrable weak gradients and facet traces, without evaluating a volume
representative on a null set.

`TauCeti.SimplicialMesh.sipgErrorSq_le` bounds the energy error by the error of any comparison
in the same discrete space of broken polynomials of degree at most `k`, augmented by the
scaled normal flux error and a consistency residual.
`TauCeti.SimplicialMesh.HasGradTrace.sipgFluxErrorSq_le` bounds the squared flux error
using the comparison flux error and both energy errors.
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
def sipgErrorSq (g : 𝔼 → 𝔼) (v : M.CellPolynomials) : ℝ :=
  (∑ i, ∫ x in (M.cell i).closedInterior, ∑ l,
    (g x l - polynomialEvalₗ (Fin d) (pderiv l (v i)) x) ^ 2) +
    M.jumpForm v v

/-- The facet part of the augmented error, comparing outward normal fluxes `φ` to the
averages of the discrete normal derivatives with weight equal to the facet diameter. -/
def sipgFluxErrorSq (φ : Fin M.numCells → Fin (d + 1) → 𝔼 → ℝ)
    (v : M.CellPolynomials) : ℝ :=
  ∑ i, ∑ a, M.faceWeight i a * ((M.cell i).faceOpposite a).cellDiam *
    ∫ x in ((M.cell i).faceOpposite a).closedInterior,
      (φ i a x - polynomialEvalₗ (Fin d) (M.avgNormalDeriv i a v) x) ^ 2 ∂μHE[d - 1]

/-- Action of a zero-jump trial function with gradient `g` and outward normal fluxes `φ`
against a broken polynomial. The fluxes pair with jumps of the test function. -/
def sipgAction (g : 𝔼 → 𝔼) (φ : Fin M.numCells → Fin (d + 1) → 𝔼 → ℝ)
    (z : M.CellPolynomials) : ℝ :=
  (∑ i, ∫ x in (M.cell i).closedInterior, ∑ l,
    g x l * polynomialEvalₗ (Fin d) (pderiv l (z i)) x) -
    ∑ i, ∑ a, M.faceWeight i a * ∫ x in ((M.cell i).faceOpposite a).closedInterior,
      φ i a x * polynomialEvalₗ (Fin d) (M.jumpPoly i a z) x ∂μHE[d - 1]

theorem sipgErrorSq_def (g : 𝔼 → 𝔼) (v : M.CellPolynomials) :
    M.sipgErrorSq g v =
      (∑ i, ∫ x in (M.cell i).closedInterior, ∑ l,
        (g x l - polynomialEvalₗ (Fin d) (pderiv l (v i)) x) ^ 2) +
      M.jumpForm v v := (rfl)

theorem sipgFluxErrorSq_def (φ : Fin M.numCells → Fin (d + 1) → 𝔼 → ℝ)
    (v : M.CellPolynomials) :
    M.sipgFluxErrorSq φ v =
      ∑ i, ∑ a, M.faceWeight i a * ((M.cell i).faceOpposite a).cellDiam *
        ∫ x in ((M.cell i).faceOpposite a).closedInterior,
          (φ i a x - polynomialEvalₗ (Fin d) (M.avgNormalDeriv i a v) x) ^ 2 ∂μHE[d - 1] := (rfl)

theorem sipgAction_def (g : 𝔼 → 𝔼) (φ : Fin M.numCells → Fin (d + 1) → 𝔼 → ℝ)
    (z : M.CellPolynomials) :
    M.sipgAction g φ z =
      (∑ i, ∫ x in (M.cell i).closedInterior, ∑ l,
        g x l * polynomialEvalₗ (Fin d) (pderiv l (z i)) x) -
      ∑ i, ∑ a, M.faceWeight i a * ∫ x in ((M.cell i).faceOpposite a).closedInterior,
        φ i a x * polynomialEvalₗ (Fin d) (M.jumpPoly i a z) x ∂μHE[d - 1] := (rfl)

/-- The energy error splits into the global L² gradient error and the jump penalty. -/
theorem sipgErrorSq_eq_norm_sq_add (g : Lp 𝔼 2 (volume.restrict M.domainOpens))
    (v : M.CellPolynomials) :
    M.sipgErrorSq g v = ‖g - M.brokenGradientL2 v‖ ^ 2 + M.jumpForm v v := by
  rw [sipgErrorSq_def, norm_sub_brokenGradientL2_sq]

@[simp]
theorem sipgErrorSq_zero_left (v : M.CellPolynomials) :
    M.sipgErrorSq 0 v = M.sipgNormSq v := by
  simp [sipgErrorSq, sipgNormSq_apply, brokenGradientForm_eq_sum_setIntegral, sq]

variable {M} in
open scoped Gradient in
/-- For a polynomial with zero boundary values the squared SIPG error against any
broken polynomial is the discrete energy quadratic form applied to their difference. -/
theorem sipgErrorSq_eq_sipgNormSq_sub_of_eqOn_frontier {p : 𝒫}
    (hp : Set.EqOn (polynomialEvalₗ (Fin d) p) 0 (frontier M.domain)) (v : M.CellPolynomials) :
    M.sipgErrorSq (∇ (polynomialEvalₗ (Fin d) p)) v =
      M.sipgNormSq ((fun _ ↦ p) - v) := by
  rw [sipgErrorSq_def, sipgNormSq_apply, brokenGradientForm_eq_sum_setIntegral]
  congr 1
  · simp only [gradient_apply_eq_fderiv_apply_single, fderiv_polynomialEvalₗ_single,
      Pi.sub_apply, map_sub, sq]
  · rw [jumpForm_apply, jumpForm_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Affine.Simplex.polynomialL2_apply, Affine.Simplex.polynomialL2_apply]
    refine congrArg (_ * ·) (setIntegral_congr_fun
      ((M.cell i).faceOpposite a).isCompact_closedInterior.measurableSet fun x hx ↦ ?_)
    simp only [map_sub, Pi.sub_apply, M.eqOn_jumpPoly_zero_iff.mpr hp i a hx, Pi.zero_apply,
      zero_sub, neg_mul_neg]

theorem sipgErrorSq_nonneg (g : 𝔼 → 𝔼) (v : M.CellPolynomials) :
    0 ≤ M.sipgErrorSq g v := by
  rw [sipgErrorSq]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (M.jumpForm_self_nonneg v)

theorem sipgFluxErrorSq_nonneg (φ : Fin M.numCells → Fin (d + 1) → 𝔼 → ℝ)
    (v : M.CellPolynomials) : 0 ≤ M.sipgFluxErrorSq φ v :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun a _ ↦ mul_nonneg
    (mul_nonneg (M.faceWeight_pos i a).le (Affine.Simplex.cellDiam_nonneg _))
    (integral_nonneg fun _ ↦ sq_nonneg _)

variable {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {φ : Fin M.numCells → Fin (d + 1) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- The energy error depends only on the volume-a.e. class of the gradient on each cell. -/
theorem sipgErrorSq_congr_ae {g' : 𝔼 → 𝔼}
    (hg : ∀ i, g =ᵐ[volume.restrict (M.cell i).closedInterior] g') (v : M.CellPolynomials) :
    M.sipgErrorSq g v = M.sipgErrorSq g' v := by
  rw [sipgErrorSq, sipgErrorSq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae ?_
  filter_upwards [hg i] with x hx
  rw [hx]

/-- Changing a normal flux on a Hausdorff-null subset of each facet preserves the flux error. -/
theorem sipgFluxErrorSq_congr_ae {φ' : Fin M.numCells → Fin (d + 1) → 𝔼 → ℝ}
    (hφ : ∀ i a, φ i a =ᵐ[μHE[d - 1].restrict ((M.cell i).faceOpposite a).closedInterior] φ' i a)
    (v : M.CellPolynomials) :
    M.sipgFluxErrorSq φ v = M.sipgFluxErrorSq φ' v := by
  rw [sipgFluxErrorSq, sipgFluxErrorSq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hφ i a] with x hx
  rw [hx]

/-- The action is independent of the representatives of the cell gradients and facet fluxes. -/
theorem sipgAction_congr_ae {g' : 𝔼 → 𝔼} {φ' : Fin M.numCells → Fin (d + 1) → 𝔼 → ℝ}
    (hg : ∀ i, g =ᵐ[volume.restrict (M.cell i).closedInterior] g')
    (hφ : ∀ i a, φ i a =ᵐ[μHE[d - 1].restrict ((M.cell i).faceOpposite a).closedInterior] φ' i a)
    (z : M.CellPolynomials) :
    M.sipgAction g φ z = M.sipgAction g' φ' z := by
  rw [sipgAction, sipgAction]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae ?_
    filter_upwards [hg i] with x hx
    rw [hx]
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hφ i a] with x hx
    rw [hx]

/-- The action is homogeneous in the test polynomial. -/
theorem sipgAction_smul (g : 𝔼 → 𝔼) (φ : Fin M.numCells → Fin (d + 1) → 𝔼 → ℝ)
    (r : ℝ) (z : M.CellPolynomials) :
    M.sipgAction g φ (r • z) = r * M.sipgAction g φ z := by
  simp only [sipgAction, Pi.smul_apply, Derivation.map_smul, map_smul,
    smul_eq_mul, mul_left_comm _ r, ← Finset.mul_sum, integral_const_mul, mul_sub]

@[simp]
theorem sipgAction_zero (g : 𝔼 → 𝔼) (φ : Fin M.numCells → Fin (d + 1) → 𝔼 → ℝ) :
    M.sipgAction g φ 0 = 0 := by
  simpa only [zero_smul, zero_mul] using M.sipgAction_smul g φ 0 0

/-- Integrable gradient components and normal fluxes give additivity in the test polynomial. -/
theorem sipgAction_add
    (hg : ∀ i l, IntegrableOn (fun x ↦ g x l) (M.cell i).closedInterior)
    (hφ : ∀ i a, IntegrableOn (φ i a) ((M.cell i).faceOpposite a).closedInterior μHE[d - 1])
    (z w : M.CellPolynomials) :
    M.sipgAction g φ (z + w) = M.sipgAction g φ z + M.sipgAction g φ w := by
  rw [sipgAction, sipgAction, sipgAction, sub_add_sub_comm]
  congr 1
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hI (p : 𝒫) := integrable_finsetSum Finset.univ fun l _ ↦
      (hg i l).mul_polynomialEvalₗ (pderiv l p)
    simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib,
      integral_add (hI _) (hI _)]
  · simp only [← Finset.sum_add_distrib, ← mul_add]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    have hI := (hφ i a).mul_polynomialEvalₗ
    rw [map_add, map_add, ← integral_add (hI _) (hI _)]
    simp only [Pi.add_apply, mul_add]

variable {M}

omit [NeZero d] in
private theorem memLp_cell (i : Fin M.numCells) (p : 𝒫) :
    MemLp (polynomialEvalₗ (Fin d) p) 2 (volume.restrict (M.cell i).closedInterior) := by
  simpa only [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] using
    (M.cell i).memLp_euclideanHausdorffMeasure_polynomialEvalₗ p 2

/-- Splitting the energy error at a comparison polynomial costs a factor of two in
the squared norm. -/
theorem sipgErrorSq_le_add
    (hg : ∀ i l, MemLp (fun x ↦ g x l) 2 (volume.restrict (M.cell i).closedInterior))
    (u v : M.CellPolynomials) :
    M.sipgErrorSq g u ≤ 2 * M.sipgErrorSq g v + 2 * M.sipgNormSq (u - v) := by
  rw [sipgErrorSq_def, sipgErrorSq_def, sipgNormSq_apply, mul_add, mul_add, add_add_add_comm]
  apply add_le_add
  · simp only [brokenGradientForm_eq_sum_setIntegral, ← sq, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hI (w : M.CellPolynomials) (l : Fin d) :
        MemLp (fun x ↦ g x l - polynomialEvalₗ (Fin d) (pderiv l (w i)) x) 2
          (volume.restrict (M.cell i).closedInterior) :=
      (hg i l).sub (memLp_cell (M := M) i (pderiv l (w i)))
    have hD (l : Fin d) := memLp_cell (M := M) i (pderiv l ((u - v) i))
    rw [integral_finsetSum _ fun l _ ↦ (hI u l).integrable_sq,
      integral_finsetSum _ fun l _ ↦ (hI v l).integrable_sq,
      integral_finsetSum _ fun l _ ↦ (hD l).integrable_sq,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    simpa only [Pi.sub_apply, map_sub, Pi.neg_apply, ← sub_eq_add_neg,
      sub_sub_sub_cancel_right, norm_neg, Real.norm_eq_abs, sq_abs] using
      MeasureTheory.setIntegral_norm_add_sq_le (hI v l).norm.integrable_sq
        (hD l).neg.norm.integrable_sq
  · have h := M.jumpForm_self_nonneg (v - (u - v))
    simp only [map_sub, LinearMap.sub_apply, M.jumpForm_comm v u] at h ⊢
    linear_combination h

-- Three squares control flux times test jump, test flux times jump and the penalty.
private theorem facet_young {h : ℝ} (hh : 0 < h) (η t f a b j z : ℝ) :
    2 * t * (a * z + b * j - f * z - η / h * (j * z)) ≤
      (1 + η ^ 2) / h * (j * j) + h * (f - a) ^ 2 +
        (2 * t ^ 2 / h * (z * z) + t ^ 2 * h * (b * b)) := by
  simp only [div_eq_mul_inv]
  linarith only [two_mul_le_add_mul_sq (a := f - a) (b := -(t * z)) hh,
    two_mul_le_add_mul_sq (a := t * b) (b := j) hh,
    mul_le_mul_of_nonneg_left (two_mul_le_add_sq (-(t * z)) (η * j)) (inv_nonneg.mpr hh.le)]

omit [NeZero d] in
private theorem facet_bound {n : ℕ} (F : Affine.Simplex ℝ 𝔼 n)
    {h w : ℝ} (hh : 0 < h) (hw : 0 ≤ w) (η t : ℝ) {f : 𝔼 → ℝ}
    (hf : MemLp f 2 (μHE[n].restrict F.closedInterior)) (a b j z : 𝒫) :
    2 * t * (w * F.polynomialL2 a z + w * F.polynomialL2 b j -
      w * (∫ x in F.closedInterior, f x * polynomialEvalₗ (Fin d) z x ∂μHE[n]) -
        η * (w / h * F.polynomialL2 j z)) ≤
      (1 + η ^ 2) * (w / h * F.polynomialL2 j j) +
        w * h * (∫ x in F.closedInterior, (f x - polynomialEvalₗ (Fin d) a x) ^ 2 ∂μHE[n]) +
        t ^ 2 * (2 * (w / h * F.polynomialL2 z z) + w * h * F.polynomialL2 b b) := by
  have hI := F.integrableOn_polynomialEvalₗ_mul
  have hp (p : 𝒫) := F.memLp_euclideanHausdorffMeasure_polynomialEvalₗ p 2
  have h₁ := (hI a z).add (hI b j)
  have h₂ : Integrable (fun x ↦ f x * polynomialEvalₗ (Fin d) z x)
    (μHE[n].restrict F.closedInterior) := hf.integrable_mul (hp z)
  have h₃ := (hI j z).const_mul (η / h)
  have h₄ := (hI j j).const_mul ((1 + η ^ 2) / h)
  have h₅ := (hf.sub (hp a)).integrable_sq.const_mul h
  have h₆ := (hI z z).const_mul (2 * t ^ 2 / h)
  have h₇ := (hI b b).const_mul (t ^ 2 * h)
  have hle := integral_mono (((h₁.sub h₂).sub h₃).const_mul (2 * t))
    ((h₄.add h₅).add (h₆.add h₇)) fun x ↦ facet_young hh η t (f x) _ _ _ _
  rw [integral_const_mul, integral_sub' (h₁.sub h₂) h₃, integral_sub' h₁ h₂,
    integral_add' (hI a z) (hI b j), integral_add' (h₄.add h₅) (h₆.add h₇),
    integral_add' h₄ h₅, integral_add' h₆ h₇] at hle
  simp only [integral_const_mul, Pi.sub_apply, ← Affine.Simplex.polynomialL2_apply] at hle
  linear_combination w * hle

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
  linarith only [two_mul_le_add_sq (g x l - polynomialEvalₗ (Fin d) (pderiv l p) x)
    (t * polynomialEvalₗ (Fin d) (pderiv l q) x),
    sq_nonneg (η * (g x l - polynomialEvalₗ (Fin d) (pderiv l p) x))]

-- Sum the cell and facet bounds before using the discrete trace estimate.
private theorem combine_bounds {A B C P S₁ S₂ G J X V W Y β η t : ℝ}
    (hcell : 2 * t * (A - B) ≤ (1 + η ^ 2) * V + t ^ 2 * G)
    (hface : 2 * t * (S₁ + S₂ - C - η * P) ≤ (1 + η ^ 2) * W + Y + t ^ 2 * (2 * J + X))
    (htr : X ≤ β * G) (hβ : 0 ≤ β) (hG : 0 ≤ G) (hJ : 0 ≤ J) :
    2 * t * (A - C - (B - S₁ - S₂ + η * P)) ≤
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
    (η t : ℝ) (v : M.CellPolynomials) {z : M.CellPolynomials} (hz : z ∈ M.brokenPoly k) :
    2 * t * (M.sipgAction g φ z - M.sipgForm η v z) ≤
      (1 + η ^ 2) * M.sipgErrorSq g v + M.sipgFluxErrorSq φ v +
        t ^ 2 * (2 + (d + 1) * c ^ 2) * M.sipgNormSq z := by
  have : NeZero (d - 1) := ⟨by omega⟩
  have hcell := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    cell_bound i (hg i) η t (v i) (z i)
  have hface := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    Finset.sum_le_sum (s := Finset.univ) fun a _ ↦
      facet_bound ((M.cell i).faceOpposite a) ((M.cell i).faceOpposite a).cellDiam_pos
        (M.faceWeight_pos i a).le η t (hφ i a) (M.avgNormalDeriv i a v) (M.avgNormalDeriv i a z)
        (M.jumpPoly i a v) (M.jumpPoly i a z)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← sipgFlux_apply, ← jumpForm_apply] at hcell hface
  simp only [sq (polynomialEvalₗ (Fin d) _ _), ← brokenGradientForm_eq_sum_setIntegral] at hcell
  rw [sipgAction, sipgForm_apply, sipgErrorSq_def, sipgFluxErrorSq, sipgNormSq_apply]
  exact combine_bounds hcell hface (htr.sum_avgNormalDeriv_sq_le hz) (by positivity)
    (M.brokenGradientForm_self_nonneg z) (M.jumpForm_self_nonneg z)

/-- **Strang estimate for the symmetric interior penalty method.** Suppose `R` bounds the
residual of the discrete equations against the action of a volume gradient `g` and normal
fluxes `φ`, per unit of test energy norm. Above the trace threshold the energy error of
`u` is controlled by the augmented approximation error of any `v` in the discrete space
and the residual. For a consistent method one takes `R = 0`.

The bound is uniform over meshes with the same trace constant and penalty. -/
theorem sipgErrorSq_le (hd : 2 ≤ d) {k : ℕ} {c η R : ℝ}
    (htr : M.HasGradTrace k c) (hη : (d + 1) * c ^ 2 < η)
    (hg : ∀ i l, MemLp (fun x ↦ g x l) 2 (volume.restrict (M.cell i).closedInterior))
    (hφ : ∀ i a, MemLp (φ i a) 2
      (μHE[d - 1].restrict ((M.cell i).faceOpposite a).closedInterior))
    {u v : M.CellPolynomials} (hu : u ∈ M.brokenPoly k)
    (hres : ∀ z ∈ M.brokenPoly k,
      M.sipgForm η u z - M.sipgAction g φ z ≤ R * √(M.sipgNormSq z))
    (hv : v ∈ M.brokenPoly k) :
    M.sipgErrorSq g u ≤ 2 * M.sipgErrorSq g v +
      2 * ((3 + (d + 1) * c ^ 2) / ((η - (d + 1) * c ^ 2) / (1 + η)) ^ 2 *
        ((1 + η ^ 2) * M.sipgErrorSq g v + M.sipgFluxErrorSq φ v + R ^ 2)) := by
  let β := (d + 1) * c ^ 2
  have hβ : 0 ≤ β := by unfold β; positivity
  have hα : 0 < (η - β) / (1 + η) :=
    div_pos (sub_pos.mpr hη) (add_pos one_pos (hβ.trans_lt hη))
  have he := (M.brokenPoly k).sub_mem hu hv
  have hstab := sipgForm_coercive hd htr hη he
  rw [LinearMap.map_sub₂] at hstab
  have h := discrete_error_sq_le_strang (C := 2 + β) hα (by positivity)
    (M.sipgNormSq_nonneg _) hstab (hres _ he)
    (fun t ↦ mul_sipgAction_sub_sipgForm_le hd htr hg hφ η t v he)
  norm_num only [← add_assoc 1 2 β] at h
  exact (sipgErrorSq_le_add hg u v).trans (by gcongr)

/-- Under a discrete trace bound, the squared flux error of `u` is at most twice that
of `v` plus `4 (d + 1) c²` times the sum of their squared energy errors. Only their
difference needs to satisfy the degree restriction. -/
theorem HasGradTrace.sipgFluxErrorSq_le {k : ℕ} {c : ℝ} (htr : M.HasGradTrace k c)
    (hφ : ∀ i a, MemLp (φ i a) 2
      (μHE[d - 1].restrict ((M.cell i).faceOpposite a).closedInterior))
    (g : Lp 𝔼 2 (volume.restrict M.domainOpens))
    {u v : M.CellPolynomials} (huv : v - u ∈ M.brokenPoly k) :
    M.sipgFluxErrorSq φ u ≤ 2 * M.sipgFluxErrorSq φ v +
      4 * ((d + 1) * c ^ 2) * (M.sipgErrorSq g v + M.sipgErrorSq g u) := by
  have hgrad : M.brokenGradientForm (v - u) (v - u) ≤
      2 * (M.sipgErrorSq g v + M.sipgErrorSq g u) := by
    rw [brokenGradientForm_eq_inner, real_inner_self_eq_norm_sq, map_sub,
      sipgErrorSq_eq_norm_sq_add, sipgErrorSq_eq_norm_sq_add]
    have h := norm_sub_le_norm_sub_add_norm_sub (M.brokenGradientL2 v) g (M.brokenGradientL2 u)
    rw [norm_sub_rev _ g] at h
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (add_sq_le.trans ?_)
    linarith only [M.jumpForm_self_nonneg v, M.jumpForm_self_nonneg u]
  have ht := (htr.sum_avgNormalDeriv_sq_le huv).trans
    (mul_le_mul_of_nonneg_left hgrad (by positivity))
  -- Split the flux difference at v before applying the trace inequality to v - u.
  refine le_trans ?_ (add_le_add le_rfl ((mul_le_mul_of_nonneg_left ht
    (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)))
  rw [sipgFluxErrorSq_def, sipgFluxErrorSq_def]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, mul_left_comm (2 : ℝ)]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun a _ ↦ ?_
  have hp (w) := ((M.cell i).faceOpposite a).memLp_euclideanHausdorffMeasure_polynomialEvalₗ
    (M.avgNormalDeriv i a w) 2
  have h := MeasureTheory.setIntegral_norm_add_sq_le ((hφ i a).sub (hp v)).norm.integrable_sq
    (hp (v - u)).norm.integrable_sq
  rw [← mul_add, Affine.Simplex.polynomialL2_apply]
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (M.faceWeight_pos i a).le (Affine.Simplex.cellDiam_nonneg _))
  simpa only [Pi.sub_apply, map_sub, sub_add_sub_cancel, Real.norm_eq_abs, sq_abs, ← sq] using h

/-- Assembly of the consistency term. If the normal fluxes on each shared facet are opposite
almost everywhere, the weighted jump pairing recovers the sum of the cell boundary terms.
Thus the action can be evaluated by Green's identity separately on each cell. -/
theorem sipgAction_eq_sum
    (hφ : ∀ i a, IntegrableOn (φ i a) ((M.cell i).faceOpposite a).closedInterior μHE[d - 1])
    (hopp : ∀ {i a j b}, M.neighborFacet i a = some (j, b) →
      φ j b =ᵐ[μHE[d - 1].restrict ((M.cell i).faceOpposite a).closedInterior] -φ i a)
    (g : 𝔼 → 𝔼) (z : M.CellPolynomials) :
    M.sipgAction g φ z = ∑ i,
      ((∫ x in (M.cell i).closedInterior, ∑ l, g x l * polynomialEvalₗ (Fin d) (pderiv l (z i)) x) -
        ∑ a, ∫ x in ((M.cell i).faceOpposite a).closedInterior,
          φ i a x * polynomialEvalₗ (Fin d) (z i) x ∂μHE[d - 1]) := by
  let T (p : Fin M.numCells × Fin (d + 1)) :=
    ∫ x in ((M.cell p.1).faceOpposite p.2).closedInterior,
      φ p.1 p.2 x * polynomialEvalₗ (Fin d) (z p.1) x ∂μHE[d - 1]
  have hsum := M.sum_elim_neighborFacet_mean T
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
    have hI := (hφ i a).mul_polynomialEvalₗ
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
