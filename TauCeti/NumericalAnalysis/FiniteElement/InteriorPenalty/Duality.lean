/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.InteriorPenalty.Error
public import TauCeti.NumericalAnalysis.FiniteElement.BrokenPolynomial.Gradient
public import TauCeti.NumericalAnalysis.Galerkin.DirichletProblem
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Duality for the symmetric interior penalty method

The difference between a Dirichlet solution and a broken polynomial need not belong to
the energy space of the continuous problem. Test the adjoint equation with the continuous
part and use the adjoint action on the polynomial part. Galerkin orthogonality then allows
subtraction of a broken approximation to the adjoint solution.

The volume gradients live in L² on the mesh domain. The flux data live on the facets,
where the two errors in the pairing contribute a jump and a normal derivative with
reciprocal weights. This yields a product of augmented errors and allows the extra power
of the mesh size from approximation of the adjoint solution.

`abs_sipg_error_pairing_le` gives the continuity estimate for two errors.
`IsSipgSolution.norm_sub_brokenPolyToLp_le_of_hasAdjointH2Regularity` is the broken
counterpart of the conforming estimate
`TauCeti.IsGalerkinSolution.norm_value_sub_le_of_hasAdjointH2Regularity`.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and
  Mixed PDEs*, Springer, 2021, (38.15) and Theorem 38.12, pp. 205–207.
-/

public section

open MeasureTheory MvPolynomial
open scoped RealInnerProductSpace

namespace TauCeti.SimplicialMesh

variable {d : ℕ} [NeZero d] (M : SimplicialMesh d)

local notation "𝔼" => EuclideanSpace ℝ (Fin d)
local notation "μΩ" => volume.restrict (M.domainOpens : Set 𝔼)
local notation "μF(" i ", " a ")" =>
  Measure.restrict (μHE[d - 1] : Measure 𝔼)
    (Affine.Simplex.closedInterior (Affine.Simplex.faceOpposite (M.cell i) a))

/-- The energy error splits into the global L² gradient error and the jump penalty. -/
theorem sipgErrorSq_eq_norm_sq_add (g : Lp 𝔼 2 μΩ) (v : M.CellPolynomials) :
    M.sipgErrorSq g v = ‖g - M.brokenGradientL2 v‖ ^ 2 + M.jumpForm v v := by
  rw [sipgErrorSq_def, norm_sub_brokenGradientL2_sq]

variable {M} {φ ψ : Fin M.numCells → Fin (d + 1) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- The error in pairing a normal flux with a jump is controlled by the reciprocal
diameter weights in the augmented error and the jump penalty. -/
theorem abs_inner_sub_sipgAction_sub_sipgFlux_le (hd : 2 ≤ d)
    (hφ : ∀ i a, MemLp (φ i a) 2 μF(i, a))
    (g : Lp 𝔼 2 μΩ) (v w : M.CellPolynomials) :
    |⟪g, M.brokenGradientL2 w⟫ - M.sipgAction g φ w - M.sipgFlux v w| ≤
      √(M.sipgFluxErrorSq φ v) * √(M.jumpForm w w) := by
  have : NeZero (d - 1) := ⟨by omega⟩
  rw [← Real.sqrt_mul (M.sipgFluxErrorSq_nonneg _ _), sipgAction_def,
    inner_brokenGradientL2, sub_sub_cancel, sipgFlux_apply, sipgFluxErrorSq_def, jumpForm_apply]
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  refine Real.abs_le_sqrt ?_
  let face (i a) := (M.cell i).faceOpposite a
  have h₁ (i a) := mul_nonneg (mul_nonneg (M.faceWeight_pos i a).le
    (face i a).cellDiam_nonneg) (integral_nonneg (μ := μF(i, a))
      (fun x ↦ sq_nonneg (φ i a x - polynomialEvalₗ _ (M.avgNormalDeriv i a v) x)))
  have h₂ (i a) := mul_nonneg (div_nonneg (M.faceWeight_pos i a).le (face i a).cellDiam_nonneg)
    ((face i a).polynomialL2_self_nonneg (M.jumpPoly i a w))
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun i _ ↦ Finset.sum_nonneg fun a _ ↦ h₁ i a)
    (fun i _ ↦ Finset.sum_nonneg fun a _ ↦ h₂ i a) fun i _ ↦ ?_
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun a _ ↦ h₁ i a)
    (fun a _ ↦ h₂ i a) fun a _ ↦ ?_
  have hp (r) := (face i a).memLp_euclideanHausdorffMeasure_polynomialEvalₗ r 2
  have hj := hp (M.jumpPoly i a w)
  have ha := hp (M.avgNormalDeriv i a v)
  have hsub := integral_sub ((hφ i a).integrable_mul hj) (ha.integrable_mul hj)
  simp only [Pi.mul_apply] at hsub
  rw [Affine.Simplex.polynomialL2_apply, Affine.Simplex.polynomialL2_apply,
    ← hsub, mul_pow]
  simp only [← sub_mul, ← sq]
  have h := sq_integral_mul_le_integral_sq_mul_integral_sq ((hφ i a).sub ha) hj
  simp only [Pi.sub_apply] at h
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg (M.faceWeight i a))).trans_eq ?_
  have hpos := ((M.cell i).faceOpposite a).cellDiam_pos
  field_simp

private theorem component_bounds (g : Lp 𝔼 2 μΩ)
    (φ : Fin M.numCells → Fin (d + 1) → 𝔼 → ℝ) (v : M.CellPolynomials) :
    ‖g - M.brokenGradientL2 v‖ ≤ √(M.sipgErrorSq g v + M.sipgFluxErrorSq φ v) ∧
    √(M.jumpForm v v) ≤ √(M.sipgErrorSq g v + M.sipgFluxErrorSq φ v) ∧
    √(M.sipgFluxErrorSq φ v) ≤ √(M.sipgErrorSq g v + M.sipgFluxErrorSq φ v) := by
  have h := M.sipgFluxErrorSq_nonneg φ v
  have hj := M.jumpForm_self_nonneg v
  rw [sipgErrorSq_eq_norm_sq_add]
  exact ⟨Real.le_sqrt_of_sq_le (by linarith),
    Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖g - M.brokenGradientL2 v‖]),
    Real.sqrt_le_sqrt (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) hj))⟩

/-- **Continuity on two approximation errors.** The SIPG pairing of two zero-jump fields
minus their respective broken approximations is bounded by the product of the augmented
errors. Neither polynomial needs a degree bound or a discrete trace inequality. -/
theorem abs_sipg_error_pairing_le (hd : 2 ≤ d)
    (hφ : ∀ i a, MemLp (φ i a) 2 μF(i, a)) (hψ : ∀ i a, MemLp (ψ i a) 2 μF(i, a))
    (g r : Lp 𝔼 2 μΩ) (η : ℝ) (v w : M.CellPolynomials) :
    |⟪g, r⟫ - M.sipgAction g φ w - M.sipgAction r ψ v + M.sipgForm η v w| ≤
      (3 + |η|) * √(M.sipgErrorSq g v + M.sipgFluxErrorSq φ v) *
        √(M.sipgErrorSq r w + M.sipgFluxErrorSq ψ w) := by
  let A := √(M.sipgErrorSq g v + M.sipgFluxErrorSq φ v)
  let B := √(M.sipgErrorSq r w + M.sipgFluxErrorSq ψ w)
  obtain ⟨hg, hj, hf⟩ := component_bounds g φ v
  obtain ⟨hr, hk, ht⟩ := component_bounds r ψ w
  have hvol : |⟪g - M.brokenGradientL2 v, r - M.brokenGradientL2 w⟫| ≤ A * B :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hg hr (norm_nonneg _) (Real.sqrt_nonneg _))
  have hleft := (abs_inner_sub_sipgAction_sub_sipgFlux_le hd hφ g v w).trans
    (mul_le_mul hf hk (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hright := (abs_inner_sub_sipgAction_sub_sipgFlux_le hd hψ r w v).trans
    (mul_le_mul ht hj (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hjump : |η * M.jumpForm v w| ≤ |η| * (A * B) := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h := M.jumpForm.apply_mul_apply_le_of_forall_zero_le M.jumpForm_self_nonneg v w
    rw [M.jumpForm_comm w v, ← sq] at h
    refine (Real.abs_le_sqrt h).trans ?_
    rw [Real.sqrt_mul (M.jumpForm_self_nonneg _)]
    exact mul_le_mul hj hk (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm r (M.brokenGradientL2 v),
    ← brokenGradientForm_eq_inner] at hvol
  dsimp only [A, B] at hvol hjump
  rw [sipgForm_apply]
  apply abs_le.mpr
  simp only [abs_le] at hvol hleft hright hjump
  constructor <;> linarith only [hvol, hleft, hright, hjump]

/-- A discrete trace bound transfers a flux estimate for a comparison polynomial to
the computed solution. Only their difference needs to satisfy the degree restriction. -/
theorem HasGradTrace.sipgFluxErrorSq_le {k : ℕ} {c : ℝ} (htr : M.HasGradTrace k c)
    (hφ : ∀ i a, MemLp (φ i a) 2 μF(i, a)) (g : Lp 𝔼 2 μΩ)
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

open PDE

local notation "H" => W1p volume M.domainOpens 2

/-- **SIPG duality with a single adjoint test.** For a Dirichlet function `u` and a
broken approximation `v`, let `z` solve the adjoint Poisson equation with load `e`.
Assume the action of `z` on `v` reproduces that load and the primal error is orthogonal
to a comparison `w`. The pairing of `e` with the error is then bounded by the product
of the primal and adjoint augmented errors. -/
theorem abs_inner_sub_brokenPolyToLp_le_of_sipg_orthogonal (hd : 2 ≤ d)
    (hφ : ∀ i a, MemLp (φ i a) 2 μF(i, a)) (hψ : ∀ i a, MemLp (ψ i a) 2 μF(i, a))
    {e : Lp ℝ 2 μΩ} {u z : W1p0 volume M.domainOpens 2} {v w : M.CellPolynomials} {η : ℝ}
    (hz : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 e z)
    (hdual : M.sipgAction (W1p.gradient (z : H)) ψ v =
      ∑ i, ∫ x in (M.cell i).closedInterior, e x * polynomialEvalₗ _ (v i) x)
    (horth : M.sipgAction (W1p.gradient (u : H)) φ w = M.sipgForm η v w) :
    |⟪e, W1p.value (u : H) - M.brokenPolyToLp 2 v⟫| ≤
      (3 + |η|) * √(M.sipgErrorSq (W1p.gradient (u : H)) v + M.sipgFluxErrorSq φ v) *
        √(M.sipgErrorSq (W1p.gradient (z : H)) w + M.sipgFluxErrorSq ψ w) := by
  have h := abs_sipg_error_pairing_le hd hφ hψ (W1p.gradient (u : H))
    (W1p.gradient (z : H)) η v w
  rw [real_inner_comm, hz.inner_gradient_eq u, horth, hdual, sub_right_comm,
    sub_add_cancel] at h
  rw [inner_sub_right, M.inner_eq_sum_setIntegral_mul (f := e) (u := fun _ ↦ e)
    (fun _ ↦ Filter.EventuallyEq.rfl) (M.coeFn_brokenPolyToLp 2 v)]
  exact h

/-- **Aubin–Nitsche estimate for SIPG under adjoint H² regularity.** Assume primal
consistency and that for each H² adjoint solution one can choose consistent normal
fluxes and a discrete comparison with augmented error at most `ε` times its H² seminorm.
Then the L² error gains a factor `ε` over the augmented primal error. The latter can be
estimated by `HasGradTrace.sipgFluxErrorSq_le` and `sipgErrorSq_le`. -/
theorem IsSipgSolution.norm_sub_brokenPolyToLp_le_of_hasAdjointH2Regularity
    (hd : 2 ≤ d) {k : ℕ} {η ε Creg : ℝ} {f : Lp ℝ 2 μΩ}
    {u : W1p0 volume M.domainOpens 2} {v : M.CellPolynomials}
    (hv : M.IsSipgSolution k η f v) (hφ : ∀ i a, MemLp (φ i a) 2 μF(i, a))
    (hcons : ∀ w ∈ M.brokenPoly k, M.sipgAction (W1p.gradient (u : H)) φ w =
      ∑ i, ∫ x in (M.cell i).closedInterior, f x * polynomialEvalₗ _ (w i) x)
    (hreg : HasAdjointH2Regularity volume M.domainOpens (fun _ ↦ 1) Creg)
    (hε : 0 ≤ ε)
    (happrox : ∀ (e : Lp ℝ 2 μΩ) (z : W1p0 volume M.domainOpens 2)
      (y : Wkp volume M.domainOpens 2 2), IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 e z →
      Wkp.firstOrder 1 y = (z : H) → ∃ ψ, (∀ i a, MemLp (ψ i a) 2 μF(i, a)) ∧
        M.sipgAction (W1p.gradient (z : H)) ψ v =
          (∑ i, ∫ x in (M.cell i).closedInterior, e x * polynomialEvalₗ _ (v i) x) ∧
        ∃ w ∈ M.brokenPoly k, √(M.sipgErrorSq (W1p.gradient (z : H)) w +
          M.sipgFluxErrorSq ψ w) ≤ ε * Wkp.seminorm 2 2 le_rfl y) :
    ‖W1p.value (u : H) - M.brokenPolyToLp 2 v‖ ≤
      (3 + |η|) * √(M.sipgErrorSq (W1p.gradient (u : H)) v + M.sipgFluxErrorSq φ v) *
        (ε * |Creg|) := by
  let e := W1p.value (u : H) - M.brokenPolyToLp 2 v
  rcases (norm_nonneg e).eq_or_lt with hzero | hpos
  · rw [← hzero]
    positivity
  obtain ⟨z, hz, y, hy, hreg'⟩ := hasAdjointH2Regularity_iff.mp hreg e
  simp only [Matrix.transpose_one] at hz
  obtain ⟨ψ, hψ, hdual, w, hw, herr⟩ := happrox e z y hz hy
  have h := abs_inner_sub_brokenPolyToLp_le_of_sipg_orthogonal hd hφ hψ hz hdual
    ((hcons w hw).trans (hv.sipgForm_eq w hw).symm)
  refine le_of_mul_le_mul_right ?_ hpos
  rw [← sq, ← real_inner_self_eq_norm_sq, ← abs_of_nonneg (real_inner_self_nonneg)]
  refine h.trans ?_
  rw [mul_assoc _ (ε * |Creg|), mul_assoc ε]
  gcongr
  exact herr.trans (mul_le_mul_of_nonneg_left
    (hreg'.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hpos.le)) hε)

end TauCeti.SimplicialMesh
