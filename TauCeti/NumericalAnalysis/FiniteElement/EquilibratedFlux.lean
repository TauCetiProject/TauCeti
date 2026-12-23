/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.NumericalAnalysis.FiniteElement.Mesh
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.PayneWeinberger
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Guaranteed error bounds from fluxes equilibrated in cell means

Let `u ∈ H¹₀(Ω)` be the weak solution of `-Δu = f` on the domain `Ω` of a simplicial mesh, and let
`u_h ∈ H¹₀(Ω)`. By the Prager–Synge identity, a flux `σ` with `div σ = f` gives the bound
`‖∇(u - u_h)‖ ≤ ‖∇u_h + σ‖` (`TauCeti.PDE.norm_gradient_sub_le_of_equilibrated`). A flux in a finite
element space only satisfies `div σ = g` for a piecewise polynomial `g`. This file proves that if
`g` has the same integral as `f` on every cell `K`, then

`‖∇(u - u_h)‖ ≤ (∑_K (‖∇u_h + σ‖_K + (h_K / π) ‖f - g‖_K)²)^{1/2}`,

where `h_K` is the diameter of `K`. Every quantity on the right-hand side is computable from
`u_h`, `σ` and `f`; there is no unknown constant.

The error `e = u - u_h` satisfies `‖∇e‖² = -⟪∇u_h + σ, ∇e⟫ + ⟪f - g, e⟫`. On each cell `f - g`
has mean zero, so the second term is controlled by the Payne–Weinberger inequality, whose constant
`h_K / π` holds on every convex cell. No shape regularity of the mesh is needed.

## Main results

* `TauCeti.SimplicialMesh.norm_gradient_sub_le_of_cellMeans`: the guaranteed upper bound.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Texts in Applied Mathematics 73, Springer, 2021, Lemma 52.13, (52.23), pp. 402–403.
-/

public section

open MeasureTheory TopologicalSpace
open scoped InnerProductSpace

namespace TauCeti

namespace SimplicialMesh

variable {d : ℕ} (M : SimplicialMesh d)

/-- Lebesgue measure on a closed cell is at most Lebesgue measure on the open mesh domain, since the
boundary of the cell is a null set. -/
private theorem restrict_closedInterior_le (i : Fin M.numCells) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (M.cell i).closedInterior ≤
      volume.restrict M.domainOpens := by
  rw [M.restrict_domainOpens]
  exact Measure.restrict_mono_set _ (M.closedInterior_subset_domain i)

/-- On a cell, the integral of a Sobolev function against a function of mean zero is controlled by
the weak gradient, with constant `h_K / π`. -/
private theorem abs_setIntegral_cell_mul_value_le [NeZero d] (i : Fin M.numCells)
    (v : W1p volume M.domainOpens 2) {r : EuclideanSpace ℝ (Fin d) → ℝ}
    (hr : MemLp r 2 (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d)))))
    (hr0 : ∫ x in (M.cell i).closedInterior, r x = 0) :
    |∫ x in (M.cell i).closedInterior, r x * W1p.value v x| ≤
      (M.cell i).cellDiam / Real.pi * √(∫ x in (M.cell i).closedInterior, r x ^ 2) *
        √(∫ x in (M.cell i).closedInterior, ‖W1p.gradient v x‖ ^ 2) := by
  have hle := M.cellOpen_le_domainOpens i
  have hspan := M.affineSpan_cell_eq_top i
  have hcell : (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (M.cell i).closedInterior =
      volume.restrict (M.cell i).cellOpen := by
    rw [(M.cell i).coe_cellOpen_eq_interior hspan]
    exact Measure.restrict_congr_set (M.cell i).interior_ae_eq_closedInterior.symm
  rw [hcell] at hr0 ⊢
  have h := W1p.abs_setIntegral_mul_value_le_of_setIntegral_eq_zero (M.cell i).convex_cellOpen
    ((M.cell i).isCompact_closedInterior.isBounded.subset (M.cell i).cellOpen_subset_closedInterior)
    (W1p.restrictL hle v) (hr.mono_measure (Measure.restrict_mono_set _ hle)) hr0
  have hval : ∫ x in (M.cell i).cellOpen, r x * W1p.value (W1p.restrictL hle v) x =
      ∫ x in (M.cell i).cellOpen, r x * W1p.value v x :=
    integral_congr_ae ((W1p.value_restrictL_ae hle v).mono fun x hx ↦ by simp only [hx])
  rwa [hval, (M.cell i).diam_cellOpen ((M.cell i).cellOpen_nonempty hspan),
    ← Real.sqrt_sq (norm_nonneg (W1p.gradient _)),
    Lp.norm_sq_eq_integral_of_ae_eq (W1p.gradient_restrictL_ae hle v)] at h

/-- The integral of a function integrable on the open mesh domain is the sum of its integrals over
the closed cells. -/
private theorem integral_domainOpens_eq_sum [NeZero d] {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : IntegrableOn F M.domainOpens) :
    ∫ x in M.domainOpens, F x = ∑ i, ∫ x in (M.cell i).closedInterior, F x := by
  rw [IntegrableOn, M.restrict_domainOpens] at hF
  rw [M.restrict_domainOpens, M.integral_domain_eq_sum hF]

/-- If `r` has mean zero on every cell, then `⟪r, v⟫ - ⟪w, ∇v⟫` is at most the `ℓ²` norm of the cell
quantities `‖w‖_K + (h_K / π) ‖r‖_K` times `‖∇v‖`. -/
private theorem inner_value_sub_inner_gradient_le [NeZero d] (v : W1p volume M.domainOpens 2)
    (w : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d)))))
    (r : Lp ℝ 2 (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d)))))
    (hr0 : ∀ i, ∫ x in (M.cell i).closedInterior, r x = 0) :
    ⟪r, W1p.value v⟫_ℝ - ⟪w, W1p.gradient v⟫_ℝ ≤
      √(∑ i, (√(∫ x in (M.cell i).closedInterior, ‖w x‖ ^ 2) + (M.cell i).cellDiam / Real.pi *
        √(∫ x in (M.cell i).closedInterior, r x ^ 2)) ^ 2) * ‖W1p.gradient v‖ := by
  -- Cauchy–Schwarz on a cell.
  have hcs (i : Fin M.numCells) : |∫ x in (M.cell i).closedInterior, ⟪w x, W1p.gradient v x⟫_ℝ| ≤
      √(∫ x in (M.cell i).closedInterior, ‖w x‖ ^ 2) *
        √(∫ x in (M.cell i).closedInterior, ‖W1p.gradient v x‖ ^ 2) := by
    have hw := (Lp.memLp w).mono_measure (M.restrict_closedInterior_le i)
    have hv := (Lp.memLp (W1p.gradient v)).mono_measure (M.restrict_closedInterior_le i)
    rw [← hw.norm_toLp_sq, ← hv.norm_toLp_sq, Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (norm_nonneg _)]
    refine (abs_real_inner_le_norm (hw.toLp w) (hv.toLp _)).trans_eq' (congrArg _ ?_)
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hw.coeFn_toLp, hv.coeFn_toLp] with x h1 h2
    rw [h1, h2]
  have hgrad : ‖W1p.gradient v‖ =
      √(∑ i, √(∫ x in (M.cell i).closedInterior, ‖W1p.gradient v x‖ ^ 2) ^ 2) := by
    simp_rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
    rw [← M.integral_domainOpens_eq_sum
        ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1 (Lp.memLp _)),
      Lp.integral_norm_sq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [L2.inner_def, L2.inner_def, M.integral_domainOpens_eq_sum (L2.integrable_inner _ _),
    M.integral_domainOpens_eq_sum (L2.integrable_inner _ _), ← Finset.sum_sub_distrib, hgrad]
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans (Real.sum_mul_le_sqrt_mul_sqrt _ _ _)
  have h1 := (abs_le.1 (hcs i)).1
  have h2 := (le_abs_self _).trans
    (M.abs_setIntegral_cell_mul_value_le i v (Lp.memLp r) (hr0 i))
  simp only [RCLike.inner_apply, conj_trivial, mul_comm (W1p.value v _)]
  linarith

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- **Guaranteed upper bound.** Let `u ∈ H¹₀(Ω)` be the weak solution of `-Δu = f` on the domain `Ω`
of a simplicial mesh, let `u_h ∈ H¹₀(Ω)`, and let `σ` be an `L²` flux with `div σ = g` in the weak
sense, where `g` has the same integral as `f` on every cell `K`. Then
`‖∇(u - u_h)‖ ≤ (∑_K (‖∇u_h + σ‖_K + (h_K / π) ‖f - g‖_K)²)^{1/2}`. -/
theorem norm_gradient_sub_le_of_cellMeans {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hM : M.domainOpens = Ω)
    {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))} {u : W1p0 volume Ω 2}
    (hu : PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u) (uh : W1p0 volume Ω 2)
    (σ : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hdiv : ∀ v : W1p0 volume Ω 2,
      ⟪σ, W1p.gradient (v : W1p volume Ω 2)⟫_ℝ = -⟪g, W1p.value (v : W1p volume Ω 2)⟫_ℝ)
    (hmean : ∀ i, ∫ x in (M.cell i).closedInterior, g x =
      ∫ x in (M.cell i).closedInterior, f x) :
    ‖W1p.gradient (u : W1p volume Ω 2) - W1p.gradient (uh : W1p volume Ω 2)‖ ≤
      √(∑ i, (√(∫ x in (M.cell i).closedInterior,
          ‖(W1p.gradient (uh : W1p volume Ω 2) + σ) x‖ ^ 2) +
        (M.cell i).cellDiam / Real.pi *
          √(∫ x in (M.cell i).closedInterior, (f x - g x) ^ 2)) ^ 2) := by
  rcases eq_or_ne d 0 with rfl | hd
  · have h0 : W1p.gradient (u : W1p volume Ω 2) = W1p.gradient (uh : W1p volume Ω 2) :=
      Lp.ext (.of_forall fun _ ↦ Subsingleton.elim _ _)
    rw [h0, sub_self, norm_zero]
    exact Real.sqrt_nonneg _
  have : NeZero d := ⟨hd⟩
  subst hM
  set gu := W1p.gradient (u : W1p volume M.domainOpens 2)
  set guh := W1p.gradient (uh : W1p volume M.domainOpens 2)
  set e : W1p0 volume M.domainOpens 2 := u - uh with he
  have hgrad : W1p.gradient (e : W1p volume M.domainOpens 2) = gu - guh := by
    rw [he, Submodule.coe_sub, map_sub]
  have hsub (i : Fin M.numCells) :
      ⇑(f - g) =ᵐ[volume.restrict (M.cell i).closedInterior] fun x ↦ f x - g x :=
    ae_mono (M.restrict_closedInterior_le i) (Lp.coeFn_sub f g)
  have hint (q : Lp ℝ 2 (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d)))))
      (i : Fin M.numCells) : IntegrableOn q (M.cell i).closedInterior := by
    have := isFiniteMeasure_restrict.2
      ((M.cell i).isCompact_closedInterior.measure_lt_top (μ := volume)).ne
    exact ((Lp.memLp q).mono_measure (M.restrict_closedInterior_le i)).integrable one_le_two
  have h := M.inner_value_sub_inner_gradient_le (e : W1p volume M.domainOpens 2) (guh + σ) (f - g)
    fun i ↦ by
      rw [integral_congr_ae (hsub i), integral_sub (hint f i) (hint g i), hmean i, sub_self]
  -- The weak equation and the divergence of `σ` identify the left-hand side with `‖∇(u - u_h)‖²`.
  have hsq : ‖gu - guh‖ ^ 2 = ⟪f - g, W1p.value (e : W1p volume M.domainOpens 2)⟫_ℝ -
      ⟪guh + σ, W1p.gradient (e : W1p volume M.domainOpens 2)⟫_ℝ := by
    rw [inner_sub_left, inner_add_left, hdiv, ← hu.inner_gradient_eq, hgrad,
      ← real_inner_self_eq_norm_sq, inner_sub_left gu guh]
    ring
  rw [← hsq, hgrad, sq] at h
  have hsubsq (i : Fin M.numCells) : ∫ x in (M.cell i).closedInterior, (f - g) x ^ 2 =
      ∫ x in (M.cell i).closedInterior, (f x - g x) ^ 2 :=
    integral_congr_ae ((hsub i).fun_comp (· ^ 2))
  simp_rw [hsubsq] at h
  rcases (norm_nonneg (gu - guh)).eq_or_lt with h0 | h0
  · rw [← h0]
    exact Real.sqrt_nonneg _
  · exact le_of_mul_le_mul_right h h0

end SimplicialMesh

end TauCeti
