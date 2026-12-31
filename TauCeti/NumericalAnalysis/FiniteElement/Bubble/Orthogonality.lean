/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Bubble.Space
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Energy orthogonality of cell bubbles

A cell bubble has zero trace on each cell separately. Its gradient therefore has zero
mean on each cell and is orthogonal to the gradients of continuous piecewise affine
functions. The resulting energy decomposition of a MINI velocity component lets one
discard its bubble part without increasing the gradient norm, as needed when transferring
pressure tests to the Taylor–Hood space. The divergence pairing of the discarded
bubbles with a piecewise affine pressure is bounded in terms of the bubble energy
and the mesh-weighted pressure gradient.

The MINI space is that of D. N. Arnold, F. Brezzi and M. Fortin, *A stable finite element
for the Stokes equations*, Calcolo 21 (1984), 337–344.
-/

public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace TauCeti.SimplicialMesh

variable {d : ℕ} [NeZero d] (M : SimplicialMesh d) {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "H" => W1p volume M.domainOpens 2
local notation "V" => W1p0 volume M.domainOpens 2

/-- A Sobolev function represented by a cell bubble restricts to a zero-boundary function
on every cell for finite exponents. -/
theorem restrictL_mem_w1p0Submodule_of_mem_bubbleSpace (hp : p ≠ ∞)
    {u : W1p volume M.domainOpens p} {f : E → ℝ} (hf : f ∈ M.bubbleSpace)
    (hu : W1p.value u =ᵐ[volume.restrict M.domainOpens] f) (i : Fin M.numCells) :
    W1p.restrictL (M.cellOpen_le_domainOpens i) u ∈
      w1p0Submodule volume (M.cell i).cellOpen p := by
  obtain ⟨hL, hzero⟩ := M.mem_bubbleSpace_iff.mp hf
  obtain ⟨_, hLip⟩ := M.exists_lipschitzOnWith_of_mem_lagrangeSpace hL
  have hcl := (M.cell i).closure_cellOpen ((M.cell i).cellOpen_nonempty
    (M.affineSpan_cell_eq_top i))
  have hle := M.cellOpen_le_domainOpens i
  refine W1p.mem_w1p0Submodule_of_continuousOn_closure hp
    ((M.cell i).isCompact_closedInterior.isBounded.subset (M.cell i).cellOpen_subset_closedInterior)
    (g := f) ?_ (fun x hx ↦ ?_) ((W1p.value_restrictL_ae hle u).trans
      (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hle) hu))
  · rw [hcl]
    exact (hLip i).continuousOn
  · rw [(M.cell i).cellOpen.isOpen.frontier_eq, hcl,
      (M.cell i).coe_cellOpen_eq_interior (M.affineSpan_cell_eq_top i),
      (M.cell i).closedInterior_sdiff_interior] at hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact hzero i j hj

/-- Every directional derivative of a cell bubble integrates to zero on each cell. -/
theorem setIntegral_inner_gradient_eq_zero_of_mem_bubbleSpace
    {u : W1p volume M.domainOpens p} {f : E → ℝ} (hf : f ∈ M.bubbleSpace)
    (hu : W1p.value u =ᵐ[volume.restrict M.domainOpens] f) (i : Fin M.numCells) (e : E) :
    ∫ x in (M.cell i).closedInterior, ⟪W1p.gradient u x, e⟫ = 0 := by
  let v := W1p.ofExponentLE (Fact.out : 1 ≤ p) u
  have hv : W1p.value v =ᵐ[volume.restrict M.domainOpens] f := by
    rwa [W1p.coeFn_value_ofExponentLE]
  have h0 := M.restrictL_mem_w1p0Submodule_of_mem_bubbleSpace (by simp) hf hv i
  have hb := (M.cell i).isCompact_closedInterior.isBounded.subset
    (M.cell i).cellOpen_subset_closedInterior
  rw [(M.cell i).convex_closedInterior.restrict_eq_restrict_interior volume,
    ← Affine.Simplex.coe_cellOpen]
  refine Eq.trans (integral_congr_ae ?_) (W1p0.setIntegral_inner_gradient_eq_zero hb ⟨_, h0⟩ e)
  filter_upwards [W1p.gradient_restrictL_ae (M.cellOpen_le_domainOpens i) v] with x hx
  rw [hx, W1p.coeFn_gradient_ofExponentLE]

/-- The weak gradients of a cell bubble and a piecewise affine function are orthogonal
in the mesh domain. -/
theorem inner_gradient_eq_zero_of_mem_bubbleSpace {b a : H} {f : E → ℝ}
    (hf : f ∈ M.bubbleSpace) (hb : W1p.value b =ᵐ[volume.restrict M.domainOpens] f)
    (ha : a ∈ M.lagrangeSubmoduleW1p 1 M.domainOpens 2) :
    ⟪W1p.gradient b, W1p.gradient a⟫ = 0 := by
  obtain ⟨A, hA, haA⟩ := M.mem_lagrangeSubmoduleW1p_iff.mp ha
  rw [L2.inner_def, M.setIntegral_domainOpens_eq_sum
    (L2.integrable_inner (𝕜 := ℝ) (W1p.gradient b) (W1p.gradient a))]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  obtain ⟨g, hg, -⟩ := M.exists_gradient_ae_eq_const_of_mem_lagrangeSpace_one hA haA i
  refine Eq.trans (integral_congr_ae ?_)
    (M.setIntegral_inner_gradient_eq_zero_of_mem_bubbleSpace hf hb i g)
  filter_upwards [hg] with x hx
  rw [hx]

/-- A MINI velocity component splits as a cell bubble and a Dirichlet piecewise affine
function, with additive Dirichlet energies. -/
theorem exists_add_of_mem_miniSubmoduleW1p0 {u : V}
    (hu : u ∈ M.miniSubmoduleW1p0 M.domainOpens 2) :
    ∃ b a : V, (∃ f ∈ M.bubbleSpace, W1p.value (b : H) =ᵐ[volume.restrict M.domainOpens] f) ∧
      a ∈ M.lagrangeSubmoduleW1p0 1 M.domainOpens 2 ∧ u = b + a ∧
      ‖W1p.gradient (u : H)‖ ^ 2 =
        ‖W1p.gradient (b : H)‖ ^ 2 + ‖W1p.gradient (a : H)‖ ^ 2 := by
  obtain ⟨_, h, hval⟩ := M.mem_miniSubmoduleW1p0_iff.mp hu
  obtain ⟨A, hA, f, hf, rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨b, hb, -⟩ := M.exists_W1p0_of_mem_bubbleSpace (p := 2) (by simp) hf
  have ha : (↑(u - b) : H) ∈ M.lagrangeSubmoduleW1p 1 M.domainOpens 2 := by
    refine M.mem_lagrangeSubmoduleW1p_iff.mpr ⟨A, hA, ?_⟩
    rw [Submodule.coe_sub]
    exact (W1p.value_sub_ae _ _).trans ((hval.sub hb).trans (add_sub_cancel_right A f).eventuallyEq)
  have he : u = b + (u - b) := (add_sub_cancel _ _).symm
  refine ⟨b, u - b, ⟨f, hf, hb⟩, M.mem_lagrangeSubmoduleW1p0_iff.mpr ha, he, ?_⟩
  conv_lhs => rw [he, Submodule.coe_add, map_add]
  simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_real
    (M.inner_gradient_eq_zero_of_mem_bubbleSpace hf hb ha)

-- Subtract a single pressure value on each cell. The constant pairs to zero with
-- the derivative, and the remaining increment is controlled by the diameter.
private theorem mul_setIntegral_gradient_mul_value_le {b q : H} {f : E → ℝ}
    (hf : f ∈ M.bubbleSpace) (hb : W1p.value b =ᵐ[volume.restrict M.domainOpens] f)
    (hq : q ∈ M.lagrangeSubmoduleW1p 1 M.domainOpens 2) (j : Fin d) (t : ℝ) :
    2 * t * (∫ x in M.domainOpens, W1p.gradient b x j * W1p.value q x) ≤
      t ^ 2 * ‖W1p.gradient b‖ ^ 2 + (∑ i, (M.cell i).cellDiam ^ 2 *
        ∫ x in (M.cell i).closedInterior, ‖W1p.gradient q x‖ ^ 2) := by
  obtain ⟨Q, hQ, hqQ⟩ := M.mem_lagrangeSubmoduleW1p_iff.mp hq
  have hm : MemLp (fun x ↦ W1p.gradient b x j) 2 (volume.restrict M.domainOpens) := by
    simpa only [EuclideanSpace.inner_basisFun_real] using
      (Lp.memLp (W1p.gradient b)).inner_const (𝕜 := ℝ) (EuclideanSpace.basisFun _ ℝ j)
  have hp : Integrable (fun x ↦ W1p.gradient b x j * W1p.value q x)
      (volume.restrict M.domainOpens) := hm.integrable_mul (Lp.memLp (W1p.value q))
  have hi (w : H) := (Lp.memLp (W1p.gradient w)).integrable_norm_pow two_ne_zero
  rw [← Lp.integral_norm_sq_eq_norm_sq, M.setIntegral_domainOpens_eq_sum (hi b),
    M.setIntegral_domainOpens_eq_sum hp, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  obtain ⟨g, hg, hinc⟩ := M.exists_gradient_ae_eq_const_of_mem_lagrangeSpace_one hQ hqQ i
  obtain ⟨y, hy⟩ := (M.cell i).nonempty_closedInterior
  have hz : (∫ x in (M.cell i).closedInterior, W1p.gradient b x j) = 0 := by
    simpa only [EuclideanSpace.inner_basisFun_real] using
      M.setIntegral_inner_gradient_eq_zero_of_mem_bubbleSpace hf hb i
        (EuclideanSpace.basisFun _ ℝ j)
  have hle := M.restrict_closedInterior_le i
  have hcst := ((hm.integrable (by norm_num)).mono_measure hle).mul_const (Q y)
  have ha := ((hi b).mono_measure hle).const_mul (t ^ 2)
  have hc := ((hi q).mono_measure hle).const_mul ((M.cell i).cellDiam ^ 2)
  have he := integral_sub (hp.mono_measure hle) hcst
  rw [integral_mul_const, hz, zero_mul, sub_zero] at he
  rw [← he, ← integral_const_mul, ← integral_const_mul (t ^ 2), ← integral_const_mul,
    ← integral_add ha hc]
  apply integral_mono_ae (((hp.mono_measure hle).sub hcst).const_mul _) (ha.add hc)
  filter_upwards [hg, ae_mono hle hqQ, ae_restrict_mem
    (M.cell i).isClosed_closedInterior.measurableSet] with x hx hxQ hxK
  simp only [Pi.sub_apply, Pi.add_apply, hx, hxQ, ← mul_sub, hinc x hxK y hy]
  rw [← mul_assoc, mul_assoc 2]
  refine (two_mul_le_add_sq _ _).trans (add_le_add ?_ ?_)
  · rw [mul_pow, ← sq_abs (W1p.gradient b x j), ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (PiLp.norm_apply_le (W1p.gradient b x) j) 2) (sq_nonneg _)
  · rw [← sq_abs, ← mul_pow, mul_comm (M.cell i).cellDiam]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (by
        rw [← dist_eq_norm]
        exact (M.cell i).dist_le_cellDiam hxK hy) (norm_nonneg _))) 2

/-- The divergence pairing of a bubble velocity with a piecewise affine pressure is
controlled by the velocity energy and the mesh-weighted pressure gradient. The real
parameter `t` allows either sign and arbitrary relative weight in Young's inequality. -/
theorem mul_setIntegral_div_mul_value_le_of_mem_bubbleSpace {b : Fin d → H} {q : H}
    (hb : ∀ j, ∃ f ∈ M.bubbleSpace, W1p.value (b j) =ᵐ[volume.restrict M.domainOpens] f)
    (hq : q ∈ M.lagrangeSubmoduleW1p 1 M.domainOpens 2) (t : ℝ) :
    2 * t * (∫ x in M.domainOpens, (∑ j, W1p.gradient (b j) x j) * W1p.value q x) ≤
      t ^ 2 * ∑ j, ‖W1p.gradient (b j)‖ ^ 2 + d * (∑ i, (M.cell i).cellDiam ^ 2 *
        ∫ x in (M.cell i).closedInterior, ‖W1p.gradient q x‖ ^ 2) := by
  have hi (j : Fin d) : Integrable (fun x ↦ W1p.gradient (b j) x j * W1p.value q x)
      (volume.restrict M.domainOpens) := by
    simpa only [EuclideanSpace.inner_basisFun_real] using
      W1p.integrable_inner_gradient_mul_value (b j) q (EuclideanSpace.basisFun _ ℝ j)
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ fun j _ ↦ hi j, Finset.mul_sum, Finset.mul_sum]
  choose _ hf hb' using hb
  have h (j : Fin d) := M.mul_setIntegral_gradient_mul_value_le (hf j) (hb' j) hq j t
  simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ h j

end TauCeti.SimplicialMesh
