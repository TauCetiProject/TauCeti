/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Conformity
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Sobolev.W1p.ConnectedComponents
import TauCeti.MeasureTheory.Function.Lp.Integral.L2NormSq
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.BoundaryValues
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.InverseEstimate

/-!
# The Poisson stiffness matrix in mesh-dependent coordinates

For mesh size `h` in dimension `d`, the discrete inner product weights each nodal value by
`h ^ d`. The matrix representing the Dirichlet energy in this inner product is the Gram matrix
of the gradients of the nodal functions divided by `h ^ d`. An embedding of indices into the
global nodes chooses the free degrees of freedom. Taking just the interior nodes imposes
homogeneous Dirichlet boundary conditions.

For linear elements the squared continuous `L²` norm is bounded by the discrete squared norm
times the volume of the unit ball. The global inverse estimate then bounds the spectral norm
of the stiffness matrix by `C h⁻²`, uniformly on shape-regular quasi-uniform families. This
gives a choice of damping for Richardson smoothing independent of the number of nodes.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Definition 6.2.1 and Lemmas 6.2.7–6.2.8, pp. 157–158.
-/

public section

noncomputable section

open MeasureTheory Set Metric Matrix
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator

namespace TauCeti.SimplicialMesh

variable {d k : ℕ} (M : SimplicialMesh d)

/-- The absolute value of a piecewise affine function at a point of a closed cell is bounded
by its absolute value at some vertex of the cell. -/
theorem exists_abs_le_abs_vertex (v : M.lagrangeSpace 1) {i : Fin M.numCells}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (M.cell i).closedInterior) :
    ∃ a, |v.val x| ≤ |v.val ((M.cell i).points a)| := by
  obtain ⟨A, hA⟩ := mem_polynomialsDegLE_one_iff.1 (M.cellPolynomial 1 i v).property
  have h := M.eqOn_cellPolynomial 1 v i
  rw [← hA] at h
  have hc := (convexOn_norm (convex_univ : Convex ℝ (univ : Set ℝ))).comp_affineMap A
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hc.exists_ge_of_mem_convexHull
    (t := range (M.cell i).points) (by simp)
    (by rw [Affine.Simplex.convexHull_eq_closedInterior]; exact hx)
  refine ⟨a, ?_⟩
  rw [h hx, h ((M.cell i).point_mem_closedInterior a)]
  simpa only [Function.comp_apply, Real.norm_eq_abs] using ha

/-- The continuous squared `L²` norm of a piecewise affine function is controlled by the
mesh-weighted nodal sum. No shape or size comparison between different cells is needed. -/
theorem norm_value_lagrangeEquivW1p_one_sq_le [Fintype (M.globalNodes 1)]
    (v : M.lagrangeSpace 1) :
    ‖W1p.value (M.lagrangeEquivW1p 1 2 v).val‖ ^ 2 ≤
      M.meshSize ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        ∑ a : M.globalNodes 1, v.val a ^ 2 := by
  -- Every point lies within one mesh diameter of a vertex that bounds its value.
  let f (a : M.globalNodes 1) := (closedBall a.val M.meshSize).indicator
    (fun _ ↦ v.val a ^ 2)
  have hf (a : M.globalNodes 1) : Integrable (f a) volume :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const measure_closedBall_lt_top.ne)
  have hle (x) (hx : x ∈ M.domain) : v.val x ^ 2 ≤ ∑ a, f a x := by
    obtain ⟨i, hi⟩ := M.mem_domain.mp hx
    obtain ⟨j, hj⟩ := M.exists_abs_le_abs_vertex v hi
    have hn := M.range_node_subset_globalNodes 1 i
    rw [Affine.Simplex.range_node_one] at hn
    let a : M.globalNodes 1 := ⟨_, hn (mem_range_self j)⟩
    have hd : x ∈ closedBall a.val M.meshSize := by
      exact (dist_le_diam_of_mem (M.cell i).isCompact_closedInterior.isBounded hi
        ((M.cell i).point_mem_closedInterior j)).trans (M.diam_le_meshSize i)
    refine le_trans ?_ (Finset.single_le_sum (f := fun b ↦ f b x)
      (fun b _ ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) _) (Finset.mem_univ a))
    simp only [f, indicator_of_mem hd]
    exact sq_le_sq.mpr hj
  rw [L2.norm_sq_eq_integral_sq_of_ae_eq (M.value_lagrangeEquivW1p_ae v)]
  have hi := integrable_finsetSum Finset.univ (fun a _ ↦ hf a)
  calc
    _ ≤ ∫ x in M.domainOpens, ∑ a, f a x :=
      integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hi.integrableOn
        ((ae_restrict_iff' M.domainOpens.isOpen.measurableSet).2
          (ae_of_all _ fun x hx ↦ hle x (M.domainOpens_subset_domain hx)))
    _ ≤ ∫ x, ∑ a, f a x := setIntegral_le_integral hi (ae_of_all _ fun x ↦
      Finset.sum_nonneg fun a _ ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)
    _ = _ := by
      rw [integral_finsetSum _ (fun a _ ↦ hf a), Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [integral_indicator measurableSet_closedBall, setIntegral_const,
          Measure.addHaar_real_closedBall volume _ M.meshSize_nonneg,
          finrank_euclideanSpace_fin, smul_eq_mul]

variable {ι : Type*} (hk : 0 < k) (e : ι ↪ M.globalNodes k)

/-- Interpolate the coefficients at the selected nodes, setting all other nodal values to zero,
and take the Sobolev representative of the resulting Lagrange function. -/
def lagrangeNodalLift : (ι → ℝ) →ₗ[ℝ] M.lagrangeSubmoduleW1p k M.domainOpens 2 :=
  (M.lagrangeEquivW1p k 2).toLinearMap ∘ₗ (M.lagrangeNodesEquiv k hk).symm.toLinearMap ∘ₗ
    Function.ExtendByZero.linearMap ℝ ℝ e

theorem lagrangeNodalLift_apply (x : ι → ℝ) :
    M.lagrangeNodalLift hk e x =
      M.lagrangeEquivW1p k 2 ((M.lagrangeNodesEquiv k hk).symm (Function.extend e x 0)) := (rfl)

/-- Nodal coefficients are recovered by evaluation of the continuous representative. -/
@[simp]
theorem lagrangeEquivW1p_symm_lagrangeNodalLift (x : ι → ℝ) (a : M.globalNodes k) :
    ((M.lagrangeEquivW1p k 2).symm (M.lagrangeNodalLift hk e x)).val a =
      Function.extend e x 0 a := by
  rw [lagrangeNodalLift_apply, LinearEquiv.symm_apply_apply, lagrangeNodesEquiv_symm_apply]

/-- The nodal lift has zero trace exactly when every free boundary node carries zero data. -/
@[simp]
theorem lagrangeNodalLift_mem_w1p0Submodule_iff (x : ι → ℝ) :
    (M.lagrangeNodalLift hk e x).val ∈ w1p0Submodule volume M.domainOpens 2 ↔
      ∀ i, (e i).val ∈ frontier M.domain → x i = 0 := by
  rw [lagrangeNodalLift_apply, M.coe_lagrangeEquivW1p_mem_w1p0Submodule_iff
    (p := 2) ENNReal.ofNat_ne_top, M.eqOn_frontier_iff_eqOn_globalNodes hk
    (Submodule.coe_mem _) (M.lagrangeSpace k).zero_mem]
  constructor
  · intro h i hi
    have ha := h (x := (e i).val) ⟨(e i).property, hi⟩
    rwa [lagrangeNodesEquiv_symm_apply, e.injective.extend_apply, Pi.zero_apply] at ha
  · rintro h a ⟨ha, ha'⟩
    refine (M.lagrangeNodesEquiv_symm_apply k hk _ ⟨a, ha⟩).trans ?_
    by_cases hn : ∃ i, e i = ⟨a, ha⟩
    · obtain ⟨i, hi⟩ := hn
      rw [← hi, e.injective.extend_apply]
      exact h i (by rw [hi]; exact ha')
    · exact Function.extend_apply' _ _ _ hn

variable [DecidableEq ι]

/-- The Poisson stiffness matrix in the mesh inner product with weight `h ^ d` at each free
node. The columns of the gradient map correspond to unit nodal data. -/
def lagrangeStiffness : Matrix ι ι ℝ :=
  (M.meshSize ^ d)⁻¹ • Matrix.gram ℝ
    (fun i ↦ W1p.gradient (M.lagrangeNodalLift hk e (Pi.single i 1)).val)

theorem lagrangeStiffness_def :
    M.lagrangeStiffness hk e = (M.meshSize ^ d)⁻¹ • Matrix.gram ℝ
      (fun i ↦ W1p.gradient (M.lagrangeNodalLift hk e (Pi.single i 1)).val) := (rfl)

/-- The matrix is positive semidefinite even if boundary nodes are free. -/
theorem lagrangeStiffness_posSemidef : (M.lagrangeStiffness hk e).PosSemidef := by
  rw [lagrangeStiffness_def]
  exact (posSemidef_gram ℝ _).smul (inv_nonneg.mpr (pow_nonneg M.meshSize_nonneg _))

variable [Fintype ι] in
/-- The stiffness pairing of nodal data is the Dirichlet form divided by the mesh weight. -/
theorem dotProduct_lagrangeStiffness_mulVec (x y : ι → ℝ) :
    x ⬝ᵥ M.lagrangeStiffness hk e *ᵥ y = (M.meshSize ^ d)⁻¹ *
      ⟪W1p.gradient (M.lagrangeNodalLift hk e x).val,
        W1p.gradient (M.lagrangeNodalLift hk e y).val⟫_ℝ := by
  have hsum (z : ι → ℝ) : ∑ i, z i • W1p.gradient (M.lagrangeNodalLift hk e (Pi.single i 1)).val =
      W1p.gradient (M.lagrangeNodalLift hk e z).val := by
    have hz : ∑ i, z i • (Pi.single i 1 : ι → ℝ) = z := by
      simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using (Pi.basisFun ℝ ι).sum_repr z
    simp only [← map_smul, ← Submodule.coe_smul_of_tower, ← map_sum, ← Submodule.coe_sum, hz]
  rw [lagrangeStiffness_def, smul_mulVec, dotProduct_smul, smul_eq_mul]
  simpa only [star_trivial, hsum] using
    congrArg ((M.meshSize ^ d)⁻¹ * ·) (star_dotProduct_gram_mulVec
      (fun i ↦ W1p.gradient (M.lagrangeNodalLift hk e (Pi.single i 1)).val) x y)

/-- With only interior nodes free, every nonzero coefficient vector has positive energy. -/
theorem lagrangeStiffness_posDef [NeZero d] (he : ∀ i, (e i).val ∉ frontier M.domain) :
    (M.lagrangeStiffness hk e).PosDef := by
  let := Fintype.ofFinite (M.globalNodes k)
  let := Fintype.ofInjective e e.injective
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨(M.lagrangeStiffness_posSemidef hk e).isHermitian, fun x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hh : 0 < M.meshSize := by
    obtain ⟨j, -, -⟩ := (M.mem_globalNodes k).mp (e i).property
    exact (M.cell j).cellDiam_pos.trans_le (by
      rw [Affine.Simplex.cellDiam_def]
      exact M.diam_le_meshSize j)
  rw [star_trivial, dotProduct_lagrangeStiffness_mulVec, real_inner_self_eq_norm_sq]
  refine mul_pos (by positivity) (pow_pos (norm_pos_iff.mpr ?_) _)
  intro hg
  have hu := (M.lagrangeNodalLift_mem_w1p0Submodule_iff hk e x).2 fun i hi ↦ (he i hi).elim
  have hz := W1p0.eq_zero_of_gradient_eq_zero (p := 2) ENNReal.ofNat_ne_top
    (u := ⟨_, hu⟩) hg
  have hz' := congrArg Subtype.val hz
  have hx0 : M.lagrangeNodalLift hk e x = 0 := Subtype.ext hz'
  have hi' := M.lagrangeEquivW1p_symm_lagrangeNodalLift hk e x (e i)
  rw [hx0, LinearEquiv.map_zero, e.injective.extend_apply] at hi'
  exact hi hi'.symm

/-- **Spectral bound for the Poisson stiffness matrices** (Brenner and Scott, Lemma 6.2.8).
For piecewise linear elements on any shape-regular, quasi-uniform family, the largest eigenvalue
is at most `C h⁻²`. The spectral norm formulation includes levels without free nodes. -/
theorem exists_norm_lagrangeStiffness_le [NeZero d] (σ τ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ → SimplicialMesh d, IsShapeRegular T σ → IsQuasiUniform T τ →
      ∀ n, ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι ↪ (T n).globalNodes 1),
        ‖(T n).lagrangeStiffness one_pos e‖ ≤ C * ((T n).meshSize⁻¹) ^ 2 := by
  obtain ⟨B, -, hInv⟩ := exists_global_inverse_estimate (d := d) (p := 2) σ τ 1
  let V := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨B ^ 2 * V, mul_nonneg (sq_nonneg _) hV, fun T hσ hτ n ι _ _ e ↦ ?_⟩
  let N := T n
  have hh := N.meshSize_nonneg
  have hA := N.lagrangeStiffness_posSemidef one_pos e
  have hc : 0 ≤ B ^ 2 * V * (N.meshSize⁻¹) ^ 2 := by positivity
  apply (hA.l2_opNorm_le_iff hc).2
  refine Matrix.posSemidef_iff_dotProduct_mulVec.2
    ⟨((Matrix.PosSemidef.one.smul hc).isHermitian.sub hA.isHermitian), fun x ↦ ?_⟩
  simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul, sub_nonneg, dotProduct_lagrangeStiffness_mulVec,
    real_inner_self_eq_norm_sq]
  let u := N.lagrangeNodalLift one_pos e x
  -- Extension by zero preserves the sum of squares of the coefficients.
  have hmass : ‖W1p.value u.val‖ ^ 2 ≤ N.meshSize ^ d * V * (x ⬝ᵥ x) := by
    let := Fintype.ofFinite (N.globalNodes 1)
    have h := N.norm_value_lagrangeEquivW1p_one_sq_le
      ((N.lagrangeNodesEquiv 1 one_pos).symm (Function.extend e x 0))
    have hdot : Function.extend e x 0 ⬝ᵥ Function.extend e x 0 = x ⬝ᵥ x := by
      rw [extend_zero_dotProduct e.injective, Function.extend_comp e.injective]
    rw [← hdot]
    simpa only [u, lagrangeNodalLift_apply, lagrangeNodesEquiv_symm_apply, dotProduct, sq] using h
  have hg := hInv T hσ hτ n u.val u.property
  calc
    _ ≤ (N.meshSize ^ d)⁻¹ * (B * N.meshSize⁻¹ * ‖W1p.value u.val‖) ^ 2 := by gcongr
    _ ≤ (N.meshSize ^ d)⁻¹ * ((B * N.meshSize⁻¹) ^ 2 * (N.meshSize ^ d * V * (x ⬝ᵥ x))) := by
      rw [mul_pow]
      gcongr
    _ ≤ _ := by
      by_cases hz : N.meshSize = 0
      · simp [hz]
      · field_simp
        exact le_of_eq (by ring)

end TauCeti.SimplicialMesh
