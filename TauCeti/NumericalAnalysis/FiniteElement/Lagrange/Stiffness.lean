/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Conformity
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Sobolev.W1p.ConnectedComponents
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.BoundaryValues
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.InverseEstimate

/-!
# The Poisson stiffness matrix in mesh-dependent coordinates

For mesh size `h` in dimension `d`, the discrete inner product weights each nodal value by
`h ^ d`. The matrix representing the Dirichlet energy in this inner product is the Gram matrix
of the gradients of the nodal functions divided by `h ^ d`. An embedding of indices into the
global nodes chooses the free degrees of freedom. Taking just the interior nodes imposes
homogeneous Dirichlet boundary conditions.

At fixed positive degree the squared continuous `L²` norm is bounded by a constant times the
discrete squared norm. For linear elements the volume of the unit ball suffices. The global
inverse estimate then bounds the spectral norm of the stiffness matrix by `C h⁻²`. This permits
a Richardson step proportional to `h²` on each level, with a uniform proportionality constant
for fixed dimension, degree, shape regularity and quasi-uniformity bounds.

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

variable {ι : Type*} (hk : 0 < k) (e : ι ↪ M.globalNodes k)

/-- The Poisson stiffness matrix in the mesh inner product with weight `h ^ d` at each free
node. The columns of the gradient map correspond to unit nodal data. -/
def lagrangeStiffness : Matrix ι ι ℝ :=
  (M.meshSize ^ d)⁻¹ • Matrix.gram ℝ
    (fun i ↦
      W1p.gradient (M.lagrangeNodalLift 2 hk e (indicator {i} (fun _ ↦ 1))).val)

theorem lagrangeStiffness_def :
    M.lagrangeStiffness hk e = (M.meshSize ^ d)⁻¹ • Matrix.gram ℝ
      (fun i ↦
        W1p.gradient (M.lagrangeNodalLift 2 hk e (indicator {i} (fun _ ↦ 1))).val) := (rfl)

/-- Each entry is the scaled inner product of two nodal gradients. -/
@[simp]
theorem lagrangeStiffness_apply (i j : ι) :
    M.lagrangeStiffness hk e i j = (M.meshSize ^ d)⁻¹ *
      ⟪W1p.gradient (M.lagrangeNodalLift 2 hk e (indicator {i} (fun _ ↦ 1))).val,
        W1p.gradient (M.lagrangeNodalLift 2 hk e (indicator {j} (fun _ ↦ 1))).val⟫_ℝ := by
  rw [lagrangeStiffness_def, Matrix.smul_apply, smul_eq_mul, gram_apply]

/-- The matrix is positive semidefinite even if boundary nodes are free. -/
theorem lagrangeStiffness_posSemidef : (M.lagrangeStiffness hk e).PosSemidef := by
  rw [lagrangeStiffness_def]
  exact (posSemidef_gram ℝ _).smul (inv_nonneg.mpr (pow_nonneg M.meshSize_nonneg _))

variable [Fintype ι] in
/-- The stiffness pairing of nodal data is the Dirichlet form divided by the mesh weight. -/
theorem dotProduct_lagrangeStiffness_mulVec (x y : ι → ℝ) :
    x ⬝ᵥ M.lagrangeStiffness hk e *ᵥ y = (M.meshSize ^ d)⁻¹ *
      ⟪W1p.gradient (M.lagrangeNodalLift 2 hk e x).val,
        W1p.gradient (M.lagrangeNodalLift 2 hk e y).val⟫_ℝ := by
  classical
  let G := W1p.gradient.toLinearMap ∘ₗ (M.lagrangeSubmoduleW1p k M.domainOpens 2).subtype ∘ₗ
    M.lagrangeNodalLift 2 hk e
  have hsum (z : ι → ℝ) : ∑ i, z i • G (indicator {i} (fun _ ↦ 1)) = G z := by
    simpa only [Module.Basis.constr_apply_fintype, Pi.basisFun_equivFun, LinearEquiv.refl_apply,
      Pi.basisFun_apply, indicator_singleton] using
      LinearMap.congr_fun ((Pi.basisFun ℝ ι).constr_self ℝ G) z
  rw [lagrangeStiffness_def, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have h := star_dotProduct_gram_mulVec (fun i ↦ G (indicator {i} (fun _ ↦ 1))) x y
  rw [star_trivial, hsum, hsum] at h
  simpa only [G, LinearMap.comp_apply, Submodule.subtype_apply, ContinuousLinearMap.coe_coe] using
    congrArg ((M.meshSize ^ d)⁻¹ * ·) h

/-- In positive dimension, if only interior nodes are free, every nonzero coefficient vector
has positive energy. -/
theorem lagrangeStiffness_posDef [NeZero d] (he : ∀ i, (e i).val ∉ frontier M.domain) :
    (M.lagrangeStiffness hk e).PosDef := by
  classical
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
  have hu := (M.lagrangeNodalLift_mem_w1p0Submodule_iff (p := 2) ENNReal.ofNat_ne_top hk e x).2
    fun i hi ↦ (he i hi).elim
  have hz := W1p0.eq_zero_of_gradient_eq_zero (p := 2) ENNReal.ofNat_ne_top
    (u := ⟨_, hu⟩) hg
  have hx0 : M.lagrangeNodalLift 2 hk e x = 0 := by
    apply Submodule.coe_eq_zero.mp
    simpa only [Submodule.coe_zero] using congrArg Subtype.val hz
  have hi' := M.lagrangeEquivW1p_symm_lagrangeNodalLift_apply 2 hk e x (e i)
  rw [hx0, LinearEquiv.map_zero, Submodule.coe_zero, Pi.zero_apply, e.injective.extend_apply] at hi'
  exact hi hi'.symm

/-- **Spectral bound for the Poisson stiffness matrices** (Brenner and Scott, Lemma 6.2.8).
At fixed positive degree on a shape-regular, quasi-uniform family, the Euclidean operator norm
is at most `C h⁻²` for any selection of free nodes. When at least one node is free, this norm
is the largest eigenvalue. -/
theorem exists_l2_opNorm_lagrangeStiffness_le [NeZero d] (σ τ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ → SimplicialMesh d, IsShapeRegular T σ → IsQuasiUniform T τ →
      ∀ n, ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι ↪ (T n).globalNodes k),
        ‖(T n).lagrangeStiffness hk e‖ ≤ C * ((T n).meshSize⁻¹) ^ 2 := by
  obtain ⟨B, -, hInv⟩ := exists_global_inverse_estimate (d := d) (p := 2) σ τ k
  let V := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
    (if k = 1 then 1 else Fintype.card (LatticeIndex d k) * (k : ℝ) ^ k) ^ 2
  have hV : 0 ≤ V := mul_nonneg measureReal_nonneg (sq_nonneg _)
  refine ⟨B ^ 2 * V, mul_nonneg (sq_nonneg _) hV, fun T hσ hτ n ι _ _ e ↦ ?_⟩
  let N := T n
  have hh := N.meshSize_nonneg
  have hA := N.lagrangeStiffness_posSemidef hk e
  have hc : 0 ≤ B ^ 2 * V * (N.meshSize⁻¹) ^ 2 := by positivity
  apply (hA.l2_opNorm_le_iff hc).2
  refine hA.isHermitian.isSymm.posSemidef_smul_one_sub fun x ↦ ?_
  rw [dotProduct_lagrangeStiffness_mulVec, real_inner_self_eq_norm_sq]
  let u := N.lagrangeNodalLift 2 hk e x
  -- Extension by zero preserves the sum of squares of the coefficients.
  have hmass : ‖W1p.value u.val‖ ^ 2 ≤ N.meshSize ^ d * V * (x ⬝ᵥ x) := by
    let := Fintype.ofFinite (N.globalNodes k)
    have h := N.norm_value_lagrangeEquivW1p_sq_le hk
      ((N.lagrangeNodesEquiv k hk).symm (Function.extend e x 0))
    have hdot : Function.extend e x 0 ⬝ᵥ Function.extend e x 0 = x ⬝ᵥ x := by
      rw [extend_zero_dotProduct e.injective, Function.extend_comp e.injective]
    rw [← hdot]
    simpa only [u, lagrangeNodalLift_apply, lagrangeNodesEquiv_symm_apply,
      finsum_eq_sum_of_fintype, dotProduct, sq, V] using h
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
