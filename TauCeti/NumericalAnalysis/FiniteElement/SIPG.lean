/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Neighbor
public import TauCeti.Analysis.MvPolynomial.PolynomialSpace
import TauCeti.Analysis.Calculus.Gradient

/-!
# Symmetric interior penalty on a simplicial mesh

The symmetric interior penalty Galerkin (SIPG) method imposes continuity and homogeneous
Dirichlet data weakly, by penalizing the jump of a broken polynomial across each facet.
`TauCeti.SimplicialMesh.sipgForm` combines the broken Dirichlet form, the flux terms and
the jump penalty. Facets carry Euclidean Hausdorff measure.

Each cell contributes its own outward derivative to the flux with weight one half on
interior facets. The sum equals the usual formula with averaged normal derivatives
(`TauCeti.SimplicialMesh.sipgFlux_eq_sum_avgNormalDeriv`). The cellwise formula allows a
direct estimate using the trace inequality on each cell separately.
For dimension at least two, `TauCeti.SimplicialMesh.sipgForm_coercive` gives an explicit
coercivity constant when the penalty exceeds the trace threshold. In dimension one a
facet is a point, so its diameter cannot be used as a length scale.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and
  Mixed PDEs*, Springer, 2021, (38.4), (38.7), (38.10) and Lemma 38.6, pp. 201–203.
-/

public section

noncomputable section

open MeasureTheory MvPolynomial
open scoped Gradient RealInnerProductSpace

namespace TauCeti.SimplicialMesh

variable {d : ℕ} (M : SimplicialMesh d)

/-- Polynomials of total degree at most `k` on each cell, with no matching conditions. -/
def brokenPoly (k : ℕ) : Submodule ℝ (Fin M.numCells → MvPolynomial (Fin d) ℝ) :=
  Submodule.pi Set.univ fun _ ↦ restrictTotalDegree (Fin d) ℝ k

theorem brokenPoly_def (k : ℕ) :
    M.brokenPoly k = Submodule.pi Set.univ fun _ ↦ restrictTotalDegree (Fin d) ℝ k := (rfl)

@[simp]
theorem mem_brokenPoly {k : ℕ} {v : Fin M.numCells → MvPolynomial (Fin d) ℝ} :
    v ∈ M.brokenPoly k ↔ ∀ i, v i ∈ restrictTotalDegree (Fin d) ℝ k := by
  simp only [brokenPoly_def, Submodule.mem_pi, Set.mem_univ, forall_true_left]

variable (u v : Fin M.numCells → MvPolynomial (Fin d) ℝ)

/-- Sum of the cellwise Dirichlet forms. -/
def brokenDirichletForm : ℝ :=
  ∑ i, ∫ x in (M.cell i).closedInterior,
    ⟪∇ (polynomialEvalₗ (Fin d) (u i)) x, ∇ (polynomialEvalₗ (Fin d) (v i)) x⟫

theorem brokenDirichletForm_def :
    M.brokenDirichletForm u v = ∑ i, ∫ x in (M.cell i).closedInterior,
      ⟪∇ (polynomialEvalₗ (Fin d) (u i)) x, ∇ (polynomialEvalₗ (Fin d) (v i)) x⟫ := (rfl)

theorem brokenDirichletForm_self :
    M.brokenDirichletForm v v = ∑ i, ∫ x in (M.cell i).closedInterior,
      ‖∇ (polynomialEvalₗ (Fin d) (v i)) x‖ ^ 2 := by
  simp only [brokenDirichletForm_def, real_inner_self_eq_norm_sq]

theorem brokenDirichletForm_self_nonneg : 0 ≤ M.brokenDirichletForm v v := by
  rw [brokenDirichletForm_self]
  exact Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

variable [NeZero d] (i : Fin M.numCells) (a : Fin (d + 1))

/-- A boundary facet is counted once, an interior facet twice with weight `1/2`. -/
def faceWeight : ℝ := if (M.neighbor i a).isSome then 1 / 2 else 1

theorem faceWeight_def :
    M.faceWeight i a = if (M.neighbor i a).isSome then 1 / 2 else 1 := (rfl)

theorem faceWeight_pos : 0 < M.faceWeight i a := by
  rw [faceWeight_def]
  split <;> norm_num

theorem faceWeight_le_one : M.faceWeight i a ≤ 1 := by
  rw [faceWeight_def]
  split <;> norm_num

/-- The jump with the orientation from cell `i`, taking zero as the exterior value. -/
def jumpPoly : MvPolynomial (Fin d) ℝ :=
  v i - (M.neighbor i a).elim 0 v

theorem jumpPoly_def : M.jumpPoly v i a = v i - (M.neighbor i a).elim 0 v := (rfl)

/-- Average of the two directional derivatives in the direction of the normal of cell `i`.
On the boundary this is just the outward derivative. -/
def avgNormalDeriv (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  M.faceWeight i a * (⟪∇ (polynomialEvalₗ (Fin d) (v i)) x, (M.cell i).facetNormal a⟫ +
    (M.neighbor i a).elim 0 fun j ↦
      ⟪∇ (polynomialEvalₗ (Fin d) (v j)) x, (M.cell i).facetNormal a⟫)

theorem avgNormalDeriv_apply (x : EuclideanSpace ℝ (Fin d)) :
    M.avgNormalDeriv v i a x =
      M.faceWeight i a * (⟪∇ (polynomialEvalₗ (Fin d) (v i)) x, (M.cell i).facetNormal a⟫ +
        (M.neighbor i a).elim 0 fun j ↦
          ⟪∇ (polynomialEvalₗ (Fin d) (v j)) x, (M.cell i).facetNormal a⟫) := (rfl)

/-- The consistency term pairing the normal derivative of `u` with the jump of `v`. -/
def sipgFlux : ℝ :=
  ∑ i, ∑ a, M.faceWeight i a * ∫ x in ((M.cell i).faceOpposite a).closedInterior,
    ⟪∇ (polynomialEvalₗ (Fin d) (u i)) x, (M.cell i).facetNormal a⟫ *
      polynomialEvalₗ (Fin d) (M.jumpPoly v i a) x ∂μHE[d - 1]

theorem sipgFlux_def :
    M.sipgFlux u v = ∑ i, ∑ a, M.faceWeight i a *
      ∫ x in ((M.cell i).faceOpposite a).closedInterior,
        ⟪∇ (polynomialEvalₗ (Fin d) (u i)) x, (M.cell i).facetNormal a⟫ *
          polynomialEvalₗ (Fin d) (M.jumpPoly v i a) x ∂μHE[d - 1] := (rfl)

/-- Jump penalty with reciprocal facet diameters and unit penalty parameter. -/
def sipgPenalty : ℝ :=
  ∑ i, ∑ a, M.faceWeight i a * ((M.cell i).faceOpposite a).cellDiam⁻¹ *
    ∫ x in ((M.cell i).faceOpposite a).closedInterior,
      polynomialEvalₗ (Fin d) (M.jumpPoly u i a) x *
        polynomialEvalₗ (Fin d) (M.jumpPoly v i a) x ∂μHE[d - 1]

theorem sipgPenalty_def :
    M.sipgPenalty u v = ∑ i, ∑ a, M.faceWeight i a * ((M.cell i).faceOpposite a).cellDiam⁻¹ *
      ∫ x in ((M.cell i).faceOpposite a).closedInterior,
        polynomialEvalₗ (Fin d) (M.jumpPoly u i a) x *
          polynomialEvalₗ (Fin d) (M.jumpPoly v i a) x ∂μHE[d - 1] := (rfl)

/-- The symmetric interior penalty form with penalty parameter `η`. -/
def sipgForm (η : ℝ) (u v : Fin M.numCells → MvPolynomial (Fin d) ℝ) : ℝ :=
  M.brokenDirichletForm u v - M.sipgFlux u v - M.sipgFlux v u + η * M.sipgPenalty u v

theorem sipgForm_def (η : ℝ) : M.sipgForm η u v =
    M.brokenDirichletForm u v - M.sipgFlux u v - M.sipgFlux v u + η * M.sipgPenalty u v := (rfl)

/-- Squared discrete energy, with both interior and boundary jumps. -/
def sipgNormSq : ℝ := M.brokenDirichletForm v v + M.sipgPenalty v v

theorem sipgNormSq_def :
    M.sipgNormSq v = M.brokenDirichletForm v v + M.sipgPenalty v v := (rfl)

/-- The normal derivative trace inequality for degree `k`, uniform over the mesh. -/
def HasGradTrace (k : ℕ) (c : ℝ) : Prop :=
  ∀ i a, ∀ p ∈ restrictTotalDegree (Fin d) ℝ k,
    ((M.cell i).faceOpposite a).cellDiam *
      (∫ x in ((M.cell i).faceOpposite a).closedInterior,
        ⟪∇ (polynomialEvalₗ (Fin d) p) x, (M.cell i).facetNormal a⟫ ^ 2 ∂μHE[d - 1]) ≤
      c ^ 2 * ∫ x in (M.cell i).closedInterior, ‖∇ (polynomialEvalₗ (Fin d) p) x‖ ^ 2

theorem hasGradTrace_iff {k : ℕ} {c : ℝ} : M.HasGradTrace k c ↔
    ∀ i a, ∀ p ∈ restrictTotalDegree (Fin d) ℝ k,
      ((M.cell i).faceOpposite a).cellDiam *
        (∫ x in ((M.cell i).faceOpposite a).closedInterior,
          ⟪∇ (polynomialEvalₗ (Fin d) p) x, (M.cell i).facetNormal a⟫ ^ 2 ∂μHE[d - 1]) ≤
        c ^ 2 * ∫ x in (M.cell i).closedInterior, ‖∇ (polynomialEvalₗ (Fin d) p) x‖ ^ 2 := Iff.rfl

/-! ### Assembly from the two orientations -/

/-- Summing the one-sided fluxes with facet weights is equivalent to using the average
normal derivative on every oriented facet. -/
theorem sipgFlux_eq_sum_avgNormalDeriv :
    M.sipgFlux u v = ∑ i, ∑ a, M.faceWeight i a *
      ∫ x in ((M.cell i).faceOpposite a).closedInterior,
        M.avgNormalDeriv u i a x * polynomialEvalₗ (Fin d) (M.jumpPoly v i a) x ∂μHE[d - 1] := by
  rw [sipgFlux_def, ← sub_eq_zero]
  simp only [← Finset.sum_sub_distrib]
  apply M.sum_eq_zero_of_neighbor
  · intro i a h
    simp [avgNormalDeriv_apply, faceWeight_def, h]
  · intro i a j b hi hj he hn
    have hgi := (u i).contDiff_polynomialEvalₗ.continuous_gradient one_ne_zero
    have hgj := (u j).contDiff_polynomialEvalₗ.continuous_gradient one_ne_zero
    have hvi := ((v i).contDiff_polynomialEvalₗ (n := 1)).continuous
    have hvj := ((v j).contDiff_polynomialEvalₗ (n := 1)).continuous
    simp only [avgNormalDeriv_apply, faceWeight_def, jumpPoly_def, hi, hj, he, hn,
      Option.elim_some, Option.isSome_some, ite_true, inner_neg_right, map_sub, Pi.sub_apply]
    rw [sub_add_sub_comm, ← mul_add, ← mul_add, sub_eq_zero]
    congr 1
    rw [← integral_add, ← integral_add]
    · apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x ↦ by ring
    all_goals
      refine ((M.cell j).faceOpposite b).integrableOn_closedInterior_euclideanHausdorffMeasure
        (Continuous.continuousOn ?_)
      apply Continuous.mul
      · fun_prop
      · first | exact hvi.sub hvj | exact hvj.sub hvi

section Bilinear

/-! ### Symmetry and bilinearity -/

variable (w : Fin M.numCells → MvPolynomial (Fin d) ℝ) (r η : ℝ)

@[simp]
theorem jumpPoly_add :
    M.jumpPoly (u + v) i a = M.jumpPoly u i a + M.jumpPoly v i a := by
  cases h : M.neighbor i a <;> simp [jumpPoly_def, h]
  abel

@[simp]
theorem jumpPoly_smul : M.jumpPoly (r • v) i a = r • M.jumpPoly v i a := by
  cases h : M.neighbor i a <;> simp [jumpPoly_def, h, smul_sub]

theorem sipgPenalty_self_nonneg : 0 ≤ M.sipgPenalty v v := by
  rw [sipgPenalty_def]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun a _ ↦ mul_nonneg
    (mul_nonneg (M.faceWeight_pos i a).le (inv_nonneg.mpr
      ((M.cell i).faceOpposite a).cellDiam_nonneg)) ?_
  exact integral_nonneg fun _ ↦ mul_self_nonneg _

theorem sipgNormSq_nonneg : 0 ≤ M.sipgNormSq v := by
  rw [sipgNormSq_def]
  exact add_nonneg (M.brokenDirichletForm_self_nonneg v) (M.sipgPenalty_self_nonneg v)

/-- The two flux terms make the method symmetric. -/
theorem sipgForm_comm : M.sipgForm η u v = M.sipgForm η v u := by
  have hD : M.brokenDirichletForm u v = M.brokenDirichletForm v u := by
    simp only [brokenDirichletForm_def, real_inner_comm (∇ (polynomialEvalₗ (Fin d) (u _)) _)]
  have hP : M.sipgPenalty u v = M.sipgPenalty v u := by
    simp only [sipgPenalty_def, mul_comm (polynomialEvalₗ (Fin d) (M.jumpPoly u _ _) _)]
  rw [sipgForm_def, sipgForm_def, hD, hP, sub_right_comm]

/-- Additivity of the SIPG form in its trial function. -/
@[simp] theorem sipgForm_add_left :
    M.sipgForm η (u + v) w = M.sipgForm η u w + M.sipgForm η v w := by
  have hd (p : MvPolynomial (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
      DifferentiableAt ℝ (polynomialEvalₗ (Fin d) p) x :=
    (p.contDiff_polynomialEvalₗ (n := 1)).differentiable one_ne_zero x
  have hc (p : MvPolynomial (Fin d) ℝ) :=
    (p.contDiff_polynomialEvalₗ (n := 1)).continuous
  have hg (p : MvPolynomial (Fin d) ℝ) :=
    p.contDiff_polynomialEvalₗ.continuous_gradient one_ne_zero
  have hD : M.brokenDirichletForm (u + v) w =
      M.brokenDirichletForm u w + M.brokenDirichletForm v w := by
    simp only [brokenDirichletForm_def, Pi.add_apply, map_add, gradient_add (hd _ _) (hd _ _),
      inner_add_left, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ integral_add ?_ ?_
    all_goals
      refine ContinuousOn.integrableOn_compact (M.cell i).isCompact_closedInterior
        (Continuous.continuousOn ?_)
      fun_prop
  rw [sipgForm_def, sipgForm_def, sipgForm_def, hD]
  simp only [sipgFlux_def, sipgPenalty_def, jumpPoly_add, Pi.add_apply, map_add,
    gradient_add (hd _ _) (hd _ _), inner_add_left, add_mul, mul_add]
  have hi (i : Fin M.numCells) (a : Fin (d + 1)) {f : EuclideanSpace ℝ (Fin d) → ℝ}
      (hf : Continuous f) :
      Integrable f (μHE[d - 1].restrict ((M.cell i).faceOpposite a).closedInterior) :=
    ((M.cell i).faceOpposite a).integrableOn_closedInterior_euclideanHausdorffMeasure
      hf.continuousOn
  simp (disch := apply hi <;> fun_prop) only [integral_add, mul_add, Finset.sum_add_distrib]
  ring

/-- Homogeneity of the SIPG form in its trial function. -/
@[simp] theorem sipgForm_smul_left : M.sipgForm η (r • u) v = r * M.sipgForm η u v := by
  simp only [sipgForm_def, brokenDirichletForm_def, sipgFlux_def, sipgPenalty_def,
    jumpPoly_smul, Pi.smul_apply, map_smul, gradient_const_smul, conj_trivial,
    real_inner_smul_left, smul_eq_mul, mul_assoc r, mul_left_comm _ r, integral_const_mul,
    ← Finset.mul_sum]
  ring

/-- Additivity of the SIPG form in its test function. -/
@[simp] theorem sipgForm_add_right :
    M.sipgForm η u (v + w) = M.sipgForm η u v + M.sipgForm η u w := by
  rw [sipgForm_comm, sipgForm_add_left, sipgForm_comm M v, sipgForm_comm M w]

/-- Homogeneity of the SIPG form in its test function. -/
@[simp] theorem sipgForm_smul_right : M.sipgForm η u (r • v) = r * M.sipgForm η u v := by
  rw [sipgForm_comm, sipgForm_smul_left, sipgForm_comm]

end Bilinear

/-! ### Flux estimate and coercivity -/

variable {v} {k : ℕ} {c t η : ℝ}

private theorem two_mul_facet_flux_le (hd : 2 ≤ d)
    (htr : M.HasGradTrace k c) (hv : v ∈ M.brokenPoly k) (ht : 0 < t) :
    2 * (M.faceWeight i a * ∫ x in ((M.cell i).faceOpposite a).closedInterior,
      ⟪∇ (polynomialEvalₗ (Fin d) (v i)) x, (M.cell i).facetNormal a⟫ *
        polynomialEvalₗ (Fin d) (M.jumpPoly v i a) x ∂μHE[d - 1]) ≤
    t⁻¹ * (c ^ 2 * ∫ x in (M.cell i).closedInterior, ‖∇ (polynomialEvalₗ (Fin d) (v i)) x‖ ^ 2) +
      t * (M.faceWeight i a * ((M.cell i).faceOpposite a).cellDiam⁻¹ *
        ∫ x in ((M.cell i).faceOpposite a).closedInterior,
          polynomialEvalₗ (Fin d) (M.jumpPoly v i a) x ^ 2 ∂μHE[d - 1]) := by
  let F := (M.cell i).faceOpposite a
  let f := fun x ↦ ⟪∇ (polynomialEvalₗ (Fin d) (v i)) x, (M.cell i).facetNormal a⟫
  let g := polynomialEvalₗ (Fin d) (M.jumpPoly v i a)
  have hf : Continuous f :=
    ((v i).contDiff_polynomialEvalₗ.continuous_gradient one_ne_zero).inner continuous_const
  have hg : Continuous g := (contDiff_polynomialEvalₗ (n := 1) _).continuous
  have hint {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Continuous φ) :
      Integrable φ (μHE[d - 1].restrict F.closedInterior) :=
    F.integrableOn_closedInterior_euclideanHausdorffMeasure hφ.continuousOn
  have : NeZero (d - 1) := ⟨by omega⟩
  -- Young’s inequality with scale h_F / t matches both the trace and jump weights.
  have hε := mul_pos F.cellDiam_pos (inv_pos.mpr ht)
  have hy := integral_mono (hint ((continuous_const.mul hf).mul hg))
    ((hint (continuous_const.mul (hf.pow 2))).add (hint (continuous_const.mul (hg.pow 2))))
    (fun x ↦ two_mul_le_add_mul_sq (a := f x) (b := g x) hε)
  rw [integral_add' (hint (continuous_const.mul (hf.pow 2)))
    (hint (continuous_const.mul (hg.pow 2)))] at hy
  simp only [Pi.mul_apply, Pi.pow_apply, mul_assoc (2 : ℝ), integral_const_mul,
    mul_inv_rev, inv_inv] at hy
  have htrace := (M.hasGradTrace_iff.mp htr) i a (v i) (M.mem_brokenPoly.mp hv i)
  have hw := M.faceWeight_pos i a
  have hle := mul_le_of_le_one_left (integral_nonneg (μ := μHE[d - 1].restrict F.closedInterior)
    (fun x ↦ sq_nonneg (f x))) (M.faceWeight_le_one i a)
  linarith only [mul_le_mul_of_nonneg_left hy hw.le,
    mul_le_mul_of_nonneg_left hle hε.le, mul_le_mul_of_nonneg_left htrace (inv_pos.mpr ht).le]

/-- The flux term is controlled by the broken gradient and the jump penalty for any
positive splitting parameter `t`. Each cell contributes `d + 1` trace estimates. -/
theorem two_mul_sipgFlux_le (hd : 2 ≤ d) (htr : M.HasGradTrace k c)
    (hv : v ∈ M.brokenPoly k) (ht : 0 < t) :
    2 * M.sipgFlux v v ≤ t⁻¹ * ((d + 1) * c ^ 2) * M.brokenDirichletForm v v +
      t * M.sipgPenalty v v := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    Finset.sum_le_sum (s := Finset.univ) fun a _ ↦ M.two_mul_facet_flux_le i a hd htr hv ht
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, ← Finset.mul_sum] at h
  rw [sipgFlux_def, sipgPenalty_def, brokenDirichletForm_self]
  simp only [sq, mul_assoc] at h ⊢
  linarith only [h]

/-- **Coercivity of the symmetric interior penalty form** (Ern–Guermond, Lemma 38.6).
Above the trace threshold `(d + 1) c²`, the form controls the squared discrete energy. -/
theorem sipgForm_coercive (hd : 2 ≤ d) (htr : M.HasGradTrace k c)
    (hη : (d + 1) * c ^ 2 < η) (hv : v ∈ M.brokenPoly k) :
    (η - (d + 1) * c ^ 2) / (1 + η) * M.sipgNormSq v ≤ M.sipgForm η v v := by
  set D : ℝ := (d + 1) * c ^ 2
  have hD : 0 ≤ D := by positivity
  have hη' := hD.trans_lt hη
  set α := (η - D) / (1 + η)
  have he : α * (1 + η) = η - D := div_mul_cancel₀ _ (by positivity)
  have ht : 0 < η - α := by
    have ha : 0 < α := div_pos (sub_pos.mpr hη) (by positivity)
    nlinarith
  have hcoef : (η - α)⁻¹ * D ≤ 1 - α := by
    rw [inv_mul_le_iff₀ ht]
    nlinarith [sq_nonneg α]
  rw [sipgNormSq_def, sipgForm_def]
  linarith only [M.two_mul_sipgFlux_le hd htr hv ht,
    mul_le_mul_of_nonneg_right hcoef (M.brokenDirichletForm_self_nonneg v)]

end TauCeti.SimplicialMesh
