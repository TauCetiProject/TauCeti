/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Spectrum.Basic
public import TauCeti.Analysis.PDE.ClassicalSolution
public import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace
import TauCeti.Analysis.Calculus.FDeriv.Pi.SeparatedProduct
import TauCeti.Analysis.Calculus.Deriv.Second
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Convex.Gauge.Lipschitz
import TauCeti.Analysis.InnerProductSpace.Cube
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Fourier.SineCosineSeries
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality
import TauCeti.LinearAlgebra.QuadraticForm.IntegerPoints
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The Dirichlet spectrum of `-Δ` on a box

On a product of bounded intervals `(aᵢ,bᵢ)`, the products
`∏ᵢ sin (kᵢ π (xᵢ - aᵢ) / (bᵢ - aᵢ))`, with positive integer indices, are nonzero
Dirichlet eigenfunctions of `-Δ`, with eigenvalue `∑ᵢ (kᵢ π / (bᵢ - aᵢ))²`.
We prove the classical equation and vanishing on the frontier, then realize these functions
in `H¹₀` with their weak eigenfunction identity. No smoothness of the boundary is needed.

Conversely, these separated modes exhaust the spectrum. They are complete: a function integrable
on the box and orthogonal to all of them vanishes
(`TauCeti.PDE.ae_eq_zero_of_forall_setIntegral_mul_boxSineMode_eq_zero`, from the completeness
of the product sine system `TauCeti.ae_eq_zero_of_forall_setIntegral_mul_prod_sin_eq_zero`). The
energy form of `-Δ` is symmetric, so an eigenfunction with eigenvalue `κ` is orthogonal to the
modes with other eigenvalues; subtracting its projection onto the finitely many modes with
eigenvalue `κ` leaves a function orthogonal to every mode. Hence every Dirichlet eigenfunction is
a finite combination of separated modes with the same eigenvalue
(`TauCeti.PDE.exists_finset_value_ae_eq_sum_boxSineMode`), and the Dirichlet eigenvalues of `-Δ`
on the box are exactly the sums `∑ᵢ (kᵢ π / (bᵢ - aᵢ))²`
(`TauCeti.PDE.isDirichletEigenvalue_laplacian_boxDomain_iff`).

Distinct separated modes are orthogonal in `L²` of the box
(`TauCeti.PDE.setIntegral_boxSineMode_mul_boxSineMode_eq_zero`): by Fubini the integral is a
product of one-dimensional integrals, and the factor of a coordinate where the indices differ
vanishes (`TauCeti.integral_sin_mul_sin_eq_zero_of_ne`). So the modes with eigenvalue `κ` form a
basis of the eigenspace, and the multiplicity of `κ`, the dimension of the eigenspace of the
Dirichlet solution operator for `κ⁻¹`, is the number of positive multi-indices with
`∑ᵢ (kᵢ π / (bᵢ - aᵢ))² = κ` (`TauCeti.PDE.finrank_eigenspace_dirichletSolutionOperator_boxDomain`).
An eigenvalue may have several separated modes: on `(0, π)²` the value `5 = 1² + 2² = 2² + 1²` is
attained twice, and is an eigenvalue of multiplicity `2`.

On the Euclidean plane, an integral over the rectangle `boxDomain a b` is the iterated integral
over its sides (`TauCeti.PDE.setIntegral_boxDomain_eq_intervalIntegral`).

The passage from classical to weak eigenfunctions uses
`TauCeti.PDE.exists_value_ae_eq_and_energyFormH1_eq_of_laplacian_eq`.
The coordinate calculation uses `TauCeti.fderiv_fderiv_prod_comp_eval_apply_single_single_self`.

## References

* L. C. Evans, *Partial Differential Equations*, §6.5.1 (Dirichlet eigenvalues and
  separation of variables).
-/

public section

noncomputable section

open Bornology InnerProductSpace Laplacian MeasureTheory Set TopologicalSpace
open scoped BigOperators

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι]

/-- The product of the open intervals `(aᵢ,bᵢ)` in Euclidean space. -/
def boxDomain (a b : ι → ℝ) : Opens (EuclideanSpace ℝ ι) :=
  ⟨⋂ i, (fun x : EuclideanSpace ℝ ι ↦ x i) ⁻¹' Ioo (a i) (b i),
    isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage
      (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i)⟩

@[simp]
theorem mem_boxDomain {a b : ι → ℝ} {x : EuclideanSpace ℝ ι} :
    x ∈ boxDomain a b ↔ ∀ i, x i ∈ Ioo (a i) (b i) := by
  simp only [boxDomain, Opens.mem_mk, mem_iInter, mem_preimage]

/-- The closure of the open box is contained in the corresponding closed box, including
when one of the intervals is empty. -/
theorem closure_boxDomain_subset (a b : ι → ℝ) :
    closure (boxDomain a b : Set (EuclideanSpace ℝ ι)) ⊆
      {x | ∀ i, x i ∈ Icc (a i) (b i)} := by
  intro x hx i
  have hsub : (boxDomain a b : Set (EuclideanSpace ℝ ι)) ⊆
      (fun y : EuclideanSpace ℝ ι ↦ y i) ⁻¹' Icc (a i) (b i) :=
    fun y hy ↦ Ioo_subset_Icc_self (mem_boxDomain.mp hy i)
  exact closure_minimal hsub (isClosed_Icc.preimage
    (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i)) hx

/-- A finite product of bounded intervals is bounded in the Euclidean norm. -/
theorem isBounded_boxDomain (a b : ι → ℝ) :
    IsBounded (boxDomain a b : Set (EuclideanSpace ℝ ι)) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)
  have hc : IsCompact (e ⁻¹' Icc a b) := e.toHomeomorph.isCompact_preimage.mpr isCompact_Icc
  exact hc.isBounded.subset fun x hx ↦
    ⟨fun i ↦ (mem_boxDomain.mp hx i).1.le, fun i ↦ (mem_boxDomain.mp hx i).2.le⟩

/-- A point on the frontier of a box lies on at least one of its coordinate faces. -/
theorem exists_eq_endpoint_of_mem_frontier_boxDomain {a b : ι → ℝ}
    {x : EuclideanSpace ℝ ι} (hx : x ∈ frontier (boxDomain a b : Set (EuclideanSpace ℝ ι))) :
    ∃ i, x i = a i ∨ x i = b i := by
  have hc := closure_boxDomain_subset a b (frontier_subset_closure hx)
  by_contra! h
  have hi : x ∈ boxDomain a b := mem_boxDomain.mpr fun i ↦
    ⟨lt_of_le_of_ne (hc i).1 (h i).1.symm, lt_of_le_of_ne (hc i).2 (h i).2⟩
  exact disjoint_frontier_iff_isOpen.mpr (boxDomain a b).isOpen |>.notMem_of_mem_right hi hx

/-- A box `∏ⱼ (aⱼ, bⱼ)` with `aⱼ < bⱼ` for every `j` is nonempty: it contains its centre. -/
theorem nonempty_boxDomain {a b : ι → ℝ} (hab : ∀ j, a j < b j) :
    (boxDomain a b : Set (EuclideanSpace ℝ ι)).Nonempty :=
  ⟨WithLp.toLp 2 fun j ↦ (a j + b j) / 2, mem_boxDomain.2 fun j ↦
    ⟨by simp; linarith [hab j], by simp; linarith [hab j]⟩⟩

open Metric in
open scoped NNReal in
/-- A nonempty open patch with a ball of star centres of positive radius `r` and outer radius
`R` is an ambient bi-Lipschitz image of the unit cube. The cube contains the open ball of
radius `1/2` about its centre and fits inside the closed ball of radius `√(card ι)/2`. -/
theorem _root_.IsOpen.exists_homeomorph_image_boxDomain_zero_one
    {Ω : Set (EuclideanSpace ℝ ι)} {p : EuclideanSpace ℝ ι}
    {r R : ℝ≥0} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (hr : 0 < r)
    (hstar : ∀ z ∈ ball p r, StarConvex ℝ z Ω) (hb : Ω ⊆ closedBall p R) :
    ∃ e : EuclideanSpace ℝ ι ≃ₜ EuclideanSpace ℝ ι,
      e '' (boxDomain (0 : ι → ℝ) 1 : Set _) = Ω ∧ LipschitzWith (2 * R * (2 + R * r⁻¹)) e ∧
      LipschitzWith (r⁻¹ * (NNReal.sqrt (Fintype.card ι) / 2) *
        (2 + NNReal.sqrt (Fintype.card ι))) e.symm := by
  let c : EuclideanSpace ℝ ι := WithLp.toLp 2 fun _ ↦ (1 : ℝ) / 2
  let Q := boxDomain (0 : ι → ℝ) 1
  let B := EuclideanSpace.basisFun ι ℝ
  have hcube : (Q : Set _) = B.cube c (1 / 2) := by
    ext x
    simp only [Q, SetLike.mem_coe, mem_boxDomain, B.mem_cube]
    norm_num [B, EuclideanSpace.basisFun_inner, c, mem_Ioo, abs_lt]
    exact forall_congr' fun i ↦ by constructor <;> intro h <;> constructor <;> linarith
  have hs : ∀ z ∈ ball c ((1 / 2 : ℝ≥0) : ℝ), StarConvex ℝ z (Q : Set _) := by
    rw [hcube]
    push_cast
    exact fun z hz ↦ (B.convex_cube _ _).starConvex (B.ball_subset_cube _ _ hz)
  have hQ : (Q : Set _) ⊆ closedBall c ((NNReal.sqrt (Fintype.card ι) / 2 : ℝ≥0) : ℝ) := by
    rw [hcube]
    simpa [div_eq_mul_inv] using B.cube_subset_closedBall c (1 / 2)
  obtain ⟨e, -, he, hf, hg⟩ := Q.isOpen.exists_homeomorph_image_eq_of_forall_starConvex
    hΩ (nonempty_boxDomain (by simp)) hne (by norm_num : (0 : ℝ≥0) < 1 / 2) hr hs hstar hQ hb
  exact ⟨e, he, by simpa using hf, by simpa using hg⟩

/-- A function continuous on the closure of a box is integrable on the box, for every measure
that is finite on compact sets. -/
theorem integrableOn_boxDomain {E : Type*} [NormedAddCommGroup E] {a b : ι → ℝ}
    {mu : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasureOnCompacts mu]
    {F : EuclideanSpace ℝ ι → E} (hF : ContinuousOn F (closure (boxDomain a b))) :
    IntegrableOn F (boxDomain a b) mu :=
  (hF.integrableOn_compact (isBounded_boxDomain a b).isCompact_closure).mono_set subset_closure

/-- The volume of the box `∏ᵢ (aᵢ, bᵢ)` is `∏ᵢ (bᵢ - aᵢ)⁺`. -/
@[simp]
theorem volume_boxDomain (a b : ι → ℝ) :
    volume (boxDomain a b : Set (EuclideanSpace ℝ ι)) = ∏ i, ENNReal.ofReal (b i - a i) := by
  have hpre : (boxDomain a b : Set (EuclideanSpace ℝ ι)) =
      WithLp.ofLp ⁻¹' univ.pi fun i ↦ Ioo (a i) (b i) := by
    ext x
    simp
  rw [hpre, (PiLp.volume_preserving_ofLp ι).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet, Real.volume_pi_Ioo]

/-- The line through `x` parallel to the `i`-th axis meets the box in its `i`-th side exactly when
the other coordinates of `x` lie in the box. -/
theorem toLp_update_mem_boxDomain_iff [DecidableEq ι] {a b : ι → ℝ} {i : ι} (x : ι → ℝ)
    (t : ℝ) :
    WithLp.toLp 2 (Function.update x i t) ∈ (boxDomain a b : Set (EuclideanSpace ℝ ι)) ↔
      t ∈ Ioo (a i) (b i) ∧ ∀ j ≠ i, x j ∈ Ioo (a j) (b j) := by
  simp only [SetLike.mem_coe, mem_boxDomain]
  refine ⟨fun h ↦ ⟨by simpa using h i, fun j hj ↦ by simpa [hj] using h j⟩, fun h j ↦ ?_⟩
  by_cases hj : j = i
  · subst hj
    simpa using h.1
  · simpa [hj] using h.2 j hj

/-- A part of the hyperplane `xᵢ = aᵢ` misses the box `∏ⱼ (aⱼ, bⱼ)`. -/
theorem disjoint_boxDomain_of_forall_apply_eq_left {a b : ι → ℝ} {i : ι}
    {Γ : Set (EuclideanSpace ℝ ι)} (hΓ : ∀ x ∈ Γ, x i = a i) :
    Disjoint Γ (boxDomain a b : Set (EuclideanSpace ℝ ι)) :=
  Set.disjoint_left.2 fun x hx hxΩ ↦ by
    have := (mem_boxDomain.1 hxΩ i).1
    rw [hΓ x hx] at this
    exact lt_irrefl _ this

/-- Along the line through `x` parallel to the `i`-th axis, the integral over the box is the
integral over the `i`-th side when the other coordinates of `x` lie in the box, and `0`
otherwise. -/
theorem lintegral_indicator_boxDomain_toLp_update [DecidableEq ι] {a b : ι → ℝ} {i : ι}
    (F : EuclideanSpace ℝ ι → ENNReal) (x : ι → ℝ) :
    ∫⁻ t, (boxDomain a b : Set (EuclideanSpace ℝ ι)).indicator F
        (WithLp.toLp 2 (Function.update x i t)) =
      if ∀ j ≠ i, x j ∈ Ioo (a j) (b j) then
        ∫⁻ t in Ioo (a i) (b i), F (WithLp.toLp 2 (Function.update x i t)) else 0 := by
  classical
  split_ifs with hx
  · rw [← lintegral_indicator measurableSet_Ioo]
    congr 1
    ext t
    simp only [Set.indicator_apply, toLp_update_mem_boxDomain_iff, and_iff_left hx]
  · simp only [Set.indicator_apply, toLp_update_mem_boxDomain_iff, hx, and_false, ite_false,
      lintegral_zero]

/-- **Comparison of integrals over a box along the lines parallel to one axis.** If `F, G ≥ 0` are
continuous and the integral of `F` over each segment of the box parallel to the `i`-th axis is at
most that of `G`, then `∫_Ω F ≤ ∫_Ω G`, for every additive Haar measure. -/
theorem setIntegral_boxDomain_le [DecidableEq ι] {a b : ι → ℝ} {i : ι}
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure] {F G : EuclideanSpace ℝ ι → ℝ}
    (hF : Continuous F) (hG : Continuous G) (hF0 : ∀ x, 0 ≤ F x) (hG0 : ∀ x, 0 ≤ G x)
    (h : ∀ x : ι → ℝ, (∀ j ≠ i, x j ∈ Ioo (a j) (b j)) →
      ∫⁻ t in Ioo (a i) (b i), ENNReal.ofReal (F (WithLp.toLp 2 (Function.update x i t))) ≤
        ∫⁻ t in Ioo (a i) (b i), ENNReal.ofReal (G (WithLp.toLp 2 (Function.update x i t)))) :
    ∫ x in boxDomain a b, F x ∂mu ≤ ∫ x in boxDomain a b, G x ∂mu := by
  have hΩ : MeasurableSet (boxDomain a b : Set (EuclideanSpace ℝ ι)) :=
    (boxDomain a b).isOpen.measurableSet
  rw [← ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg hΩ fun x _ => hG0 x),
    ofReal_integral_eq_lintegral_ofReal (f := F) (integrableOn_boxDomain hF.continuousOn)
      (ae_of_all _ hF0),
    ofReal_integral_eq_lintegral_ofReal (f := G) (integrableOn_boxDomain hG.continuousOn)
      (ae_of_all _ hG0),
    ← lintegral_indicator hΩ, ← lintegral_indicator hΩ]
  refine lintegral_le_lintegral_of_forall_lintegral_update_le mu
    (hF.measurable.ennreal_ofReal.indicator hΩ) (hG.measurable.ennreal_ofReal.indicator hΩ) i
    fun x => ?_
  rw [lintegral_indicator_boxDomain_toLp_update, lintegral_indicator_boxDomain_toLp_update]
  split_ifs with hx
  · exact h x hx
  · exact le_rfl

/-- The rectangle `boxDomain a b` of the Euclidean plane is the preimage of
`(a₀, b₀) × (a₁, b₁)` under the coordinates `TauCeti.euclideanPlaneEquivProd`. -/
theorem preimage_euclideanPlaneEquivProd_Ioo_prod_Ioo (a b : Fin 2 → ℝ) :
    euclideanPlaneEquivProd ⁻¹' (Ioo (a 0) (b 0) ×ˢ Ioo (a 1) (b 1)) =
      (boxDomain a b : Set (EuclideanSpace ℝ (Fin 2))) := by
  ext x
  simp [mem_boxDomain, Fin.forall_fin_two]

/-- **Fubini on a rectangle.** The integral of a continuous function over the rectangle
`boxDomain a b` of the Euclidean plane is the iterated integral over its sides. -/
theorem setIntegral_boxDomain_eq_intervalIntegral {a b : Fin 2 → ℝ} (hab : ∀ i, a i ≤ b i)
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : Continuous F) :
    ∫ x in boxDomain a b, F x =
      ∫ s in a 0..b 0, ∫ t in a 1..b 1, F (WithLp.toLp 2 ![s, t]) := by
  have hG : Continuous fun p : ℝ × ℝ => F (WithLp.toLp 2 ![p.1, p.2]) :=
    (hF.comp euclideanPlaneEquivProdL.symm.continuous).congr fun p => by simp
  have hFE : (fun x => F x) = fun x => F (WithLp.toLp 2
      ![(euclideanPlaneEquivProd x).1, (euclideanPlaneEquivProd x).2]) := by
    funext x
    rw [← euclideanPlaneEquivProd_symm_apply, MeasurableEquiv.symm_apply_apply]
  rw [← preimage_euclideanPlaneEquivProd_Ioo_prod_Ioo, hFE,
    measurePreserving_euclideanPlaneEquivProd.setIntegral_preimage_emb
      euclideanPlaneEquivProd.measurableEmbedding (fun p => F (WithLp.toLp 2 ![p.1, p.2])),
    Measure.volume_eq_prod, setIntegral_prod _
      ((hG.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)),
    intervalIntegral.integral_of_le (hab 0), integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
  rw [intervalIntegral.integral_of_le (hab 1), integral_Ioc_eq_integral_Ioo]

/-- The separated sine mode of a rectangular box, extended smoothly to the whole space. -/
def boxSineMode (a b : ι → ℝ) (k : ι → ℕ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∏ i, Real.sin ((k i * Real.pi / (b i - a i)) * (x i - a i))

/-- The product formula for the separated sine mode. -/
theorem boxSineMode_def (a b : ι → ℝ) (k : ι → ℕ) (x : EuclideanSpace ℝ ι) :
    boxSineMode a b k x =
      ∏ i, Real.sin ((k i * Real.pi / (b i - a i)) * (x i - a i)) := (rfl)

/-- The separated modes are smooth on the whole Euclidean space. -/
theorem contDiff_boxSineMode (a b : ι → ℝ) (k : ι → ℕ) :
    ContDiff ℝ ⊤ (boxSineMode a b k) := by
  have _ : ContDiff ℝ ⊤ (WithLp.ofLp : EuclideanSpace ℝ ι → (ι → ℝ)) :=
    PiLp.contDiff_ofLp
  unfold boxSineMode
  fun_prop

/-- The separated sine modes vanish on every face of the box. -/
theorem boxSineMode_eq_zero_of_mem_frontier {a b : ι → ℝ} (hab : ∀ i, a i < b i)
    (k : ι → ℕ) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ frontier (boxDomain a b : Set (EuclideanSpace ℝ ι))) :
    boxSineMode a b k x = 0 := by
  classical
  obtain ⟨i, hi | hi⟩ := exists_eq_endpoint_of_mem_frontier_boxDomain hx
  · exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  · apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [hi, div_mul_cancel₀ _ (sub_pos.mpr (hab i)).ne']
    exact Real.sin_nat_mul_pi (k i)

/-- The classical separated-variable equation for the Dirichlet Laplacian. -/
theorem laplacian_boxSineMode (a b : ι → ℝ) (k : ι → ℕ) (x : EuclideanSpace ℝ ι) :
    Δ (boxSineMode a b k) x =
      -(∑ i, (k i * Real.pi / (b i - a i)) ^ 2) * boxSineMode a b k x := by
  classical
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)
  let f : (ι → ℝ) → ℝ := fun y ↦
    ∏ i, Real.sin ((k i * Real.pi / (b i - a i)) * (y i - a i))
  have he : boxSineMode a b k = f ∘ e := by
    funext y
    rw [boxSineMode_def]
    simp only [Function.comp_apply, f, e, PiLp.continuousLinearEquiv_apply]
  rw [he, laplacian_comp_continuousLinearEquiv_right_apply e (EuclideanSpace.basisFun ι ℝ)]
  have hterm (i : ι) :
      iteratedFDeriv ℝ 2 f (e x) ![e (EuclideanSpace.basisFun ι ℝ i),
        e (EuclideanSpace.basisFun ι ℝ i)] =
      -(k i * Real.pi / (b i - a i)) ^ 2 * boxSineMode a b k x := by
    have hb : e (EuclideanSpace.basisFun ι ℝ i) = Pi.single i 1 := by
      rw [EuclideanSpace.basisFun_apply, PiLp.coe_continuousLinearEquiv]
      exact PiLp.ofLp_single 2 i 1
    simp only [iteratedFDeriv_two_apply, hb, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [fderiv_fderiv_prod_comp_eval_apply_single_single_self
      (φ := fun j t ↦ Real.sin ((k j * Real.pi / (b j - a j)) * (t - a j)))
      (fun j ↦ by fun_prop) i]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    have hD (c d t : ℝ) : deriv (deriv (fun s ↦ Real.sin (c * (s - d)))) t =
        -c ^ 2 * Real.sin (c * (t - d)) := by
      have h := congrFun (iteratedDeriv_comp_sub_const (n := 2)
        (f := fun s ↦ Real.sin (c * s)) (s := d)) t
      rw [iteratedDeriv_comp_mul_left] at h
      simpa [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_sin,
        Real.deriv_cos', smul_eq_mul, mul_comm] using h
    rw [hD, boxSineMode_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [e, PiLp.continuousLinearEquiv_apply, mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp_rw [hterm]
  rw [← Finset.sum_mul, ← Finset.sum_neg_distrib, ← he]

private theorem exists_boxSineMode_eq_one {a b : ι → ℝ} (hab : ∀ i, a i < b i)
    {k : ι → ℕ} (hk : ∀ i, 0 < k i) :
    ∃ x ∈ boxDomain a b, boxSineMode a b k x = 1 := by
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ a i + (b i - a i) / (2 * k i)
  have hk' (i : ι) : (1 : ℝ) ≤ k i := by exact_mod_cast hk i
  have hba (i : ι) : 0 < b i - a i := sub_pos.mpr (hab i)
  refine ⟨x, mem_boxDomain.mpr (fun i ↦ ?_), ?_⟩
  · have hki : (0 : ℝ) < k i := lt_of_lt_of_le zero_lt_one (hk' i)
    have hpos : 0 < (b i - a i) / (2 * k i) := div_pos (hba i) (by positivity)
    have hlt : (b i - a i) / (2 * k i) < b i - a i :=
      div_lt_self (hba i) (by linarith [hk' i])
    simp only [x]
    constructor <;> linarith
  · rw [boxSineMode_def]
    apply Finset.prod_eq_one
    intro i _
    have harg : (k i * Real.pi / (b i - a i)) * (x i - a i) = Real.pi / 2 := by
      simp only [x]
      field_simp [(hba i).ne', (lt_of_lt_of_le zero_lt_one (hk' i)).ne']
      ring
    rw [harg, Real.sin_pi_div_two]

variable [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]

/-- The separated sine mode is the value of an `H¹₀` function satisfying the weak
Dirichlet eigenfunction identity. This also allows zero indices, when the mode vanishes. -/
theorem exists_value_ae_eq_boxSineMode_and_energyFormH1_eq {a b : ι → ℝ}
    (hab : ∀ i, a i < b i) (k : ι → ℕ) :
    ∃ u : W1p0 mu (boxDomain a b) 2,
      W1p.value (u : W1p mu (boxDomain a b) 2)
        =ᵐ[mu.restrict (boxDomain a b : Set (EuclideanSpace ℝ ι))] boxSineMode a b k ∧
      ∀ v : W1p0 mu (boxDomain a b) 2,
        energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p mu (boxDomain a b) 2)
          (v : W1p mu (boxDomain a b) 2) =
        (∑ i, (k i * Real.pi / (b i - a i)) ^ 2) *
          ⟪W1p.value (u : W1p mu (boxDomain a b) 2),
            W1p.value (v : W1p mu (boxDomain a b) 2)⟫_ℝ :=
  exists_value_ae_eq_and_energyFormH1_eq_of_laplacian_eq (isBounded_boxDomain a b)
    ((contDiff_boxSineMode a b k).of_le le_top).contDiffOn
    (contDiff_boxSineMode a b k).continuous.continuousOn
    (fun _ hx ↦ boxSineMode_eq_zero_of_mem_frontier hab k hx)
    (fun x _ ↦ laplacian_boxSineMode a b k x)

omit [DecidableEq ι] in
/-- An element of `L²` of a box that is a.e. equal to a separated mode with positive indices is
nonzero: the mode is continuous and takes the value `1` somewhere in the open box. -/
private theorem ne_zero_of_ae_eq_boxSineMode {a b : ι → ℝ} (hab : ∀ i, a i < b i) {k : ι → ℕ}
    (hk : ∀ i, 0 < k i) {ψ : Lp ℝ 2 (mu.restrict (boxDomain a b : Set (EuclideanSpace ℝ ι)))}
    (hψ : ψ =ᵐ[mu.restrict (boxDomain a b : Set (EuclideanSpace ℝ ι))] boxSineMode a b k) :
    ψ ≠ 0 := by
  intro h0
  have hz : EqOn (boxSineMode a b k) 0 (boxDomain a b) := by
    refine Measure.eqOn_open_of_ae_eq (μ := mu) ?_ (boxDomain a b).isOpen
      (contDiff_boxSineMode a b k).continuous.continuousOn continuousOn_const
    filter_upwards [hψ, Lp.coeFn_zero ℝ 2
      (mu.restrict (boxDomain a b : Set (EuclideanSpace ℝ ι)))] with x h1 h2
    rw [← h1, h0, h2]
  obtain ⟨x, hx, hpeak⟩ := exists_boxSineMode_eq_one hab hk
  simpa [hpeak] using hz hx

/-- Every positive multi-index gives a Dirichlet eigenvalue of `-Δ` on a box. Its
nonzero eigenfunction is the product of the corresponding one-dimensional sine modes. -/
theorem isDirichletEigenvalue_laplacian_boxDomain {a b : ι → ℝ}
    (hab : ∀ i, a i < b i) {k : ι → ℕ} (hk : ∀ i, 0 < k i) :
    IsDirichletEigenvalue mu (boxDomain a b) (fun _ ↦ 1) 0 0
      (∑ i, (k i * Real.pi / (b i - a i)) ^ 2) := by
  obtain ⟨u, hu, heq⟩ := exists_value_ae_eq_boxSineMode_and_energyFormH1_eq (mu := mu) hab k
  refine (isDirichletEigenvalue_iff_setIntegral _).mpr
    ⟨u, fun h0 ↦ ?_, fun v ↦ by rw [heq v, W1p.inner_value_eq_setIntegral]⟩
  exact ne_zero_of_ae_eq_boxSineMode hab hk hu (by rw [← W1p0.valueL_apply, h0, map_zero])

omit [DecidableEq ι] in
/-- The identification `ι → ℝ ≃ EuclideanSpace ℝ ι` carries the product of the intervals
`(aᵢ, bᵢ)` onto the box, preserving volume. -/
private theorem measurePreserving_toLp_boxDomain (a b : ι → ℝ) :
    MeasurePreserving (MeasurableEquiv.toLp 2 (ι → ℝ))
      (volume.restrict (univ.pi fun i => Ioo (a i) (b i)))
      (volume.restrict (boxDomain a b : Set (EuclideanSpace ℝ ι))) := by
  have hpre : MeasurableEquiv.toLp 2 (ι → ℝ) ⁻¹' (boxDomain a b : Set (EuclideanSpace ℝ ι)) =
      univ.pi fun i => Ioo (a i) (b i) := by
    ext y
    simp
  rw [← hpre]
  exact (PiLp.volume_preserving_toLp ι).restrict_preimage (boxDomain a b).isOpen.measurableSet

omit [DecidableEq ι] in
/-- **Completeness of the separated modes on a box.** A function integrable on a box and
orthogonal to every separated sine mode with positive indices vanishes almost everywhere on the
box. -/
theorem ae_eq_zero_of_forall_setIntegral_mul_boxSineMode_eq_zero {a b : ι → ℝ}
    {g : EuclideanSpace ℝ ι → ℝ} (hg : IntegrableOn g (boxDomain a b) mu)
    (h : ∀ k : ι → ℕ, (∀ i, 0 < k i) →
      ∫ x in boxDomain a b, g x * boxSineMode a b k x ∂mu = 0) :
    g =ᵐ[mu.restrict (boxDomain a b)] 0 := by
  -- Reduce from the Haar measure `mu` to the volume, a positive multiple of it.
  set c := mu.addHaarScalarFactor volume
  have hmu : mu = c • volume := Measure.isAddLeftInvariant_eq_smul mu volume
  have hc : c ≠ 0 := (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure mu volume).ne'
  rw [hmu, Measure.restrict_smul]
  refine Measure.ae_smul_measure ?_ _
  rw [hmu, IntegrableOn, Measure.restrict_smul, ENNReal.smul_def,
    integrable_smul_measure (by exact_mod_cast hc) ENNReal.coe_ne_top] at hg
  -- Read `g` on `ι → ℝ`, where the product sine system is complete.
  let T := MeasurableEquiv.toLp 2 (ι → ℝ)
  have hTΩ := measurePreserving_toLp_boxDomain a b
  have hzero := ae_eq_zero_of_forall_setIntegral_mul_prod_sin_eq_zero (g := g ∘ T)
    (hTΩ.integrable_comp_emb T.measurableEmbedding |>.2 hg) fun k hk => by
      have hk' := h k hk
      rw [hmu, Measure.restrict_smul, integral_smul_nnreal_measure, smul_eq_zero] at hk'
      rw [← hk'.resolve_left hc, ← hTΩ.integral_comp']
      congr 1 with y
      simp only [Function.comp_apply, boxSineMode_def]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [MeasurableEquiv.coe_toLp, PiLp.toLp_apply]
      ring_nf
  have hge : (g ∘ T) ∘ T.symm = g := funext fun x => by simp
  rw [← hge]
  exact (hTΩ.symm T).quasiMeasurePreserving.ae_eq_comp hzero

omit [DecidableEq ι] in
/-- Only finitely many positive multi-indices give the same separated eigenvalue `κ`: they are
integer points of the ellipsoid `∑ᵢ (π kᵢ / (bᵢ - aᵢ))² = κ`. -/
private theorem finite_setOf_forall_pos_and_sum_sq_eq {a b : ι → ℝ} (hab : ∀ i, a i < b i)
    (kappa : ℝ) :
    {k : ι → ℕ | (∀ i, 0 < k i) ∧
      ∑ i, (k i * Real.pi / (b i - a i)) ^ 2 = kappa}.Finite := by
  have hinj : Function.Injective fun (k : ι → ℕ) i ↦ (k i : ℤ) :=
    fun _ _ h ↦ funext fun i ↦ Nat.cast_injective (congrFun h i)
  refine ((finite_setOf_sum_mul_intCast_add_sq_le (w := fun i ↦ (Real.pi / (b i - a i)) ^ 2)
    (fun i ↦ pow_pos (div_pos Real.pi_pos (sub_pos.2 (hab i))) 2) 0 kappa).preimage
      hinj.injOn).subset fun k hk ↦ ?_
  rw [Set.mem_preimage, Set.mem_ofPred_eq, ← hk.2]
  exact (Finset.sum_congr rfl fun i _ ↦ by rw [Pi.zero_apply]; push_cast; ring).le

/-- Given `H¹₀` realizations `φ k` of the separated modes, an eigenfunction with eigenvalue `κ`
lies in the span of the realizations whose eigenvalue is `κ`. Its orthogonal projection onto that
finite-dimensional span differs from it by a function orthogonal to every mode, which vanishes by
completeness. -/
private theorem value_mem_span_of_energyFormH1_eq {a b : ι → ℝ} (hab : ∀ i, a i < b i)
    {φ : (ι → ℕ) → W1p0 mu (boxDomain a b) 2}
    (hφ : ∀ k, W1p.value (φ k : W1p mu (boxDomain a b) 2)
      =ᵐ[mu.restrict (boxDomain a b : Set (EuclideanSpace ℝ ι))] boxSineMode a b k)
    (hφeq : ∀ k (v : W1p0 mu (boxDomain a b) 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (φ k : W1p mu (boxDomain a b) 2)
          (v : W1p mu (boxDomain a b) 2) =
        (∑ i, (k i * Real.pi / (b i - a i)) ^ 2) *
          ⟪W1p.value (φ k : W1p mu (boxDomain a b) 2), W1p.value (v : W1p mu (boxDomain a b) 2)⟫_ℝ)
    {kappa : ℝ} {u : W1p0 mu (boxDomain a b) 2}
    (hu : ∀ v : W1p0 mu (boxDomain a b) 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p mu (boxDomain a b) 2)
          (v : W1p mu (boxDomain a b) 2) =
        kappa * ⟪W1p.value (u : W1p mu (boxDomain a b) 2),
          W1p.value (v : W1p mu (boxDomain a b) 2)⟫_ℝ) :
    W1p.value (u : W1p mu (boxDomain a b) 2) ∈ Submodule.span ℝ
      ((fun k ↦ W1p.value (φ k : W1p mu (boxDomain a b) 2)) ''
        {k | (∀ i, 0 < k i) ∧ ∑ i, (k i * Real.pi / (b i - a i)) ^ 2 = kappa}) := by
  have : IsFiniteMeasure (mu.restrict (boxDomain a b : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.2 (isBounded_boxDomain a b).measure_lt_top.ne
  have hsymm : ∀ᵐ x ∂mu.restrict (boxDomain a b : Set (EuclideanSpace ℝ ι)),
      ((fun _ ↦ (1 : Matrix ι ι ℝ)) x).IsSymm := ae_of_all _ fun _ ↦ Matrix.isSymm_one
  set ψ := fun k ↦ W1p.value (φ k : W1p mu (boxDomain a b) 2)
  set S : Set (ι → ℕ) := {k | (∀ i, 0 < k i) ∧ ∑ i, (k i * Real.pi / (b i - a i)) ^ 2 = kappa}
  set V := Submodule.span ℝ (ψ '' S)
  have : FiniteDimensional ℝ V :=
    FiniteDimensional.span_of_finite ℝ ((finite_setOf_forall_pos_and_sum_sq_eq hab kappa).image ψ)
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  set w := W1p.value (u : W1p mu (boxDomain a b) 2) -
    V.starProjection (W1p.value (u : W1p mu (boxDomain a b) 2))
  -- The remainder `w` is orthogonal to every mode: to those in `V` by construction, and to the
  -- others because their eigenvalues differ from `κ`.
  have hw (k : ι → ℕ) (hk : ∀ i, 0 < k i) : ⟪w, ψ k⟫_ℝ = 0 := by
    by_cases hkS : k ∈ S
    · rw [real_inner_comm]
      exact V.inner_right_of_mem_orthogonal (Submodule.subset_span ⟨k, hkS, rfl⟩)
        (V.sub_starProjection_mem_orthogonal _)
    · have hne : ∑ i, (k i * Real.pi / (b i - a i)) ^ 2 ≠ kappa := fun h ↦ hkS ⟨hk, h⟩
      have hV : V ≤ (ℝ ∙ ψ k)ᗮ := Submodule.span_le.2 <| by
        rintro _ ⟨j, hj, rfl⟩
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.2
          (inner_value_eq_zero_of_energyFormH1_eq_of_ne hsymm (hj.2 ▸ hne) (hφeq k) (hφeq j))
      have hP := Submodule.mem_orthogonal_singleton_iff_inner_right.1
        (hV (V.starProjection_apply_mem (W1p.value (u : W1p mu (boxDomain a b) 2))))
      rw [inner_sub_left, real_inner_comm (ψ k)
        (V.starProjection (W1p.value (u : W1p mu (boxDomain a b) 2))), hP,
        inner_value_eq_zero_of_energyFormH1_eq_of_ne hsymm hne.symm hu (hφeq k), sub_zero]
  have hw0 : w = 0 := by
    refine Lp.ext ((ae_eq_zero_of_forall_setIntegral_mul_boxSineMode_eq_zero
      ((Lp.memLp w).integrable one_le_two) fun k hk ↦ ?_).trans (Lp.coeFn_zero _ _ _).symm)
    rw [← hw k hk, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hφ k] with x hx
    simp [ψ, hx, mul_comm]
  have hP : W1p.value (u : W1p mu (boxDomain a b) 2) =
      V.starProjection (W1p.value (u : W1p mu (boxDomain a b) 2)) := sub_eq_zero.1 hw0
  rw [hP]
  exact V.starProjection_apply_mem _

/-- **Dirichlet eigenfunctions on a box are products of sines.** Every solution `u ∈ H¹₀` of the
Dirichlet eigenvalue identity for `-Δ` on the box `∏ᵢ (aᵢ, bᵢ)` with eigenvalue `κ` is, almost
everywhere, a finite linear combination of separated sine modes `boxSineMode a b k` whose indices
are positive and whose eigenvalue `∑ᵢ (kᵢ π / (bᵢ - aᵢ))²` is `κ`. -/
theorem exists_finset_value_ae_eq_sum_boxSineMode {a b : ι → ℝ} (hab : ∀ i, a i < b i)
    {kappa : ℝ} {u : W1p0 mu (boxDomain a b) 2}
    (hu : ∀ v : W1p0 mu (boxDomain a b) 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p mu (boxDomain a b) 2)
          (v : W1p mu (boxDomain a b) 2) =
        kappa * ⟪W1p.value (u : W1p mu (boxDomain a b) 2),
          W1p.value (v : W1p mu (boxDomain a b) 2)⟫_ℝ) :
    ∃ (s : Finset (ι → ℕ)) (c : (ι → ℕ) → ℝ),
      (∀ k ∈ s, (∀ i, 0 < k i) ∧ ∑ i, (k i * Real.pi / (b i - a i)) ^ 2 = kappa) ∧
      W1p.value (u : W1p mu (boxDomain a b) 2)
        =ᵐ[mu.restrict (boxDomain a b : Set (EuclideanSpace ℝ ι))]
          fun x ↦ ∑ k ∈ s, c k * boxSineMode a b k x := by
  classical
  choose φ hφ hφeq using fun k : ι → ℕ ↦
    exists_value_ae_eq_boxSineMode_and_energyFormH1_eq (mu := mu) hab k
  obtain ⟨l, hl, hlu⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).1
    (value_mem_span_of_energyFormH1_eq hab hφ hφeq hu)
  refine ⟨l.support, l, fun k hk ↦ (Finsupp.mem_supported ℝ l).1 hl hk, ?_⟩
  rw [← hlu]
  -- The value of a finite combination of the realizations is the combination of the modes.
  refine (Lp.coeFn_linearCombination l _).trans ?_
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  filter_upwards [eventuallyEq_sum fun k _ ↦ (hφ k).const_smul (l k)] with x hx
  simpa using hx

/-- **The Dirichlet spectrum of `-Δ` on a box.** The Dirichlet eigenvalues of `-Δ` on the box
`∏ᵢ (aᵢ, bᵢ)` are exactly the sums `∑ᵢ (kᵢ π / (bᵢ - aᵢ))²` with positive integers `kᵢ`: the
homogeneous Dirichlet problem `-Δu = κ u` has a nonzero weak solution in `H¹₀` of the box exactly
for these `κ`. -/
theorem isDirichletEigenvalue_laplacian_boxDomain_iff {a b : ι → ℝ} (hab : ∀ i, a i < b i)
    {kappa : ℝ} :
    IsDirichletEigenvalue mu (boxDomain a b) (fun _ ↦ 1) 0 0 kappa ↔
      ∃ k : ι → ℕ, (∀ i, 0 < k i) ∧ kappa = ∑ i, (k i * Real.pi / (b i - a i)) ^ 2 := by
  refine ⟨fun hkappa ↦ ?_, fun ⟨k, hk, hkappa⟩ ↦
    hkappa ▸ isDirichletEigenvalue_laplacian_boxDomain hab hk⟩
  obtain ⟨u, hu0, hu⟩ := (isDirichletEigenvalue_iff kappa).1 hkappa
  obtain ⟨s, c, hs, hsum⟩ := exists_finset_value_ae_eq_sum_boxSineMode hab hu
  rcases s.eq_empty_or_nonempty with rfl | ⟨k, hk⟩
  · -- With no admissible mode, the eigenfunction would vanish.
    refine absurd (Subtype.ext (W1p.ext_value (Lp.ext ?_))) hu0
    rw [ZeroMemClass.coe_zero, map_zero]
    filter_upwards [hsum, Lp.coeFn_zero ℝ 2
      (mu.restrict (boxDomain a b : Set (EuclideanSpace ℝ ι)))] with x h1 h2
    rw [h1, h2]
    simp
  · exact ⟨k, (hs k hk).1, (hs k hk).2.symm⟩

/-! ### Orthogonality of the separated modes and multiplicities -/

omit [DecidableEq ι] in
/-- **Orthogonality of the separated sine modes.** Two separated modes of a box with distinct
multi-indices are orthogonal in `L²` of the box, for every additive Haar measure. The integral
splits by Fubini into one-dimensional integrals, and the factor of a coordinate where the indices
differ vanishes. No relation between `aᵢ` and `bᵢ` is assumed: an empty factor makes the box
empty. -/
theorem setIntegral_boxSineMode_mul_boxSineMode_eq_zero {a b : ι → ℝ} {k l : ι → ℕ}
    (hkl : k ≠ l) :
    ∫ x in boxDomain a b, boxSineMode a b k x * boxSineMode a b l x ∂mu = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hkl
  -- Reduce from the Haar measure `mu` to the volume, a positive multiple of it.
  rw [Measure.isAddLeftInvariant_eq_smul mu volume, Measure.restrict_smul,
    integral_smul_nnreal_measure, smul_eq_zero]
  right
  -- Read the integral on `ι → ℝ`, where the box is a product of intervals.
  rw [← (measurePreserving_toLp_boxDomain a b).integral_comp', volume_pi, Measure.restrict_pi_pi]
  simp only [MeasurableEquiv.coe_toLp, boxSineMode_def, ← Finset.prod_mul_distrib]
  refine (integral_fintype_prod_eq_prod (fun j t ↦
    Real.sin ((k j * Real.pi / (b j - a j)) * (t - a j)) *
      Real.sin ((l j * Real.pi / (b j - a j)) * (t - a j)))).trans
    (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
  rcases lt_or_ge (a i) (b i) with hab | hba
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
    exact integral_sin_mul_sin_eq_zero_of_ne (a i) (b i) hi
  · rw [Ioo_eq_empty hba.not_gt, Measure.restrict_empty, integral_zero_measure]

/-- Given `H¹₀` realizations `φ k` of the separated modes, the eigenspace of the Dirichlet solution
operator of `-Δ` on a box for `κ⁻¹` is spanned by the realizations whose eigenvalue is `κ`. -/
private theorem eigenspace_dirichletSolutionOperator_eq_span {a b : ι → ℝ}
    (hab : ∀ i, a i < b i)
    (hcoeff : MemLp (fun x ↦ energyIntegrand ((fun _ ↦ (1 : Matrix ι ι ℝ)) x)
      ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x) ((0 : EuclideanSpace ℝ ι → ℝ) x)) ⊤
      (mu.restrict (boxDomain a b : Set (EuclideanSpace ℝ ι))))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) {kappa : ℝ} (hkappa : kappa ≠ 0)
    {φ : (ι → ℕ) → W1p0 mu (boxDomain a b) 2}
    (hφ : ∀ k, W1p.value (φ k : W1p mu (boxDomain a b) 2)
      =ᵐ[mu.restrict (boxDomain a b : Set (EuclideanSpace ℝ ι))] boxSineMode a b k)
    (hφeq : ∀ k (v : W1p0 mu (boxDomain a b) 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (φ k : W1p mu (boxDomain a b) 2)
          (v : W1p mu (boxDomain a b) 2) =
        (∑ i, (k i * Real.pi / (b i - a i)) ^ 2) *
          ⟪W1p.value (φ k : W1p mu (boxDomain a b) 2),
            W1p.value (v : W1p mu (boxDomain a b) 2)⟫_ℝ) :
    Module.End.eigenspace (dirichletSolutionOperator hcoeff hcoercive :
      Lp ℝ 2 (mu.restrict (boxDomain a b : Set (EuclideanSpace ℝ ι))) →ₗ[ℝ]
        Lp ℝ 2 (mu.restrict (boxDomain a b : Set (EuclideanSpace ℝ ι)))) kappa⁻¹ =
      Submodule.span ℝ ((fun k ↦ W1p.value (φ k : W1p mu (boxDomain a b) 2)) ''
        {k | (∀ i, 0 < k i) ∧ ∑ i, (k i * Real.pi / (b i - a i)) ^ 2 = kappa}) := by
  refine le_antisymm (fun w hw ↦ ?_) (Submodule.span_le.2 ?_)
  · -- An eigenvector `w` is the value of the eigenfunction `κ S w` in `H¹₀`.
    rw [Module.End.mem_eigenspace_iff, ContinuousLinearMap.coe_coe,
      dirichletSolutionOperator_apply] at hw
    obtain ⟨u, hu_def⟩ : ∃ u : W1p0 mu (boxDomain a b) 2,
        u = kappa • weakSolutionDirichlet hcoeff hcoercive w := ⟨_, rfl⟩
    have hu : W1p.value (u : W1p mu (boxDomain a b) 2) = w := by
      rw [← W1p0.valueL_apply, hu_def, map_smul, W1p0.valueL_apply, hw, smul_inv_smul₀ hkappa]
    have hueq (v : W1p0 mu (boxDomain a b) 2) :
        energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p mu (boxDomain a b) 2)
            (v : W1p mu (boxDomain a b) 2) =
          kappa * ⟪W1p.value (u : W1p mu (boxDomain a b) 2),
            W1p.value (v : W1p mu (boxDomain a b) 2)⟫_ℝ := by
      have hS := (isWeakSolutionDirichlet_iff_inner w _).mp
        (isWeakSolutionDirichlet_weakSolutionDirichlet hcoeff hcoercive w) v
      rw [hu, ← energyFormH1L0_apply hcoeff, hu_def]
      simp [energyFormH1L0_apply, hS]
    exact hu ▸ value_mem_span_of_energyFormH1_eq hab hφ hφeq hueq
  · -- Each mode with eigenvalue `κ` is an eigenvector.
    rintro _ ⟨k, hk, rfl⟩
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, ContinuousLinearMap.coe_coe,
      dirichletSolutionOperator_def]
    have h := hcoercive.formSolutionOperator_apply_eq_inv_smul hkappa (u := φ k)
      (J := W1p0.valueL (mu := mu) (Omega := boxDomain a b) (p := 2)) fun v ↦ by
        rw [energyFormH1L0_apply, hφeq k v, hk.2, W1p0.valueL_apply, W1p0.valueL_apply]
    simpa only [W1p0.valueL_apply] using h

omit [DecidableEq ι] in
/-- Realizations in `L²` of the separated modes with positive indices are linearly independent:
they are nonzero and, by `TauCeti.PDE.setIntegral_boxSineMode_mul_boxSineMode_eq_zero`, pairwise
orthogonal. -/
private theorem linearIndependent_of_ae_eq_boxSineMode {a b : ι → ℝ} (hab : ∀ i, a i < b i)
    {s : Set (ι → ℕ)} (hs : ∀ k ∈ s, ∀ i, 0 < k i)
    {ψ : (ι → ℕ) → Lp ℝ 2 (mu.restrict (boxDomain a b : Set (EuclideanSpace ℝ ι)))}
    (hψ : ∀ k, ψ k =ᵐ[mu.restrict (boxDomain a b : Set (EuclideanSpace ℝ ι))] boxSineMode a b k) :
    LinearIndependent ℝ fun k : s ↦ ψ k := by
  refine linearIndependent_of_ne_zero_of_inner_eq_zero
    (fun k ↦ ne_zero_of_ae_eq_boxSineMode hab (hs k k.property) (hψ k)) fun k l hkl ↦ ?_
  dsimp only
  rw [MeasureTheory.L2.inner_def, ← setIntegral_boxSineMode_mul_boxSineMode_eq_zero (mu := mu)
    (Subtype.coe_injective.ne hkl)]
  refine integral_congr_ae ?_
  filter_upwards [hψ k, hψ l] with x hk hl
  simp [hk, hl, mul_comm]

/-- **The multiplicity of a Dirichlet eigenvalue of a box.** On the box `∏ᵢ (aᵢ, bᵢ)`, the
eigenspace of the Dirichlet solution operator of `-Δ` for the eigenvalue `κ⁻¹`, `κ ≠ 0`, has
dimension the number of positive multi-indices `k` with `∑ᵢ (kᵢ π / (bᵢ - aᵢ))² = κ`. So the
multiplicity of the Dirichlet eigenvalue `κ` is the number of separated modes with eigenvalue `κ`:
these modes are eigenfunctions, they are orthogonal
(`TauCeti.PDE.setIntegral_boxSineMode_mul_boxSineMode_eq_zero`), and every eigenfunction is a
combination of them (`TauCeti.PDE.exists_finset_value_ae_eq_sum_boxSineMode`). Unlike the first
Dirichlet eigenvalue of a connected domain, a higher eigenvalue need not be simple: on `(0, π)²`
the value `5 = 1² + 2² = 2² + 1²` has multiplicity `2`. -/
theorem finrank_eigenspace_dirichletSolutionOperator_boxDomain {a b : ι → ℝ}
    (hab : ∀ i, a i < b i)
    (hcoeff : MemLp (fun x ↦ energyIntegrand ((fun _ ↦ (1 : Matrix ι ι ℝ)) x)
      ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x) ((0 : EuclideanSpace ℝ ι → ℝ) x)) ⊤
      (mu.restrict (boxDomain a b : Set (EuclideanSpace ℝ ι))))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) {kappa : ℝ} (hkappa : kappa ≠ 0) :
    Module.finrank ℝ (Module.End.eigenspace (dirichletSolutionOperator hcoeff hcoercive :
      Lp ℝ 2 (mu.restrict (boxDomain a b : Set (EuclideanSpace ℝ ι))) →ₗ[ℝ]
        Lp ℝ 2 (mu.restrict (boxDomain a b : Set (EuclideanSpace ℝ ι)))) kappa⁻¹) =
      {k : ι → ℕ | (∀ i, 0 < k i) ∧ ∑ i, (k i * Real.pi / (b i - a i)) ^ 2 = kappa}.ncard := by
  choose φ hφ hφeq using fun k : ι → ℕ ↦
    exists_value_ae_eq_boxSineMode_and_energyFormH1_eq (mu := mu) hab k
  set S : Set (ι → ℕ) := {k | (∀ i, 0 < k i) ∧ ∑ i, (k i * Real.pi / (b i - a i)) ^ 2 = kappa}
  have : Fintype S := (finite_setOf_forall_pos_and_sum_sq_eq hab kappa).fintype
  have hli := linearIndependent_of_ae_eq_boxSineMode (s := S) hab (fun _ hk ↦ hk.1) hφ
  rw [eigenspace_dirichletSolutionOperator_eq_span hab hcoeff hcoercive hkappa hφ hφeq,
    Set.image_eq_range, finrank_span_eq_card hli, Set.ncard_eq_toFinset_card', Set.toFinset_card]

end TauCeti.PDE
