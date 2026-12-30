/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.UpperCholesky
public import TauCeti.Geometry.Manifold.Complex.KahlerMetric.Osculation.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType
public import TauCeti.Geometry.Manifold.DifferentialForm.PointwiseRegularity
import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.ModelSpace
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# Unitary coframes with vanishing exterior derivative at a point

Let `g` be a smooth Hermitian metric on a complex manifold `M` of dimension `n`, with fundamental
form `ω(u, v) = g(i u, v)` and Hermitian form `h = g + i ω`, conjugate linear in the first slot. A
unitary coframe of type `(1,0)` consists of `n` complex one-forms `φ j` of type `(1,0)` with
`h(u, v) = ∑ j, conj (φ j u) * φ j v`.

In a holomorphic chart with coordinates `w k` and metric matrix `H`, the Gram-Schmidt process gives
the smooth unitary coframe `φ j = ∑ k, A j k • dw k`, where `A` is the upper triangular matrix with
positive diagonal and `Aᴴ * A = H`. If the first derivative of `H` vanishes at a point, then so do
the first derivative of `A` and the exterior derivative of every `φ j`.

With the osculating holomorphic coordinates this shows that, for a fixed point `p`, there is a
smooth unitary coframe of type `(1,0)` near `p` whose exterior derivatives vanish at `p` exactly
when `dω` vanishes at `p`. So the metric is Kähler exactly when there is such a coframe at every
point.

## Main definitions

* `Bundle.ContMDiffRiemannianMetric.unitaryCoframe`: the unitary coframe of a holomorphic chart.

## Main results

* `Bundle.ContMDiffRiemannianMetric.isOfType_unitaryCoframe`,
  `Bundle.ContMDiffRiemannianMetric.sum_conj_unitaryCoframe_mul_unitaryCoframe`,
  `Bundle.ContMDiffRiemannianMetric.isContMDiffAt_unitaryCoframe`: on the source of the chart it
  has type `(1,0)`, is unitary and is smooth.
* `Bundle.ContMDiffRiemannianMetric.mextDeriv_unitaryCoframe_eq_zero`: its exterior derivative
  vanishes where the first derivative of the metric matrix does.
* `Bundle.ContMDiffRiemannianMetric.mextDeriv_fundamentalForm_eq_zero_of_unitary`: if a unitary
  family of one-forms has vanishing exterior derivatives at `p`, then `dω` vanishes at `p`.
* `Bundle.ContMDiffRiemannianMetric.exists_unitary_mextDeriv_eq_zero_iff`: a unitary coframe with
  vanishing exterior derivatives at `p` exists exactly when `dω` vanishes at `p`.
* `Bundle.ContMDiffRiemannianMetric.unitaryCoframe_refl_apply_of_inner_eq`: for the flat metric of
  `ℂⁿ` the coframe consists of the coordinate differentials.
* `TauCeti.isKahlerMetric_iff_forall_exists_unitary`: the characterization of Kähler metrics.

## References

* W. Ballmann, *Lectures on Kähler Manifolds*, Theorem 4.17, pp. 47–48,
  <https://people.maths.ox.ac.uk/joyce/Nairobi2019/BallmannKahlerManifolds.pdf>.
-/

public section

noncomputable section

open Bundle Filter Function Module Set TauCeti TauCeti.SmoothAlmostComplexStructure
open scoped ComplexConjugate ComplexOrder ContDiff Manifold Topology TauCeti.ComplexManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

namespace Bundle.ContMDiffRiemannianMetric

/-- Over the model space, a one-form that is smooth at a point as a function into the space of
alternating maps is smooth there as a form. -/
private theorem isContMDiffAt_of_contDiffAt_modelSpace {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {θ : RoughForm 𝓘(ℝ, V) V ℂ 1} {w : V}
    (hθ : ContDiffAt ℝ (E := V) (F := V [⋀^Fin 1]→L[ℝ] ℂ) ∞ θ w) : θ.IsContMDiffAt ∞ w := by
  refine contMDiffAt_form_of_contDiffWithinAt_inChartAt_self ?_
  rw [RoughForm.inChartAt_modelSpace, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
  exact ContDiffAt.contDiffWithinAt hθ

variable (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  (hg : ∀ x (v w : E), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w)

section Chart

variable {n : ℕ} (b : Basis (Fin n) ℂ E)

/-- The constant one-form `dw k` on `E`, for the coordinates `w` of the basis `b`. -/
private def coordinateForm₁ (k : Fin n) : E [⋀^Fin 1]→L[ℝ] ℂ :=
  have := Module.Finite.of_basis b
  ContinuousAlternatingMap.ofSubsingleton ℝ E ℂ (0 : Fin 1)
    (LinearMap.toContinuousLinearMap ((b.coord k).restrictScalars ℝ))

private theorem coordinateForm₁_apply (k : Fin n) (v : Fin 1 → E) :
    coordinateForm₁ b k v = b.repr (v 0) k := by
  simp [coordinateForm₁]

/-- The unitary coframe in the coordinates given by `ψ`, as a family of one-forms on `E`. -/
private def modelCoframe (ψ : E → M) (j : Fin n) (w : E) : E [⋀^Fin 1]→L[ℝ] ℂ :=
  ∑ k, (g.metricMatrix b ψ w).upperCholesky j k • coordinateForm₁ b k

/-- The **unitary coframe** of a Hermitian metric `g` in a holomorphic chart `e`, obtained by
Gram-Schmidt. For the coordinates `w k` of `e` in the basis `b`, it consists of the one-forms
`φ j = ∑ k, A j k • dw k`, where `A` is the upper triangular Cholesky factor of the matrix `H` of
the metric, so that `Aᴴ * A = H`. Its values outside the source of `e` have no meaning. -/
def unitaryCoframe (e : OpenPartialHomeomorph M E) (j : Fin n) : RoughForm 𝓘(ℝ, E) M ℂ 1 :=
  mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e (g.modelCoframe b e.symm j)

variable {e : OpenPartialHomeomorph M E} {x : M}

/-- The unitary coframe of a chart, evaluated on a tangent vector. -/
theorem unitaryCoframe_apply (e : OpenPartialHomeomorph M E) (j : Fin n) (x : M)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    g.unitaryCoframe b e j x ![v] = ∑ k, (g.metricMatrix b e.symm (e x)).upperCholesky j k *
      b.repr (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x v) k := by
  refine (mpullback_apply_one _ _ x v).trans ?_
  refine (sum_apply (F := E [⋀^Fin 1]→L[ℝ] ℂ) _ _ _).trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  exact congrArg (_ * ·) (coordinateForm₁_apply b k _)

/-- Where the metric matrix of a chart is the identity, the unitary coframe of the chart consists of
the coordinate differentials `dw j`. -/
theorem unitaryCoframe_apply_of_metricMatrix_eq_one (h : g.metricMatrix b e.symm (e x) = 1)
    (j : Fin n) (v : TangentSpace 𝓘(ℝ, E) x) :
    g.unitaryCoframe b e j x ![v] = b.repr (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x v) j := by
  refine (g.unitaryCoframe_apply b e j x v).trans ?_
  rw [h]
  simp [Matrix.one_apply]

/-- The unitary coframe of a holomorphic chart has type `(1,0)` on the source of the chart. -/
theorem isOfType_unitaryCoframe (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    (hx : x ∈ e.source) (j : Fin n) :
    (g.unitaryCoframe b e j x).IsOfType ((ofComplexManifold E M).toEndomorphism x) 1 0 := by
  have hd := ((contMDiffAt_of_mem_maximalAtlas he hx).mdifferentiableAt
    (by simp)).mfderiv_modelWithCornersSelf_smul ℝ Complex.I
  refine (ContinuousAlternatingMap.isOfType_one_zero_iff (V := TangentSpace 𝓘(ℝ, E) x) _).2
    fun v ↦ ?_
  have hv : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x ((ofComplexManifold E M).toEndomorphism x v) =
      Complex.I • (id (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x v) : E) :=
    (congrArg _ (ofComplexManifold_apply (E := E) x v)).trans (hd v)
  rw [unitaryCoframe_apply, unitaryCoframe_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk := congrArg (fun u : E ↦ b.repr u k) hv
  simp only [map_smul, smul_apply] at hk
  exact (congrArg (_ * ·) hk).trans (mul_smul_comm _ _ _)

include hg in
/-- In a holomorphic chart, the matrix of a Hermitian metric is positive definite at every point of
the target. -/
private theorem posDef_metricMatrix_symm (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) {w : E}
    (hw : w ∈ e.target) : (g.metricMatrix b e.symm w).PosDef :=
  posDef_metricMatrix hg ((contMDiffAt_symm_of_mem_maximalAtlas he hw).mdifferentiableAt (by simp))
    ((e.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas
      (IsManifold.maximalAtlas_subset_restrictScalars ℝ he) hw).mfderivToContinuousLinearEquiv
        (by simp)).injective b.linearIndependent

include hg in
/-- The unitary coframe of a holomorphic chart is unitary on the source of the chart: the Hermitian
form of the metric is `h(u, v) = ∑ j, conj (φ j u) * φ j v`. -/
theorem sum_conj_unitaryCoframe_mul_unitaryCoframe [FiniteDimensional ℂ E]
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) (hx : x ∈ e.source) (u v : E) :
    ∑ j, conj (g.unitaryCoframe b e j x ![u]) * g.unitaryCoframe b e j x ![v] =
      twoFormHermitianForm E (g.fundamentalForm hg).val x u v := by
  have hex := e.map_source hx
  have heℝ := IsManifold.maximalAtlas_subset_restrictScalars ℝ he
  have hψ := (contMDiffAt_symm_of_mem_maximalAtlas he hex).mdifferentiableAt (by simp)
  have hinv (v : E) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x v) = v :=
    e.mfderiv_symm_apply_mfderiv_apply hx
      ((contMDiffAt_of_mem_maximalAtlas heℝ hx).mdifferentiableAt (by simp))
      ((contMDiffAt_symm_of_mem_maximalAtlas heℝ hex).mdifferentiableAt (by simp)) v
  set H := g.metricMatrix b e.symm (e x) with hH
  have hpos : H.PosDef := g.posDef_metricMatrix_symm hg b he hex
  -- Read in the chart, the Hermitian form of the metric is sesquilinear with matrix `H`.
  have hα (u v : E) : (g.fundamentalForm hg).val x ![Complex.I • u, Complex.I • v] =
      (g.fundamentalForm hg).val x ![u, v] :=
    (g.fundamentalForm_apply_eq_inner_I_smul hg x ![Complex.I • u, Complex.I • v]).trans
      ((hg x _ _).trans (g.fundamentalForm_apply_eq_inner_I_smul hg x ![u, v]).symm)
  let L : E →ₗ[ℂ] E := (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm (e x)).toLinearMap
  have hL (v : E) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e x) v = L v :=
    hψ.mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ v
  let S : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ :=
    ((twoFormSesqForm E (g.fundamentalForm hg).val x hα).comp L).compl₂ L
  have hS (j k : Fin n) : S (b j) (b k) = H j k := by
    refine .trans ?_ (g.metricMatrix_apply_eq_twoFormHermitianForm hg b hψ j k).symm
    rw [e.left_inv hx]
    exact (twoFormSesqForm_apply hα _ _).trans (congrArg₂ _ (hL _).symm (hL _).symm)
  set u' : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x u with hu'
  set v' : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x v with hv'
  have hSuv : S u' v' = twoFormHermitianForm E (g.fundamentalForm hg).val x u v :=
    (twoFormSesqForm_apply hα _ _).trans
      (congrArg₂ _ ((hL _).symm.trans (hinv u)) ((hL _).symm.trans (hinv v)))
  have hexp : S u' v' = ∑ i, ∑ k, conj (b.repr u' i) * (b.repr v' k * H i k) := by
    rw [← LinearMap.sum_repr_mul_repr_mulₛₗ b b u' v']
    simp [Finsupp.sum_fintype, hS]
  rw [← hSuv, hexp]
  have hA (i k : Fin n) : H i k = ∑ j, conj (H.upperCholesky j i) * H.upperCholesky j k := by
    conv_lhs => rw [← hpos.conjTranspose_upperCholesky_mul_self]
    simp [Matrix.mul_apply]
  refine (Finset.sum_congr rfl fun j _ ↦ congrArg₂ (fun a c : ℂ ↦ conj a * c)
    (g.unitaryCoframe_apply b e j x u) (g.unitaryCoframe_apply b e j x v)).trans ?_
  simp_rw [← hH, ← hu', ← hv', hA, map_sum, map_mul, Finset.sum_mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

include hg in
/-- The coframe in the coordinates of a holomorphic chart is smooth on the target. -/
private theorem contDiffAt_modelCoframe (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) {w : E}
    (hw : w ∈ e.target) (j : Fin n) : ContDiffAt ℝ ∞ (g.modelCoframe b e.symm j) w := by
  refine ContDiffAt.sum fun k _ ↦ ContDiffAt.fun_smul ?_ contDiffAt_const
  exact (g.posDef_metricMatrix_symm hg b he hw).contDiffAt_upperCholesky_apply
    (eventually_of_mem (e.open_target.mem_nhds hw) fun y hy ↦
      (g.posDef_metricMatrix_symm hg b he hy).isHermitian)
    (g.contDiffAt_metricMatrix_apply b (contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.maximalAtlas_subset_restrictScalars ℝ he) hw)) j k

include hg in
/-- The coframe in the coordinates of a holomorphic chart, as a form on `E`, is smooth. -/
private theorem isContMDiffAt_modelCoframe (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) {w : E}
    (hw : w ∈ e.target) (j : Fin n) :
    RoughForm.IsContMDiffAt (I := 𝓘(ℝ, E)) ∞ (g.modelCoframe b e.symm j) w :=
  isContMDiffAt_of_contDiffAt_modelSpace (g.contDiffAt_modelCoframe hg b he hw j)

include hg in
/-- The unitary coframe of a holomorphic chart is smooth on the source of the chart. -/
theorem isContMDiffAt_unitaryCoframe (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    (hx : x ∈ e.source) (j : Fin n) : (g.unitaryCoframe b e j).IsContMDiffAt ∞ x :=
  (g.isContMDiffAt_modelCoframe hg b he (e.map_source hx) j).mpullback_form
    (contMDiffAt_of_mem_maximalAtlas (IsManifold.maximalAtlas_subset_restrictScalars ℝ he) hx)
    (by simp)

include hg in
/-- If the first derivative of the metric matrix of a holomorphic chart vanishes at a point, then so
does the exterior derivative of the unitary coframe of the chart. -/
theorem mextDeriv_unitaryCoframe_eq_zero (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    (hx : x ∈ e.source)
    (hd : ∀ j k, HasFDerivAt (𝕜 := ℝ) (fun w ↦ g.metricMatrix b e.symm w j k) 0 (e x))
    (j : Fin n) : mextDeriv (g.unitaryCoframe b e j) x = 0 := by
  have hex := e.map_source hx
  have hA (k : Fin n) :=
    (g.posDef_metricMatrix_symm hg b he hex).hasFDerivAt_upperCholesky_apply_zero
      (eventually_of_mem (e.open_target.mem_nhds hex) fun y hy ↦
        (g.posDef_metricMatrix_symm hg b he hy).isHermitian) hd j k
  have hθ : HasFDerivAt (𝕜 := ℝ) (g.modelCoframe b e.symm j) 0 (e x) := by
    have h := HasFDerivAt.fun_sum (u := Finset.univ)
      fun k _ ↦ (hA k).smul_const (coordinateForm₁ b k)
    simp only [ContinuousLinearMap.zero_smulRight, Finset.sum_const_zero] at h
    exact h
  have hθ' : mextDeriv (I := 𝓘(ℝ, E)) (M := E) (g.modelCoframe b e.symm j) (e x) = 0 := by
    refine (mextDeriv_eq_extDeriv _ _).trans ?_
    rw [extDeriv, hθ.fderiv]
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    refine (ContinuousAlternatingMap.alternatizeUncurryFin_apply _ _).trans (.trans ?_
      (zero_apply (F := E [⋀^Fin 2]→L[ℝ] ℂ) v).symm)
    simp
  rw [unitaryCoframe, ← mpullback_mextDeriv_at
    ((contMDiffAt_of_mem_maximalAtlas (IsManifold.maximalAtlas_subset_restrictScalars ℝ he)
      hx).of_le (by simp))
    ((g.isContMDiffAt_modelCoframe hg b he hex j).of_le (by simp))]
  ext v
  rw [mpullback_apply, hθ']
  simp

end Chart

section Fundamental

/-- The pairing `(a, c) ↦ Im (conj a * c) / 2`, whose wedge of a complex one-form with itself is
`(u, v) ↦ Im (conj (φ u) * φ v)`. -/
private def imPairing : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ ((2⁻¹ : ℝ) • Complex.imCLM)).comp
    ((ContinuousLinearMap.mul ℝ ℂ).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ))

private theorem imPairing_apply (a c : ℂ) : imPairing a c = 2⁻¹ * (conj a * c).im := by
  simp [imPairing]

variable {ι : Type*} [Fintype ι] {φ : ι → RoughForm 𝓘(ℝ, E) M ℂ 1} {p : M}

/-- If `φ` is a finite family of one-forms, differentiable at `p` and unitary near `p`, and all the
exterior derivatives `dφ j` vanish at `p`, then `dω` vanishes at `p`. The forms are not assumed to
have type `(1,0)`. -/
theorem mextDeriv_fundamentalForm_eq_zero_of_unitary [FiniteDimensional ℂ E]
    (hφ : ∀ j, (φ j).IsMDifferentiableAt p)
    (hu : ∀ᶠ x in 𝓝 p, ∀ u v : E, ∑ j, conj (φ j x ![u]) * φ j x ![v] =
      twoFormHermitianForm E (g.fundamentalForm hg).val x u v)
    (hd : ∀ j, mextDeriv (φ j) p = 0) : mextDeriv (g.fundamentalForm hg).val p = 0 := by
  classical
  let η (j : ι) : RoughForm 𝓘(ℝ, E) M ℝ 2 := (φ j).wedgeWith imPairing (φ j)
  have hη (j : ι) : DifferentiableWithinAt ℝ ((η j).inChartAt p) (range 𝓘(ℝ, E))
      (extChartAt 𝓘(ℝ, E) p p) := by
    have h := RoughForm.differentiableWithinAt_range_inChartAt_of_mdifferentiableAt _ (hφ j)
    exact RoughForm.differentiableWithinAt_inChartAt_wedgeWith imPairing h h
  have hηd (j : ι) : mextDeriv (η j) p = 0 := by
    ext v
    refine (mextDeriv_wedgeWith imPairing (hφ j) (hφ j) v).trans ?_
    rw [RoughForm.wedgeWith_apply, RoughForm.wedgeWith_apply, hd j]
    simp
  have hsum (s : Finset ι) : DifferentiableWithinAt ℝ ((∑ j ∈ s, η j).inChartAt p)
      (range 𝓘(ℝ, E)) (extChartAt 𝓘(ℝ, E) p p) ∧ mextDeriv (∑ j ∈ s, η j) p = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, RoughForm.inChartAt_zero]
      exact ⟨differentiableWithinAt_const _, congrFun mextDeriv_zero p⟩
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, RoughForm.inChartAt_add]
      exact ⟨(hη j).add ih.1, by rw [mextDeriv_add (hη j) ih.1, hηd j, ih.2, add_zero]⟩
  have hω : ∀ᶠ x in 𝓝 p, (g.fundamentalForm hg).val x = (∑ j, η j) x := by
    filter_upwards [hu] with x hx
    ext v
    obtain ⟨u, w, rfl⟩ : ∃ u w : E, v = ![u, w] := ⟨v 0, v 1, by ext i; fin_cases i <;> rfl⟩
    have h := congrArg Complex.im ((hx u w).trans (twoFormHermitianForm_def u w))
    have hηa (j : ι) : η j x ![u, w] = (conj (φ j x ![u]) * φ j x ![w]).im := by
      refine (RoughForm.wedgeWith_apply_one_one imPairing (φ j) (φ j) x u w).trans ?_
      rw [imPairing_apply, imPairing_apply]
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    refine h.symm.trans ?_
    rw [Complex.im_sum]
    refine (Finset.sum_congr rfl fun j _ ↦ (hηa j).symm).trans ?_
    rw [Finset.sum_apply]
    exact (sum_apply (F := E [⋀^Fin 2]→L[ℝ] ℝ) _ _ _).symm
  rw [mextDeriv_congr_of_eventuallyEq hω, (hsum _).2]

/-- **Unitary coframes with vanishing exterior derivative at a point.** For a Hermitian metric `g`
and a fixed point `p`, there are smooth one-forms `φ j` of type `(1,0)`, unitary near `p`, with
`dφ j = 0` at `p`, exactly when `dω` vanishes at `p`. -/
theorem exists_unitary_mextDeriv_eq_zero_iff [FiniteDimensional ℂ E] [T2Space M] (p : M) :
    (∃ φ : Fin (finrank ℂ E) → SmoothForm 𝓘(ℝ, E) M ℂ 1,
      (∀ j, (φ j).IsOfType (ofComplexManifold E M) 1 0) ∧
      (∀ᶠ x in 𝓝 p, ∀ u v : E, ∑ j, conj ((φ j).val x ![u]) * (φ j).val x ![v] =
        twoFormHermitianForm E (g.fundamentalForm hg).val x u v) ∧
      ∀ j, mextDeriv (φ j).val p = 0) ↔
      mextDeriv (g.fundamentalForm hg).val p = 0 := by
  constructor
  · rintro ⟨φ, -, hu, hd⟩
    exact g.mextDeriv_fundamentalForm_eq_zero_of_unitary hg
      (fun j ↦ (φ j).mdifferentiableAt p) hu hd
  · intro hω
    let b := finBasis ℂ E
    obtain ⟨e, he, hp, hp0, -, hd⟩ := (g.exists_mem_maximalAtlas_osculating_iff hg b p).2 hω
    -- Cut the unitary coframe of the osculating chart off away from `p`.
    obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) p).mem_iff.1
      (e.open_source.mem_nhds hp)
    have hs (j : Fin (finrank ℂ E)) : IsSmoothForm 𝓘(ℝ, E) ∞ (⇑χ • g.unitaryCoframe b e j) :=
      (isSmoothForm_def _ _).2 (ContMDiffOn.smul_section_of_tsupport χ.contMDiff.contMDiffOn
        e.open_source hχ fun x hx ↦
          (g.isContMDiffAt_unitaryCoframe hg b he hx j).contMDiffWithinAt)
    have hχ1 (j : Fin (finrank ℂ E)) :
        ∀ᶠ x in 𝓝 p, (⇑χ • g.unitaryCoframe b e j) x = g.unitaryCoframe b e j x := by
      filter_upwards [χ.eventuallyEq_one] with x hx
      rw [Pi.smul_apply', hx, Pi.one_apply, one_smul]
    have ht (j : Fin (finrank ℂ E)) (x : M) : ((⇑χ • g.unitaryCoframe b e j) x).IsOfType
        ((ofComplexManifold E M).toEndomorphism x) 1 0 := by
      have hx' : (⇑χ • g.unitaryCoframe b e j) x = (χ x : ℂ) • g.unitaryCoframe b e j x :=
        (Complex.coe_smul (E := E [⋀^Fin 1]→L[ℝ] ℂ) (χ x) _).symm
      rw [hx']
      by_cases hx : x ∈ e.source
      · exact (g.isOfType_unitaryCoframe b he hx j).smul _
      · have h0 : (0 : ℂ) • g.unitaryCoframe b e j x = 0 :=
          zero_smul (A := E [⋀^Fin 1]→L[ℝ] ℂ) ℂ _
        rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hχ h), Complex.ofReal_zero, h0]
        exact ContinuousAlternatingMap.isOfType_zero_iff.2 rfl
    refine ⟨fun j ↦ ⟨_, (hs j).mem_smoothBundleForms⟩,
      fun j ↦ SmoothForm.isOfType_iff_forall.2 ⟨rfl, ht j⟩, ?_, fun j ↦ ?_⟩
    · filter_upwards [eventually_all.2 hχ1, e.open_source.mem_nhds hp] with x hx hxs u v
      simp_rw [hx]
      exact g.sum_conj_unitaryCoframe_mul_unitaryCoframe hg b he hxs u v
    · rw [mextDeriv_congr_of_eventuallyEq (hχ1 j)]
      exact g.mextDeriv_unitaryCoframe_eq_zero hg b he hp (hp0.symm ▸ hd) j

end Fundamental

section Flat

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- For the flat metric `Re ⟪u, v⟫` of a finite-dimensional complex inner product space, such as
`ℂⁿ`, the unitary coframe of the identity chart and an orthonormal basis consists of the
differentials `dw j` of the coordinates. -/
theorem unitaryCoframe_refl_apply_of_inner_eq {n : ℕ}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, V) ∞ V (fun x : V ↦ TangentSpace 𝓘(ℝ, V) x)}
    (hg : ∀ x (u v : V), g.inner x u v = (Inner.inner ℂ u v).re)
    (b : OrthonormalBasis (Fin n) ℂ V) (j : Fin n) (x v : V) :
    g.unitaryCoframe b.toBasis (.refl V) j x ![v] = b.repr v j := by
  have hd : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (OpenPartialHomeomorph.refl V) x v = v := by
    rw [OpenPartialHomeomorph.refl_apply]
    exact DFunLike.congr_fun mfderiv_id v
  refine (g.unitaryCoframe_apply_of_metricMatrix_eq_one b.toBasis (e := .refl V)
    (metricMatrix_id_eq_one_of_inner_eq hg (by simp) x) j v).trans ?_
  rw [hd]
  simp

end Flat

end Bundle.ContMDiffRiemannianMetric

namespace TauCeti

variable {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}

/-- **A Hermitian metric is Kähler exactly when at every point `p` it has a smooth unitary
coframe of type `(1,0)` whose exterior derivatives vanish at `p`.** -/
theorem isKahlerMetric_iff_forall_exists_unitary [FiniteDimensional ℂ E] [T2Space M]
    (hg : ∀ x (v w : E), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w) :
    IsKahlerMetric g ↔ ∀ p, ∃ φ : Fin (finrank ℂ E) → SmoothForm 𝓘(ℝ, E) M ℂ 1,
      (∀ j, (φ j).IsOfType (ofComplexManifold E M) 1 0) ∧
      (∀ᶠ x in 𝓝 p, ∀ u v : E, ∑ j, conj ((φ j).val x ![u]) * (φ j).val x ![v] =
        twoFormHermitianForm E (g.fundamentalForm hg).val x u v) ∧
      ∀ j, mextDeriv (φ j).val p = 0 := by
  simp_rw [g.exists_unitary_mextDeriv_eq_zero_iff hg]
  exact ⟨fun h ↦ congrFun ((SmoothForm.isClosed_def _).1 h.isClosed_fundamentalForm),
    fun h ↦ ⟨hg, (SmoothForm.isClosed_def _).2 (funext h)⟩⟩

end TauCeti
