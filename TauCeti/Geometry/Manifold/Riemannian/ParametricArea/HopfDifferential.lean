/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
public import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Basic
import TauCeti.Analysis.Calculus.FDeriv.RestrictScalars
import TauCeti.Analysis.Complex.OperatorNorm
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.Riemannian.MapEnergy.Density

/-!
# The Hopf differential and parametric area

At differentiability points of a map from the complex plane to a Riemannian manifold,
the Hopf differential `φ dz²` is the (2, 0) part of the pullback metric.
Its coefficient vanishes precisely when the map is weakly conformal at such a point.
At points of nondifferentiability the totalized differential and coefficient are zero.

* `MDifferentiableAt.hopfDifferential_comp_right` gives the quadratic transformation law for a
  holomorphic change of parameter. Target isometries preserve the coefficient.
* `TauCeti.hopfDifferential_eq_wirtingerDeriv_mul_conj` identifies the coefficient for a
  flat complex target with `f_z` times the conjugate of `f_{\bar z}`.
* `TauCeti.hopfDifferential_mul_add_mul_conj`: the real-linear map `z ↦ a z + b (conj z)` of the
  flat plane has Hopf differential `a (conj b)`, which fixes the normalisation.
* `OrthonormalBasis.riemannianJacobian_eq_sqrt_sub_hopfDifferential` computes the area density as
  `√(e² - 4‖φ‖²)` for the Dirichlet energy density `e`.
* `IsOpen.ae_hopfDifferential_eq_zero_of_parametricAreaOn_eq` gives the equality case of
  the area-energy inequality for a `C¹` map into a manifold with continuous metric,
  assuming finite energy on the chosen subset of the planar domain.
  The stretch `x + iy ↦ 2x + iy` on the whole plane shows why finiteness matters.

## References

* H. Pan and M. Wolf, *Ray structures on Teichmüller space*, §3.2, after (3.1)
  (arXiv:2206.01371v3), for the coefficient convention.
* N. Sagman and P. Smillie, *Unstable minimal surfaces in symmetric spaces of non-compact
  type*, §2.2, (6)–(7) (arXiv:2208.04885v2), for the area and energy formulas.
-/

public noncomputable section

open Bundle Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Manifold Topology

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)] {f : ℂ → N} {z : ℂ}

variable (J) in
/-- The coefficient of the Hopf differential of `f` in the coordinate `z = x + iy`.
We use `∂_z = (∂_x - i∂_y)/2` and extend the metric complex bilinearly.
As with `mfderiv`, the value at a point of nondifferentiability is zero. -/
def _root_.ModelWithCorners.hopfDifferential (f : ℂ → N) (z : ℂ) : ℂ :=
  let D := mfderiv 𝓘(ℝ, ℂ) J f z
  ⟨(‖D (1 : ℂ)‖ ^ 2 - ‖D Complex.I‖ ^ 2) / 4, -⟪D (1 : ℂ), D Complex.I⟫_ℝ / 2⟩

open ModelWithCorners (hopfDifferential)

namespace TauCeti

/-- The Hopf coefficient in terms of the two columns of the differential. -/
theorem hopfDifferential_def (f : ℂ → N) (z : ℂ) :
    hopfDifferential J f z =
      let D := mfderiv 𝓘(ℝ, ℂ) J f z
      ⟨(‖D (1 : ℂ)‖ ^ 2 - ‖D Complex.I‖ ^ 2) / 4, -⟪D (1 : ℂ), D Complex.I⟫_ℝ / 2⟩ :=
  (rfl)

/-- The real part records the difference of the squared column lengths. -/
@[simp] theorem hopfDifferential_re (f : ℂ → N) (z : ℂ) :
    (hopfDifferential J f z).re = (‖mfderiv 𝓘(ℝ, ℂ) J f z (1 : ℂ)‖ ^ 2 -
      ‖mfderiv 𝓘(ℝ, ℂ) J f z Complex.I‖ ^ 2) / 4 := by
  rw [hopfDifferential_def]

/-- The imaginary part records the mixed term of the pullback metric. -/
@[simp] theorem hopfDifferential_im (f : ℂ → N) (z : ℂ) :
    (hopfDifferential J f z).im =
      -⟪mfderiv 𝓘(ℝ, ℂ) J f z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) J f z Complex.I⟫_ℝ / 2 := by
  rw [hopfDifferential_def]

/-- The squared modulus of the Hopf differential: `16|φ|² = (|f_x|² − |f_y|²)² + 4 h(f_x, f_y)²`. -/
theorem sixteen_mul_norm_sq_hopfDifferential (f : ℂ → N) (z : ℂ) :
    16 * ‖hopfDifferential J f z‖ ^ 2 =
      (‖mfderiv 𝓘(ℝ, ℂ) J f z (1 : ℂ)‖ ^ 2 - ‖mfderiv 𝓘(ℝ, ℂ) J f z Complex.I‖ ^ 2) ^ 2 +
        4 * ⟪mfderiv 𝓘(ℝ, ℂ) J f z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) J f z Complex.I⟫_ℝ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, hopfDifferential_re, hopfDifferential_im]
  ring

/-- The Hopf differential vanishes exactly when the columns of the totalized
differential are orthogonal and have equal length, possibly zero. At differentiability
points these columns are the two partial derivatives. -/
theorem hopfDifferential_eq_zero_iff :
    hopfDifferential J f z = 0 ↔
      ⟪mfderiv 𝓘(ℝ, ℂ) J f z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) J f z Complex.I⟫_ℝ = 0 ∧
        ‖mfderiv 𝓘(ℝ, ℂ) J f z (1 : ℂ)‖ = ‖mfderiv 𝓘(ℝ, ℂ) J f z Complex.I‖ := by
  rw [Complex.ext_iff, hopfDifferential_re, hopfDifferential_im]
  simp [div_eq_zero_iff, sub_eq_zero, sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), and_comm]

/-- The Hopf coefficient vanishes wherever the differential vanishes, in particular
at branch points. -/
theorem hopfDifferential_eq_zero_of_mfderiv_eq_zero (h : mfderiv 𝓘(ℝ, ℂ) J f z = 0) :
    hopfDifferential J f z = 0 := by
  rw [hopfDifferential_eq_zero_iff, h]
  exact ⟨inner_zero_left _, rfl⟩

/-- At a point of nondifferentiability the totalized Hopf coefficient is zero. -/
theorem hopfDifferential_of_not_mdifferentiableAt (hf : ¬MDifferentiableAt 𝓘(ℝ, ℂ) J f z) :
    hopfDifferential J f z = 0 :=
  hopfDifferential_eq_zero_of_mfderiv_eq_zero (mfderiv_zero_of_not_mdifferentiableAt hf)

/-- Constant maps have zero Hopf differential. -/
@[simp] theorem hopfDifferential_const (p : N) : hopfDifferential J (fun _ ↦ p) = 0 :=
  funext fun _ ↦ hopfDifferential_eq_zero_of_mfderiv_eq_zero mfderiv_const

/-- The Hopf differential depends only on the germ of the map. -/
theorem _root_.Filter.EventuallyEq.hopfDifferential_eq {g : ℂ → N} (h : f =ᶠ[𝓝 z] g) :
    hopfDifferential J f z = hopfDifferential J g z := by
  rw [hopfDifferential_def, hopfDifferential_def, h.mfderiv_eq, h.eq_of_nhds]
  -- The transport inserted by `mfderiv_eq` is the identity on the common tangent space.
  rfl

section Composition

variable {E' H' P : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {K : ModelWithCorners ℝ E' H'} [TopologicalSpace P] [ChartedSpace H' P]
  [RiemannianBundle (fun y : P ↦ TangentSpace K y)]

/-- Postcomposition by a map that scales the metric by `c` at `f z` multiplies the Hopf
coefficient by `c`. This includes conformal parametrizations of the target. -/
theorem _root_.MDifferentiableAt.hopfDifferential_comp_left_of_inner_mfderiv {g : N → P} {c : ℝ}
    (hg : MDifferentiableAt J K g (f z)) (hf : MDifferentiableAt 𝓘(ℝ, ℂ) J f z)
    (h : ∀ v w, ⟪mfderiv J K g (f z) v, mfderiv J K g (f z) w⟫_ℝ = c * ⟪v, w⟫_ℝ) :
    hopfDifferential K (g ∘ f) z = c • hopfDifferential J f z := by
  have hd (v : ℂ) : mfderiv 𝓘(ℝ, ℂ) K (g ∘ f) z v =
      mfderiv J K g (f z) (mfderiv 𝓘(ℝ, ℂ) J f z v) := mfderiv_comp_apply z hg hf v
  apply Complex.ext <;>
    simp only [hopfDifferential_re, hopfDifferential_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul, ← real_inner_self_eq_norm_sq, hd, h] <;> ring

/-- Target isometries preserve the Hopf differential, even at points where the
differential is zero by convention. -/
@[simp] theorem RiemannianIsometry.hopfDifferential_comp_left (g : RiemannianIsometry J K N P)
    (f : ℂ → N) (z : ℂ) : hopfDifferential K (g ∘ f) z = hopfDifferential J f z := by
  -- Evaluate the chain rule on model vectors, identifying the source tangent space with ℂ.
  have h (v : ℂ) : mfderiv 𝓘(ℝ, ℂ) K (g ∘ f) z v =
      mfderiv J K g (f z) (mfderiv 𝓘(ℝ, ℂ) J f z v) := by
    exact DFunLike.congr_fun
      (g.toDiffeomorph.mfderiv_diffeomorph_comp (K := 𝓘(ℝ, ℂ)) (by simp) f z) v
  simp only [hopfDifferential_def, h, g.norm_mfderiv, g.inner_mfderiv]

/-- The transformation law for a quadratic differential under a holomorphic change of
parameter. It also applies at a critical point of the parameter map. -/
theorem _root_.MDifferentiableAt.hopfDifferential_comp_right {g : ℂ → ℂ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) J f (g z))
    (hg : DifferentiableAt ℂ g z) :
    hopfDifferential J (f ∘ g) z = deriv g z ^ 2 * hopfDifferential J f (g z) := by
  let D : ℂ →L[ℝ] TangentSpace J (f (g z)) := mfderiv 𝓘(ℝ, ℂ) J f (g z)
  -- Read the source tangent vectors in the model space for the real-linear expansion.
  have hD (v : ℂ) : mfderiv 𝓘(ℝ, ℂ) J f (g z) v = D v := rfl
  have hd (v : ℂ) : mfderiv 𝓘(ℝ, ℂ) J (f ∘ g) z v = D (v * deriv g z) := by
    refine (mfderiv_comp_apply z hf (hg.restrictScalars ℝ).mdifferentiableAt v).trans ?_
    rw [mfderiv_eq_fderiv]
    -- In the model space the two `fromTangentSpace` maps are identities on vectors.
    exact congrArg D (hg.fderiv_restrictScalars_eq_smul_deriv ℝ v)
  have hx := (hd 1).trans (D.apply_eq_re_smul_one_add_im_smul_I _)
  have hy := (hd Complex.I).trans (D.apply_eq_re_smul_one_add_im_smul_I _)
  simp only [one_mul, Complex.I_mul_re, Complex.I_mul_im] at hx hy
  apply Complex.ext <;>
    simp only [hopfDifferential_re, hopfDifferential_im, hx, hy, hD, pow_two (deriv g z),
      Complex.mul_re, Complex.mul_im, ← real_inner_self_eq_norm_sq, inner_add_left,
      inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (D 1) (D Complex.I)] <;> ring

end Composition

section Plane

/-- For a flat complex target, the Hopf coefficient is `f_z` times the complex conjugate
of `f_{\bar z}`. Together with the metric scaling law this gives the
formula in a conformal target chart. -/
theorem hopfDifferential_eq_wirtingerDeriv_mul_conj (u : ℂ → ℂ) (z : ℂ) :
    hopfDifferential 𝓘(ℝ, ℂ) u z = wirtingerDeriv u z 1 * conj (conjWirtingerDeriv u z 1) := by
  have h (v w : ℂ) : ⟪mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) u z v, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) u z w⟫_ℝ =
      (fderiv ℝ u z w * conj (fderiv ℝ u z v)).re := by
    refine (Manifold.inner_mfderiv_eq_inner_mvfderiv u z v w).trans ?_
    have hv (a : ℂ) : mvfderiv 𝓘(ℝ, ℂ) u z a = fderiv ℝ u z a :=
      mvfderiv_eq_fderiv_apply u z a
    rw [hv, hv, Complex.inner]
  rw [wirtingerDeriv_apply, conjWirtingerDeriv_apply]
  apply Complex.ext <;>
    simp only [hopfDifferential_re, hopfDifferential_im, ← real_inner_self_eq_norm_sq, h,
      smul_eq_mul, mul_one] <;>
    norm_num [Complex.inv_re, Complex.inv_im, Complex.normSq_apply] <;> ring

/-- **The Hopf differential of a real-linear map of the flat plane.** Every real-linear map of `ℂ`
is `z ↦ a z + b (conj z)`, with Wirtinger derivatives `a` and `b`, and its Hopf differential is
`a (conj b)`. For instance `(x, y) ↦ (2x, y)`, which is `z ↦ (3/2) z + (1/2) (conj z)`, has Hopf
differential `3/4`. -/
theorem hopfDifferential_mul_add_mul_conj (a b w : ℂ) :
    hopfDifferential 𝓘(ℝ, ℂ) (fun z ↦ a * z + b * conj z) w = a * conj b := by
  have h : (fun z ↦ a * z + b * conj z) = wirtingerPartsCLM a b := by
    funext z
    simp [mul_comm]
  rw [h, hopfDifferential_eq_wirtingerDeriv_mul_conj]
  simp

/-- A holomorphic map of planar domains has vanishing Hopf coefficient. -/
@[simp] theorem _root_.DifferentiableAt.hopfDifferential_eq_zero {u : ℂ → ℂ}
    (hu : DifferentiableAt ℂ u z) : hopfDifferential 𝓘(ℝ, ℂ) u z = 0 := by
  simp [hopfDifferential_eq_wirtingerDeriv_mul_conj, hu.conjWirtingerDeriv_eq_zero]

end Plane

end TauCeti

open TauCeti

section Area

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Dirichlet energy density of a map from `ℂ` is `e = ½(|f_x|² + |f_y|²)`. -/
theorem TauCeti.mapDirichletEnergyDensity_eq_norm_sq_add_norm_sq_div_two (f : ℂ → N) (z : ℂ) :
    mapDirichletEnergyDensity J f z =
      (‖mfderiv 𝓘(ℝ, ℂ) J f z (1 : ℂ)‖ ^ 2 + ‖mfderiv 𝓘(ℝ, ℂ) J f z Complex.I‖ ^ 2) / 2 := by
  rw [mapDirichletEnergyDensity_eq_sum Complex.orthonormalBasisOneI, Fin.sum_univ_two]
  simp

/-- The squared area density is the squared energy density minus four times the squared
norm of the Hopf coefficient. The Jacobian may be read in any orthonormal basis. -/
theorem _root_.OrthonormalBasis.riemannianJacobian_sq_eq_sub_hopfDifferential
    (b : OrthonormalBasis ι ℝ ℂ) (f : ℂ → N) (z : ℂ) :
    riemannianJacobian (I := J) b.toBasis f z ^ 2 =
      mapDirichletEnergyDensity J f z ^ 2 - 4 * ‖hopfDifferential J f z‖ ^ 2 := by
  have hb : riemannianJacobian (I := J) b.toBasis f z =
      riemannianJacobian (I := J) Complex.orthonormalBasisOneI.toBasis f z := by
    simp only [riemannianJacobian_eq_normDet]
  rw [hb, riemannianJacobian_eq_sqrt_det_gram, Real.sq_sqrt (Matrix.posSemidef_gram ℝ _).det_nonneg]
  rw [mapDirichletEnergyDensity_eq_sum Complex.orthonormalBasisOneI, Fin.sum_univ_two]
  rw [Complex.sq_norm, Complex.normSq_apply, hopfDifferential_re, hopfDifferential_im]
  simp only [Matrix.det_fin_two, Matrix.gram_apply, OrthonormalBasis.coe_toBasis,
    Complex.coe_orthonormalBasisOneI, Matrix.cons_val_zero, Matrix.cons_val_one,
    real_inner_self_eq_norm_sq, real_inner_comm _ (mfderiv 𝓘(ℝ, ℂ) J f z (1 : ℂ))]
  ring

/-- The area density in a complex coordinate is `√(e² - 4‖φ‖²)`. -/
theorem _root_.OrthonormalBasis.riemannianJacobian_eq_sqrt_sub_hopfDifferential
    (b : OrthonormalBasis ι ℝ ℂ) (f : ℂ → N) (z : ℂ) :
    riemannianJacobian (I := J) b.toBasis f z =
      Real.sqrt (mapDirichletEnergyDensity J f z ^ 2 - 4 * ‖hopfDifferential J f z‖ ^ 2) := by
  rw [← b.riemannianJacobian_sq_eq_sub_hopfDifferential,
    Real.sqrt_sq (riemannianJacobian_nonneg _ _ _)]

/-- Twice the norm of the Hopf coefficient is bounded by the energy density. -/
theorem TauCeti.two_mul_norm_hopfDifferential_le (f : ℂ → N) (z : ℂ) :
    2 * ‖hopfDifferential J f z‖ ≤ mapDirichletEnergyDensity J f z := by
  have h := OrthonormalBasis.riemannianJacobian_sq_eq_sub_hopfDifferential (J := J)
    Complex.orthonormalBasisOneI f z
  have hJ := sq_nonneg (riemannianJacobian (I := J) Complex.orthonormalBasisOneI.toBasis f z)
  rw [h] at hJ
  exact le_of_sq_le_sq (by nlinarith only [hJ]) (mapDirichletEnergyDensity_nonneg _ _)

/-- Equality of the two densities is equivalent to vanishing of the Hopf differential. -/
theorem
    OrthonormalBasis.riemannianJacobian_eq_mapDirichletEnergyDensity_iff_hopfDifferential_eq_zero
    (b : OrthonormalBasis ι ℝ ℂ) (f : ℂ → N) (z : ℂ) :
    riemannianJacobian (I := J) b.toBasis f z = mapDirichletEnergyDensity J f z ↔
      hopfDifferential J f z = 0 := by
  rw [← sq_eq_sq₀ (riemannianJacobian_nonneg _ _ _) (mapDirichletEnergyDensity_nonneg _ _),
    b.riemannianJacobian_sq_eq_sub_hopfDifferential]
  simp

end Area

section Integral

variable {s U : Set ℂ}

/-- Vanishing of the Hopf coefficient almost everywhere suffices for equality of area and
energy, even when both are infinite. -/
theorem
    Filter.Eventually.parametricAreaOn_eq_mapDirichletEnergyOn_of_ae_hopfDifferential_eq_zero
    (h : ∀ᵐ z ∂volume.restrict s, hopfDifferential J f z = 0) :
    parametricAreaOn J f s = mapDirichletEnergyOn J f s := by
  apply parametricAreaOn_eq_mapDirichletEnergyOn_of_ae Complex.orthonormalBasisOneI
  simpa only [Complex.coe_orthonormalBasisOneI, Matrix.cons_val_zero, Matrix.cons_val_one,
    hopfDifferential_eq_zero_iff] using h

/-- With an a.e. measurable energy density, the only other way that area can equal energy
besides a.e. vanishing of the totalized Hopf coefficient is that the area itself is infinite. -/
theorem
    AEMeasurable.parametricAreaOn_eq_mapDirichletEnergyOn_iff_eq_top_or_ae_hopfDifferential_eq_zero
    (hm : AEMeasurable (mapDirichletEnergyDensity J f) (volume.restrict s)) :
    parametricAreaOn J f s = mapDirichletEnergyOn J f s ↔
      parametricAreaOn J f s = ⊤ ∨ ∀ᵐ z ∂volume.restrict s, hopfDifferential J f z = 0 := by
  rw [hm.parametricAreaOn_eq_mapDirichletEnergyOn_iff_eq_top_or_ae_eq Complex.orthonormalBasisOneI]
  let b := Complex.orthonormalBasisOneI
  exact or_congr_right <| eventually_congr (Eventually.of_forall fun z ↦
    b.riemannianJacobian_eq_mapDirichletEnergyDensity_iff_hopfDifferential_eq_zero f z)

variable [IsManifold J 1 N] [IsContinuousRiemannianBundle E (fun y : N ↦ TangentSpace J y)]

/-- A `C¹` map has continuous Hopf differential on an open set for a continuous metric. -/
theorem _root_.ContMDiffOn.continuousOn_hopfDifferential
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) J 1 f U) (hU : IsOpen U) :
    ContinuousOn (hopfDifferential J f) U := by
  have : IsContMDiffRiemannianBundle J 0 E (fun y : N ↦ TangentSpace J y) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  have h (v w : ℂ) := (hf.contDiffOn_inner_mfderiv (m := 0) (by simp) hU v w).continuousOn
  have hr : ContinuousOn (fun z ↦ (hopfDifferential J f z).re) U := by
    simp only [hopfDifferential_re, ← real_inner_self_eq_norm_sq]
    exact ((h 1 1).sub (h Complex.I Complex.I)).div_const _
  have hi : ContinuousOn (fun z ↦ (hopfDifferential J f z).im) U := by
    simp only [hopfDifferential_im]
    exact (h 1 Complex.I).neg.div_const _
  exact (hr.ofReal.add (hi.ofReal.mul continuousOn_const)).congr
    fun z _ ↦ (Complex.re_add_im (hopfDifferential J f z)).symm

/-- On any subset of an open set where `f` is `C¹`, equality of area and finite energy
forces the Hopf differential to vanish almost everywhere. -/
theorem _root_.IsOpen.ae_hopfDifferential_eq_zero_of_parametricAreaOn_eq
    (hU : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ, ℂ) J 1 f U) (hsU : s ⊆ U)
    (hE : mapDirichletEnergyOn J f s ≠ ⊤)
    (hA : parametricAreaOn J f s = mapDirichletEnergyOn J f s) :
    ∀ᵐ z ∂volume.restrict s, hopfDifferential J f z = 0 := by
  have hc : ContinuousOn (mapDirichletEnergyDensity J f) U := by
    have : IsContinuousRiemannianBundle ℂ (fun z : ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) z) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, ℂ)) (n := 1)
    rw [← funext (Manifold.energyDensity_eq_mapDirichletEnergyDensity (J := J) f)]
    exact fun z hz ↦
      (hf.contMDiffAt (hU.mem_nhds hz)).continuousAt_energyDensity.continuousWithinAt
  have hm := (hc.aemeasurable (μ := volume) hU.measurableSet).mono_measure
    (Measure.restrict_mono_set _ hsU)
  have h :=
    hm.parametricAreaOn_eq_mapDirichletEnergyOn_iff_eq_top_or_ae_hopfDifferential_eq_zero.mp hA
  exact h.resolve_left (hA ▸ hE)

/-- On an open set, continuity upgrades the equality case to pointwise vanishing. -/
theorem _root_.IsOpen.hopfDifferential_eqOn_zero_of_parametricAreaOn_eq
    (hU : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ, ℂ) J 1 f U)
    (hE : mapDirichletEnergyOn J f U ≠ ⊤)
    (hA : parametricAreaOn J f U = mapDirichletEnergyOn J f U) :
    EqOn (hopfDifferential J f) 0 U :=
  Measure.eqOn_open_of_ae_eq
    (hU.ae_hopfDifferential_eq_zero_of_parametricAreaOn_eq hf Subset.rfl hE hA)
    hU (hf.continuousOn_hopfDifferential hU) continuousOn_const

end Integral

namespace TauCeti

/-- A real-linear map can have infinite area and energy with nowhere vanishing Hopf
coefficient. The witness is the stretch `x + iy ↦ 2x + iy`, whose coefficient is `3/4`. -/
theorem exists_parametricAreaOn_eq_top_and_hopfDifferential_ne_zero :
    ∃ u : ℂ →L[ℝ] ℂ, parametricAreaOn 𝓘(ℝ, ℂ) u univ = ⊤ ∧
      mapDirichletEnergyOn 𝓘(ℝ, ℂ) u univ = ⊤ ∧ ∀ z, hopfDifferential 𝓘(ℝ, ℂ) u z ≠ 0 := by
  let u := wirtingerPartsCLM (3 / 2 : ℂ) (1 / 2)
  have hφ (z : ℂ) : hopfDifferential 𝓘(ℝ, ℂ) u z = 3 / 4 := by
    norm_num [hopfDifferential_eq_wirtingerDeriv_mul_conj, u, map_ofNat]
  have hx : u 1 = 2 := by norm_num [u]
  have hy : u Complex.I = Complex.I := by
    simp [u]
    ring
  have he (z : ℂ) : mapDirichletEnergyDensity 𝓘(ℝ, ℂ) u z = 5 / 2 := by
    rw [← Manifold.energyDensity_eq_mapDirichletEnergyDensity, u.energyDensity_eq,
      UnitarilyInvariantSeminorm.sq_frobenius_apply Complex.orthonormalBasisOneI, Fin.sum_univ_two]
    norm_num [Complex.coe_orthonormalBasisOneI, hx, hy]
  have ha : parametricAreaOn 𝓘(ℝ, ℂ) u univ = ⊤ := by
    rw [parametricAreaOn_eq_lintegral Complex.orthonormalBasisOneI]
    simp only [OrthonormalBasis.riemannianJacobian_eq_sqrt_sub_hopfDifferential, he, hφ]
    norm_num [Complex.norm_div, ENNReal.mul_top]
  refine ⟨u, ha, top_unique ?_, fun z ↦ by rw [hφ]; norm_num⟩
  rw [← ha]
  exact parametricAreaOn_le_mapDirichletEnergyOn Complex.orthonormalBasisOneI u univ

end TauCeti
