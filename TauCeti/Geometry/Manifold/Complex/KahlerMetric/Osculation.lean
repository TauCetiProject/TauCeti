/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.KahlerMetric
public import TauCeti.Geometry.Manifold.Complex.TwoFormHermitianForm
import TauCeti.Analysis.Complex.HermitianOsculation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.AlgebraTower
import TauCeti.Analysis.Calculus.FDeriv.Remainder
import TauCeti.Geometry.Manifold.Complex.InverseFunction
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.LocalDiffeomorph.ChartPullback
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.OpensModelSpace

/-!
# Osculating holomorphic coordinates

Let `g` be a smooth Hermitian metric on a complex manifold `M` modelled on `E`, with fundamental
form `ω(u, v) = g(i u, v)`. In a parametrization `ψ : E → M` and a basis `b` of `E`, the metric has
the matrix `H = (h(∂_j, ∂_k))` for the Hermitian form `h(u, v) = g(u, v) + i ω(u, v)`, which is
conjugate linear in the first slot.

For a fixed point `p`, there are holomorphic coordinates centred at `p` with `H(0) = 1` and
vanishing real derivative `dH(0) = 0` exactly when `dω` vanishes at `p`. No condition is imposed at
other points. So the metric is Kähler exactly when such coordinates exist at every point.

The coordinates are found in two steps. A complex linear change makes `H(0)` the identity. In
coordinates `z` centred at `p`, the quadratic change `z(w) = w - ½ Γ(w, w)` then removes the first
derivative of `H`, where `Γ` is the complex bilinear map with
`2 g₀(u, Γ(x, v)) = A(x, u, v) + A(i x, i u, v)` for the first derivative `A` of the metric. This
change has differential `v ↦ v - Γ(w, v)` because `Γ` is symmetric, and the symmetry of `Γ` is the
condition `dω = 0` at `p`. The linear algebra is in
`TauCeti.Analysis.Complex.HermitianOsculation`.

## Main definitions

* `Bundle.ContMDiffRiemannianMetric.coordinateForm`: the metric pulled back along a map `ψ : E → M`,
  as a field of real bilinear forms on `E`.
* `Bundle.ContMDiffRiemannianMetric.hermitianMatrix`: the matrix of `h = g + i ω` in the
  coordinates given by `ψ` and a family of vectors of `E`.

## Main results

* `Bundle.ContMDiffRiemannianMetric.mextDeriv_fundamentalForm_apply_mfderiv`: `dω` in a holomorphic
  chart, through the first derivative of the metric.
* `Bundle.ContMDiffRiemannianMetric.mextDeriv_fundamentalForm_eq_zero_iff`: `dω = 0` at a point as
  a cyclic condition on the first derivative of the metric in a holomorphic chart.
* `Bundle.ContMDiffRiemannianMetric.exists_mem_maximalAtlas_quadratic`: the quadratic change of
  holomorphic coordinates that removes the first derivative of the metric at a point where `dω`
  vanishes.
* `Bundle.ContMDiffRiemannianMetric.exists_mem_maximalAtlas_osculating_iff`: osculating holomorphic
  coordinates exist at `p` exactly when `dω` vanishes at `p`.
* `Bundle.ContMDiffRiemannianMetric.exists_norm_hermitianMatrix_sub_one_le`: in osculating
  coordinates, the entries of `H(w) - 1` are bounded by `C ‖w‖²` on a ball.
* `TauCeti.isKahlerMetric_iff_forall_exists_osculating`: a Hermitian metric is Kähler exactly when
  osculating holomorphic coordinates exist at every point.
* `Bundle.ContMDiffRiemannianMetric.hermitianMatrix_id_of_inner_eq`: for the flat metric of a
  complex inner product space, `H = 1` in every orthonormal basis.

## References

* W. Ballmann, *Lectures on Kähler Manifolds*, Theorem 4.17, pp. 47–48,
  <https://people.maths.ox.ac.uk/joyce/Nairobi2019/BallmannKahlerManifolds.pdf>.
-/

public section

noncomputable section

open Bundle Filter Function Module Set TauCeti
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- A holomorphic chart is a chart of the underlying real manifold. -/
private theorem mem_maximalAtlas_real {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M := by
  simpa only [modelWithCornersSelf_restrictScalars] using
    IsManifold.maximalAtlas_subset_restrictScalars ℝ he

/-- The inverse of a holomorphic chart is a smooth map of real manifolds. -/
private theorem contMDiffAt_symm_real {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) {w : E} (hw : w ∈ e.target) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm w :=
  contMDiffAt_symm_of_mem_maximalAtlas (mem_maximalAtlas_real he) hw

namespace Bundle.ContMDiffRiemannianMetric

section Smooth

variable [IsManifold 𝓘(ℂ, E) ∞ M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))

/-- The metric `g` read in the coordinates given by a map `ψ : E → M`: at `w`, the real bilinear
form `(u, v) ↦ g(dψ_w u, dψ_w v)` on `E`. For a chart `e` one takes `ψ = e.symm`. -/
def coordinateForm (ψ : E → M) (w : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  ContinuousLinearMap.pullbackBilinL (V := E) (W := E) (G := ℝ)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ w) (g.inner (ψ w))

/-- The value of the metric in the coordinates given by `ψ`. -/
theorem coordinateForm_apply (ψ : E → M) (w u v : E) :
    g.coordinateForm ψ w u v = g.inner (ψ w) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ w u)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ w v) :=
  ContinuousLinearMap.pullbackBilinL_apply (V := E) (W := E) _ _ u v

/-- The metric in coordinates is symmetric. -/
theorem coordinateForm_comm (ψ : E → M) (w u v : E) :
    g.coordinateForm ψ w u v = g.coordinateForm ψ w v u := by
  rw [coordinateForm_apply, coordinateForm_apply]
  exact g.symm _ _ _

/-- The metric in coordinates is positive definite where `ψ` is an immersion. -/
theorem coordinateForm_apply_self_pos {ψ : E → M} {w : E}
    (hψ : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ w)) {v : E} (hv : v ≠ 0) :
    0 < g.coordinateForm ψ w v v := by
  rw [coordinateForm_apply]
  exact g.pos _ _ fun h ↦ hv (hψ (h.trans (map_zero _).symm))

variable {g} in
/-- In holomorphic coordinates, a Hermitian metric is invariant under multiplication by `i`. -/
theorem coordinateForm_I_smul_I_smul
    (hg : ∀ x (v w : E), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w)
    {ψ : E → M} {w : E} (hψ : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) ψ w) (u v : E) :
    g.coordinateForm ψ w (Complex.I • u) (Complex.I • v) = g.coordinateForm ψ w u v := by
  have h := hψ.mfderiv_modelWithCornersSelf_smul ℝ Complex.I
  rw [coordinateForm_apply, coordinateForm_apply]
  exact (congrArg₂ (fun a b ↦ g.inner (ψ w) a b) (h u) (h v)).trans (hg _ _ _)

/-- The metric in coordinates near `w` depends only on `ψ` near `w`. -/
theorem _root_.Filter.EventuallyEq.coordinateForm {ψ ψ' : E → M} {w : E} (h : ψ =ᶠ[𝓝 w] ψ') :
    g.coordinateForm ψ =ᶠ[𝓝 w] g.coordinateForm ψ' := by
  filter_upwards [h.eventuallyEq_nhds] with y hy
  ext u v
  rw [coordinateForm_apply, coordinateForm_apply, hy.mfderiv_eq, hy.eq_of_nhds]
  -- What remains are casts between equal tangent spaces of `M`, all of which are `E`.
  rfl

/-- **Change of coordinates.** The metric read through `ψ ∘ φ` is the metric read through `ψ`,
evaluated at `φ w` on the images of the vectors under the differential of `φ`. -/
theorem coordinateForm_comp_apply {ψ : E → M} {φ : E → E} {φ' : E →L[ℝ] E} {w : E}
    (hψ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) ψ (φ w)) (hφ : HasFDerivAt φ φ' w) (u v : E) :
    g.coordinateForm (ψ ∘ φ) w u v = g.coordinateForm ψ (φ w) (φ' u) (φ' v) := by
  have h : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (ψ ∘ φ) w =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ (φ w)).comp φ' := by
    rw [mfderiv_comp w hψ hφ.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hφ.fderiv]
    -- The derivative of a map of model spaces is stated through the identification of the tangent
    -- spaces of `E` with `E`, which is the identity.
    rfl
  rw [coordinateForm_apply, coordinateForm_apply, h]
  -- Both sides evaluate `(mfderiv ψ (φ w)).comp φ'`, once as a composite and once in two steps.
  rfl

/-- The metric read through a smooth map is a smooth field of bilinear forms. -/
theorem contDiffAt_coordinateForm {ψ : E → M} {w : E}
    (hψ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ w) : ContDiffAt ℝ ∞ (g.coordinateForm ψ) w :=
  (TauCeti.Manifold.contMDiffAt_section_model_space_iff.1
    (contMDiffAt_bilinearForm_pullback (n := ∞) (g.contMDiff (ψ w)) hψ)).congr_of_eventuallyEq
      (.of_eq (funext fun x ↦ by ext u v; exact g.coordinateForm_apply ψ x u v))

/-- The derivative of a value of the metric in coordinates, through the derivative of the field of
bilinear forms. -/
private theorem hasFDerivAt_coordinateForm_apply {ψ : E → M} {w : E}
    (h : DifferentiableAt ℝ (g.coordinateForm ψ) w) (u v : E) :
    HasFDerivAt (𝕜 := ℝ) (fun y ↦ g.coordinateForm ψ y u v)
      (((fderiv ℝ (g.coordinateForm ψ) w).flip u).flip v) w :=
  ((h.hasFDerivAt.clm_apply (hasFDerivAt_const u w)).clm_apply (hasFDerivAt_const v w)).congr_fderiv
    (by ext; simp)

/-- The matrix `H(w) = (h(b j, b k))` of the metric in the coordinates given by `ψ`, for
`h(u, v) = g(u, v) + i g(i u, v)`, where multiplication by `i` is that of `E`. For a Hermitian
metric and holomorphic coordinates `h = g + i ω`, with `ω` the fundamental form
(`hermitianMatrix_apply_eq_twoFormHermitianForm`), and `h` is conjugate linear in the first slot. -/
def hermitianMatrix {ι : Type*} (b : ι → E) (ψ : E → M) (w : E) : Matrix ι ι ℂ :=
  .of fun j k ↦ ⟨g.coordinateForm ψ w (b j) (b k), g.coordinateForm ψ w (Complex.I • b j) (b k)⟩

variable {ι : Type*} (b : ι → E)

/-- The entries of the matrix of the metric. -/
theorem hermitianMatrix_apply (ψ : E → M) (w : E) (j k : ι) :
    g.hermitianMatrix b ψ w j k = ⟨g.coordinateForm ψ w (b j) (b k),
      g.coordinateForm ψ w (Complex.I • b j) (b k)⟩ :=
  (rfl)

/-- The matrix of the metric near `w` depends only on `ψ` near `w`. -/
theorem _root_.Filter.EventuallyEq.hermitianMatrix {ψ ψ' : E → M} {w : E} (h : ψ =ᶠ[𝓝 w] ψ') :
    g.hermitianMatrix b ψ =ᶠ[𝓝 w] g.hermitianMatrix b ψ' := by
  filter_upwards [h.coordinateForm g] with y hy
  ext j k
  rw [hermitianMatrix_apply, hermitianMatrix_apply, hy]

end Smooth

section Hermitian

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  (hg : ∀ x (v w : E), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w)
  {e e₀ : OpenPartialHomeomorph M E} {w : E} {ι : Type*}

omit [FiniteDimensional ℂ E] in
/-- The metric in a holomorphic chart is differentiable. -/
private theorem differentiableAt_coordinateForm_symm
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) (hw : w ∈ e.target) :
    DifferentiableAt ℝ (g.coordinateForm e.symm) w :=
  (g.contDiffAt_coordinateForm (contMDiffAt_symm_real he hw)).differentiableAt (by simp)

omit [FiniteDimensional ℂ E] in
include hg in
/-- The first derivative of a Hermitian metric in a holomorphic chart is symmetric and invariant
under `i` in its last two arguments. -/
private theorem derivative_coordinateForm_symmetries
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) (hw : w ∈ e.target) (x u v : E) :
    fderiv ℝ (g.coordinateForm e.symm) w x u v = fderiv ℝ (g.coordinateForm e.symm) w x v u ∧
      fderiv ℝ (g.coordinateForm e.symm) w x (Complex.I • u) (Complex.I • v) =
        fderiv ℝ (g.coordinateForm e.symm) w x u v := by
  have hd := g.hasFDerivAt_coordinateForm_apply (g.differentiableAt_coordinateForm_symm he hw)
  have hI : (fun y ↦ g.coordinateForm e.symm y (Complex.I • u) (Complex.I • v)) =ᶠ[𝓝 w]
      fun y ↦ g.coordinateForm e.symm y u v := by
    filter_upwards [e.open_target.mem_nhds hw] with y hy
    exact coordinateForm_I_smul_I_smul hg
      ((contMDiffAt_symm_of_mem_maximalAtlas he hy).mdifferentiableAt (by simp)) u v
  have hc : (fun y ↦ g.coordinateForm e.symm y u v) = fun y ↦ g.coordinateForm e.symm y v u :=
    funext fun y ↦ g.coordinateForm_comm _ y u v
  constructor
  · exact DFunLike.congr_fun ((hd u v).unique (hc ▸ hd v u)) x
  · exact DFunLike.congr_fun ((hd _ _).unique ((hd u v).congr_of_eventuallyEq hI)) x

omit [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- A real linear functional on a complex vector space vanishes if it does on the vectors `b j` and
`i b j` of a complex basis. -/
private theorem eq_zero_of_forall_basis {L : E →L[ℝ] ℝ} (b : Basis ι ℂ E)
    (h : ∀ j, L (b j) = 0 ∧ L (Complex.I • b j) = 0) : L = 0 := by
  refine ContinuousLinearMap.coe_injective ((Complex.basisOneI.smulTower b).ext fun ⟨i, j⟩ ↦ ?_)
  fin_cases i
  · simpa [Basis.smulTower_apply] using (h j).1
  · simpa [Basis.smulTower_apply] using (h j).2

omit [FiniteDimensional ℂ E] in
include hg in
/-- In a holomorphic chart, the entries of the matrix `H` of a Hermitian metric have vanishing real
derivative at `w` exactly when the field of bilinear forms has. -/
theorem hasFDerivAt_hermitianMatrix_zero_iff (b : Basis ι ℂ E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) (hw : w ∈ e.target) :
    (∀ j k, HasFDerivAt (𝕜 := ℝ) (fun w ↦ g.hermitianMatrix b e.symm w j k) 0 w) ↔
      fderiv ℝ (g.coordinateForm e.symm) w = 0 := by
  have hd := g.hasFDerivAt_coordinateForm_apply (g.differentiableAt_coordinateForm_symm he hw)
  have hs := g.derivative_coordinateForm_symmetries hg he hw
  constructor
  · intro h
    set A := fderiv ℝ (g.coordinateForm e.symm) w
    -- The entries of the matrix record the values on `(b j, b k)` and on `(i b j, b k)`.
    have hb (x : E) (j k : ι) :
        A x (b j) (b k) = 0 ∧ A x (Complex.I • b j) (b k) = 0 := by
      have h₁ := (hd (b j) (b k)).unique (Complex.reCLM.hasFDerivAt.comp w (h j k))
      have h₂ := (hd (Complex.I • b j) (b k)).unique (Complex.imCLM.hasFDerivAt.comp w (h j k))
      exact ⟨(DFunLike.congr_fun h₁ x).trans (map_zero Complex.reCLM),
        (DFunLike.congr_fun h₂ x).trans (map_zero Complex.imCLM)⟩
    have hbu (x : E) (k : ι) (u : E) : A x u (b k) = 0 :=
      DFunLike.congr_fun (eq_zero_of_forall_basis b (L := (A x).flip (b k)) fun j ↦ hb x j k) u
    ext x u v
    refine DFunLike.congr_fun (eq_zero_of_forall_basis b (L := A x u) fun k ↦ ⟨hbu x k u, ?_⟩) v
    rw [← (hs x u _).2, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, hbu, neg_zero]
  · intro h j k
    -- The derivative of a value of the metric is `fderiv ℝ (g.coordinateForm e.symm) w` with its
    -- last two arguments fixed, hence `0`.
    have h₁ := Complex.ofRealCLM.hasFDerivAt.comp w
      ((hd (b j) (b k)).congr_fderiv (by rw [h]; rfl) : HasFDerivAt (𝕜 := ℝ) _ 0 w)
    have h₂ := (Complex.I • Complex.ofRealCLM).hasFDerivAt.comp w
      ((hd (Complex.I • b j) (b k)).congr_fderiv (by rw [h]; rfl) :
        HasFDerivAt (𝕜 := ℝ) _ 0 w)
    refine ((h₁.add h₂).congr_of_eventuallyEq (.of_eq (funext fun y ↦ ?_))).congr_fderiv ?_
    · rw [hermitianMatrix_apply, Complex.mk_eq_add_mul_I]
      simp [mul_comm]
    · ext; simp

/-- **The exterior derivative of the fundamental form in a holomorphic chart.** Let `A` be the first
derivative at `w` of the metric read in the chart. On the images of the coordinate vectors `x`, `y`
and `z`, `dω` is the cyclic sum of `A(x, i y, z)`. -/
theorem mextDeriv_fundamentalForm_apply_mfderiv (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    (hw : w ∈ e.target) (x y z : E) :
    mextDeriv (g.fundamentalForm hg).val (e.symm w)
      (fun i ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm w ((![x, y, z] : Fin 3 → E) i)) =
      fderiv ℝ (g.coordinateForm e.symm) w x (Complex.I • y) z +
        fderiv ℝ (g.coordinateForm e.symm) w y (Complex.I • z) x +
        fderiv ℝ (g.coordinateForm e.symm) w z (Complex.I • x) y := by
  set A := fderiv ℝ (g.coordinateForm e.symm) w
  have hψ (y : E) (hy : y ∈ e.target) : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ e.symm y :=
    contMDiffAt_symm_of_mem_maximalAtlas he hy
  have hψℝ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm w :=
    contMDiffAt_symm_real he hw
  have hsm := (g.fundamentalForm hg).contMDiff (e.symm w)
  let φ : E → E [⋀^Fin 2]→L[ℝ] ℝ := mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (g.fundamentalForm hg).val
  have hφ : DifferentiableAt ℝ φ w :=
    (RoughForm.contDiffWithinAt_of_contMDiffWithinAt_modelSpace (n := 1) (s := univ)
      ((hsm.of_le (by simp)).mpullback_form hψℝ (by simp)).contMDiffWithinAt).contDiffAt univ_mem
        |>.differentiableAt one_ne_zero
  have hd := g.hasFDerivAt_coordinateForm_apply (g.differentiableAt_coordinateForm_symm he hw)
  have hφv (u v : E) : HasFDerivAt (𝕜 := ℝ) (fun y ↦ φ y ![u, v])
      ((A.flip (Complex.I • u)).flip v) w := by
    have heq : (fun y ↦ φ y ![u, v]) =ᶠ[𝓝 w]
        fun y ↦ g.coordinateForm e.symm y (Complex.I • u) v := by
      filter_upwards [e.open_target.mem_nhds hw] with y hy
      have hs := ((hψ y hy).mdifferentiableAt (by simp)).mfderiv_modelWithCornersSelf_smul ℝ
        Complex.I u
      rw [coordinateForm_apply]
      refine (mpullback_apply_pair e.symm _ y u v).trans ?_
      refine (g.fundamentalForm_apply_eq_inner_I_smul hg _ _).trans ?_
      exact congrArg (fun a ↦ g.inner (e.symm y) a _) hs.symm
    exact (hd (Complex.I • u) v).congr_of_eventuallyEq heq
  have h := DFunLike.congr_fun
    (mpullback_mextDeriv_at (hψℝ.of_le (by simp)) (hsm.of_le (by simp))) (![x, y, z] : Fin 3 → E)
  refine ((mpullback_apply e.symm _ w (![x, y, z] : Fin 3 → E)).symm.trans h).trans ?_
  refine (DFunLike.congr_fun (mextDeriv_eq_extDeriv φ w) (![x, y, z] : Fin 3 → E)).trans ?_
  have h₀ : Fin.removeNth 0 (![x, y, z] : Fin 3 → E) = ![y, z] := by
    ext i; fin_cases i <;> rfl
  have h₁ : Fin.removeNth 1 (![x, y, z] : Fin 3 → E) = ![x, z] := by
    ext i; fin_cases i <;> rfl
  have h₂ : Fin.removeNth 2 (![x, y, z] : Fin 3 → E) = ![x, y] := by
    ext i; fin_cases i <;> rfl
  refine (extDeriv_apply hφ (![x, y, z] : Fin 3 → E)).trans ?_
  rw [Fin.sum_univ_three, h₀, h₁, h₂, (hφv y z).fderiv, (hφv x z).fderiv, (hφv x y).fderiv]
  have ha := (g.derivative_coordinateForm_symmetries hg he hw y (Complex.I • z) x).1
  have hb := (g.derivative_coordinateForm_symmetries hg he hw y (Complex.I • x) z).2
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, neg_apply] at hb
  have hsum (a b c : ℝ) : (-1 : ℤ) ^ ((0 : Fin 3) : ℕ) • a + (-1 : ℤ) ^ ((1 : Fin 3) : ℕ) • b +
      (-1 : ℤ) ^ ((2 : Fin 3) : ℕ) • c = a - b + c := by
    simp [sub_eq_add_neg]
  refine (hsum _ _ _).trans ?_
  -- The derivatives in `hφv` are `A` with its last two arguments fixed.
  change A x (Complex.I • y) z - A y (Complex.I • x) z + A z (Complex.I • x) y = _
  linarith

/-- **`dω = 0` at a point, in a holomorphic chart.** Let `A` be the first derivative at `w` of the
metric read in the chart. Then `dω` vanishes at the corresponding point exactly when the cyclic sum
of `A(x, i y, z)` over `x, y, z` vanishes. -/
theorem mextDeriv_fundamentalForm_eq_zero_iff (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    (hw : w ∈ e.target) :
    mextDeriv (g.fundamentalForm hg).val (e.symm w) = 0 ↔
      ∀ x y z, fderiv ℝ (g.coordinateForm e.symm) w x (Complex.I • y) z +
        fderiv ℝ (g.coordinateForm e.symm) w y (Complex.I • z) x +
        fderiv ℝ (g.coordinateForm e.symm) w z (Complex.I • x) y = 0 := by
  have hsurj : Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm w) :=
    ((e.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas
      (mem_maximalAtlas_real he) hw).mfderivToContinuousLinearEquiv (by simp)).surjective
  constructor
  · intro h x y z
    rw [← g.mextDeriv_fundamentalForm_apply_mfderiv hg he hw, h]
    rfl
  · intro h
    ext v
    choose u hu using fun i ↦ hsurj (v i)
    have hv : v = fun i ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm w ((![u 0, u 1, u 2] : Fin 3 → E) i) := by
      ext i; fin_cases i <;> exact (hu _).symm
    rw [hv]
    exact (g.mextDeriv_fundamentalForm_apply_mfderiv hg he hw _ _ _).trans (h _ _ _)

/-- In holomorphic coordinates, the entries of the matrix of a Hermitian metric are the values, on
the coordinate vectors `dψ (b j)`, of the Hermitian form `h = g + i ω` of the fundamental form. -/
theorem hermitianMatrix_apply_eq_twoFormHermitianForm (b : ι → E) {ψ : E → M}
    (hψ : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) ψ w) (j k : ι) :
    g.hermitianMatrix b ψ w j k = twoFormHermitianForm E (g.fundamentalForm hg).val (ψ w)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ w (b j)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ w (b k)) := by
  have hs := hψ.mfderiv_modelWithCornersSelf_smul ℝ Complex.I (b j)
  rw [hermitianMatrix_apply, coordinateForm_apply, coordinateForm_apply]
  refine .trans (congrArg₂ Complex.mk ?_ ?_) (twoFormHermitianForm_def _ _).symm
  · exact ((g.fundamentalForm_apply_eq_inner_I_smul hg (ψ w) _).trans (hg _ _ _)).symm
  · refine Eq.trans ?_ (g.fundamentalForm_apply_eq_inner_I_smul hg (ψ w) _).symm
    exact congrArg (fun a ↦ g.inner (ψ w) a (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ w (b k))) hs

/-- A holomorphic chart composed with a holomorphic map of the model space whose differential at `w`
is bijective gives, near `w`, a holomorphic chart. -/
private theorem exists_chart_comp
    (he₀ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) {φ : E → E}
    (hφ : Differentiable ℂ φ) (hw : φ w ∈ e₀.target) (hb : Bijective (fderiv ℂ φ w)) :
    ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M, w ∈ e.target ∧ e.symm =ᶠ[𝓝 w] e₀.symm ∘ φ := by
  have hloc : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ φ w :=
    hφ.mdifferentiable.mdifferentiableOn.isLocalDiffeomorphAt_of_bijective_mfderiv univ_mem
      (by rwa [mfderiv_eq_fderiv])
  have hcomp := IsLocalDiffeomorphAt.comp (hf := hloc)
    (hg := e₀.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas he₀ hw)
  obtain ⟨e, he, hwe, h⟩ := hcomp.exists_mem_maximalAtlas_eqOn_symm
  exact ⟨e, he, hwe, h.eventuallyEq_of_mem (e.open_target.mem_nhds hwe)⟩

/-- **The quadratic change of coordinates.** Let `e₀` be a holomorphic chart whose target contains
`0`, and suppose that `dω` vanishes at the point with coordinate `0`. Let `A` be the first
derivative at `0` of the metric `g₀` read in `e₀`. There is a symmetric complex bilinear map `Γ`,
with `2 g₀(u, Γ(x, v)) = A(x, u, v) + A(i x, i u, v)` at `0`, and a holomorphic chart `e` in which
the coordinate `w` corresponds to the coordinate `w - ½ Γ(w, w)` of `e₀`, such that the metric read
in `e` has the same value at `0` and vanishing first derivative there. -/
theorem exists_mem_maximalAtlas_quadratic (he₀ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    (h₀ : 0 ∈ e₀.target) (hω : mextDeriv (g.fundamentalForm hg).val (e₀.symm 0) = 0) :
    ∃ Γ : E →L[ℂ] E →L[ℂ] E, (∀ u v, Γ u v = Γ v u) ∧
      (∀ x u v, g.coordinateForm e₀.symm 0 u (Γ x v) =
        (fderiv ℝ (g.coordinateForm e₀.symm) 0 x u v +
          fderiv ℝ (g.coordinateForm e₀.symm) 0 (Complex.I • x) (Complex.I • u) v) / 2) ∧
      ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M, 0 ∈ e.target ∧
        e.symm =ᶠ[𝓝 0] (fun w ↦ e₀.symm (w - (2⁻¹ : ℂ) • Γ w w)) ∧
        g.coordinateForm e.symm 0 = g.coordinateForm e₀.symm 0 ∧
        fderiv ℝ (g.coordinateForm e.symm) 0 = 0 := by
  have hsmooth {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
      {w : E} (hw : w ∈ e.target) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm w :=
    contMDiffAt_symm_real he hw
  let G := g.coordinateForm e₀.symm 0
  have hA := (g.differentiableAt_coordinateForm_symm he₀ h₀).hasFDerivAt
  have hAs := fun x u v ↦ (g.derivative_coordinateForm_symmetries hg he₀ h₀ x u v).1
  have hAI := fun x u v ↦ (g.derivative_coordinateForm_symmetries hg he₀ h₀ x u v).2
  have hGs : ∀ u v, G u v = G v u := g.coordinateForm_comm _ 0
  have hGI : ∀ u v, G (Complex.I • u) (Complex.I • v) = G u v := coordinateForm_I_smul_I_smul hg
    ((contMDiffAt_symm_of_mem_maximalAtlas he₀ h₀).mdifferentiableAt (by simp))
  have hG : ∀ v, v ≠ 0 → 0 < G v v := fun v hv ↦ g.coordinateForm_apply_self_pos
    ((e₀.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas
      (mem_maximalAtlas_real he₀) h₀).mfderivToContinuousLinearEquiv
        (by simp)).injective hv
  obtain ⟨Γ, hΓ⟩ := exists_apply_apply_eq_half_add hG hGI hAI
  have hΓs : ∀ u v, Γ u v = Γ v u :=
    (forall_apply_comm_iff_cyclic_sum_eq_zero hGs hG hGI hAs hAI hΓ).2
      ((g.mextDeriv_fundamentalForm_eq_zero_iff hg he₀ h₀).1 hω)
  let φ : E → E := fun w ↦ w - (2⁻¹ : ℂ) • Γ w w
  have hφ (w : E) : HasFDerivAt (𝕜 := ℂ) φ (.id ℂ E - Γ w) w :=
    hasFDerivAt_sub_half_smul_apply_apply Γ hΓs w
  have hφ0 : φ 0 = 0 := by simp [φ]
  obtain ⟨e, he, h0, heq⟩ := exists_chart_comp he₀ (w := 0) (φ := φ)
    (fun w ↦ (hφ w).differentiableAt) (by rwa [hφ0])
    (by rw [(hφ 0).fderiv]; simpa using bijective_id)
  -- The form in the new chart, near the origin.
  have hform (u v : E) : (fun w ↦ g.coordinateForm e.symm w u v) =ᶠ[𝓝 0]
      fun w ↦ g.coordinateForm e₀.symm (φ w) (u - Γ w u) (v - Γ w v) := by
    have hmem : ∀ᶠ w in 𝓝 (0 : E), φ w ∈ e₀.target :=
      (hφ 0).continuousAt.eventually_mem (by rw [hφ0]; exact e₀.open_target.mem_nhds h₀)
    filter_upwards [heq.coordinateForm g, hmem] with w hw hφw
    rw [hw, g.coordinateForm_comp_apply ((hsmooth he₀ hφw).mdifferentiableAt (by simp))
      ((hφ w).restrictScalars ℝ)]
    rfl
  refine ⟨Γ, hΓs, hΓ, e, he, h0, heq, ?_, ?_⟩
  · ext u v
    simpa [hφ0] using (hform u v).eq_of_nhds
  · ext x u v
    have h₁ := g.hasFDerivAt_coordinateForm_apply (g.differentiableAt_coordinateForm_symm he h0) u v
    have h₂ := (hasFDerivAt_apply_sub_apply_sub hA
      (apply_apply_left_add_apply_apply_right hGs hAs hAI hΓ) u v).congr_of_eventuallyEq (hform u v)
    exact DFunLike.congr_fun (h₁.unique h₂) x

include hg in
/-- Around every point there are centred holomorphic coordinates in which the matrix of a Hermitian
metric at the point is the identity. -/
theorem exists_mem_maximalAtlas_hermitianMatrix_eq_one [DecidableEq ι] (b : Basis ι ℂ E) (p : M) :
    ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M, p ∈ e.source ∧ e p = 0 ∧
      g.hermitianMatrix b e.symm 0 = 1 := by
  let c := chartAt E p
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hcp : c p ∈ c.target := mem_chart_target E p
  let G := g.coordinateForm c.symm (c p)
  have hholo := (contMDiffAt_symm_of_mem_maximalAtlas hc hcp).mdifferentiableAt (by simp)
  have hGs : ∀ u v, G u v = G v u := g.coordinateForm_comm _ _
  have hGI : ∀ u v, G (Complex.I • u) (Complex.I • v) = G u v :=
    coordinateForm_I_smul_I_smul hg hholo
  have hG : ∀ v, v ≠ 0 → 0 < G v v := fun v hv ↦ g.coordinateForm_apply_self_pos
    ((c.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas
      (mem_maximalAtlas_real hc) hcp).mfderivToContinuousLinearEquiv
        (by simp)).injective hv
  obtain ⟨b', hb'⟩ := exists_basis_hermitian_orthonormal hG hGs hGI
  let L : E ≃L[ℂ] E := (b.equiv b' (b.indexEquiv b')).toContinuousLinearEquiv
  have hL (j : ι) : L (b j) = b' (b.indexEquiv b' j) := b.equiv_apply _ _ _
  let φ : E → E := fun w ↦ L w + c p
  have hφ (w : E) : HasFDerivAt (𝕜 := ℂ) φ (L : E →L[ℂ] E) w := L.hasFDerivAt.add_const _
  have hφ0 : φ 0 = c p := by simp [φ]
  obtain ⟨e, he, h0, heq⟩ := exists_chart_comp hc (w := 0) (φ := φ)
    (fun w ↦ (hφ w).differentiableAt) (by rwa [hφ0]) (by rw [(hφ 0).fderiv]; exact L.bijective)
  have hep : e.symm 0 = p := by
    rw [heq.eq_of_nhds, comp_apply, hφ0]
    exact c.left_inv (mem_chart_source E p)
  refine ⟨e, he, hep ▸ e.map_target h0, by rw [← hep, e.right_inv h0], ?_⟩
  have hform (u v : E) : g.coordinateForm e.symm 0 u v = G (L u) (L v) := by
    rw [(heq.coordinateForm g).eq_of_nhds, g.coordinateForm_comp_apply
      (φ' := (L : E →L[ℂ] E).restrictScalars ℝ) ?_ ((hφ 0).restrictScalars ℝ), hφ0]
    · rfl
    · rw [hφ0]
      exact (contMDiffAt_symm_real hc hcp).mdifferentiableAt
        (by simp)
  ext j k
  rw [hermitianMatrix_apply, hform, hform, map_smul, hL, hL, hb', Matrix.one_apply]
  simp

/-- **Osculating holomorphic coordinates.** For a Hermitian metric `g` and a fixed point `p`, there
are holomorphic coordinates centred at `p` in which the matrix `H` of the metric satisfies
`H(0) = 1` and `dH(0) = 0`, for the real derivative, exactly when `dω` vanishes at `p`. -/
theorem exists_mem_maximalAtlas_osculating_iff [DecidableEq ι] (b : Basis ι ℂ E) (p : M) :
    (∃ e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M, p ∈ e.source ∧ e p = 0 ∧
      g.hermitianMatrix b e.symm 0 = 1 ∧
      ∀ j k, HasFDerivAt (𝕜 := ℝ) (fun w ↦ g.hermitianMatrix b e.symm w j k) 0 0) ↔
      mextDeriv (g.fundamentalForm hg).val p = 0 := by
  constructor
  · rintro ⟨e, he, hp, hp0, -, h⟩
    have h0 : (0 : E) ∈ e.target := hp0 ▸ e.map_source hp
    have hep : e.symm 0 = p := by rw [← hp0, e.left_inv hp]
    rw [← hep, g.mextDeriv_fundamentalForm_eq_zero_iff hg he h0,
      (g.hasFDerivAt_hermitianMatrix_zero_iff hg b he h0).1 h]
    simp
  · intro hω
    obtain ⟨e₀, he₀, hp₀, hp0, h1⟩ := g.exists_mem_maximalAtlas_hermitianMatrix_eq_one hg b p
    have h₀ : (0 : E) ∈ e₀.target := hp0 ▸ e₀.map_source hp₀
    have hep₀ : e₀.symm 0 = p := by rw [← hp0, e₀.left_inv hp₀]
    obtain ⟨Γ, -, -, e, he, h0, heq, hform, hd⟩ :=
      g.exists_mem_maximalAtlas_quadratic hg he₀ h₀ (by rwa [hep₀])
    have hep : e.symm 0 = p := by simpa [hep₀] using heq.eq_of_nhds
    refine ⟨e, he, hep ▸ e.map_target h0, by rw [← hep, e.right_inv h0], ?_,
      (g.hasFDerivAt_hermitianMatrix_zero_iff hg b he h0).2 hd⟩
    rw [← h1]
    ext j k
    rw [hermitianMatrix_apply, hermitianMatrix_apply, hform]

omit [FiniteDimensional ℂ E] in
/-- The entries of the matrix of the metric in smooth coordinates are smooth. -/
theorem contDiffAt_hermitianMatrix_apply (b : ι → E) {ψ : E → M}
    (hψ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ w) (j k : ι) :
    ContDiffAt ℝ ∞ (fun w ↦ g.hermitianMatrix b ψ w j k) w := by
  have h (u v : E) : ContDiffAt ℝ ∞ (fun w ↦ g.coordinateForm ψ w u v) w :=
    ((g.contDiffAt_coordinateForm hψ).clm_apply contDiffAt_const).clm_apply contDiffAt_const
  refine ((Complex.ofRealCLM.contDiff.contDiffAt.comp w (h (b j) (b k))).add
    ((Complex.I • Complex.ofRealCLM).contDiff.contDiffAt.comp w
      (h (Complex.I • b j) (b k)))).congr_of_eventuallyEq (.of_eq (funext fun y ↦ ?_))
  rw [hermitianMatrix_apply, Complex.mk_eq_add_mul_I]
  simp [mul_comm]

omit [FiniteDimensional ℂ E] in
/-- **The metric osculates the flat metric to second order.** If `H(0) = 1` and `dH(0) = 0` in a
holomorphic chart, then every entry of `H(w) - 1` is bounded by `C ‖w‖²` on a ball around `0`. -/
theorem exists_norm_hermitianMatrix_sub_one_le [Finite ι] [DecidableEq ι] (b : ι → E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) (h0 : 0 ∈ e.target)
    (h1 : g.hermitianMatrix b e.symm 0 = 1)
    (hd : ∀ j k, HasFDerivAt (𝕜 := ℝ) (fun w ↦ g.hermitianMatrix b e.symm w j k) 0 0) :
    ∃ r > 0, ∃ C : ℝ, Metric.ball 0 r ⊆ e.target ∧ ∀ w ∈ Metric.ball (0 : E) r, ∀ j k,
      ‖(g.hermitianMatrix b e.symm w - 1) j k‖ ≤ C * ‖w‖ ^ 2 := by
  have := Fintype.ofFinite ι
  have hψ := contMDiffAt_symm_real he h0
  have key (jk : ι × ι) : ∃ C : ℝ, ∀ᶠ w in 𝓝 (0 : E),
      ‖(g.hermitianMatrix b e.symm w - 1) jk.1 jk.2‖ ≤ C * ‖w‖ ^ 2 := by
    obtain ⟨δ, hδ, C, hC⟩ := ((g.contDiffAt_hermitianMatrix_apply b hψ jk.1 jk.2).of_le
      (by simp)).exists_pos_forall_norm_sub_sub_fderiv_sub_le_mul
    refine ⟨C, ?_⟩
    filter_upwards [Metric.closedBall_mem_nhds (0 : E) hδ] with w hw
    have h := hC w 0 (by simpa using hw) (by simpa using hδ.le)
    have h1' : g.hermitianMatrix b e.symm 0 jk.1 jk.2 = (1 : Matrix ι ι ℂ) jk.1 jk.2 := by rw [h1]
    rw [(hd _ _).fderiv] at h
    rw [Matrix.sub_apply, ← h1']
    simpa [sq, mul_assoc] using h
  choose C hC using key
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1
    ((eventually_all.2 hC).and (e.open_target.mem_nhds h0))
  refine ⟨r, hr, ∑ jk, |C jk|, fun w hw ↦ (h w hw).2, fun w hw j k ↦ ?_⟩
  refine ((h w hw).1 (j, k)).trans ?_
  gcongr
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun jk ↦ |C jk|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (j, k)))

end Hermitian

section Flat

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- For the flat metric `Re ⟪u, v⟫` of a complex inner product space, such as `ℂⁿ`, the matrix of
the metric in the identity coordinates and an orthonormal basis is the identity at every point. -/
theorem hermitianMatrix_id_of_inner_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, V) ∞ V (fun x : V ↦ TangentSpace 𝓘(ℝ, V) x)}
    (hg : ∀ x (u v : V), g.inner x u v = (Inner.inner ℂ u v).re) (b : OrthonormalBasis ι ℂ V)
    (w : V) : g.hermitianMatrix b id w = 1 := by
  have h (u v : V) : g.coordinateForm id w u v = (Inner.inner ℂ u v).re := by
    rw [coordinateForm_apply, mfderiv_id]
    exact hg w u v
  ext j k
  have hjk := orthonormal_iff_ite.1 b.orthonormal j k
  rw [hermitianMatrix_apply, h, h, inner_smul_left, hjk, Matrix.one_apply]
  split_ifs <;> apply Complex.ext <;> simp

end Flat

end Bundle.ContMDiffRiemannianMetric

namespace TauCeti

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}

/-- **A Hermitian metric is Kähler exactly when it has osculating holomorphic coordinates at every
point**: coordinates centred at the point in which the matrix `H` of the metric satisfies
`H(0) = 1` and `dH(0) = 0`. -/
theorem isKahlerMetric_iff_forall_exists_osculating {ι : Type*} [DecidableEq ι]
    (b : Basis ι ℂ E) :
    IsKahlerMetric g ↔
      (∀ x (v w : E), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w) ∧
        ∀ p, ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M, p ∈ e.source ∧ e p = 0 ∧
          g.hermitianMatrix b e.symm 0 = 1 ∧
          ∀ j k, HasFDerivAt (𝕜 := ℝ) (fun w ↦ g.hermitianMatrix b e.symm w j k) 0 0 := by
  constructor
  · exact fun h ↦ ⟨h.inner_I_smul, fun p ↦
      (g.exists_mem_maximalAtlas_osculating_iff h.inner_I_smul b p).2
        (congrFun ((SmoothForm.isClosed_def _).1 h.isClosed_fundamentalForm) p)⟩
  · exact fun ⟨hg, h⟩ ↦ ⟨hg, (SmoothForm.isClosed_def _).2 (funext fun p ↦
      (g.exists_mem_maximalAtlas_osculating_iff hg b p).1 (h p))⟩

end TauCeti
