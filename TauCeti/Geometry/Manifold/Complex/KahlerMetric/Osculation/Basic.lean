/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Geometry.Manifold.Complex.KahlerMetric.Basic
public import TauCeti.Geometry.Manifold.Complex.TwoFormHermitianForm
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Coordinate.Form
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.FDeriv.Remainder
import TauCeti.Analysis.Complex.HermitianOsculation
import TauCeti.Analysis.InnerProductSpace.InvariantBilinearForm
import TauCeti.Geometry.Manifold.Complex.InverseFunction
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.ModelSpace
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.LinearAlgebra.Complex.BasisExt
import TauCeti.LinearAlgebra.Complex.LeviForm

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

The metric read in coordinates is the field of real bilinear forms
`Bundle.ContMDiffRiemannianMetric.coordinateForm`.

## Main definitions

* `Bundle.ContMDiffRiemannianMetric.metricMatrix`: the matrix of `h = g + i ω` in the
  coordinates given by `ψ` and a family of vectors of `E`.

## Main results

* `Bundle.ContMDiffRiemannianMetric.isHermitian_metricMatrix` and
  `Bundle.ContMDiffRiemannianMetric.posDef_metricMatrix`: the matrix of a Hermitian metric in
  holomorphic coordinates is Hermitian, and positive definite for linearly independent vectors where
  the coordinates are immersive. `Bundle.ContMDiffRiemannianMetric.posDef_metricMatrix_symm` is the
  case of a holomorphic chart.
* `Bundle.ContMDiffRiemannianMetric.twoFormHermitianForm_eq_sum_metricMatrix`: in a holomorphic
  chart, the metric matrix is the matrix of the Hermitian form `g + i ω`.
* `Bundle.ContMDiffRiemannianMetric.mextDeriv_fundamentalForm_apply_mfderiv`: `dω` in a holomorphic
  chart, through the first derivative of the metric.
* `Bundle.ContMDiffRiemannianMetric.mextDeriv_fundamentalForm_eq_zero_iff`: `dω = 0` at a point as
  a cyclic condition on the first derivative of the metric in a holomorphic chart.
* `mextDeriv_fundamentalForm_eq_zero_of_hasFDerivAt_metricMatrix`, in the same namespace: if `dH`
  vanishes at a point of a holomorphic chart, then `dω` vanishes at the corresponding point.
* `Bundle.ContMDiffRiemannianMetric.exists_mem_maximalAtlas_fderiv_coordinateForm_eq_zero`: the
  quadratic change of holomorphic coordinates that removes the first derivative of the metric at a
  point where `dω` vanishes.
* `Bundle.ContMDiffRiemannianMetric.exists_mem_maximalAtlas_osculating_iff`: osculating holomorphic
  coordinates exist at `p` exactly when `dω` vanishes at `p`.
* `Bundle.ContMDiffRiemannianMetric.exists_norm_metricMatrix_sub_one_le`: in osculating
  coordinates, the entries of `H(w) - 1` are bounded by `C ‖w‖²` on a ball.
* `TauCeti.isKahlerMetric_iff_forall_exists_osculating`: a Hermitian metric is Kähler exactly when
  osculating holomorphic coordinates exist at every point.
* `Bundle.ContMDiffRiemannianMetric.metricMatrix_id_eq_one_of_inner_eq`: for the flat metric of
  a complex inner product space, `H = 1` at every point in the identity coordinates and any
  orthonormal family.

## References

* W. Ballmann, *Lectures on Kähler Manifolds*, Theorem 4.17, pp. 47–48,
  <https://people.maths.ox.ac.uk/joyce/Nairobi2019/BallmannKahlerManifolds.pdf>.
-/

public section

noncomputable section

open Bundle Filter Function Module Set TauCeti
open scoped ComplexConjugate ContDiff Manifold Topology TauCeti.ComplexManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

namespace Bundle.ContMDiffRiemannianMetric

section Smooth

variable [IsManifold 𝓘(ℂ, E) ∞ M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))

variable {g} in
/-- In holomorphic coordinates, a Hermitian metric is invariant under multiplication by `i`. -/
theorem coordinateForm_I_smul_I_smul
    (hg : ∀ x (v w : E), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w)
    {ψ : E → M} {w : E} (hψ : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) ψ w) (u v : E) :
    g.coordinateForm ψ w (Complex.I • u) (Complex.I • v) = g.coordinateForm ψ w u v := by
  have h := hψ.mfderiv_modelWithCornersSelf_smul ℝ Complex.I
  rw [coordinateForm_apply, coordinateForm_apply]
  exact (congrArg₂ (fun a b ↦ g.inner (ψ w) a b) (h u) (h v)).trans (hg _ _ _)

/-- The matrix `H(w) = (h(b j, b k))` of the metric in the coordinates given by `ψ`, for
`h(u, v) = g(u, v) + i g(i u, v)`, where multiplication by `i` is that of `E`. For a Hermitian
metric and holomorphic coordinates `h = g + i ω`, with `ω` the fundamental form
(`metricMatrix_apply_eq_twoFormHermitianForm`), and `h` is conjugate linear in the first slot. -/
def metricMatrix {ι : Type*} (b : ι → E) (ψ : E → M) (w : E) : Matrix ι ι ℂ :=
  .of fun j k ↦ ⟨g.coordinateForm ψ w (b j) (b k), g.coordinateForm ψ w (Complex.I • b j) (b k)⟩

variable {ι : Type*} (b : ι → E)

/-- The entries of the matrix of the metric. -/
theorem metricMatrix_apply (ψ : E → M) (w : E) (j k : ι) :
    g.metricMatrix b ψ w j k = ⟨g.coordinateForm ψ w (b j) (b k),
      g.coordinateForm ψ w (Complex.I • b j) (b k)⟩ :=
  (rfl)

/-- The entries of the matrix of the metric, as the sum of their real and imaginary parts. -/
theorem metricMatrix_apply_eq_ofReal_add (ψ : E → M) (w : E) (j k : ι) :
    g.metricMatrix b ψ w j k = (g.coordinateForm ψ w (b j) (b k) : ℂ) +
      Complex.I * (g.coordinateForm ψ w (Complex.I • b j) (b k) : ℂ) := by
  rw [metricMatrix_apply, Complex.mk_eq_add_mul_I, mul_comm]

variable {g} in
/-- In holomorphic coordinates, the entries of the matrix of a Hermitian metric are the values of a
sesquilinear form, the Levi form of twice the metric. -/
private theorem metricMatrix_apply_eq_leviForm
    (hg : ∀ x (v w : E), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w)
    {ψ : E → M} {w : E} (hψ : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) ψ w) (j k : ι) :
    g.metricMatrix b ψ w j k =
      ((2 : ℝ) • (g.coordinateForm ψ w).toBilinForm).leviForm (b j) (b k) :=
  (LinearMap.BilinForm.leviForm_two_smul_apply (B := (g.coordinateForm ψ w).toBilinForm)
    (coordinateForm_I_smul_I_smul hg hψ) _ _).symm

variable {g} in
/-- In holomorphic coordinates, the matrix of a Hermitian metric is Hermitian. -/
theorem isHermitian_metricMatrix
    (hg : ∀ x (v w : E), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w)
    {ψ : E → M} {w : E} (hψ : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) ψ w) :
    (g.metricMatrix b ψ w).IsHermitian := by
  have hs : ((2 : ℝ) • (g.coordinateForm ψ w).toBilinForm).IsSymm :=
    ⟨fun u v ↦ by simp [g.coordinateForm_comm ψ w u v]⟩
  ext j k
  rw [Matrix.conjTranspose_apply, metricMatrix_apply_eq_leviForm b hg hψ,
    metricMatrix_apply_eq_leviForm b hg hψ]
  exact (LinearMap.BilinForm.isSymm_leviForm hs).eq _ _

open scoped ComplexOrder in
variable {g b} in
/-- In holomorphic coordinates that are immersive at `w`, the matrix of a Hermitian metric in a
linearly independent family of vectors is positive definite at `w`. -/
theorem posDef_metricMatrix
    (hg : ∀ x (v w : E), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w)
    {ψ : E → M} {w : E} (hψ : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) ψ w)
    (hinj : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ w)) (hb : LinearIndependent ℂ b) :
    (g.metricMatrix b ψ w).PosDef := by
  refine ⟨isHermitian_metricMatrix b hg hψ, fun x hx ↦ ?_⟩
  -- The quadratic form of the matrix at `x` is the Hermitian form at `v = ∑ x j • b j`.
  set v := Finsupp.linearCombination ℂ b x with hv
  have hv0 : v ≠ 0 := fun h ↦ hx (linearIndependent_iff.1 hb x h)
  have hI := coordinateForm_I_smul_I_smul hg hψ
  have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * g.metricMatrix b ψ w i j * xj) =
      ((2 : ℝ) • (g.coordinateForm ψ w).toBilinForm).leviForm v v := by
    simp only [hv, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, LinearMap.sum_apply,
      map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum,
      metricMatrix_apply_eq_leviForm b hg hψ]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp only [starRingEnd_apply]; ring
  rw [hsum, LinearMap.BilinForm.leviForm_two_smul_apply
    (B := (g.coordinateForm ψ w).toBilinForm) hI, Complex.pos_iff]
  refine ⟨g.coordinateForm_apply_self_pos hinj hv0, ?_⟩
  have h := LinearMap.BilinForm.apply_I_smul_right (B := (g.coordinateForm ψ w).toBilinForm) hI v v
  simp only [ContinuousLinearMap.toBilinForm_apply, g.coordinateForm_comm ψ w v] at h ⊢
  linarith

/-- The matrix of the metric near `w` depends only on `ψ` near `w`. -/
theorem _root_.Filter.EventuallyEq.metricMatrix {ψ ψ' : E → M} {w : E} (h : ψ =ᶠ[𝓝 w] ψ') :
    g.metricMatrix b ψ =ᶠ[𝓝 w] g.metricMatrix b ψ' := by
  filter_upwards [h.coordinateForm g] with y hy
  ext j k
  rw [metricMatrix_apply, metricMatrix_apply, hy]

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
  (g.contDiffAt_coordinateForm (contMDiffAt_symm_of_mem_maximalAtlas
    (IsManifold.maximalAtlas_subset_restrictScalars ℝ he) hw)).differentiableAt (by simp)

omit [FiniteDimensional ℂ E] in
include hg in
/-- A Hermitian metric read in a holomorphic chart is symmetric, invariant under `i` and positive
definite at every point of the target. -/
private theorem coordinateForm_symm_properties
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) (hw : w ∈ e.target) :
    (∀ u v, g.coordinateForm e.symm w u v = g.coordinateForm e.symm w v u) ∧
      (∀ u v, g.coordinateForm e.symm w (Complex.I • u) (Complex.I • v) =
        g.coordinateForm e.symm w u v) ∧
      ∀ v, v ≠ 0 → 0 < g.coordinateForm e.symm w v v :=
  ⟨g.coordinateForm_comm _ w, coordinateForm_I_smul_I_smul hg
      ((contMDiffAt_symm_of_mem_maximalAtlas he hw).mdifferentiableAt (by simp)),
    fun _ hv ↦ g.coordinateForm_apply_self_pos ((e.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas
      (IsManifold.maximalAtlas_subset_restrictScalars ℝ he) hw).mfderivToContinuousLinearEquiv
        (by simp)).injective hv⟩

omit [FiniteDimensional ℂ E] in
open scoped ComplexOrder in
include hg in
/-- In a holomorphic chart, the matrix of a Hermitian metric in a linearly independent family of
vectors is positive definite at every point of the target. -/
theorem posDef_metricMatrix_symm {b : ι → E} (hb : LinearIndependent ℂ b)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) (hw : w ∈ e.target) :
    (g.metricMatrix b e.symm w).PosDef :=
  posDef_metricMatrix hg ((contMDiffAt_symm_of_mem_maximalAtlas he hw).mdifferentiableAt (by simp))
    ((e.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas
      (IsManifold.maximalAtlas_subset_restrictScalars ℝ he) hw).mfderivToContinuousLinearEquiv
        (by simp)).injective hb

omit [FiniteDimensional ℂ E] in
include hg in
/-- The first derivative of a Hermitian metric in a holomorphic chart is symmetric and invariant
under `i` in its last two arguments. -/
private theorem derivative_coordinateForm_symmetries
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) (hw : w ∈ e.target) (x u v : E) :
    fderiv ℝ (g.coordinateForm e.symm) w x u v = fderiv ℝ (g.coordinateForm e.symm) w x v u ∧
      fderiv ℝ (g.coordinateForm e.symm) w x (Complex.I • u) (Complex.I • v) =
        fderiv ℝ (g.coordinateForm e.symm) w x u v := by
  refine ⟨fderiv_apply_apply_comm (.of_forall fun y ↦ g.coordinateForm_comm _ y u v) x, ?_⟩
  have hd := (g.differentiableAt_coordinateForm_symm he hw).hasFDerivAt.clm_apply_const₂
  have hI : (fun y ↦ g.coordinateForm e.symm y (Complex.I • u) (Complex.I • v)) =ᶠ[𝓝 w]
      fun y ↦ g.coordinateForm e.symm y u v := by
    filter_upwards [e.open_target.mem_nhds hw] with y hy
    exact coordinateForm_I_smul_I_smul hg
      ((contMDiffAt_symm_of_mem_maximalAtlas he hy).mdifferentiableAt (by simp)) u v
  exact DFunLike.congr_fun ((hd _ _).unique ((hd u v).congr_of_eventuallyEq hI)) x

omit [FiniteDimensional ℂ E] in
include hg in
/-- In the first derivative of a Hermitian metric in a holomorphic chart, multiplication by `i`
moves from the last argument to the one before with a sign. -/
private theorem derivative_coordinateForm_I_smul_right
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) (hw : w ∈ e.target) (x u v : E) :
    fderiv ℝ (g.coordinateForm e.symm) w x u (Complex.I • v) =
      -fderiv ℝ (g.coordinateForm e.symm) w x (Complex.I • u) v :=
  LinearMap.BilinForm.apply_I_smul_right
    (B := (fderiv ℝ (g.coordinateForm e.symm) w x).toBilinForm)
    (fun u v ↦ (g.derivative_coordinateForm_symmetries hg he hw x u v).2) u v

omit [FiniteDimensional ℂ E] in
include hg in
/-- In a holomorphic chart, the entries of the matrix `H` of a Hermitian metric have vanishing real
derivative at `w` exactly when the field of bilinear forms has. -/
theorem hasFDerivAt_metricMatrix_zero_iff (b : Basis ι ℂ E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) (hw : w ∈ e.target) :
    (∀ j k, HasFDerivAt (𝕜 := ℝ) (fun w ↦ g.metricMatrix b e.symm w j k) 0 w) ↔
      fderiv ℝ (g.coordinateForm e.symm) w = 0 := by
  have hd := (g.differentiableAt_coordinateForm_symm he hw).hasFDerivAt.clm_apply_const₂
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
      LinearMap.congr_fun (b.ext_real (f := ((A x).flip (b k)).toLinearMap) (g := 0)
        (fun j ↦ (hb x j k).1) fun j ↦ (hb x j k).2) u
    ext x u v
    refine LinearMap.congr_fun (b.ext_real (f := (A x u).toLinearMap) (g := 0)
      (fun k ↦ hbu x k u) fun k ↦ ?_) v
    rw [ContinuousLinearMap.coe_coe, LinearMap.zero_apply,
      g.derivative_coordinateForm_I_smul_right hg he hw, hbu, neg_zero]
  · intro h j k
    -- The derivative of a value of the metric is `fderiv ℝ (g.coordinateForm e.symm) w` with its
    -- last two arguments fixed, hence `0`.
    have hz (u v : E) : HasFDerivAt (𝕜 := ℝ) (fun y ↦ g.coordinateForm e.symm y u v) 0 w :=
      (hd u v).congr_fderiv (by
        ext x
        simp only [ContinuousLinearMap.flip_apply, h, zero_apply])
    have h₁ := Complex.ofRealCLM.hasFDerivAt.comp w (hz (b j) (b k))
    have h₂ := (Complex.I • Complex.ofRealCLM).hasFDerivAt.comp w (hz (Complex.I • b j) (b k))
    refine ((h₁.add h₂).congr_of_eventuallyEq (.of_eq (funext fun y ↦
      g.metricMatrix_apply_eq_ofReal_add b e.symm y j k))).congr_fderiv ?_
    ext; simp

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
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.maximalAtlas_subset_restrictScalars ℝ he) hw
  have hsm := (g.fundamentalForm hg).contMDiff (e.symm w)
  let φ : E → E [⋀^Fin 2]→L[ℝ] ℝ := mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (g.fundamentalForm hg).val
  have hφ : DifferentiableAt ℝ φ w :=
    (((g.fundamentalForm hg).contDiffOn_mpullback e.open_target
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.maximalAtlas_subset_restrictScalars ℝ he)))
        |>.contDiffAt (e.open_target.mem_nhds hw)).differentiableAt (by simp)
  have hd := (g.differentiableAt_coordinateForm_symm he hw).hasFDerivAt.clm_apply_const₂
  have hφA (t u v : E) : fderiv ℝ φ w t ![u, v] = A t (Complex.I • u) v := by
    have heq : (fun y ↦ φ y ![u, v]) =ᶠ[𝓝 w]
        fun y ↦ g.coordinateForm e.symm y (Complex.I • u) v := by
      filter_upwards [e.open_target.mem_nhds hw] with y hy
      have hs := ((hψ y hy).mdifferentiableAt (by simp)).mfderiv_modelWithCornersSelf_smul ℝ
        Complex.I u
      rw [coordinateForm_apply]
      refine (mpullback_apply_pair e.symm _ y u v).trans ?_
      refine (g.fundamentalForm_apply_eq_inner_I_smul hg _ _).trans ?_
      exact congrArg (fun a ↦ g.inner (e.symm y) a _) hs.symm
    rw [← fderiv_continuousAlternatingMap_apply_const_apply hφ,
      ((hd (Complex.I • u) v).congr_of_eventuallyEq heq).fderiv]
    simp only [ContinuousLinearMap.flip_apply, A]
  have h := DFunLike.congr_fun
    (mpullback_mextDeriv_at (hψℝ.of_le (by simp)) (hsm.of_le (by simp))) (![x, y, z] : Fin 3 → E)
  refine ((mpullback_apply e.symm _ w (![x, y, z] : Fin 3 → E)).symm.trans h).trans ?_
  refine (DFunLike.congr_fun (mextDeriv_eq_extDeriv φ w) (![x, y, z] : Fin 3 → E)).trans ?_
  refine (extDeriv_apply_triple w x y z).trans ?_
  rw [hφA, hφA, hφA]
  have ha := (g.derivative_coordinateForm_symmetries hg he hw y (Complex.I • z) x).1
  have hb := g.derivative_coordinateForm_I_smul_right hg he hw y x z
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
      (IsManifold.maximalAtlas_subset_restrictScalars ℝ he) hw).mfderivToContinuousLinearEquiv
        (by simp)).surjective
  constructor
  · intro h x y z
    rw [← g.mextDeriv_fundamentalForm_apply_mfderiv hg he hw, h, zero_apply]
  · intro h
    ext v
    choose u hu using fun i ↦ hsurj (v i)
    have hv : v = fun i ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm w ((![u 0, u 1, u 2] : Fin 3 → E) i) := by
      ext i; fin_cases i <;> exact (hu _).symm
    rw [hv]
    exact (g.mextDeriv_fundamentalForm_apply_mfderiv hg he hw _ _ _).trans (h _ _ _)

/-- If the entries of the matrix `H` of a Hermitian metric in a holomorphic chart have vanishing
real derivative at `w`, then `dω` vanishes at the corresponding point. The value `H(w)` is
arbitrary. -/
theorem mextDeriv_fundamentalForm_eq_zero_of_hasFDerivAt_metricMatrix (b : Basis ι ℂ E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) (hw : w ∈ e.target)
    (h : ∀ j k, HasFDerivAt (𝕜 := ℝ) (fun y ↦ g.metricMatrix b e.symm y j k) 0 w) :
    mextDeriv (g.fundamentalForm hg).val (e.symm w) = 0 := by
  rw [g.mextDeriv_fundamentalForm_eq_zero_iff hg he hw,
    (g.hasFDerivAt_metricMatrix_zero_iff hg b he hw).1 h]
  simp

/-- In holomorphic coordinates, the entries of the matrix of a Hermitian metric are the values, on
the coordinate vectors `dψ (b j)`, of the Hermitian form `h = g + i ω` of the fundamental form. -/
theorem metricMatrix_apply_eq_twoFormHermitianForm (b : ι → E) {ψ : E → M}
    (hψ : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) ψ w) (j k : ι) :
    g.metricMatrix b ψ w j k = twoFormHermitianForm E (g.fundamentalForm hg).val (ψ w)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ w (b j)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ w (b k)) := by
  have hs := hψ.mfderiv_modelWithCornersSelf_smul ℝ Complex.I (b j)
  rw [metricMatrix_apply, coordinateForm_apply, coordinateForm_apply]
  refine .trans (congrArg₂ Complex.mk ?_ ?_) (twoFormHermitianForm_def _ _).symm
  · exact ((g.fundamentalForm_apply_eq_inner_I_smul hg (ψ w) _).trans (hg _ _ _)).symm
  · refine Eq.trans ?_ (g.fundamentalForm_apply_eq_inner_I_smul hg (ψ w) _).symm
    exact congrArg (fun a ↦ g.inner (ψ w) a (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ w (b k))) hs

/-- In a holomorphic chart `e`, the Hermitian form `h = g + i ω` of a Hermitian metric is the
sesquilinear form whose matrix in the basis `b` is the metric matrix, evaluated on the images of the
tangent vectors under the differential of `e`. -/
theorem twoFormHermitianForm_eq_sum_metricMatrix [Fintype ι] (b : Basis ι ℂ E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) {x : M} (hx : x ∈ e.source) (u v : E) :
    twoFormHermitianForm E (g.fundamentalForm hg).val x u v =
      ∑ i, ∑ k, conj (b.repr (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x u) i) *
        (b.repr (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x v) k * g.metricMatrix b e.symm (e x) i k) := by
  have hex := e.map_source hx
  have heℝ := IsManifold.maximalAtlas_subset_restrictScalars ℝ he
  have hψ := (contMDiffAt_symm_of_mem_maximalAtlas he hex).mdifferentiableAt (by simp)
  have hinv (v : E) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x v) = v :=
    e.mfderiv_symm_apply_mfderiv_apply hx
      ((contMDiffAt_of_mem_maximalAtlas heℝ hx).mdifferentiableAt (by simp))
      ((contMDiffAt_symm_of_mem_maximalAtlas heℝ hex).mdifferentiableAt (by simp)) v
  have hα := (g.compatible_fundamentalForm hg).invariant.apply_I_smul_I_smul x
  let L : E →ₗ[ℂ] E := (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm (e x)).toLinearMap
  have hL (v : E) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e x) v = L v :=
    hψ.mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ v
  let S : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ :=
    ((twoFormSesqForm E (g.fundamentalForm hg).val x hα).comp L).compl₂ L
  have hS (j k : ι) : S (b j) (b k) = g.metricMatrix b e.symm (e x) j k := by
    refine .trans ?_ (g.metricMatrix_apply_eq_twoFormHermitianForm hg b hψ j k).symm
    rw [e.left_inv hx]
    exact (twoFormSesqForm_apply hα _ _).trans (congrArg₂ _ (hL _).symm (hL _).symm)
  set u' : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x u
  set v' : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x v
  have hSuv : S u' v' = twoFormHermitianForm E (g.fundamentalForm hg).val x u v :=
    (twoFormSesqForm_apply hα _ _).trans
      (congrArg₂ _ ((hL _).symm.trans (hinv u)) ((hL _).symm.trans (hinv v)))
  rw [← hSuv, ← LinearMap.sum_repr_mul_repr_mulₛₗ b b u' v']
  simp [Finsupp.sum_fintype, hS]

/-- A holomorphic change of coordinates `φ` around `0`, with differentials `φ' w`, turns a
holomorphic chart `e₀` into a holomorphic chart `e` with inverse `e₀.symm ∘ φ` near `0`. In `e`, the
metric at `w` is the metric in `e₀` at `φ w`, evaluated on the images of the vectors under
`φ' w`. -/
private theorem exists_mem_maximalAtlas_coordinateForm_eq
    (he₀ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) {φ : E → E} {φ' : E → E →L[ℂ] E}
    (hφ : ∀ w, HasFDerivAt φ (φ' w) w) (hb : Bijective (φ' 0)) (h₀ : φ 0 ∈ e₀.target) :
    ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M, 0 ∈ e.target ∧ e.symm =ᶠ[𝓝 0] e₀.symm ∘ φ ∧
      ∀ᶠ w in 𝓝 0, ∀ u v, g.coordinateForm e.symm w u v =
        g.coordinateForm e₀.symm (φ w) (φ' w u) (φ' w v) := by
  obtain ⟨e, he, h0, heq⟩ := MDifferentiableOn.exists_mem_maximalAtlas_symm_eventuallyEq he₀
    (φ := φ) (fun w _ ↦ (hφ w).differentiableAt.mdifferentiableAt.mdifferentiableWithinAt)
    univ_mem h₀ (by rwa [mfderiv_eq_fderiv, (hφ 0).fderiv])
  refine ⟨e, he, h0, heq, ?_⟩
  filter_upwards [heq.coordinateForm g,
    (hφ 0).continuousAt.eventually_mem (e₀.open_target.mem_nhds h₀)] with w hw hφw u v
  rw [hw, g.coordinateForm_comp_apply
    ((contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.maximalAtlas_subset_restrictScalars ℝ he₀) hφw).mdifferentiableAt (by simp))
    ((hφ w).restrictScalars ℝ)]
  simp only [ContinuousLinearMap.coe_restrictScalars']

/-- **The quadratic change of coordinates.** Let `e₀` be a holomorphic chart whose target contains
`0`, and suppose that `dω` vanishes at the point with coordinate `0`. Let `A` be the first
derivative at `0` of the metric `g₀` read in `e₀`. There is a symmetric complex bilinear map `Γ`,
with `2 g₀(u, Γ(x, v)) = A(x, u, v) + A(i x, i u, v)` at `0`, and a holomorphic chart `e` in which
the coordinate `w` corresponds to the coordinate `w - ½ Γ(w, w)` of `e₀`, such that the metric read
in `e` has the same value at `0` and vanishing first derivative there. -/
theorem exists_mem_maximalAtlas_fderiv_coordinateForm_eq_zero
    (he₀ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) (h₀ : 0 ∈ e₀.target)
    (hω : mextDeriv (g.fundamentalForm hg).val (e₀.symm 0) = 0) :
    ∃ Γ : E →L[ℂ] E →L[ℂ] E, (∀ u v, Γ u v = Γ v u) ∧
      (∀ x u v, g.coordinateForm e₀.symm 0 u (Γ x v) =
        (fderiv ℝ (g.coordinateForm e₀.symm) 0 x u v +
          fderiv ℝ (g.coordinateForm e₀.symm) 0 (Complex.I • x) (Complex.I • u) v) / 2) ∧
      ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M, 0 ∈ e.target ∧
        e.symm =ᶠ[𝓝 0] (fun w ↦ e₀.symm (w - (2⁻¹ : ℂ) • Γ w w)) ∧
        g.coordinateForm e.symm 0 = g.coordinateForm e₀.symm 0 ∧
        fderiv ℝ (g.coordinateForm e.symm) 0 = 0 := by
  have hAs := fun x u v ↦ (g.derivative_coordinateForm_symmetries hg he₀ h₀ x u v).1
  have hAI := fun x u v ↦ (g.derivative_coordinateForm_symmetries hg he₀ h₀ x u v).2
  obtain ⟨hGs, hGI, hG⟩ := g.coordinateForm_symm_properties hg he₀ h₀
  have hGn : (g.coordinateForm e₀.symm 0).toBilinForm.Nondegenerate :=
    ⟨fun u hu ↦ by_contra fun h ↦ (hG u h).ne' (hu u),
      fun v hv ↦ by_contra fun h ↦ (hG v h).ne' (hv v)⟩
  obtain ⟨Γ, hΓ⟩ := exists_apply_apply_eq_add_div_two hGn hGI hAI
  have hΓs : ∀ u v, Γ u v = Γ v u :=
    (forall_apply_comm_iff_cyclic_sum_eq_zero hGs hGn hGI hAs hAI hΓ).2
      ((g.mextDeriv_fundamentalForm_eq_zero_iff hg he₀ h₀).1 hω)
  let φ : E → E := fun w ↦ w - (2⁻¹ : ℂ) • Γ w w
  have hφ (w : E) : HasFDerivAt (𝕜 := ℂ) φ (.id ℂ E - Γ w) w :=
    (hasFDerivAt_id w).sub (Γ.hasFDerivAt_inv_two_smul_apply_self_of_symm hΓs w)
  have hφ0 : φ 0 = 0 := by simp [φ]
  -- The real differential of `φ`, and its derivative at the origin.
  have hφ' : fderiv ℝ φ = fun w ↦ (.id ℂ E - Γ w : E →L[ℂ] E).restrictScalars ℝ :=
    funext fun w ↦ ((hφ w).restrictScalars ℝ).fderiv
  have hφ'' : HasFDerivAt (fderiv ℝ φ)
      ((ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).comp (-Γ.restrictScalars ℝ)) 0 :=
    hφ' ▸ (ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).hasFDerivAt.comp 0
      (((Γ.hasFDerivAt (x := 0)).restrictScalars ℝ).const_sub (.id ℂ E))
  obtain ⟨e, he, h0, heq, hform⟩ := g.exists_mem_maximalAtlas_coordinateForm_eq he₀ hφ
    (by rw [map_zero, sub_zero]; exact bijective_id) (by rwa [hφ0])
  refine ⟨Γ, hΓs, hΓ, e, he, h0, heq, ?_, ?_⟩
  · ext u v
    simpa [hφ0] using hform.self_of_nhds u v
  · ext x u v
    have h := DifferentiableAt.fderiv_apply_of_bilinear_pullback (B := g.coordinateForm e.symm)
      (hφ0.symm ▸ g.differentiableAt_coordinateForm_symm he₀ h₀)
      ((hφ 0).restrictScalars ℝ).differentiableAt hφ''.differentiableAt
      (hform.mono fun w hw u v ↦ by
        simp only [hw, hφ', ContinuousLinearMap.coe_restrictScalars']) x u v
    rw [h, hφ''.fderiv, hφ', hφ0]
    simp [← apply_apply_left_add_apply_apply_right hGs hAs hAI hΓ x u v]

include hg in
/-- Around every point there are centred holomorphic coordinates in which the matrix of a Hermitian
metric at the point is the identity. -/
theorem exists_mem_maximalAtlas_metricMatrix_eq_one [DecidableEq ι] (b : Basis ι ℂ E) (p : M) :
    ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M, p ∈ e.source ∧ e p = 0 ∧
      g.metricMatrix b e.symm 0 = 1 := by
  let c := chartAt E p
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hcp : c p ∈ c.target := mem_chart_target E p
  let G := g.coordinateForm c.symm (c p)
  obtain ⟨hGs, hGI, hG⟩ := g.coordinateForm_symm_properties hg hc hcp
  obtain ⟨b', hb'⟩ := LinearMap.BilinForm.IsSymm.exists_basis_hermitian_orthonormal
    (B := G.toBilinForm) ⟨hGs⟩ hG hGI
  let L : E ≃L[ℂ] E := (b.equiv b' (b.indexEquiv b')).toContinuousLinearEquiv
  have hL (j : ι) : L (b j) = b' (b.indexEquiv b' j) := b.equiv_apply _ _ _
  let φ : E → E := fun w ↦ L w + c p
  have hφ (w : E) : HasFDerivAt (𝕜 := ℂ) φ (L : E →L[ℂ] E) w := L.hasFDerivAt.add_const _
  have hφ0 : φ 0 = c p := by simp [φ]
  obtain ⟨e, he, h0, heq, hform'⟩ := g.exists_mem_maximalAtlas_coordinateForm_eq hc hφ
    L.bijective (by rwa [hφ0])
  have hep : e.symm 0 = p := by
    rw [heq.eq_of_nhds, comp_apply, hφ0]
    exact c.left_inv (mem_chart_source E p)
  refine ⟨e, he, hep ▸ e.map_target h0, by rw [← hep, e.right_inv h0], ?_⟩
  have hform (u v : E) : g.coordinateForm e.symm 0 u v = G (L u) (L v) := by
    simpa only [hφ0, G, ContinuousLinearEquiv.coe_coe] using hform'.self_of_nhds u v
  ext j k
  simp only [ContinuousLinearMap.toBilinForm_apply] at hb'
  rw [metricMatrix_apply, hform, hform, map_smul, hL, hL, hb', Matrix.one_apply]
  simp

/-- **Osculating holomorphic coordinates.** For a Hermitian metric `g` and a fixed point `p`, there
are holomorphic coordinates centred at `p` in which the matrix `H` of the metric satisfies
`H(0) = 1` and `dH(0) = 0`, for the real derivative, exactly when `dω` vanishes at `p`. -/
theorem exists_mem_maximalAtlas_osculating_iff [DecidableEq ι] (b : Basis ι ℂ E) (p : M) :
    (∃ e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M, p ∈ e.source ∧ e p = 0 ∧
      g.metricMatrix b e.symm 0 = 1 ∧
      ∀ j k, HasFDerivAt (𝕜 := ℝ) (fun w ↦ g.metricMatrix b e.symm w j k) 0 0) ↔
      mextDeriv (g.fundamentalForm hg).val p = 0 := by
  constructor
  · rintro ⟨e, he, hp, hp0, -, h⟩
    have h0 : (0 : E) ∈ e.target := hp0 ▸ e.map_source hp
    have hep : e.symm 0 = p := by rw [← hp0, e.left_inv hp]
    exact hep ▸ g.mextDeriv_fundamentalForm_eq_zero_of_hasFDerivAt_metricMatrix hg b he h0 h
  · intro hω
    obtain ⟨e₀, he₀, hp₀, hp0, h1⟩ := g.exists_mem_maximalAtlas_metricMatrix_eq_one hg b p
    have h₀ : (0 : E) ∈ e₀.target := hp0 ▸ e₀.map_source hp₀
    have hep₀ : e₀.symm 0 = p := by rw [← hp0, e₀.left_inv hp₀]
    obtain ⟨Γ, -, -, e, he, h0, heq, hform, hd⟩ :=
      g.exists_mem_maximalAtlas_fderiv_coordinateForm_eq_zero hg he₀ h₀ (by rwa [hep₀])
    have hep : e.symm 0 = p := by simpa [hep₀] using heq.eq_of_nhds
    refine ⟨e, he, hep ▸ e.map_target h0, by rw [← hep, e.right_inv h0], ?_,
      (g.hasFDerivAt_metricMatrix_zero_iff hg b he h0).2 hd⟩
    rw [← h1]
    ext j k
    rw [metricMatrix_apply, metricMatrix_apply, hform]

omit [FiniteDimensional ℂ E] in
/-- The entries of the matrix of the metric in smooth coordinates are smooth. -/
theorem contDiffAt_metricMatrix_apply (b : ι → E) {ψ : E → M}
    (hψ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ w) (j k : ι) :
    ContDiffAt ℝ ∞ (fun w ↦ g.metricMatrix b ψ w j k) w := by
  have h (u v : E) : ContDiffAt ℝ ∞ (fun w ↦ g.coordinateForm ψ w u v) w :=
    ((g.contDiffAt_coordinateForm hψ).clm_apply contDiffAt_const).clm_apply contDiffAt_const
  refine ((Complex.ofRealCLM.contDiff.contDiffAt.comp w (h (b j) (b k))).add
    ((Complex.I • Complex.ofRealCLM).contDiff.contDiffAt.comp w
      (h (Complex.I • b j) (b k)))).congr_of_eventuallyEq (.of_eq (funext fun y ↦
        g.metricMatrix_apply_eq_ofReal_add b ψ y j k))

omit [FiniteDimensional ℂ E] in
/-- **The metric osculates the flat metric to second order.** If `H(0) = 1` and `dH(0) = 0` in a
smooth chart, for instance a holomorphic one, then every entry of `H(w) - 1` is bounded by
`C ‖w‖²` on a ball around `0`. -/
theorem exists_norm_metricMatrix_sub_one_le [Finite ι] [DecidableEq ι] (b : ι → E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (h0 : 0 ∈ e.target)
    (h1 : g.metricMatrix b e.symm 0 = 1)
    (hd : ∀ j k, HasFDerivAt (𝕜 := ℝ) (fun w ↦ g.metricMatrix b e.symm w j k) 0 0) :
    ∃ r > 0, ∃ C : ℝ, Metric.ball 0 r ⊆ e.target ∧ ∀ w ∈ Metric.ball (0 : E) r, ∀ j k,
      ‖(g.metricMatrix b e.symm w - 1) j k‖ ≤ C * ‖w‖ ^ 2 := by
  have := Fintype.ofFinite ι
  have hψ := contMDiffAt_symm_of_mem_maximalAtlas he h0
  have key (jk : ι × ι) : ∃ C : ℝ, ∀ᶠ w in 𝓝 (0 : E),
      ‖(g.metricMatrix b e.symm w - 1) jk.1 jk.2‖ ≤ C * ‖w‖ ^ 2 := by
    obtain ⟨δ, hδ, C, hC⟩ := ((g.contDiffAt_metricMatrix_apply b hψ jk.1 jk.2).of_le
      (by simp)).exists_pos_forall_norm_sub_sub_fderiv_sub_le_mul
    refine ⟨C, ?_⟩
    filter_upwards [Metric.closedBall_mem_nhds (0 : E) hδ] with w hw
    have h := hC w 0 (by simpa using hw) (by simpa using hδ.le)
    have h1' : g.metricMatrix b e.symm 0 jk.1 jk.2 = (1 : Matrix ι ι ℂ) jk.1 jk.2 := by rw [h1]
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
the metric in the identity coordinates and an orthonormal family is the identity at every point. -/
theorem metricMatrix_id_eq_one_of_inner_eq {ι : Type*} [DecidableEq ι]
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, V) ∞ V (fun x : V ↦ TangentSpace 𝓘(ℝ, V) x)}
    (hg : ∀ x (u v : V), g.inner x u v = (Inner.inner ℂ u v).re) {b : ι → V}
    (hb : Orthonormal ℂ b) (w : V) : g.metricMatrix b id w = 1 := by
  have h (u v : V) : g.coordinateForm id w u v = (Inner.inner ℂ u v).re := by
    rw [coordinateForm_apply, mfderiv_id]
    exact hg w u v
  ext j k
  have hjk := orthonormal_iff_ite.1 hb j k
  rw [metricMatrix_apply, h, h, inner_smul_left, hjk, Matrix.one_apply]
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
          g.metricMatrix b e.symm 0 = 1 ∧
          ∀ j k, HasFDerivAt (𝕜 := ℝ) (fun w ↦ g.metricMatrix b e.symm w j k) 0 0 := by
  constructor
  · exact fun h ↦ ⟨h.inner_I_smul, fun p ↦
      (g.exists_mem_maximalAtlas_osculating_iff h.inner_I_smul b p).2
        (congrFun ((SmoothForm.isClosed_def _).1 h.isClosed_fundamentalForm) p)⟩
  · exact fun ⟨hg, h⟩ ↦ ⟨hg, (SmoothForm.isClosed_def _).2 (funext fun p ↦
      (g.exists_mem_maximalAtlas_osculating_iff hg b p).1 (h p))⟩

end TauCeti
