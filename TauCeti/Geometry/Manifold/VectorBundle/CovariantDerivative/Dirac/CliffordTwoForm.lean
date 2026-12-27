/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Divergence
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.CliffordCompatible
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthonormalBasis

/-!
# The Clifford two-form of a section and its divergence

Let `V` be a bundle of real inner product spaces over a Riemannian manifold `M`, with a Clifford
multiplication `c x : T_x M → End (V x)` and a field `J` of endomorphisms of `V`, such as
multiplication by `i` on the spinor bundle of a `Spinᶜ` structure. To a section `ψ` of `V` this
file attaches the field of bilinear forms on the tangent spaces

`σ_ψ(u, w) = ⟪ψ, c(u) c(w) J ψ⟫`

(`TauCeti.cliffordTwoForm`). When `c` satisfies the Clifford relation `c(v)² = -⟪v, v⟫` and `J` is
skew-adjoint, `σ_ψ` is alternating (`TauCeti.cliffordTwoForm_apply_swap`). On the positive spinors
of a `Spinᶜ` structure on a four-manifold, with `J` multiplication by `i`, it is the quadratic map
`q` of the Seiberg–Witten curvature equation `F_A⁺ = q(ψ) + η`, read on two-forms: for orthonormal
`u` and `w` the Clifford map `C(iα) = i c₂(α)` sends `u ∧ w` to `i c(u) c(w) = c(u) c(w) J`, so
`σ_ψ(u, w) = 4 ⟪q(ψ), u ∧ w⟫` by `⟪q(ψ), α⟫ = Re ⟪ψ, C(iα) ψ⟫ / 4`
(`TauCeti.SeibergWitten.inner_quadraticTwoForm_eq_re_inner`).

**The covariant derivative.** Let `∇` be a metric connection on `V`, compatible with `c` and a
connection `∇ᵀ` on the tangent bundle (`CovariantDerivative.IsCliffordCompatibleAt`), and let `J`
be parallel. Then the covariant derivative of `σ_ψ` for `∇ᵀ`
(`CovariantDerivative.derivBilinearTensor`) sees only the derivative of `ψ`:

`(∇_v σ_ψ)(u, w) = ⟪∇_v ψ, c(u) c(w) J ψ⟫ + ⟪ψ, c(u) c(w) J ∇_v ψ⟫`

(`CovariantDerivative.derivBilinearTensor_cliffordTwoForm`). No condition on `∇ᵀ` is needed: the
terms in `∇ᵀu` and `∇ᵀw` cancel by Clifford compatibility.

**The divergence.** If moreover `c` satisfies the Clifford relation at `x`, each `c(v)` and `J` are
skew-adjoint there and `J` commutes with `c`, then the divergence
`(div σ_ψ)(a) = ∑ᵢ (∇_{eᵢ} σ_ψ)(eᵢ, a)` (`CovariantDerivative.divergenceBilinearTensor`) is

`(div σ_ψ)(a) = -2 ⟪D ψ, c(a) J ψ⟫ + 2 ⟪∇_a ψ, J ψ⟫`

(`CovariantDerivative.divergenceBilinearTensor_cliffordTwoForm`), where `D` is the Dirac operator
of `(∇, c)` (`CovariantDerivative.diracOperator`). The first term collects the Clifford
contraction `∑ᵢ c(eᵢ) ∇_{eᵢ} ψ` of the derivative; the second is what the Clifford relation
`c(eᵢ) c(a) + c(a) c(eᵢ) = -2 ⟪eᵢ, a⟫` leaves over. At a solution of the Dirac equation the
divergence of `σ_ψ` is therefore the current `2 ⟪∇ ψ, J ψ⟫`
(`CovariantDerivative.divergenceBilinearTensor_cliffordTwoForm_of_diracOperator_eq_zero`), which
involves only the first derivative of `ψ`, and it is bounded by `2 ‖J‖ ‖∇_a ψ‖ ‖ψ‖`
(`CovariantDerivative.abs_divergenceBilinearTensor_cliffordTwoForm_le_of_diracOperator_eq_zero`).

This is the identity by which the Seiberg–Witten equations control the divergence of the
curvature. Over a four-manifold the divergence of the curvature of a connection is twice that of
its self-dual part
(`CovariantDerivative.IsMetricCompatible.sum_derivCurvatureTensor_eq_two_smul_sum_hom_hom`). For a
solution of `D_A ψ = 0` and `F_A⁺ = q(ψ) + η`, the curvature equation turns this into the
divergence of `q(ψ) + η`, and the identity above computes the divergence of `q(ψ)` from `∇ψ` and
`ψ` alone, with no second derivative: this is the second-order equation of Seiberg–Witten theory
expressing `d* F_A` through the current of `ψ`. Bounds on the divergence of the curvature of this
form are the divergence hypotheses of Taubes's gradient bound
(`TauCeti.SeibergWitten.innerCovariantDerivative_self_add_mul_innerCovariantDerivative_self_le`).

## Main definitions

* `TauCeti.cliffordTwoForm c J ψ`: the field of bilinear forms `(u, w) ↦ ⟪ψ, c(u) c(w) J ψ⟫`.

## Main results

* `TauCeti.cliffordTwoForm_apply_swap`: `σ_ψ` is alternating.
* `TauCeti.abs_cliffordTwoForm_apply_le`: `|σ_ψ(u, w)| ≤ |ψ|² |u| |w|`.
* `CovariantDerivative.derivBilinearTensor_cliffordTwoForm`: the covariant derivative of `σ_ψ`.
* `CovariantDerivative.divergenceBilinearTensor_cliffordTwoForm`: its divergence,
  `-2 ⟪D ψ, c(a) J ψ⟫ + 2 ⟪∇_a ψ, J ψ⟫`.
* `CovariantDerivative.divergenceBilinearTensor_cliffordTwoForm_of_diracOperator_eq_zero` and
  `CovariantDerivative.abs_divergenceBilinearTensor_cliffordTwoForm_le_of_diracOperator_eq_zero`:
  at a solution of the Dirac equation the divergence is the current `2 ⟪∇_a ψ, J ψ⟫`.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter II, §5 (Dirac bundles).
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996.
* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2.
-/

public section

open Bundle FiberBundle
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V]
  {c : Π y : M, TangentSpace I y →L[ℝ] V y →L[ℝ] V y} {J : Π y : M, V y →L[ℝ] V y}
  {ψ : Π y : M, V y}

namespace TauCeti

variable (c J ψ) in
/-- The **Clifford two-form** of a section `ψ` of a bundle with a Clifford multiplication `c` and
a field of endomorphisms `J`: the field of bilinear forms `(u, w) ↦ ⟪ψ, c(u) c(w) J ψ⟫` on the
tangent spaces. For the positive spinors of a `Spinᶜ` structure on a four-manifold, with `J`
multiplication by `i`, it is `4` times the quadratic map `q(ψ)` of the Seiberg–Witten curvature
equation, read on two-forms. -/
def cliffordTwoForm (y : M) : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
  letI (z : M) : IsNormableSpace ℝ (TangentSpace I z) := instIsNormableSpaceTangentSpace I z
  ((ContinuousLinearMap.compL ℝ (TangentSpace I y) (V y) ℝ (innerSL ℝ (ψ y))).comp
    ((ContinuousLinearMap.compL ℝ (TangentSpace I y) (V y) (V y)).flip
      ((c y).flip (J y (ψ y))))).comp (c y)

@[simp]
theorem cliffordTwoForm_apply (y : M) (u w : TangentSpace I y) :
    cliffordTwoForm c J ψ y u w = ⟪ψ y, c y u (c y w (J y (ψ y)))⟫ :=
  (rfl)

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- **The Clifford two-form is alternating.** If `c` satisfies the Clifford relation
`c(v)² = -⟪v, v⟫` at `y` and `J` is skew-adjoint there, then
`σ_ψ(w, u) = -σ_ψ(u, w)`: the symmetric part `c(u) c(w) + c(w) c(u) = -2 ⟪u, w⟫` pairs `ψ` with
`J ψ`, which is orthogonal to `ψ`. -/
theorem cliffordTwoForm_apply_swap {y : M}
    (hcl : ∀ (v : TangentSpace I y) (s : V y), c y v (c y v s) = -⟪v, v⟫ • s)
    (hJskew : ∀ s t : V y, ⟪J y s, t⟫ = -⟪s, J y t⟫) (u w : TangentSpace I y) :
    cliffordTwoForm c J ψ y w u = -cliffordTwoForm c J ψ y u w := by
  have hJ : ⟪ψ y, J y (ψ y)⟫ = 0 := inner_self_apply_eq_zero_of_skew hJskew (ψ y)
  have h := (c y).apply_apply_add_swap_eq_neg_two_inner hcl w u (J y (ψ y))
  rw [cliffordTwoForm_apply, cliffordTwoForm_apply, eq_neg_iff_add_eq_zero, ← inner_add_right, h,
    inner_smul_right, hJ, mul_zero]

/-- **The comass of the Clifford two-form.** If `c(v)` is skew-adjoint with `c(v)² = -⟪v, v⟫` and
`J` is a skew-adjoint complex structure at `y`, then `c(v)` scales norms by `|v|` and `J` preserves
them, so `|σ_ψ(u, w)| ≤ |ψ|² |u| |w|`. -/
theorem abs_cliffordTwoForm_apply_le {y : M}
    (hskew : ∀ (v : TangentSpace I y) (s t : V y), ⟪c y v s, t⟫ = -⟪s, c y v t⟫)
    (hcl : ∀ (v : TangentSpace I y) (s : V y), c y v (c y v s) = -⟪v, v⟫ • s)
    (hJskew : ∀ s t : V y, ⟪J y s, t⟫ = -⟪s, J y t⟫) (hJJ : ∀ s : V y, J y (J y s) = -s)
    (u w : TangentSpace I y) :
    |cliffordTwoForm c J ψ y u w| ≤ ‖ψ y‖ ^ 2 * ‖u‖ * ‖w‖ := by
  have hcn (v : TangentSpace I y) (s : V y) : ‖c y v s‖ = ‖v‖ * ‖s‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), ← real_inner_self_eq_norm_sq, hskew, hcl,
      inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  rw [cliffordTwoForm_apply]
  refine (abs_real_inner_le_norm _ _).trans_eq ?_
  rw [hcn, hcn, norm_apply_of_skew_of_sq_neg_id hJskew hJJ]
  ring

end TauCeti

namespace CovariantDerivative

open TauCeti

variable [IsManifold I 2 M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle 1 F V I] [IsContMDiffRiemannianBundle I 1 F V]
  {cov : _root_.CovariantDerivative I F V}
  (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)) {x : M}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [ContMDiffVectorBundle 1 F V I] in
/-- The Clifford two-form pairs vector fields differentiable at `x` to a function differentiable at
`x`, when `ψ` and `J` are differentiable at `x` and Clifford multiplication carries differentiable
vector fields and sections to differentiable sections. This is the condition under which its
covariant derivative `CovariantDerivative.derivBilinearTensor` is defined. -/
theorem _root_.TauCeti.mdifferentiableAt_cliffordTwoForm_apply (hψ : MDiffAt (T% ψ) x)
    (hcd : ∀ {Y : Π y : M, TangentSpace I y} {s : Π y : M, V y}, MDiffAt (T% Y) x →
      MDiffAt (T% s) x → MDiffAt (T% (fun y ↦ c y (Y y) (s y))) x)
    (hJs : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)) x)
    {Y Z : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    MDiffAt (fun y ↦ cliffordTwoForm c J ψ y (Y y) (Z y)) x := by
  simp only [cliffordTwoForm_apply]
  exact MDifferentiableAt.inner_bundle (IB := I) (F := F) (E := V) (b := id) hψ
    (hcd hY (hcd hZ (hJs.clm_bundle_apply hψ)))

variable (hcov : cov.IsMetricCompatible) (hcomp : cov.IsCliffordCompatibleAt covT c x)
  (hψ : MDiffAt (T% ψ) x)
  (hcd : ∀ {Y : Π y : M, TangentSpace I y} {s : Π y : M, V y}, MDiffAt (T% Y) x →
    MDiffAt (T% s) x → MDiffAt (T% (fun y ↦ c y (Y y) (s y))) x)
  (hJs : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)) x)
  (hJpar : cov.hom cov J x = 0)
include hcov hcomp hψ hcd hJs hJpar

/-- **The covariant derivative of the Clifford two-form.** Let `∇` be a metric connection on `V`,
Clifford compatible at `x` with `c` and a connection `∇ᵀ` on the tangent bundle, and let `J` be
parallel at `x`. Then the covariant derivative of `σ_ψ(u, w) = ⟪ψ, c(u) c(w) J ψ⟫` for `∇ᵀ` is
`(∇_v σ_ψ)(u, w) = ⟪∇_v ψ, c(u) c(w) J ψ⟫ + ⟪ψ, c(u) c(w) J ∇_v ψ⟫` at `x`. -/
theorem derivBilinearTensor_cliffordTwoForm (v u w : TangentSpace I x) :
    covT.derivBilinearTensor (cliffordTwoForm c J ψ) x u w v =
      ⟪cov ψ x v, c x u (c x w (J x (ψ x)))⟫ + ⟪ψ x, c x u (c x w (J x (cov ψ x v)))⟫ := by
  set Y := extend E u
  set Z := extend E w
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E u
  have hZ : MDiffAt (T% Z) x := mdifferentiableAt_extend I E w
  have hJψ := hJs.clm_bundle_apply hψ
  have hcZ := hcd hZ hJψ
  have h := covT.derivBilinearTensor_apply
    (fun _ _ hY' hZ' ↦ mdifferentiableAt_cliffordTwoForm_apply hψ hcd hJs hY' hZ') hY hZ v
  simp only [Y, Z, extend_apply_self] at h
  rw [h]
  -- Differentiate `⟪ψ, c(Y) c(Z) J ψ⟫` by the metric and the Clifford Leibniz rules.
  have hmetric := hcov.mvfderiv_inner_eq (fun _ ↦ v) hψ (hcd hY hcZ)
  have hJ := covariantDerivative_clm_apply_of_hom_eq_zero cov cov hJs hψ hJpar v
  simp only [cliffordTwoForm_apply, hmetric, hcomp.leibniz hY hcZ, hcomp.leibniz hZ hJψ, hJ,
    extend_apply_self, map_add, inner_add_right, Y, Z]
  ring

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  (hskew : ∀ (v : TangentSpace I x) (s t : V x), ⟪c x v s, t⟫ = -⟪s, c x v t⟫)
  (hcl : ∀ (v : TangentSpace I x) (s : V x), c x v (c x v s) = -⟪v, v⟫ • s)
  (hJskew : ∀ s t : V x, ⟪J x s, t⟫ = -⟪s, J x t⟫)
  (hJc : ∀ (v : TangentSpace I x) (s : V x), J x (c x v s) = c x v (J x s))
include hskew hcl hJskew hJc

/-- **The divergence of the Clifford two-form.** Under the hypotheses of
`CovariantDerivative.derivBilinearTensor_cliffordTwoForm`, let moreover `c` satisfy the Clifford
relation `c(v)² = -⟪v, v⟫` at `x`, let each `c(v)` and `J` be skew-adjoint at `x`, and let `J`
commute with `c` there. Then the divergence of `σ_ψ`
(`CovariantDerivative.divergenceBilinearTensor`) is

`(div σ_ψ)(a) = -2 ⟪D ψ, c(a) J ψ⟫ + 2 ⟪∇_a ψ, J ψ⟫`,

where `D` is the Dirac operator of `(∇, c)`. -/
theorem divergenceBilinearTensor_cliffordTwoForm (a : TangentSpace I x) :
    covT.divergenceBilinearTensor (cliffordTwoForm c J ψ) x a =
      -2 * ⟪cov.diracOperator c ψ x, c x a (J x (ψ x))⟫ + 2 * ⟪cov ψ x a, J x (ψ x)⟫ := by
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  simp only [divergenceBilinearTensor_apply_eq_sum covT _ b a,
    derivBilinearTensor_cliffordTwoForm covT hcov hcomp hψ hcd hJs hJpar, Finset.sum_add_distrib]
  -- In the terms with `∇ψ` in the first slot, `c(eᵢ)` moves onto `∇_{eᵢ} ψ`.
  have hfirst : ∑ i, ⟪cov ψ x (b i), c x (b i) (c x a (J x (ψ x)))⟫ =
      -⟪cov.diracOperator c ψ x, c x a (J x (ψ x))⟫ := by
    rw [diracOperator_eq_sum cov c ψ x b, sum_inner, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hskew, neg_neg]
  -- In the terms with `ψ` in the first slot, the Clifford relation splits off `∇_a ψ`.
  have hterm (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
      ⟪ψ x, c x (b i) (c x a (J x (cov ψ x (b i))))⟫ =
        -⟪ψ x, c x a (c x (b i) (J x (cov ψ x (b i))))⟫ -
          2 * (⟪b i, a⟫ * ⟪ψ x, J x (cov ψ x (b i))⟫) := by
    rw [eq_sub_of_add_eq ((c x).apply_apply_add_swap_eq_neg_two_inner hcl (b i) a
      (J x (cov ψ x (b i)))), inner_sub_right, real_inner_smul_right]
    ring
  -- Skew-adjointness moves `c(a)` and `J` across the inner product onto the Dirac operator.
  have hadj (s t : V x) : ⟪s, c x a (J x t)⟫ = ⟪J x (c x a s), t⟫ := by
    rw [hJskew, hskew, neg_neg]
  have hsum : ∑ i, c x (b i) (J x (cov ψ x (b i))) = J x (cov.diracOperator c ψ x) := by
    simp only [diracOperator_eq_sum cov c ψ x b, map_sum, hJc]
  have hD : ∑ i, ⟪ψ x, c x a (c x (b i) (J x (cov ψ x (b i))))⟫ =
      ⟪cov.diracOperator c ψ x, c x a (J x (ψ x))⟫ := by
    rw [← inner_sum, ← map_sum, hsum, hadj, hJc, real_inner_comm]
  have hcurrent : ∑ i, ⟪b i, a⟫ * ⟪ψ x, J x (cov ψ x (b i))⟫ = ⟪ψ x, J x (cov ψ x a)⟫ := by
    conv_rhs => rw [← b.sum_repr' a]
    simp only [map_sum, map_smul, inner_sum, real_inner_smul_right]
  -- Skew-adjointness of `J` writes the current as `⟪∇_a ψ, J ψ⟫`.
  have hJcur : ⟪ψ x, J x (cov ψ x a)⟫ = -⟪cov ψ x a, J x (ψ x)⟫ := by
    rw [← hJskew, real_inner_comm (ψ x)]
  rw [hfirst, Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, ← Finset.mul_sum, hcurrent, hD, hJcur]
  ring

/-- **The divergence of the Clifford two-form at a solution of the Dirac equation** is the current
`2 ⟪∇_a ψ, J ψ⟫`: under the hypotheses of
`CovariantDerivative.divergenceBilinearTensor_cliffordTwoForm`, if `D ψ = 0` at `x`, then
`(div σ_ψ)(a) = 2 ⟪∇_a ψ, J ψ⟫`. -/
theorem divergenceBilinearTensor_cliffordTwoForm_of_diracOperator_eq_zero (a : TangentSpace I x)
    (hD : cov.diracOperator c ψ x = 0) :
    covT.divergenceBilinearTensor (cliffordTwoForm c J ψ) x a = 2 * ⟪cov ψ x a, J x (ψ x)⟫ := by
  rw [divergenceBilinearTensor_cliffordTwoForm covT hcov hcomp hψ hcd hJs hJpar hskew hcl hJskew
    hJc, hD, inner_zero_left]
  ring

/-- **The divergence of the Clifford two-form at a solution of the Dirac equation is first
order**: under the hypotheses of
`CovariantDerivative.divergenceBilinearTensor_cliffordTwoForm_of_diracOperator_eq_zero`,
`|(div σ_ψ)(a)| ≤ 2 ‖J‖ ‖∇_a ψ‖ ‖ψ‖` at `x`. -/
theorem abs_divergenceBilinearTensor_cliffordTwoForm_le_of_diracOperator_eq_zero
    (a : TangentSpace I x) (hD : cov.diracOperator c ψ x = 0) :
    |covT.divergenceBilinearTensor (cliffordTwoForm c J ψ) x a| ≤
      2 * ‖J x‖ * ‖cov ψ x a‖ * ‖ψ x‖ := by
  rw [divergenceBilinearTensor_cliffordTwoForm_of_diracOperator_eq_zero covT hcov hcomp hψ hcd hJs
    hJpar hskew hcl hJskew hJc a hD, abs_mul, abs_two]
  calc 2 * |⟪cov ψ x a, J x (ψ x)⟫| ≤ 2 * (‖cov ψ x a‖ * (‖J x‖ * ‖ψ x‖)) := by
        gcongr
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left ((J x).le_opNorm _) (norm_nonneg _))
    _ = 2 * ‖J x‖ * ‖cov ψ x a‖ * ‖ψ x‖ := by ring

end CovariantDerivative
