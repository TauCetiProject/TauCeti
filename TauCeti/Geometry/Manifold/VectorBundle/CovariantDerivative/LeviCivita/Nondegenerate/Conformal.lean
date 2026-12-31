/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Strong
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Conformal
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Gradient
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Exp
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

/-!
# The Levi-Civita connection of a strong metric under conformal change

Let `g` be a strong symmetric nondegenerate metric of class `C^k`, `k ≥ 1`, of any signature, on a
manifold modelled on a real normed space, possibly with boundary or corners, and let `u` be a
function of class `C^k`. The Levi-Civita connections of `g` and of its conformal change
`ĝ = e^{2u} g` differ by the tensor

`A(Y, X) = du(X) Y + du(Y) X - g(X, Y) g^♯(du)`,

where `g^♯(du)` is the sharp of the covector `du` for `g`, its image under the continuous inverse
of the flat map of `g`: `∇^ĝ_X Y = ∇^g_X Y + A(Y, X)` for every vector field `Y` differentiable at
the base point. The sign of the last term is fixed by `g(A(Y, X), Z) + g(Y, A(Z, X)) =
2 du(X) g(Y, Z)`, which is the derivative of the factor `e^{2u}`.

The tensor is built from `g` and `u` alone and is added to a connection with Mathlib's
`CovariantDerivative.addOneForm`. Adding it to a torsion-free connection compatible with `g` gives
a torsion-free connection compatible with `ĝ`: torsion-freeness since `A` is symmetric, and
compatibility by the product rule for `e^{2u} g(Y, Z)`. The uniqueness theorem
`TauCeti.Manifold.ContMDiffNondegenerateMetric.leviCivitaConnection_unique`, which holds at every
regularity on every normed model, then identifies the result with every torsion-free connection
compatible with `ĝ`, in particular with the connection
`TauCeti.Manifold.ContMDiffNondegenerateMetric.chartLeviCivitaConnection` of `ĝ`. The only use of
strongness is the sharp `g^♯(du)`; no finite dimensionality or completeness is needed. For
Riemannian metrics on finite-dimensional manifolds, given by a `RiemannianBundle` instance, the
same formula is `Bundle.ContMDiffRiemannianMetric.leviCivitaConnection_rescale_apply` together with
`TauCeti.Manifold.conformalConnectionTensor_exp_two_mul_apply`.

## Main definitions and results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `conformalConnectionTensor`: the tensor `A` above.
* `conformalConnectionTensor_apply`, `conformalConnectionTensor_comm` and
  `apply_conformalConnectionTensor`: its value, its symmetry, and its pairing with a third vector
  where `g` is invertible.
* `contMDiff_conformalConnectionTensor_apply`: on a Banach model space, for a strong metric of
  class `C^k` and `u` of class `C^(n + 1)`, `n ≤ k`, the tensor evaluated on two `C^n` vector
  fields is a `C^n` vector field.
* `mdifferentiableAt_conformalConnectionTensor_apply`: the pointwise version for differentiable
  vector fields.
* `IsMetricCompatible.cov_conformalConnectionTensor`: the covariant derivative of `A` is
  `(∇_v A)(Z, W) = Hess u(v, W) Z + Hess u(v, Z) W - g(Z, W) ∇_v g^♯(du)`.
* `isMetricCompatible_conformal_addOneForm`: adding `A` to a connection compatible with a strong
  metric `g` gives a connection compatible with `e^{2u} g`.
* `IsMetricCompatible.apply_eq_add_conformalConnectionTensor`: the conformal connection formula
  `∇^ĝ_X Y = ∇^g_X Y + A(Y, X)` for any torsion-free connections compatible with `g` and `ĝ`.
* `chartLeviCivitaConnection_conformal_apply`: the conformal connection formula for the
  Levi-Civita connections of a strong metric of class `C^k`, `k ≥ 1`.
* `leviCivitaConnection_conformal_apply`: the conformal connection formula for the Levi-Civita
  connection of a smooth metric on a finite-dimensional manifold.

In the namespace `Bundle.ContMDiffRiemannianMetric`:

* `isLeviCivitaConnection_conformal_leviCivitaConnection_rescale`: the Levi-Civita connection of
  the Riemannian metric `f g`, for `f = e^{2φ}`, is a Levi-Civita connection of the conformal
  change by `φ` of `g`, read as a nondegenerate metric.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  Ch. 3: the Koszul formula and the Levi-Civita connection in every signature.
* A. L. Besse, *Einstein Manifolds*, Springer (1987), Section 1.J: the conformal change of the
  Levi-Civita connection.
-/

public section

open Bundle ContinuousLinearMap
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {k : ℕ∞ω} (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)
  {cov cov' : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  {Y : Π x : M, TangentSpace I x} {x : M}

/-! ### The conformal connection tensor -/

/-- The difference between the Levi-Civita connections of `g` and of its conformal change
`e^{2u} g`: `A(v, w) = du(w) v + du(v) w - g(v, w) g^♯(du)`, where `g^♯(du)` is the image of `du`
under the inverse `(g x).inverse` of the flat map of `g`. As for
`CovariantDerivative.addOneForm`, the first argument `v` is the value of the vector field being
differentiated and the second argument `w` is the direction of differentiation. The term
`g^♯(du)` is the sharp of `du` where `g` is invertible, and zero elsewhere. -/
def conformalConnectionTensor (u : M → ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  -- The tangent space carries no norm, so the operator-valued maps are formed on the model space.
  let du : E →L[ℝ] ℝ := mvfderiv I u x
  let b : E →L[ℝ] E →L[ℝ] ℝ := g x
  StrongDual.smulRightL ℝ E E du + du.smulRight (.id ℝ E) -
    (compL ℝ E ℝ E (toSpanSingleton ℝ (b.inverse du))).comp b

/-- The conformal connection tensor is `A(v, w) = du(w) v + du(v) w - g(v, w) g^♯(du)`. -/
@[simp]
theorem conformalConnectionTensor_apply (u : M → ℝ) (x : M) (v w : TangentSpace I x) :
    g.conformalConnectionTensor u x v w =
      mvfderiv I u x w • v + mvfderiv I u x v • w -
        g x v w • (g x).inverse (mvfderiv I u x) :=
  (rfl)

/-- The conformal connection tensor is symmetric, which is why the conformally changed connection
stays torsion free. -/
theorem conformalConnectionTensor_comm (u : M → ℝ) (x : M) (v w : TangentSpace I x) :
    g.conformalConnectionTensor u x v w = g.conformalConnectionTensor u x w v := by
  rw [conformalConnectionTensor_apply, conformalConnectionTensor_apply, g.apply_comm x v w,
    add_comm (mvfderiv I u x w • v)]

/-- The pairing of the conformal connection tensor with a third vector at a point where `g` is
invertible: `g(A(v, w), z) = du(w) g(v, z) + du(v) g(w, z) - du(z) g(v, w)`. -/
theorem apply_conformalConnectionTensor (u : M → ℝ) (hx : (g x).IsInvertible)
    (v w z : TangentSpace I x) :
    g x (g.conformalConnectionTensor u x v w) z =
      mvfderiv I u x w * g x v z + mvfderiv I u x v * g x w z -
        mvfderiv I u x z * g x v w := by
  simp only [conformalConnectionTensor_apply, map_sub, map_add, map_smul, sub_apply, add_apply,
    smul_apply, hx.self_apply_inverse, smul_eq_mul]
  ring

/-- On a Banach model space, the conformal connection tensor of a strong metric `g` of class
`C^k` and a `C^(n + 1)` function `u`, evaluated on two `C^n` vector fields, is a `C^n` vector
field, for `n ≤ k`. -/
theorem contMDiff_conformalConnectionTensor_apply [CompleteSpace E] (hg : g.IsStrong) {n : ℕ∞ω}
    (hn : n ≤ k) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) (n + 1) u)
    {Y Z : Π x : M, TangentSpace I x} (hY : CMDiff n (T% Y)) (hZ : CMDiff n (T% Z)) :
    CMDiff n (T% (fun y ↦ g.conformalConnectionTensor u y (Y y) (Z y))) := by
  have hdu := hu.contMDiff_totalSpaceMk_mvfderiv
  have hdu_apply {V : Π x : M, TangentSpace I x} (hV : CMDiff n (T% V)) :
      ContMDiff I 𝓘(ℝ) n (fun y ↦ mvfderiv I u y (V y)) := fun x ↦ by
    simpa [contMDiffAt_section_iff] using hdu.clm_bundle_apply hV x
  have hgYZ : ContMDiff I 𝓘(ℝ) n (fun y ↦ g y (Y y) (Z y)) := fun x ↦
    g.contMDiffAt_apply hn (hY x) (hZ x)
  refine ((((hdu_apply hZ).smul_section hY).add_section
    ((hdu_apply hY).smul_section hZ)).sub_section
      (hgYZ.smul_section (hg.contMDiff_inverse_apply hn hdu))).congr fun y ↦ ?_
  simp [conformalConnectionTensor_apply]

/-! ### Conformal change of compatible connections -/

variable {g}

/-- **Conformal change of a compatible connection.** If `∇` is compatible with a strong metric `g`
of class `C^k`, `k ≥ 1`, then `∇ + A` is compatible with the conformal change `e^{2u} g`, for `u`
of class `C^k` and its conformal connection tensor `A`. -/
theorem isMetricCompatible_conformal_addOneForm (hk : 1 ≤ k) (hg : g.IsStrong) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) k u) (h : g.IsMetricCompatible cov) :
    (g.conformal u hu).IsMetricCompatible (cov.addOneForm (g.conformalConnectionTensor u)) := by
  refine isMetricCompatible_iff.2 fun x X σ τ hX hσ hτ ↦ ?_
  have hk0 : k ≠ 0 := (one_pos.trans_le hk).ne'
  have hux : MDiffAt u x := hu.mdifferentiableAt hk0
  have hgx : MDiffAt (fun y ↦ g y (σ y) (τ y)) x := g.mdifferentiableAt_apply hk0 hσ hτ
  have h2u : MDiffAt (fun y ↦ 2 * u y) x := mdifferentiableAt_const.mul hux
  have hexpd : MDiffAt (fun y ↦ Real.exp (2 * u y)) x :=
    Real.differentiable_exp.differentiableAt.comp_mdifferentiableAt h2u
  have hexp : mvfderiv I (fun y ↦ Real.exp (2 * u y)) x =
      Real.exp (2 * u x) • (2 : ℝ) • mvfderiv I u x := by
    rw [TauCeti.mvfderiv_exp h2u, mvfderiv_fun_mul mdifferentiableAt_const hux]
    simp [mvfderiv_const]
  simp only [conformal_apply]
  rw [mvfderiv_fun_mul hexpd hgx, hexp]
  simp only [CovariantDerivative.addOneForm, add_apply, map_add, smul_apply, smul_eq_mul,
    g.apply_conformalConnectionTensor u (hg.isInvertible x),
    (isMetricCompatible_iff.1 h) hX hσ hτ]
  rw [g.apply_comm x (σ x) (g.conformalConnectionTensor u x (τ x) (X x)),
    g.apply_conformalConnectionTensor u (hg.isInvertible x), g.apply_comm x (X x) (τ x),
    g.apply_comm x (τ x) (σ x), g.apply_comm x (X x) (σ x)]
  ring

/-- The conformal connection tensor on two vector fields, with `du` written as the pairing with
`G = g^♯(du)`: `A(Z, W) = g(G, W) Z + g(G, Z) W - g(Z, W) G`. -/
private theorem conformalConnectionTensor_eq_add (hg : g.IsStrong) (u : M → ℝ)
    (Z W : Π x : M, TangentSpace I x) :
    letI G := fun y ↦ (g y).inverse (mvfderiv I u y)
    (fun y ↦ g.conformalConnectionTensor u y (Z y) (W y)) =
      (fun y ↦ g y (G y) (W y)) • Z + (fun y ↦ g y (G y) (Z y)) • W +
        (fun y ↦ -g y (Z y) (W y)) • G := by
  funext y
  simp only [conformalConnectionTensor_apply, Pi.add_apply, Pi.smul_apply',
    hg.apply_inverse_apply, neg_smul, sub_eq_add_neg]

/-- On a Banach model space, the conformal connection tensor of a strong metric of class `C^k`,
`k ≥ 1`, and a function which is `C²` at `x`, evaluated on two vector fields differentiable at `x`,
is differentiable at `x`. -/
theorem mdifferentiableAt_conformalConnectionTensor_apply [CompleteSpace E] (hg : g.IsStrong)
    (hk : 1 ≤ k) {u : M → ℝ} (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) {Z W : Π x : M, TangentSpace I x}
    (hZ : MDiffAt (T% Z) x) (hW : MDiffAt (T% W) x) :
    MDiffAt (T% (fun y ↦ g.conformalConnectionTensor u y (Z y) (W y))) x := by
  have hk0 : k ≠ 0 := (one_pos.trans_le hk).ne'
  have hG := hg.mdifferentiableAt_inverse_mvfderiv hk hu
  exact (mdifferentiableAt_add_section
    (mdifferentiableAt_add_section ((g.mdifferentiableAt_apply hk0 hG hW).smul_section hZ)
      ((g.mdifferentiableAt_apply hk0 hG hZ).smul_section hW))
    ((g.mdifferentiableAt_apply hk0 hZ hW).neg.smul_section hG)).congr_of_eventuallyEq <|
      .of_forall fun y ↦
        congrArg (TotalSpace.mk' E y) (congrFun (conformalConnectionTensor_eq_add hg u Z W) y)

/-- **The covariant derivative of the conformal connection tensor.** Let `∇` be compatible with a
strong metric `g` of class `C^k`, `k ≥ 1`, on a manifold modelled on a Banach space, and let `u` be
`C²` at `x`. With `G = g^♯(du)` and `(∇_v A)(Z, W) = ∇_v (A(Z, W)) - A(∇_v Z, W) - A(Z, ∇_v W)`,

`(∇_v A)(Z, W) = g(∇_v G, W) Z + g(∇_v G, Z) W - g(Z, W) ∇_v G`

at `x`, where `g(∇_v G, W)` is the Hessian of `u`. -/
theorem IsMetricCompatible.cov_conformalConnectionTensor [CompleteSpace E]
    (h : g.IsMetricCompatible cov) (hg : g.IsStrong) (hk : 1 ≤ k) {u : M → ℝ}
    (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) {Z W : Π x : M, TangentSpace I x} (hZ : MDiffAt (T% Z) x)
    (hW : MDiffAt (T% W) x) (v : TangentSpace I x) :
    letI G := fun y ↦ (g y).inverse (mvfderiv I u y)
    cov (fun y ↦ g.conformalConnectionTensor u y (Z y) (W y)) x v =
      g.conformalConnectionTensor u x (cov Z x v) (W x) +
        g.conformalConnectionTensor u x (Z x) (cov W x v) +
          (g x (cov G x v) (W x) • Z x + g x (cov G x v) (Z x) • W x -
            g x (Z x) (W x) • cov G x v) := by
  set G : Π y : M, TangentSpace I y := fun y ↦ (g y).inverse (mvfderiv I u y) with hG_def
  have hk0 : k ≠ 0 := (one_pos.trans_le hk).ne'
  have hG : MDiffAt (T% G) x := hg.mdifferentiableAt_inverse_mvfderiv hk hu
  have hGy (y : M) (w : TangentSpace I y) : g y (G y) w = mvfderiv I u y w :=
    hg.apply_inverse_apply y _ w
  have hGW := g.mdifferentiableAt_apply hk0 hG hW
  have hGZ := g.mdifferentiableAt_apply hk0 hG hZ
  have hZW : MDiffAt (fun y ↦ -g y (Z y) (W y)) x := (g.mdifferentiableAt_apply hk0 hZ hW).neg
  have hcov := cov.isCovariantDerivativeOnUniv
  rw [conformalConnectionTensor_eq_add hg, ← hG_def,
    hcov.add (mdifferentiableAt_add_section (hGW.smul_section hZ) (hGZ.smul_section hW))
      (hZW.smul_section hG), hcov.add (hGW.smul_section hZ) (hGZ.smul_section hW),
    hcov.leibniz hZ hGW, hcov.leibniz hW hGZ, hcov.leibniz hG hZW]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, mvfderiv_fun_neg,
    neg_apply, h.mvfderiv_eq hG hW, h.mvfderiv_eq hG hZ, h.mvfderiv_eq hZ hW]
  simp only [conformalConnectionTensor_apply, hGy]
  module

/-- **The conformal connection formula** for torsion-free connections compatible with a strong
metric `g` of class `C^k`, `k ≥ 1`, and with its conformal change `ĝ = e^{2u} g`, for `u` of class
`C^k`: `∇^ĝ_v Y = ∇^g_v Y + du(v) Y + du(Y) v - g(Y, v) g^♯(du)` for every vector field `Y`
differentiable at the base point. -/
theorem IsMetricCompatible.apply_eq_add_conformalConnectionTensor (hk : 1 ≤ k) (hg : g.IsStrong)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) k u) (h : g.IsMetricCompatible cov)
    (ht : cov.IsTorsionFree) (h' : (g.conformal u hu).IsMetricCompatible cov')
    (ht' : cov'.IsTorsionFree) (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    cov' Y x v = cov Y x v + g.conformalConnectionTensor u x (Y x) v := by
  rw [(g.conformal u hu).leviCivitaConnection_unique h' ht'
    (isMetricCompatible_conformal_addOneForm hk hg hu h)
    (CovariantDerivative.isTorsionFree_addOneForm ht (g.conformalConnectionTensor_comm u)) hY v]
  simp only [CovariantDerivative.addOneForm, add_apply]

/-- **The Levi-Civita connection of a strong metric under conformal change.** For a strong metric
`g` of class `C^k`, `k ≥ 1`, of any signature, on a manifold modelled on a normed space, and `u`
of class `C^k`, the Levi-Civita connection of `ĝ = e^{2u} g` is
`∇^ĝ_v Y = ∇^g_v Y + du(v) Y + du(Y) v - g(Y, v) g^♯(du)` on every vector field `Y`
differentiable at the base point. -/
theorem chartLeviCivitaConnection_conformal_apply (hk : 1 ≤ k) (hg : g.IsStrong) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) k u) (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    (g.conformal u hu).chartLeviCivitaConnection Y x v =
      g.chartLeviCivitaConnection Y x v + g.conformalConnectionTensor u x (Y x) v :=
  (isMetricCompatible_chartLeviCivitaConnection hk hg).apply_eq_add_conformalConnectionTensor hk
    hg hu g.isTorsionFree_chartLeviCivitaConnection
    (isMetricCompatible_chartLeviCivitaConnection hk ((g.isStrong_conformal_iff hu).2 hg))
    (g.conformal u hu).isTorsionFree_chartLeviCivitaConnection hY v

/-- **The Levi-Civita connection of a smooth metric under conformal change**, on a
finite-dimensional manifold, where every nondegenerate metric is strong: for a smooth function
`u`, `∇^ĝ_v Y = ∇^g_v Y + du(v) Y + du(Y) v - g(Y, v) g^♯(du)` for the Levi-Civita connection of
`ĝ = e^{2u} g` and every vector field `Y` differentiable at the base point. -/
theorem leviCivitaConnection_conformal_apply [FiniteDimensional ℝ E]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    (g.conformal u hu).leviCivitaConnection Y x v =
      g.leviCivitaConnection Y x v + g.conformalConnectionTensor u x (Y x) v :=
  g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
    |>.apply_eq_add_conformalConnectionTensor (by simp) g.isStrong hu
      g.isLeviCivitaConnection_leviCivitaConnection.isTorsionFree
      (g.conformal u hu).isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
      (g.conformal u hu).isLeviCivitaConnection_leviCivitaConnection.isTorsionFree hY v

end TauCeti.Manifold.ContMDiffNondegenerateMetric

namespace Bundle.ContMDiffRiemannianMetric

open TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The Levi-Civita connection of `f g`, for `f = e^(2φ)`, is a Levi-Civita connection of the
conformal change by `φ` of `g`, regarded as a nondegenerate metric. -/
theorem isLeviCivitaConnection_conformal_leviCivitaConnection_rescale
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x) {φ : M → ℝ}
    (hfφ : ∀ x, f x = Real.exp (2 * φ x)) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) :
    (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
      (ContMDiffNondegenerateMetric.ofRiemannianBundle I M).conformal φ hφ).IsLeviCivitaConnection
    (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
        ⟨(g.rescale f hf hf_pos).toRiemannianMetric⟩;
      CovariantDerivative.leviCivitaConnection I M) := by
  have hg := conformal_ofRiemannianBundle_apply g hf hf_pos hfφ hφ
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨(g.rescale f hf hf_pos).toRiemannianMetric⟩
  exact (ContMDiffNondegenerateMetric.isLeviCivitaConnection_iff_of_apply_eq_inner fun x v w ↦ by
    rw [hg, inner_riemannianBundle]).2
      (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection I)

end Bundle.ContMDiffRiemannianMetric
