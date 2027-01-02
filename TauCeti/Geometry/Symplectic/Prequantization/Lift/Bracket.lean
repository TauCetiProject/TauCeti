/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv
public import TauCeti.Geometry.Manifold.VectorField.Related
public import TauCeti.Geometry.Symplectic.Hamiltonian.Bracket
public import TauCeti.Geometry.Symplectic.Prequantization.Lift.Basic

/-!
# The prequantum lift preserves the connection and brackets

Let `A` be a connection form on a principal circle bundle `π : P → M`, read as a real one-form `a`
through the coordinate of the Lie algebra of the circle that sends the generator of
`t ↦ exp (i t)` to `1`, so that `a(V) = 1` on the vertical generator `V`. Let `σ` be a two-form on
`M` and `ℏ` a real number, and suppose that the curvature of `a` is `σ / ℏ`:

`da = π^* (σ / ℏ)`.

This is the prequantum condition; on the exact prequantum circle bundle `M × U(1)` with
`a = dt - π^* θ / ℏ` it holds when `dθ = -σ`
(`TauCeti.mextDerivₗ_mapCoeff_exactPrequantumConnectionForm`). This file shows that the prequantum
lift `Y_f = -(X_f)^hor + (f / ℏ) V` of `TauCeti.PrincipalBundle.IsConnectionForm.prequantumLift`
preserves the connection and the brackets, and that, for `ℏ ≠ 0`, the lift with the opposite
horizontal sign in general does neither. Here `X_f` is the Hamiltonian vector field of `f` for
`σ`, normalized by `ι_{X_f} σ = df`, `(X_f)^hor` is its horizontal lift, and
`{f, g} = σ(X_f, X_g)` is the Poisson bracket.

* **Specified lifts.** Let `F` be a vector field on `P` with `a(F) = π^* (f / ℏ)`, projecting to
  `H` at a point. Cartan's formula `L_F a = ι_F da + d (a(F))` gives
  `L_F a = (1 / ℏ) π^* (ι_H σ + df)` there
  (`TauCeti.PrincipalBundle.mlieDerivForm_mapCoeff_apply`). As `π` is a submersion, for `ℏ ≠ 0`
  and `σ` nondegenerate, `F` preserves `a` at the point exactly when `H = -X_f`
  (`TauCeti.PrincipalBundle.mlieDerivForm_mapCoeff_eq_zero_iff`), while for `H = +X_f` the
  derivative is `(2 / ℏ) π^* df`
  (`TauCeti.PrincipalBundle.mlieDerivForm_mapCoeff_apply_of_mfderiv_proj_eq`), which for `ℏ ≠ 0`
  vanishes exactly where `df` does
  (`TauCeti.PrincipalBundle.mlieDerivForm_mapCoeff_eq_zero_iff_of_mfderiv_proj_eq`), and everywhere
  exactly when `f` is locally constant
  (`TauCeti.PrincipalBundle.forall_mlieDerivForm_mapCoeff_eq_zero_iff_isLocallyConstant`). With the
  bracket formula `(L_F a)(G) = F (a(G)) - a([F, G])`, the connection takes the value
  `(dg(H) - df(K) - σ(H, K)) / ℏ` on the bracket of two such fields projecting to `H` and `K`
  (`TauCeti.PrincipalBundle.circleGroupLieAlgebraEquiv_apply_mlieBracket`).
* **The prequantum lift.** Hence `L_{Y_f} a = 0`
  (`TauCeti.PrincipalBundle.IsConnectionForm.mlieDerivForm_prequantumLift_eq_zero`). For closed
  nondegenerate `σ` and functions `C²` at the base point, the bracket `[Y_f, Y_g]` projects to
  `[X_f, X_g] = -X_{{f, g}}` and takes the connection value `{f, g} / ℏ`, so
  `[Y_f, Y_g] = Y_{{f, g}}` at the point
  (`TauCeti.PrincipalBundle.IsConnectionForm.mlieBracket_prequantumLift_apply`). For `C²`
  functions this holds everywhere
  (`TauCeti.PrincipalBundle.IsConnectionForm.mlieBracket_prequantumLift`): `f ↦ Y_f` is a
  homomorphism from the Poisson algebra to the Lie algebra of vector fields.
* **The opposite sign.** For lifts `F_f` of `+X_f` with `a(F_f) = π^* (f / ℏ)`, the connection
  takes the value `-3 {f, g} / ℏ` on `[F_f, F_g]`
  (`TauCeti.PrincipalBundle.circleGroupLieAlgebraEquiv_apply_mlieBracket_of_mfderiv_proj_eq`), and
  `[F_f, F_g] = Y_{{f, g}} - (4 {f, g} / ℏ) V`
  (`TauCeti.PrincipalBundle.IsConnectionForm.mlieBracket_eq_prequantumLift_sub`). For the lifts
  `F_f = X_f^hor + (f / ℏ) V` this is `[F_f, F_g] = F_{-{f, g}} - (2 {f, g} / ℏ) V`
  (`TauCeti.PrincipalBundle.IsConnectionForm.mlieBracket_horizontalLiftField_add_smul`), so in
  general this assignment is not a homomorphism of Lie algebras: the opposite sign leaves the
  extra vertical term `-(2 {f, g} / ℏ) V` in the bracket.

## Main results

* `TauCeti.PrincipalBundle.mlieDerivForm_mapCoeff_apply`: `L_F a = (1 / ℏ) π^* (ι_H σ + df)`.
* `TauCeti.PrincipalBundle.mlieDerivForm_mapCoeff_eq_zero_iff`: for `ℏ ≠ 0` and nondegenerate
  `σ`, `L_F a = 0` iff `H = -X_f`.
* `TauCeti.PrincipalBundle.forall_mlieDerivForm_mapCoeff_eq_zero_iff_isLocallyConstant`: for
  `ℏ ≠ 0` and invertible flat maps, a lift of `+X_f` preserves the connection iff `f` is locally
  constant.
* `TauCeti.PrincipalBundle.IsConnectionForm.mlieDerivForm_prequantumLift_eq_zero`:
  `L_{Y_f} a = 0`.
* `TauCeti.PrincipalBundle.IsConnectionForm.mlieBracket_prequantumLift_apply`,
  `TauCeti.PrincipalBundle.IsConnectionForm.mlieBracket_prequantumLift`:
  `[Y_f, Y_g] = Y_{{f, g}}`.
* `TauCeti.PrincipalBundle.IsConnectionForm.mlieBracket_eq_prequantumLift_sub`: the bracket of
  lifts with the opposite horizontal sign.
* `TauCeti.PrincipalBundle.IsConnectionForm.mlieBracket_horizontalLiftField_add_smul`:
  `[F_f, F_g] = F_{-{f, g}} - (2 {f, g} / ℏ) V`.
* `TauCeti.mlieBracket_prequantumLift_exactPrequantumConnectionForm`: `[Y_f, Y_g] = Y_{{f, g}}` on
  the exact prequantum circle bundle.

## References

* B. Kostant, *Quantization and unitary representations*, in Lectures in Modern Analysis and
  Applications III, Lecture Notes in Mathematics 170, Springer, 1970, 87–208.
* M. Schottenloher, *Lecture Notes on Geometric Quantization*, version 15.6, Theorem 7.8, p. 99,
  and Proposition 7.10, p. 101, with the conjugate line convention and curvature scale `1/ℏ`.
* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Theorem 14.35 (Cartan's formula).
-/

public section

noncomputable section

open Bundle Manifold VectorField
open scoped ContDiff Manifold Topology

namespace TauCeti

namespace PrincipalBundle

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {A : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) (EuclideanSpace ℝ (Fin 1)) 1}
  {σ : SmoothTwoForm I M} {ℏ : ℝ}

/-- The base projection of the principal circle bundle. -/
local notation "πP" => ManifoldTotalSpace.proj Circle P

/-- The real connection form `a`, read through the coordinate of the Lie algebra of the circle
that sends the generator of `t ↦ exp (i t)` to `1`. -/
local notation "aP" =>
  SmoothForm.mapCoeff (circleGroupLieAlgebraEquiv : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) A

/-- The real connection form on a tangent vector is the coordinate of the connection value. -/
private theorem mapCoeff_circleGroupLieAlgebraEquiv_val_apply (p : ManifoldTotalSpace Circle P)
    (v : TangentSpace (I.prod (𝓡 1)) p) :
    (aP).val p ![v] = circleGroupLieAlgebraEquiv (A.val p ![v]) := by
  rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, ContinuousLinearEquiv.coe_coe]

/-- If `da = π^* (σ / ℏ)`, the exterior derivative of the real connection form at `p` is
`σ / ℏ` on the projections of its two arguments. -/
private theorem mextDeriv_mapCoeff_apply
    (hcurv : mextDerivₗ (I.prod (𝓡 1)) 1 aP =
      SmoothForm.mpullback πP (ManifoldTotalSpace.contMDiff_proj ∞ Circle P I (𝓡 1)) (ℏ⁻¹ • σ))
    (p : ManifoldTotalSpace Circle P) (v w : TangentSpace (I.prod (𝓡 1)) p) :
    mextDeriv (aP).val p ![v, w] =
      ℏ⁻¹ * σ.val (πP p) ![mfderiv (I.prod (𝓡 1)) I πP p v, mfderiv (I.prod (𝓡 1)) I πP p w] := by
  rw [← mextDerivₗ_apply, hcurv, SmoothForm.coe_mpullback, TauCeti.mpullback_apply_pair]
  simp

omit [IsManifold I ∞ M] [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)] in
/-- The derivative of the pullback `f ∘ π / ℏ` of a function differentiable on the base. -/
private theorem mvfderiv_comp_proj_div {f : M → ℝ} {p : ManifoldTotalSpace Circle P}
    (hf : MDifferentiableAt I 𝓘(ℝ) f (πP p)) (v : TangentSpace (I.prod (𝓡 1)) p) :
    mvfderiv (I.prod (𝓡 1)) (fun y ↦ f (πP y) / ℏ) p v =
      ℏ⁻¹ * mvfderiv I f (πP p) (mfderiv (I.prod (𝓡 1)) I πP p v) := by
  have hπ : MDifferentiableAt (I.prod (𝓡 1)) I πP p :=
    (ManifoldTotalSpace.contMDiff_proj ∞ Circle P I (𝓡 1) p).mdifferentiableAt (by simp)
  have h : (fun y ↦ f (πP y) / ℏ) = ℏ⁻¹ • (f ∘ πP) := by
    funext y
    simp [div_eq_inv_mul]
  rw [h, _root_.mvfderiv_const_smul]
  simp [mvfderiv_comp_apply p hf hπ]

/-- **Cartan's formula for a specified lift.** Let the real connection form `a` have curvature
`da = π^* (σ / ℏ)`, and let `F` be a vector field on the total space, differentiable at `p`, on
which `a` takes the values `a(F) = π^* (f / ℏ)` near `p`, for a function `f` differentiable at
the base point. Then at `p`, with `H = dπ (F p)`,

`L_F a = (1 / ℏ) π^* (ι_H σ + df)`.

No circle invariance of `F` is needed. -/
theorem mlieDerivForm_mapCoeff_apply
    (hcurv : mextDerivₗ (I.prod (𝓡 1)) 1 aP =
      SmoothForm.mpullback πP (ManifoldTotalSpace.contMDiff_proj ∞ Circle P I (𝓡 1)) (ℏ⁻¹ • σ))
    {F : Π p : ManifoldTotalSpace Circle P, TangentSpace (I.prod (𝓡 1)) p} {f : M → ℝ}
    {p : ManifoldTotalSpace Circle P}
    (hF : MDifferentiableAt (I.prod (𝓡 1)) (I.prod (𝓡 1)).tangent
      (fun y ↦ (F y : TangentBundle (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P))) p)
    (hf : MDifferentiableAt I 𝓘(ℝ) f (πP p))
    (hFa : ∀ᶠ y in 𝓝 p, circleGroupLieAlgebraEquiv (A.val y ![F y]) = f (πP y) / ℏ)
    (v : TangentSpace (I.prod (𝓡 1)) p) :
    mlieDerivForm F (aP).val p ![v] =
      ℏ⁻¹ * (σ.val (πP p) ![mfderiv (I.prod (𝓡 1)) I πP p (F p),
          mfderiv (I.prod (𝓡 1)) I πP p v] +
        mvfderiv I f (πP p) (mfderiv (I.prod (𝓡 1)) I πP p v)) := by
  have haF : (fun y ↦ (aP).val y ![F y]) =ᶠ[𝓝 p] fun y ↦ f (πP y) / ℏ :=
    hFa.mono fun y hy ↦ (mapCoeff_circleGroupLieAlgebraEquiv_val_apply y (F y)).trans hy
  rw [mlieDerivForm_apply_eq_mextDeriv_add (fun _ ↦ rfl) ((aP).mdifferentiable p) hF v,
    haF.mvfderiv_eq, mextDeriv_mapCoeff_apply hcurv, mvfderiv_comp_proj_div hf, mul_add]

/-- **A lift of `-X_f` preserves the connection.** Under the hypotheses of
`TauCeti.PrincipalBundle.mlieDerivForm_mapCoeff_apply`, if `σ` is nondegenerate at the base point
and `F p` projects to `-X_f`, then `L_F a` vanishes at `p`: `ι_{-X_f} σ + df = 0`. -/
theorem mlieDerivForm_mapCoeff_eq_zero
    (hcurv : mextDerivₗ (I.prod (𝓡 1)) 1 aP =
      SmoothForm.mpullback πP (ManifoldTotalSpace.contMDiff_proj ∞ Circle P I (𝓡 1)) (ℏ⁻¹ • σ))
    {F : Π p : ManifoldTotalSpace Circle P, TangentSpace (I.prod (𝓡 1)) p}
    {f : M → ℝ} {p : ManifoldTotalSpace Circle P} (hσ : (σ.flat (πP p)).IsInvertible)
    (hF : MDifferentiableAt (I.prod (𝓡 1)) (I.prod (𝓡 1)).tangent
      (fun y ↦ (F y : TangentBundle (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P))) p)
    (hf : MDifferentiableAt I 𝓘(ℝ) f (πP p))
    (hFa : ∀ᶠ y in 𝓝 p, circleGroupLieAlgebraEquiv (A.val y ![F y]) = f (πP y) / ℏ)
    (hFX : mfderiv (I.prod (𝓡 1)) I πP p (F p) = -σ.hamiltonianVectorField f (πP p)) :
    mlieDerivForm F (aP).val p = 0 := by
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  have hv : v = ![v 0] := (FinVec.etaExpand_eq v).symm
  rw [hv, mlieDerivForm_mapCoeff_apply hcurv hF hf hFa, hFX, ← SmoothBundleForm.eval₂_apply,
    SmoothBundleForm.eval₂_neg_left, SmoothTwoForm.eval₂_hamiltonianVectorField_of_isInvertible hσ,
    neg_add_cancel, mul_zero, FunLike.coe_zero, Pi.zero_apply]

/-- **The connection is preserved exactly by the lift of `-X_f`.** Under the hypotheses of
`TauCeti.PrincipalBundle.mlieDerivForm_mapCoeff_apply`, for `ℏ ≠ 0` and `σ` nondegenerate at the
base point, the Lie derivative `L_F a` vanishes at `p` exactly when `F p` projects to `-X_f`. -/
theorem mlieDerivForm_mapCoeff_eq_zero_iff
    (hcurv : mextDerivₗ (I.prod (𝓡 1)) 1 aP =
      SmoothForm.mpullback πP (ManifoldTotalSpace.contMDiff_proj ∞ Circle P I (𝓡 1)) (ℏ⁻¹ • σ))
    (hℏ : ℏ ≠ 0) {F : Π p : ManifoldTotalSpace Circle P, TangentSpace (I.prod (𝓡 1)) p}
    {f : M → ℝ} {p : ManifoldTotalSpace Circle P} (hσ : (σ.flat (πP p)).IsInvertible)
    (hF : MDifferentiableAt (I.prod (𝓡 1)) (I.prod (𝓡 1)).tangent
      (fun y ↦ (F y : TangentBundle (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P))) p)
    (hf : MDifferentiableAt I 𝓘(ℝ) f (πP p))
    (hFa : ∀ᶠ y in 𝓝 p, circleGroupLieAlgebraEquiv (A.val y ![F y]) = f (πP y) / ℏ) :
    mlieDerivForm F (aP).val p = 0 ↔
      mfderiv (I.prod (𝓡 1)) I πP p (F p) = -σ.hamiltonianVectorField f (πP p) := by
  refine ⟨fun h ↦ ?_, mlieDerivForm_mapCoeff_eq_zero hcurv hσ hF hf hFa⟩
  rw [← neg_eq_iff_eq_neg, eq_comm]
  -- `X_f = -H` is tested against every vector of the base, lifted to `p`.
  refine (SmoothTwoForm.hamiltonianVectorField_eq_iff_of_isInvertible_flat hσ).2 fun w ↦ ?_
  obtain ⟨v, rfl⟩ := (ManifoldTotalSpace.isSubmersion_proj ∞ Circle P I (𝓡 1)).surjective_mfderiv
    (by simp) p w
  have hv := mlieDerivForm_mapCoeff_apply hcurv hF hf hFa v
  rwa [h, FunLike.coe_zero, Pi.zero_apply, eq_comm, mul_eq_zero, or_iff_right (inv_ne_zero hℏ),
    add_eq_zero_iff_neg_eq, ← SmoothBundleForm.eval₂_apply, ← SmoothBundleForm.eval₂_neg_left] at hv

/-- **The Lie derivative of the connection along a lift of `+X_f`.** Under the hypotheses of
`TauCeti.PrincipalBundle.mlieDerivForm_mapCoeff_apply`, if `σ` is nondegenerate at the base point
and `F p` projects to `+X_f`, then at `p`

`L_F a = (2 / ℏ) π^* df`,

which, for `ℏ ≠ 0`, vanishes exactly where `df` does
(`TauCeti.PrincipalBundle.mlieDerivForm_mapCoeff_eq_zero_iff_of_mfderiv_proj_eq`). -/
theorem mlieDerivForm_mapCoeff_apply_of_mfderiv_proj_eq
    (hcurv : mextDerivₗ (I.prod (𝓡 1)) 1 aP =
      SmoothForm.mpullback πP (ManifoldTotalSpace.contMDiff_proj ∞ Circle P I (𝓡 1)) (ℏ⁻¹ • σ))
    {F : Π p : ManifoldTotalSpace Circle P, TangentSpace (I.prod (𝓡 1)) p}
    {f : M → ℝ} {p : ManifoldTotalSpace Circle P} (hσ : (σ.flat (πP p)).IsInvertible)
    (hF : MDifferentiableAt (I.prod (𝓡 1)) (I.prod (𝓡 1)).tangent
      (fun y ↦ (F y : TangentBundle (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P))) p)
    (hf : MDifferentiableAt I 𝓘(ℝ) f (πP p))
    (hFa : ∀ᶠ y in 𝓝 p, circleGroupLieAlgebraEquiv (A.val y ![F y]) = f (πP y) / ℏ)
    (hFX : mfderiv (I.prod (𝓡 1)) I πP p (F p) = σ.hamiltonianVectorField f (πP p))
    (v : TangentSpace (I.prod (𝓡 1)) p) :
    mlieDerivForm F (aP).val p ![v] =
      2 * ℏ⁻¹ * mvfderiv I f (πP p) (mfderiv (I.prod (𝓡 1)) I πP p v) := by
  rw [mlieDerivForm_mapCoeff_apply hcurv hF hf hFa, hFX,
    SmoothTwoForm.apply_hamiltonianVectorField_of_isInvertible hσ]
  ring

/-- **A lift of `+X_f` preserves the connection exactly at critical points.** Under the
hypotheses of `TauCeti.PrincipalBundle.mlieDerivForm_mapCoeff_apply_of_mfderiv_proj_eq`, for
`ℏ ≠ 0`, the Lie derivative `L_F a` vanishes at `p` exactly when `df` vanishes at its base point. -/
theorem mlieDerivForm_mapCoeff_eq_zero_iff_of_mfderiv_proj_eq
    (hcurv : mextDerivₗ (I.prod (𝓡 1)) 1 aP =
      SmoothForm.mpullback πP (ManifoldTotalSpace.contMDiff_proj ∞ Circle P I (𝓡 1)) (ℏ⁻¹ • σ))
    (hℏ : ℏ ≠ 0) {F : Π p : ManifoldTotalSpace Circle P, TangentSpace (I.prod (𝓡 1)) p}
    {f : M → ℝ} {p : ManifoldTotalSpace Circle P} (hσ : (σ.flat (πP p)).IsInvertible)
    (hF : MDifferentiableAt (I.prod (𝓡 1)) (I.prod (𝓡 1)).tangent
      (fun y ↦ (F y : TangentBundle (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P))) p)
    (hf : MDifferentiableAt I 𝓘(ℝ) f (πP p))
    (hFa : ∀ᶠ y in 𝓝 p, circleGroupLieAlgebraEquiv (A.val y ![F y]) = f (πP y) / ℏ)
    (hFX : mfderiv (I.prod (𝓡 1)) I πP p (F p) = σ.hamiltonianVectorField f (πP p)) :
    mlieDerivForm F (aP).val p = 0 ↔ mvfderiv I f (πP p) = 0 := by
  rw [mlieDerivForm_mapCoeff_eq_zero_iff hcurv hℏ hσ hF hf hFa, hFX, eq_neg_iff_add_eq_zero,
    ← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero,
    SmoothTwoForm.hamiltonianVectorField_eq_zero_iff_of_isInvertible hσ]

/-- **A lift of `+X_f` preserves the connection exactly for locally constant functions.**
Let `da = π^* (σ / ℏ)` with `ℏ ≠ 0` and every flat map of `σ` invertible (as for a nondegenerate
form in finite dimension), and let `F` be a vector field on the
total space, differentiable everywhere, projecting to `+X_f` and with `a(F) = π^* (f / ℏ)`, for
a differentiable function `f`. Then `L_F a = 0` exactly when `f` is locally constant. -/
theorem forall_mlieDerivForm_mapCoeff_eq_zero_iff_isLocallyConstant
    (hcurv : mextDerivₗ (I.prod (𝓡 1)) 1 aP =
      SmoothForm.mpullback πP (ManifoldTotalSpace.contMDiff_proj ∞ Circle P I (𝓡 1)) (ℏ⁻¹ • σ))
    (hℏ : ℏ ≠ 0) (hσ : ∀ x, (σ.flat x).IsInvertible)
    {F : Π p : ManifoldTotalSpace Circle P, TangentSpace (I.prod (𝓡 1)) p} {f : M → ℝ}
    (hF : ∀ p, MDifferentiableAt (I.prod (𝓡 1)) (I.prod (𝓡 1)).tangent
      (fun y ↦ (F y : TangentBundle (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P))) p)
    (hf : MDifferentiable I 𝓘(ℝ) f)
    (hFa : ∀ y, circleGroupLieAlgebraEquiv (A.val y ![F y]) = f (πP y) / ℏ)
    (hFX : ∀ y, mfderiv (I.prod (𝓡 1)) I πP y (F y) = σ.hamiltonianVectorField f (πP y)) :
    (∀ p, mlieDerivForm F (aP).val p = 0) ↔ IsLocallyConstant f := by
  simp only [fun p ↦ mlieDerivForm_mapCoeff_eq_zero_iff_of_mfderiv_proj_eq hcurv hℏ
    (hσ (πP p)) (hF p) (hf _) (Filter.Eventually.of_forall hFa) (hFX p)]
  refine ⟨fun h ↦ hf.isLocallyConstant_of_mfderiv_eq_zero fun x ↦ ?_, fun h p ↦ ?_⟩
  · obtain ⟨p, rfl⟩ := ManifoldTotalSpace.proj_surjective Circle P x
    exact mvfderiv_eq_zero_iff.1 (h p)
  · rw [Filter.EventuallyEq.mvfderiv_eq (h.eventually_eq (πP p)), mvfderiv_const]

/-- **The connection on a bracket of specified lifts.** Let `da = π^* (σ / ℏ)`, and let `F` and
`G` be vector fields on the total space, differentiable at `p`, with `a(F) = π^* (f / ℏ)` and
`a(G) = π^* (g / ℏ)` near `p`, for functions `f`, `g` differentiable at the base point. With
`H = dπ (F p)` and `K = dπ (G p)`,

`a([F, G]) = (dg(H) - df(K) - σ(H, K)) / ℏ`

at `p`. -/
theorem circleGroupLieAlgebraEquiv_apply_mlieBracket
    (hcurv : mextDerivₗ (I.prod (𝓡 1)) 1 aP =
      SmoothForm.mpullback πP (ManifoldTotalSpace.contMDiff_proj ∞ Circle P I (𝓡 1)) (ℏ⁻¹ • σ))
    {F G : Π p : ManifoldTotalSpace Circle P, TangentSpace (I.prod (𝓡 1)) p}
    {f g : M → ℝ} {p : ManifoldTotalSpace Circle P}
    (hF : MDifferentiableAt (I.prod (𝓡 1)) (I.prod (𝓡 1)).tangent
      (fun y ↦ (F y : TangentBundle (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P))) p)
    (hG : MDifferentiableAt (I.prod (𝓡 1)) (I.prod (𝓡 1)).tangent
      (fun y ↦ (G y : TangentBundle (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P))) p)
    (hf : MDifferentiableAt I 𝓘(ℝ) f (πP p)) (hg : MDifferentiableAt I 𝓘(ℝ) g (πP p))
    (hFa : ∀ᶠ y in 𝓝 p, circleGroupLieAlgebraEquiv (A.val y ![F y]) = f (πP y) / ℏ)
    (hGa : ∀ᶠ y in 𝓝 p, circleGroupLieAlgebraEquiv (A.val y ![G y]) = g (πP y) / ℏ) :
    circleGroupLieAlgebraEquiv (A.val p ![mlieBracket (I.prod (𝓡 1)) F G p]) =
      ℏ⁻¹ * (mvfderiv I g (πP p) (mfderiv (I.prod (𝓡 1)) I πP p (F p)) -
        mvfderiv I f (πP p) (mfderiv (I.prod (𝓡 1)) I πP p (G p)) -
        σ.val (πP p) ![mfderiv (I.prod (𝓡 1)) I πP p (F p),
          mfderiv (I.prod (𝓡 1)) I πP p (G p)]) := by
  -- The bracket formula `L_F a (G) = F (a(G)) - a([F, G])`, with `L_F a` from Cartan's formula.
  have h := mlieDerivForm_apply_one (V := F) ((aP).mdifferentiable p) hG
  have haG : (fun y ↦ (aP).val y ![G y]) =ᶠ[𝓝 p] fun y ↦ g (πP y) / ℏ :=
    hGa.mono fun y hy ↦ (mapCoeff_circleGroupLieAlgebraEquiv_val_apply y (G y)).trans hy
  rw [mlieDerivForm_mapCoeff_apply hcurv hF hf hFa, haG.mvfderiv_eq, mvfderiv_comp_proj_div hg,
    mapCoeff_circleGroupLieAlgebraEquiv_val_apply] at h
  linear_combination h

/-- The connection value on a bracket of specified lifts of `ε • X_f` and `ε • X_g`:
`a([F, G]) = -(2 ε + ε²) {f, g} / ℏ` at `p`. -/
private theorem circleGroupLieAlgebraEquiv_apply_mlieBracket_of_mfderiv_proj_eq_smul
    (hcurv : mextDerivₗ (I.prod (𝓡 1)) 1 aP =
      SmoothForm.mpullback πP (ManifoldTotalSpace.contMDiff_proj ∞ Circle P I (𝓡 1)) (ℏ⁻¹ • σ))
    {F G : Π p : ManifoldTotalSpace Circle P, TangentSpace (I.prod (𝓡 1)) p}
    {f g : M → ℝ} {p : ManifoldTotalSpace Circle P}
    (hF : MDifferentiableAt (I.prod (𝓡 1)) (I.prod (𝓡 1)).tangent
      (fun y ↦ (F y : TangentBundle (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P))) p)
    (hG : MDifferentiableAt (I.prod (𝓡 1)) (I.prod (𝓡 1)).tangent
      (fun y ↦ (G y : TangentBundle (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P))) p)
    (hf : MDifferentiableAt I 𝓘(ℝ) f (πP p)) (hg : MDifferentiableAt I 𝓘(ℝ) g (πP p))
    (hFa : ∀ᶠ y in 𝓝 p, circleGroupLieAlgebraEquiv (A.val y ![F y]) = f (πP y) / ℏ)
    (hGa : ∀ᶠ y in 𝓝 p, circleGroupLieAlgebraEquiv (A.val y ![G y]) = g (πP y) / ℏ) (ε : ℝ)
    (hFX : mfderiv (I.prod (𝓡 1)) I πP p (F p) = ε • σ.hamiltonianVectorField f (πP p))
    (hGX : mfderiv (I.prod (𝓡 1)) I πP p (G p) = ε • σ.hamiltonianVectorField g (πP p)) :
    circleGroupLieAlgebraEquiv (A.val p ![mlieBracket (I.prod (𝓡 1)) F G p]) =
      -(2 * ε + ε ^ 2) * σ.poissonBracket f g (πP p) / ℏ := by
  rw [circleGroupLieAlgebraEquiv_apply_mlieBracket hcurv hF hG hf hg hFa hGa, hFX, hGX, map_smul,
    map_smul, ← SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_smul_left,
    SmoothBundleForm.eval₂_smul_right]
  have h₁ := σ.poissonBracket_eq_neg_mvfderiv f g (πP p)
  have h₂ := σ.poissonBracket_eq_mvfderiv f g (πP p)
  have h₃ := σ.poissonBracket_def f g (πP p)
  simp only [smul_eq_mul]
  rw [div_eq_inv_mul]
  linear_combination (ε * ℏ⁻¹) * h₁ + (ε * ℏ⁻¹) * h₂ + (ε ^ 2 * ℏ⁻¹) * h₃

/-- **The connection on a bracket of lifts of `+X_f` and `+X_g`.** Under the hypotheses of
`TauCeti.PrincipalBundle.circleGroupLieAlgebraEquiv_apply_mlieBracket`, if `F p` and `G p` project
to `+X_f` and `+X_g`, then `a([F, G]) = -3 {f, g} / ℏ` at `p`. -/
theorem circleGroupLieAlgebraEquiv_apply_mlieBracket_of_mfderiv_proj_eq
    (hcurv : mextDerivₗ (I.prod (𝓡 1)) 1 aP =
      SmoothForm.mpullback πP (ManifoldTotalSpace.contMDiff_proj ∞ Circle P I (𝓡 1)) (ℏ⁻¹ • σ))
    {F G : Π p : ManifoldTotalSpace Circle P, TangentSpace (I.prod (𝓡 1)) p}
    {f g : M → ℝ} {p : ManifoldTotalSpace Circle P}
    (hF : MDifferentiableAt (I.prod (𝓡 1)) (I.prod (𝓡 1)).tangent
      (fun y ↦ (F y : TangentBundle (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P))) p)
    (hG : MDifferentiableAt (I.prod (𝓡 1)) (I.prod (𝓡 1)).tangent
      (fun y ↦ (G y : TangentBundle (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P))) p)
    (hf : MDifferentiableAt I 𝓘(ℝ) f (πP p)) (hg : MDifferentiableAt I 𝓘(ℝ) g (πP p))
    (hFa : ∀ᶠ y in 𝓝 p, circleGroupLieAlgebraEquiv (A.val y ![F y]) = f (πP y) / ℏ)
    (hGa : ∀ᶠ y in 𝓝 p, circleGroupLieAlgebraEquiv (A.val y ![G y]) = g (πP y) / ℏ)
    (hFX : mfderiv (I.prod (𝓡 1)) I πP p (F p) = σ.hamiltonianVectorField f (πP p))
    (hGX : mfderiv (I.prod (𝓡 1)) I πP p (G p) = σ.hamiltonianVectorField g (πP p)) :
    circleGroupLieAlgebraEquiv (A.val p ![mlieBracket (I.prod (𝓡 1)) F G p]) =
      -3 * σ.poissonBracket f g (πP p) / ℏ := by
  rw [circleGroupLieAlgebraEquiv_apply_mlieBracket_of_mfderiv_proj_eq_smul hcurv hF hG hf hg hFa
    hGa 1 (by rw [hFX, one_smul]) (by rw [hGX, one_smul])]
  ring

/-- The bracket of two vector fields `π`-related near `p` to vector fields `X` and `Y` projects to
`[X, Y]`, for vector fields differentiable at `p` and at its base point. -/
private theorem mfderiv_proj_mlieBracket [CompleteSpace E]
    {F G : Π p : ManifoldTotalSpace Circle P, TangentSpace (I.prod (𝓡 1)) p}
    {X Y : Π x : M, TangentSpace I x} {p : ManifoldTotalSpace Circle P}
    (hF : MDifferentiableAt (I.prod (𝓡 1)) (I.prod (𝓡 1)).tangent
      (fun y ↦ (F y : TangentBundle (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P))) p)
    (hG : MDifferentiableAt (I.prod (𝓡 1)) (I.prod (𝓡 1)).tangent
      (fun y ↦ (G y : TangentBundle (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P))) p)
    (hX : MDifferentiableAt I I.tangent (fun x ↦ (X x : TangentBundle I M)) (πP p))
    (hY : MDifferentiableAt I I.tangent (fun x ↦ (Y x : TangentBundle I M)) (πP p))
    (hFX : ∀ᶠ y in 𝓝 p, mfderiv (I.prod (𝓡 1)) I πP y (F y) = X (πP y))
    (hGY : ∀ᶠ y in 𝓝 p, mfderiv (I.prod (𝓡 1)) I πP y (G y) = Y (πP y)) :
    mfderiv (I.prod (𝓡 1)) I πP p (mlieBracket (I.prod (𝓡 1)) F G p) =
      mlieBracket I X Y (πP p) := by
  -- The bracket of `π`-related fields needs `C²` manifolds, which `C^∞` ones are.
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  have : IsManifold (I.prod (𝓡 1)) (minSmoothness ℝ 2) (ManifoldTotalSpace Circle P) := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  exact mfderiv_mlieBracket_of_eventually_related
    (ManifoldTotalSpace.contMDiff_proj ∞ Circle P I (𝓡 1) p) (by simp) hF hG hX hY hFX hGY

/-! ### The prequantum lift -/

namespace IsConnectionForm

variable [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P] (hA : IsConnectionForm A)
include hA

/-- The vertical generator `V` of the principal circle bundle: the fundamental vector field of the
generator of `t ↦ exp (i t)`. -/
local notation "V" =>
  rightFundamentalVectorField (I := 𝓡 1) (G := Circle) (M := ManifoldTotalSpace Circle P)
    (I.prod (𝓡 1)) circleGroupLieAlgebraGenerator

omit [IsManifold I ∞ M] [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)] hA in
/-- A multiple of the vertical generator projects to zero. -/
private theorem mfderiv_proj_smul_rightFundamentalVectorField (c : ℝ)
    (p : ManifoldTotalSpace Circle P) : mfderiv (I.prod (𝓡 1)) I πP p (c • V p) = 0 := by
  rw [map_smul, mfderiv_proj_rightFundamentalVectorField (IB := I) (IG := 𝓡 1) p _, smul_zero]

omit [PrincipalBundle Circle P] in
/-- The real connection form takes the value `c` on `c • V`. -/
private theorem circleGroupLieAlgebraEquiv_apply_smul_rightFundamentalVectorField (c : ℝ)
    (p : ManifoldTotalSpace Circle P) : circleGroupLieAlgebraEquiv (A.val p ![c • V p]) = c := by
  rw [ContinuousAlternatingMap.vecCons_smul, map_smul,
    hA.circleGroupLieAlgebraEquiv_apply_rightFundamentalVectorField_circleGroupLieAlgebraGenerator,
    smul_eq_mul, mul_one]

/-- The prequantum lift of a `C¹` function with a `C¹` Hamiltonian vector field is
differentiable. -/
private theorem mdifferentiableAt_prequantumLift [FiniteDimensional ℝ E]
    {f : M → ℝ} {p : ManifoldTotalSpace Circle P} (hf : ContMDiffAt I 𝓘(ℝ) 1 f (πP p))
    (hX : ContMDiffAt I I.tangent 1
      (fun x ↦ (σ.hamiltonianVectorField f x : TangentBundle I M)) (πP p)) :
    MDifferentiableAt (I.prod (𝓡 1)) (I.prod (𝓡 1)).tangent
      (fun y ↦ (hA.prequantumLift σ ℏ f y :
        TangentBundle (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P))) p :=
  (hA.contMDiffAt_prequantumLift σ ℏ (by simp) hf hX).mdifferentiableAt one_ne_zero

/-- **The prequantum lift preserves the connection**, `L_{Y_f} a = 0`, at a point over which `σ` is
nondegenerate and `f` and its Hamiltonian vector field are `C¹`, when `da = π^* (σ / ℏ)`. -/
theorem mlieDerivForm_prequantumLift_eq_zero [FiniteDimensional ℝ E]
    (hcurv : mextDerivₗ (I.prod (𝓡 1)) 1 aP =
      SmoothForm.mpullback πP (ManifoldTotalSpace.contMDiff_proj ∞ Circle P I (𝓡 1)) (ℏ⁻¹ • σ))
    {f : M → ℝ} {p : ManifoldTotalSpace Circle P} (hσ : (σ.flat (πP p)).IsInvertible)
    (hf : ContMDiffAt I 𝓘(ℝ) 1 f (πP p))
    (hX : ContMDiffAt I I.tangent 1
      (fun x ↦ (σ.hamiltonianVectorField f x : TangentBundle I M)) (πP p)) :
    mlieDerivForm (hA.prequantumLift σ ℏ f) (aP).val p = 0 :=
  mlieDerivForm_mapCoeff_eq_zero hcurv hσ (hA.mdifferentiableAt_prequantumLift hf hX)
    (hf.mdifferentiableAt one_ne_zero)
    (.of_forall (hA.circleGroupLieAlgebraEquiv_apply_prequantumLift σ ℏ f))
    (hA.mfderiv_proj_prequantumLift σ ℏ f p)

/-- **The prequantum lift preserves brackets at a point**: for a closed nondegenerate two-form `σ`
with `da = π^* (σ / ℏ)`, and functions `f` and `g` that are `C²` at the base point of `p`,

`[Y_f, Y_g] = Y_{{f, g}}`

at `p`. Both sides project to `[X_f, X_g] = -X_{{f, g}}`, and the connection takes the value
`{f, g} / ℏ` on both. -/
theorem mlieBracket_prequantumLift_apply [FiniteDimensional ℝ E]
    (hcurv : mextDerivₗ (I.prod (𝓡 1)) 1 aP =
      SmoothForm.mpullback πP (ManifoldTotalSpace.contMDiff_proj ∞ Circle P I (𝓡 1)) (ℏ⁻¹ • σ))
    (hσ : σ.IsNondegenerate) (hσc : σ.IsClosed) {f g : M → ℝ} {p : ManifoldTotalSpace Circle P}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f (πP p)) (hg : ContMDiffAt I 𝓘(ℝ) 2 g (πP p)) :
    mlieBracket (I.prod (𝓡 1)) (hA.prequantumLift σ ℏ f) (hA.prequantumLift σ ℏ g) p =
      hA.prequantumLift σ ℏ (σ.poissonBracket f g) p := by
  have hXf := SmoothTwoForm.contMDiffAt_hamiltonianVectorField_of_isInvertible (n := 1) (by simp)
    (hσ.isInvertible_flat (πP p)) hf
  have hXg := SmoothTwoForm.contMDiffAt_hamiltonianVectorField_of_isInvertible (n := 1) (by simp)
    (hσ.isInvertible_flat (πP p)) hg
  have hYf := hA.mdifferentiableAt_prequantumLift (ℏ := ℏ) (hf.of_le one_le_two) hXf
  have hYg := hA.mdifferentiableAt_prequantumLift (ℏ := ℏ) (hg.of_le one_le_two) hXg
  refine (hA.eq_prequantumLift_iff σ ℏ).2 ⟨?_, ?_⟩
  · -- The projection: the lifts are `π`-related to `-X_f` and `-X_g`.
    rw [mfderiv_proj_mlieBracket hYf hYg
        (mdifferentiableAt_neg_section (hXf.mdifferentiableAt one_ne_zero))
        (mdifferentiableAt_neg_section (hXg.mdifferentiableAt one_ne_zero))
        (.of_forall fun z ↦ hA.mfderiv_proj_prequantumLift σ ℏ f z)
        (.of_forall fun z ↦ hA.mfderiv_proj_prequantumLift σ ℏ g z),
      mlieBracket_neg_left, mlieBracket_neg_right, neg_neg,
      SmoothTwoForm.hamiltonianVectorField_poissonBracket_apply_of_isInvertible
        hσ.isInvertible_flat hσc hf hg, neg_neg]
  · -- The connection value, from the bracket formula for lifts of `-X_f` and `-X_g`.
    rw [circleGroupLieAlgebraEquiv_apply_mlieBracket_of_mfderiv_proj_eq_smul hcurv hYf hYg
      (hf.mdifferentiableAt two_ne_zero) (hg.mdifferentiableAt two_ne_zero)
      (.of_forall (hA.circleGroupLieAlgebraEquiv_apply_prequantumLift σ ℏ f))
      (.of_forall (hA.circleGroupLieAlgebraEquiv_apply_prequantumLift σ ℏ g)) (-1)
      (by rw [mfderiv_proj_prequantumLift, neg_one_smul])
      (by rw [mfderiv_proj_prequantumLift, neg_one_smul])]
    ring

/-- **The prequantum lift is a homomorphism of Lie algebras**: for a closed nondegenerate two-form
`σ` with `da = π^* (σ / ℏ)`, and `C²` functions `f` and `g`,

`[Y_f, Y_g] = Y_{{f, g}}`

(`TauCeti.PrincipalBundle.IsConnectionForm.mlieBracket_prequantumLift_apply` at each point). -/
theorem mlieBracket_prequantumLift [FiniteDimensional ℝ E]
    (hcurv : mextDerivₗ (I.prod (𝓡 1)) 1 aP =
      SmoothForm.mpullback πP (ManifoldTotalSpace.contMDiff_proj ∞ Circle P I (𝓡 1)) (ℏ⁻¹ • σ))
    (hσ : σ.IsNondegenerate) (hσc : σ.IsClosed) {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hg : ContMDiff I 𝓘(ℝ) 2 g) :
    mlieBracket (I.prod (𝓡 1)) (hA.prequantumLift σ ℏ f) (hA.prequantumLift σ ℏ g) =
      hA.prequantumLift σ ℏ (σ.poissonBracket f g) :=
  funext fun _ ↦ hA.mlieBracket_prequantumLift_apply hcurv hσ hσc (hf _) (hg _)

/-- A tangent vector projecting to `+X_f`, on which the connection takes the value `f / ℏ`, is the
prequantum lift of `-f` at the scale `-ℏ`. -/
private theorem eq_prequantumLift_neg_neg [FiniteDimensional ℝ E] {f : M → ℝ}
    {p : ManifoldTotalSpace Circle P} {w : TangentSpace (I.prod (𝓡 1)) p}
    (hwa : circleGroupLieAlgebraEquiv (A.val p ![w]) = f (πP p) / ℏ)
    (hwX : mfderiv (I.prod (𝓡 1)) I πP p w = σ.hamiltonianVectorField f (πP p)) :
    w = hA.prequantumLift σ (-ℏ) (-f) p :=
  (hA.eq_prequantumLift_iff σ (-ℏ)).2
    ⟨by rw [hwX, SmoothTwoForm.hamiltonianVectorField_neg, neg_neg],
      by rw [hwa, Pi.neg_apply, neg_div_neg_eq]⟩

/-- A vector field projecting to `+X_f` near `p`, on which the connection takes the values
`f / ℏ` there, agrees near `p` with the prequantum lift of `-f` at the scale `-ℏ`; for nondegenerate
`σ` and `f` that is `C²` at the base point, it is therefore differentiable at `p`. -/
private theorem mdifferentiableAt_of_mfderiv_proj_eq [FiniteDimensional ℝ E]
    (hσ : σ.IsNondegenerate) {f : M → ℝ}
    {F : Π p : ManifoldTotalSpace Circle P, TangentSpace (I.prod (𝓡 1)) p}
    {p : ManifoldTotalSpace Circle P} (hf : ContMDiffAt I 𝓘(ℝ) 2 f (πP p))
    (hFa : ∀ᶠ y in 𝓝 p, circleGroupLieAlgebraEquiv (A.val y ![F y]) = f (πP y) / ℏ)
    (hFX : ∀ᶠ y in 𝓝 p,
      mfderiv (I.prod (𝓡 1)) I πP y (F y) = σ.hamiltonianVectorField f (πP y)) :
    MDifferentiableAt (I.prod (𝓡 1)) (I.prod (𝓡 1)).tangent
      (fun y ↦ (F y : TangentBundle (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P))) p := by
  refine (hA.mdifferentiableAt_prequantumLift (ℏ := -ℏ) (f := -f)
    (hf.neg.of_le one_le_two)
    (SmoothTwoForm.contMDiffAt_hamiltonianVectorField_of_isInvertible (n := 1) (by simp)
      (hσ.isInvertible_flat (πP p)) hf.neg)).congr_of_eventuallyEq ?_
  filter_upwards [hFa, hFX] with y hya hyX
  rw [hA.eq_prequantumLift_neg_neg hya hyX]

/-- **The bracket of lifts of `+X_f` and `+X_g`.** For a closed nondegenerate two-form `σ` with
`da = π^* (σ / ℏ)` and functions `f` and `g` that are `C²` at the base point of `p`, let `F` and
`G` be vector fields on the total space projecting near `p` to `+X_f` and `+X_g`, with
`a(F) = π^* (f / ℏ)` and `a(G) = π^* (g / ℏ)` near `p`, such as `F = X_f^hor + (f / ℏ) V`. Then

`[F, G] = Y_{{f, g}} - (4 {f, g} / ℏ) V`

at `p`: the vector projecting to `-X_{{f, g}}` on which the connection takes the value
`-3 {f, g} / ℏ`. For `F_h = X_h^hor + (h / ℏ) V` this is `F_{-{f, g}} - (2 {f, g} / ℏ) V`
(`TauCeti.PrincipalBundle.IsConnectionForm.mlieBracket_horizontalLiftField_add_smul`), so in
general these lifts do not preserve brackets. -/
theorem mlieBracket_eq_prequantumLift_sub [FiniteDimensional ℝ E]
    (hcurv : mextDerivₗ (I.prod (𝓡 1)) 1 aP =
      SmoothForm.mpullback πP (ManifoldTotalSpace.contMDiff_proj ∞ Circle P I (𝓡 1)) (ℏ⁻¹ • σ))
    (hσ : σ.IsNondegenerate) (hσc : σ.IsClosed) {f g : M → ℝ}
    {F G : Π p : ManifoldTotalSpace Circle P, TangentSpace (I.prod (𝓡 1)) p}
    {p : ManifoldTotalSpace Circle P} (hf : ContMDiffAt I 𝓘(ℝ) 2 f (πP p))
    (hg : ContMDiffAt I 𝓘(ℝ) 2 g (πP p))
    (hFa : ∀ᶠ y in 𝓝 p, circleGroupLieAlgebraEquiv (A.val y ![F y]) = f (πP y) / ℏ)
    (hGa : ∀ᶠ y in 𝓝 p, circleGroupLieAlgebraEquiv (A.val y ![G y]) = g (πP y) / ℏ)
    (hFX : ∀ᶠ y in 𝓝 p,
      mfderiv (I.prod (𝓡 1)) I πP y (F y) = σ.hamiltonianVectorField f (πP y))
    (hGX : ∀ᶠ y in 𝓝 p,
      mfderiv (I.prod (𝓡 1)) I πP y (G y) = σ.hamiltonianVectorField g (πP y)) :
    mlieBracket (I.prod (𝓡 1)) F G p =
      hA.prequantumLift σ ℏ (σ.poissonBracket f g) p -
        (4 * σ.poissonBracket f g (πP p) / ℏ) • V p := by
  have hF := hA.mdifferentiableAt_of_mfderiv_proj_eq hσ hf hFa hFX
  have hG := hA.mdifferentiableAt_of_mfderiv_proj_eq hσ hg hGa hGX
  refine hA.eq_of_mfderiv_proj_eq_of_apply_eq ?_ (circleGroupLieAlgebraEquiv.injective ?_)
  · rw [mfderiv_proj_mlieBracket hF hG
        (SmoothTwoForm.mdifferentiableAt_hamiltonianVectorField_of_isInvertible
          (hσ.isInvertible_flat (πP p)) hf)
        (SmoothTwoForm.mdifferentiableAt_hamiltonianVectorField_of_isInvertible
          (hσ.isInvertible_flat (πP p)) hg) hFX hGX,
      map_sub, mfderiv_proj_prequantumLift, mfderiv_proj_smul_rightFundamentalVectorField,
      sub_zero, SmoothTwoForm.hamiltonianVectorField_poissonBracket_apply_of_isInvertible
        hσ.isInvertible_flat hσc hf hg, neg_neg]
  · rw [circleGroupLieAlgebraEquiv_apply_mlieBracket_of_mfderiv_proj_eq hcurv hF hG
        (hf.mdifferentiableAt two_ne_zero) (hg.mdifferentiableAt two_ne_zero) hFa hGa
        hFX.self_of_nhds hGX.self_of_nhds,
      ContinuousAlternatingMap.map_vecCons_sub, map_sub,
      circleGroupLieAlgebraEquiv_apply_prequantumLift,
      hA.circleGroupLieAlgebraEquiv_apply_smul_rightFundamentalVectorField]
    ring

/-- **The bracket of the opposite-sign lifts.** For a closed nondegenerate two-form `σ` with
`da = π^* (σ / ℏ)` and functions `f` and `g` that are `C²` at the base point of `p`, the lifts
`F_h = X_h^hor + (h / ℏ) V` with the opposite horizontal sign satisfy

`[F_f, F_g] = F_{-{f, g}} - (2 {f, g} / ℏ) V`

at `p`, so in general `h ↦ F_h` is not a homomorphism of Lie algebras. -/
theorem mlieBracket_horizontalLiftField_add_smul [FiniteDimensional ℝ E]
    (hcurv : mextDerivₗ (I.prod (𝓡 1)) 1 aP =
      SmoothForm.mpullback πP (ManifoldTotalSpace.contMDiff_proj ∞ Circle P I (𝓡 1)) (ℏ⁻¹ • σ))
    (hσ : σ.IsNondegenerate) (hσc : σ.IsClosed) {f g : M → ℝ} {p : ManifoldTotalSpace Circle P}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f (πP p)) (hg : ContMDiffAt I 𝓘(ℝ) 2 g (πP p)) :
    mlieBracket (I.prod (𝓡 1))
        (fun y ↦ hA.isEhresmannConnection.horizontalLiftField (σ.hamiltonianVectorField f) y +
          (f (πP y) / ℏ) • V y)
        (fun y ↦ hA.isEhresmannConnection.horizontalLiftField (σ.hamiltonianVectorField g) y +
          (g (πP y) / ℏ) • V y) p =
      hA.isEhresmannConnection.horizontalLiftField
          (σ.hamiltonianVectorField (-σ.poissonBracket f g)) p +
        (-σ.poissonBracket f g (πP p) / ℏ) • V p -
        (2 * σ.poissonBracket f g (πP p) / ℏ) • V p := by
  have ha (h : M → ℝ) (y : ManifoldTotalSpace Circle P) :
      circleGroupLieAlgebraEquiv (A.val y
          ![hA.isEhresmannConnection.horizontalLiftField (σ.hamiltonianVectorField h) y +
            (h (πP y) / ℏ) • V y]) = h (πP y) / ℏ := by
    rw [ContinuousAlternatingMap.vecCons_add, mem_horizontalDistribution.1
        (hA.isEhresmannConnection.horizontalLiftField_mem (σ.hamiltonianVectorField h) y),
      zero_add, hA.circleGroupLieAlgebraEquiv_apply_smul_rightFundamentalVectorField]
  have hπ (h : M → ℝ) (y : ManifoldTotalSpace Circle P) :
      mfderiv (I.prod (𝓡 1)) I πP y
          (hA.isEhresmannConnection.horizontalLiftField (σ.hamiltonianVectorField h) y +
            (h (πP y) / ℏ) • V y) = σ.hamiltonianVectorField h (πP y) := by
    rw [map_add, IsEhresmannConnection.mfderiv_horizontalLiftField,
      mfderiv_proj_smul_rightFundamentalVectorField, add_zero]
  have hneg : σ.hamiltonianVectorField (-σ.poissonBracket f g) =
      -σ.hamiltonianVectorField (σ.poissonBracket f g) :=
    funext fun x ↦ SmoothTwoForm.hamiltonianVectorField_neg x
  rw [hA.mlieBracket_eq_prequantumLift_sub hcurv hσ hσc hf hg (.of_forall (ha f))
      (.of_forall (ha g)) (.of_forall (hπ f)) (.of_forall (hπ g)),
    prequantumLift_def, hneg, IsEhresmannConnection.horizontalLiftField_neg, Pi.neg_apply,
    add_sub_assoc, add_sub_assoc, ← sub_smul, ← sub_smul]
  congr 2
  ring

end IsConnectionForm


end PrincipalBundle

/-! ### The exact prequantum circle bundle -/

section Exact

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **The prequantum lift on the exact prequantum circle bundle is a homomorphism of Lie
algebras.** For a nondegenerate two-form `σ = -dθ` and the connection `a = dt - π^* θ / ℏ` on
`M × U(1)`, `[Y_f, Y_g] = Y_{{f, g}}` for `C²` functions `f` and `g`. -/
theorem mlieBracket_prequantumLift_exactPrequantumConnectionForm
    (θ : SmoothForm I M ℝ 1) {σ : SmoothTwoForm I M} (ℏ : ℝ) (hθ : mextDerivₗ I 1 θ = -σ)
    (hσ : σ.IsNondegenerate) {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hg : ContMDiff I 𝓘(ℝ) 2 g) :
    mlieBracket (I.prod (𝓡 1))
        ((isConnectionForm_exactPrequantumConnectionForm θ ℏ).prequantumLift σ ℏ f)
        ((isConnectionForm_exactPrequantumConnectionForm θ ℏ).prequantumLift σ ℏ g) =
      (isConnectionForm_exactPrequantumConnectionForm θ ℏ).prequantumLift σ ℏ
        (σ.poissonBracket f g) := by
  have hσc : σ.IsClosed := by
    rw [← neg_neg σ, ← hθ]
    exact (SmoothForm.isClosed_mextDerivₗ θ).neg
  exact (isConnectionForm_exactPrequantumConnectionForm θ ℏ).mlieBracket_prequantumLift
    (mextDerivₗ_mapCoeff_exactPrequantumConnectionForm hθ) hσ hσc hf hg

end Exact

end TauCeti
