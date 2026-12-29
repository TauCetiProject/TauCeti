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
preserves the connection and the brackets, and that the lift with the opposite horizontal sign
does neither.

* **Specified lifts.** Let `F` be a vector field on `P` with `a(F) = π^* (f / ℏ)`, projecting to
  `H` at a point. Cartan's formula `L_F a = ι_F da + d (a(F))` gives
  `L_F a = (1 / ℏ) π^* (ι_H σ + df)` there
  (`TauCeti.PrincipalBundle.mlieDerivForm_mapCoeff_apply`). As `π` is a submersion and `σ` is
  nondegenerate, `F` preserves `a` at the point exactly when `H = -X_f`
  (`TauCeti.PrincipalBundle.mlieDerivForm_mapCoeff_eq_zero_iff`), while for `H = +X_f` the
  derivative is `(2 / ℏ) π^* df`
  (`TauCeti.PrincipalBundle.mlieDerivForm_mapCoeff_apply_of_mfderiv_proj_eq`). With the bracket
  formula `(L_F a)(G) = F (a(G)) - a([F, G])`, the connection takes the value
  `(dg(H) - df(K) - σ(H, K)) / ℏ` on the bracket of two such fields projecting to `H` and `K`
  (`TauCeti.PrincipalBundle.circleGroupLieAlgebraEquiv_apply_mlieBracket`).
* **The prequantum lift.** Hence `L_{Y_f} a = 0`
  (`TauCeti.PrincipalBundle.IsConnectionForm.mlieDerivForm_prequantumLift_eq_zero`). For closed
  nondegenerate `σ` and `C²` functions, the bracket `[Y_f, Y_g]` projects to
  `[X_f, X_g] = -X_{{f, g}}` and takes the connection value `{f, g} / ℏ`, so
  `[Y_f, Y_g] = Y_{{f, g}}`
  (`TauCeti.PrincipalBundle.IsConnectionForm.mlieBracket_prequantumLift`): `f ↦ Y_f` is a
  homomorphism from the Poisson algebra to the Lie algebra of vector fields.
* **The opposite sign.** For lifts `F_f` of `+X_f` with `a(F_f) = π^* (f / ℏ)`, the connection
  takes the value `-3 {f, g} / ℏ` on `[F_f, F_g]`
  (`TauCeti.PrincipalBundle.circleGroupLieAlgebraEquiv_apply_mlieBracket_of_mfderiv_proj_eq`), and
  `[F_f, F_g] = Y_{{f, g}} - (4 {f, g} / ℏ) V`
  (`TauCeti.PrincipalBundle.IsConnectionForm.mlieBracket_eq_prequantumLift_sub`), which is
  `F_{-{f, g}} - (2 {f, g} / ℏ) V`: this assignment is not a homomorphism of Lie algebras.
  Changing the sign of the base field is not a change of connection alone.

## Main results

* `TauCeti.PrincipalBundle.mlieDerivForm_mapCoeff_apply`: `L_F a = (1 / ℏ) π^* (ι_H σ + df)`.
* `TauCeti.PrincipalBundle.mlieDerivForm_mapCoeff_eq_zero_iff`: `L_F a = 0` iff `H = -X_f`.
* `TauCeti.PrincipalBundle.IsConnectionForm.mlieDerivForm_prequantumLift_eq_zero`:
  `L_{Y_f} a = 0`.
* `TauCeti.PrincipalBundle.IsConnectionForm.mlieBracket_prequantumLift`:
  `[Y_f, Y_g] = Y_{{f, g}}`.
* `TauCeti.PrincipalBundle.IsConnectionForm.mlieBracket_eq_prequantumLift_sub`: the bracket of
  lifts with the opposite horizontal sign.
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
open scoped ContDiff Manifold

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

/-- If `da = π^* (σ / ℏ)`, the exterior derivative of the real connection form at `p` is
`σ / ℏ` on the projections of its two arguments. -/
private theorem mextDeriv_mapCoeff_apply
    (hcurv : mextDerivₗ (I.prod (𝓡 1)) 1 aP =
      SmoothForm.mpullback πP (ManifoldTotalSpace.contMDiff_proj ∞ Circle P I (𝓡 1)) (ℏ⁻¹ • σ))
    (p : ManifoldTotalSpace Circle P) (v w : TangentSpace (I.prod (𝓡 1)) p) :
    mextDeriv (aP).val p ![v, w] =
      ℏ⁻¹ * σ.val (πP p) ![mfderiv (I.prod (𝓡 1)) I πP p v, mfderiv (I.prod (𝓡 1)) I πP p w] := by
  rw [← mextDerivₗ_apply, hcurv, SmoothForm.mpullback_apply]
  have htuple : (fun i ↦ mfderiv (I.prod (𝓡 1)) I πP p (![v, w] i)) =
      ![mfderiv (I.prod (𝓡 1)) I πP p v, mfderiv (I.prod (𝓡 1)) I πP p w] := by
    funext i
    fin_cases i <;> rfl
  rw [htuple]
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
which `a` takes the values `a(F) = π^* (f / ℏ)` of a function `f` differentiable at the base point.
Then at `p`, with `H = dπ (F p)`,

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
    (hFa : ∀ y, circleGroupLieAlgebraEquiv (A.val y ![F y]) = f (πP y) / ℏ)
    (v : TangentSpace (I.prod (𝓡 1)) p) :
    mlieDerivForm F (aP).val p ![v] =
      ℏ⁻¹ * (σ.val (πP p) ![mfderiv (I.prod (𝓡 1)) I πP p (F p),
          mfderiv (I.prod (𝓡 1)) I πP p v] +
        mvfderiv I f (πP p) (mfderiv (I.prod (𝓡 1)) I πP p v)) := by
  rw [mlieDerivForm_apply_eq_mextDeriv_add (f := fun y ↦ f (πP y) / ℏ)
    (fun y ↦ by rw [SmoothForm.mapCoeff_val_apply]; exact hFa y) ((aP).mdifferentiable p) hF v,
    mextDeriv_mapCoeff_apply hcurv, mvfderiv_comp_proj_div hf, mul_add]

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
    (hFa : ∀ y, circleGroupLieAlgebraEquiv (A.val y ![F y]) = f (πP y) / ℏ)
    (hFX : mfderiv (I.prod (𝓡 1)) I πP p (F p) = -σ.hamiltonianVectorField f (πP p)) :
    mlieDerivForm F (aP).val p = 0 := by
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  have hv : v = ![v 0] := by
    funext i
    fin_cases i
    rfl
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
    (hFa : ∀ y, circleGroupLieAlgebraEquiv (A.val y ![F y]) = f (πP y) / ℏ) :
    mlieDerivForm F (aP).val p = 0 ↔
      mfderiv (I.prod (𝓡 1)) I πP p (F p) = -σ.hamiltonianVectorField f (πP p) := by
  have hdf (w : TangentSpace I (πP p)) : mvfderiv I f (πP p) w =
      σ.val (πP p) ![σ.hamiltonianVectorField f (πP p), w] :=
    (SmoothTwoForm.apply_hamiltonianVectorField_of_isInvertible hσ f w).symm
  constructor
  · intro h
    -- Test the flat of `σ` on `H + X_f` against every vector of the base, lifted to `p`.
    refine eq_neg_of_add_eq_zero_left (hσ.injective (ContinuousLinearMap.ext fun w ↦ ?_))
    obtain ⟨v, rfl⟩ := (ManifoldTotalSpace.isSubmersion_proj ∞ Circle P I (𝓡 1)).surjective_mfderiv
      (by simp) p w
    have hv : ℏ⁻¹ * (σ.val (πP p) ![mfderiv (I.prod (𝓡 1)) I πP p (F p),
        mfderiv (I.prod (𝓡 1)) I πP p v] +
        mvfderiv I f (πP p) (mfderiv (I.prod (𝓡 1)) I πP p v)) = 0 := by
      rw [← mlieDerivForm_mapCoeff_apply hcurv hF hf hFa, h, FunLike.coe_zero,
        Pi.zero_apply]
    rw [hdf] at hv
    simpa [SmoothTwoForm.flat_apply, SmoothBundleForm.eval₂_apply] using
      (mul_eq_zero.1 hv).resolve_left (inv_ne_zero hℏ)
  · exact mlieDerivForm_mapCoeff_eq_zero hcurv hσ hF hf hFa

/-- **The lift with the opposite horizontal sign does not preserve the connection.** Under the
hypotheses of `TauCeti.PrincipalBundle.mlieDerivForm_mapCoeff_apply`, if `σ` is nondegenerate at
the base point and `F p` projects to `+X_f`, then at `p`

`L_F a = (2 / ℏ) π^* df`,

which vanishes only at critical points of `f` (for `ℏ ≠ 0`). -/
theorem mlieDerivForm_mapCoeff_apply_of_mfderiv_proj_eq
    (hcurv : mextDerivₗ (I.prod (𝓡 1)) 1 aP =
      SmoothForm.mpullback πP (ManifoldTotalSpace.contMDiff_proj ∞ Circle P I (𝓡 1)) (ℏ⁻¹ • σ))
    {F : Π p : ManifoldTotalSpace Circle P, TangentSpace (I.prod (𝓡 1)) p}
    {f : M → ℝ} {p : ManifoldTotalSpace Circle P} (hσ : (σ.flat (πP p)).IsInvertible)
    (hF : MDifferentiableAt (I.prod (𝓡 1)) (I.prod (𝓡 1)).tangent
      (fun y ↦ (F y : TangentBundle (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P))) p)
    (hf : MDifferentiableAt I 𝓘(ℝ) f (πP p))
    (hFa : ∀ y, circleGroupLieAlgebraEquiv (A.val y ![F y]) = f (πP y) / ℏ)
    (hFX : mfderiv (I.prod (𝓡 1)) I πP p (F p) = σ.hamiltonianVectorField f (πP p))
    (v : TangentSpace (I.prod (𝓡 1)) p) :
    mlieDerivForm F (aP).val p ![v] =
      2 * ℏ⁻¹ * mvfderiv I f (πP p) (mfderiv (I.prod (𝓡 1)) I πP p v) := by
  rw [mlieDerivForm_mapCoeff_apply hcurv hF hf hFa, hFX,
    SmoothTwoForm.apply_hamiltonianVectorField_of_isInvertible hσ]
  ring

/-- **The connection on a bracket of specified lifts.** Let `da = π^* (σ / ℏ)`, and let `F` and
`G` be vector fields on the total space, differentiable at `p`, with `a(F) = π^* (f / ℏ)` and
`a(G) = π^* (g / ℏ)` for functions `f`, `g` differentiable at the base point. With `H = dπ (F p)`
and `K = dπ (G p)`,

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
    (hFa : ∀ y, circleGroupLieAlgebraEquiv (A.val y ![F y]) = f (πP y) / ℏ)
    (hGa : ∀ y, circleGroupLieAlgebraEquiv (A.val y ![G y]) = g (πP y) / ℏ) :
    circleGroupLieAlgebraEquiv (A.val p ![mlieBracket (I.prod (𝓡 1)) F G p]) =
      ℏ⁻¹ * (mvfderiv I g (πP p) (mfderiv (I.prod (𝓡 1)) I πP p (F p)) -
        mvfderiv I f (πP p) (mfderiv (I.prod (𝓡 1)) I πP p (G p)) -
        σ.val (πP p) ![mfderiv (I.prod (𝓡 1)) I πP p (F p),
          mfderiv (I.prod (𝓡 1)) I πP p (G p)]) := by
  -- The bracket formula `L_F a (G) = F (a(G)) - a([F, G])`, with `L_F a` from Cartan's formula.
  have h := mlieDerivForm_apply_one (V := F) ((aP).mdifferentiable p) hG
  have haG : (fun y ↦ (aP).val y ![G y]) = fun y ↦ g (πP y) / ℏ := by
    funext y
    rw [SmoothForm.mapCoeff_val_apply]
    exact hGa y
  rw [mlieDerivForm_mapCoeff_apply hcurv hF hf hFa, haG, mvfderiv_comp_proj_div hg,
    SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, ContinuousLinearEquiv.coe_coe] at h
  linear_combination h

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
    (hFa : ∀ y, circleGroupLieAlgebraEquiv (A.val y ![F y]) = f (πP y) / ℏ)
    (hGa : ∀ y, circleGroupLieAlgebraEquiv (A.val y ![G y]) = g (πP y) / ℏ)
    (hFX : mfderiv (I.prod (𝓡 1)) I πP p (F p) = σ.hamiltonianVectorField f (πP p))
    (hGX : mfderiv (I.prod (𝓡 1)) I πP p (G p) = σ.hamiltonianVectorField g (πP p)) :
    circleGroupLieAlgebraEquiv (A.val p ![mlieBracket (I.prod (𝓡 1)) F G p]) =
      -3 * σ.poissonBracket f g (πP p) / ℏ := by
  rw [circleGroupLieAlgebraEquiv_apply_mlieBracket hcurv hF hG hf hg hFa hGa, hFX, hGX]
  have h₁ := σ.poissonBracket_eq_neg_mvfderiv f g (πP p)
  have h₂ := σ.poissonBracket_eq_mvfderiv f g (πP p)
  have h₃ := σ.poissonBracket_def f g (πP p)
  rw [SmoothBundleForm.eval₂_apply] at h₃
  rw [div_eq_inv_mul]
  linear_combination ℏ⁻¹ * h₁ + ℏ⁻¹ * h₂ + ℏ⁻¹ * h₃

/-! ### The prequantum lift -/

namespace IsConnectionForm

variable [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P] (hA : IsConnectionForm A)
include hA

/-- The vertical generator `V` of the principal circle bundle: the fundamental vector field of the
generator of `t ↦ exp (i t)`. -/
local notation "V" =>
  rightFundamentalVectorField (I := 𝓡 1) (G := Circle) (M := ManifoldTotalSpace Circle P)
    (I.prod (𝓡 1)) circleGroupLieAlgebraGenerator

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
    (hf.mdifferentiableAt one_ne_zero) (hA.circleGroupLieAlgebraEquiv_apply_prequantumLift σ ℏ f)
    (hA.mfderiv_proj_prequantumLift σ ℏ f p)

/-- **The prequantum lift is a homomorphism of Lie algebras**: for a closed nondegenerate two-form
`σ` with `da = π^* (σ / ℏ)`, and `C²` functions `f` and `g`,

`[Y_f, Y_g] = Y_{{f, g}}`.

Both sides project to `[X_f, X_g] = -X_{{f, g}}`, and the connection takes the value
`{f, g} / ℏ` on both. -/
theorem mlieBracket_prequantumLift [FiniteDimensional ℝ E]
    (hcurv : mextDerivₗ (I.prod (𝓡 1)) 1 aP =
      SmoothForm.mpullback πP (ManifoldTotalSpace.contMDiff_proj ∞ Circle P I (𝓡 1)) (ℏ⁻¹ • σ))
    (hσ : σ.IsNondegenerate) (hσc : σ.IsClosed) {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hg : ContMDiff I 𝓘(ℝ) 2 g) :
    mlieBracket (I.prod (𝓡 1)) (hA.prequantumLift σ ℏ f) (hA.prequantumLift σ ℏ g) =
      hA.prequantumLift σ ℏ (σ.poissonBracket f g) := by
  -- The bracket of `π`-related fields needs `C²` manifolds, which `C^∞` ones are.
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  have : IsManifold (I.prod (𝓡 1)) (minSmoothness ℝ 2) (ManifoldTotalSpace Circle P) := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  have hXf := hσ.contMDiff_hamiltonianVectorField (n := 1) (by simp) (f := f) hf
  have hXg := hσ.contMDiff_hamiltonianVectorField (n := 1) (by simp) (f := g) hg
  funext p
  have hYf := hA.mdifferentiableAt_prequantumLift (ℏ := ℏ) (p := p)
    (hf.contMDiffAt.of_le one_le_two) (hXf _)
  have hYg := hA.mdifferentiableAt_prequantumLift (ℏ := ℏ) (p := p)
    (hg.contMDiffAt.of_le one_le_two) (hXg _)
  have hf' : MDifferentiableAt I 𝓘(ℝ) f (πP p) := hf.contMDiffAt.mdifferentiableAt two_ne_zero
  have hg' : MDifferentiableAt I 𝓘(ℝ) g (πP p) := hg.contMDiffAt.mdifferentiableAt two_ne_zero
  refine ((hA.eq_prequantumLift_iff σ ℏ).2 ⟨?_, ?_⟩)
  · -- The projection: the lifts are `π`-related to `-X_f` and `-X_g`.
    rw [mfderiv_mlieBracket_of_eventually_related
        (ManifoldTotalSpace.contMDiff_proj ∞ Circle P I (𝓡 1) p) (by simp) hYf hYg
        (mdifferentiableAt_neg_section ((hXf _).mdifferentiableAt one_ne_zero))
        (mdifferentiableAt_neg_section ((hXg _).mdifferentiableAt one_ne_zero))
        (Filter.Eventually.of_forall fun z ↦ hA.mfderiv_proj_prequantumLift σ ℏ f z)
        (Filter.Eventually.of_forall fun z ↦ hA.mfderiv_proj_prequantumLift σ ℏ g z),
      mlieBracket_neg_left, mlieBracket_neg_right, neg_neg,
      hσ.hamiltonianVectorField_poissonBracket hσc hf hg, Pi.neg_apply, neg_neg]
  · -- The connection value, from the bracket formula for specified lifts.
    rw [circleGroupLieAlgebraEquiv_apply_mlieBracket hcurv hYf hYg hf' hg'
      (hA.circleGroupLieAlgebraEquiv_apply_prequantumLift σ ℏ f)
      (hA.circleGroupLieAlgebraEquiv_apply_prequantumLift σ ℏ g),
      mfderiv_proj_prequantumLift, mfderiv_proj_prequantumLift, map_neg, map_neg,
      ← SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_neg_left,
      SmoothBundleForm.eval₂_neg_right, neg_neg]
    have h₁ := σ.poissonBracket_eq_neg_mvfderiv f g (πP p)
    have h₂ := σ.poissonBracket_eq_mvfderiv f g (πP p)
    have h₃ := σ.poissonBracket_def f g (πP p)
    rw [div_eq_inv_mul]
    linear_combination (-ℏ⁻¹) * h₁ + (-ℏ⁻¹) * h₂ + ℏ⁻¹ * h₃

/-- **The lifts with the opposite horizontal sign do not preserve brackets.** For a closed
nondegenerate two-form `σ` with `da = π^* (σ / ℏ)` and `C²` functions `f` and `g`, let `F` and
`G` be vector fields on the total space, differentiable at `p`, projecting to `+X_f` and `+X_g`,
with `a(F) = π^* (f / ℏ)` and `a(G) = π^* (g / ℏ)`, such as `F = X_f^hor + (f / ℏ) V`. Then

`[F, G] = Y_{{f, g}} - (4 {f, g} / ℏ) V`

at `p`: the vector projecting to `-X_{{f, g}}` on which the connection takes the value
`-3 {f, g} / ℏ`. With `F_h = X_h^hor + (h / ℏ) V`, this is `F_{-{f, g}} - (2 {f, g} / ℏ) V`. -/
theorem mlieBracket_eq_prequantumLift_sub [FiniteDimensional ℝ E]
    (hcurv : mextDerivₗ (I.prod (𝓡 1)) 1 aP =
      SmoothForm.mpullback πP (ManifoldTotalSpace.contMDiff_proj ∞ Circle P I (𝓡 1)) (ℏ⁻¹ • σ))
    (hσ : σ.IsNondegenerate) (hσc : σ.IsClosed) {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hg : ContMDiff I 𝓘(ℝ) 2 g)
    {F G : Π p : ManifoldTotalSpace Circle P, TangentSpace (I.prod (𝓡 1)) p}
    {p : ManifoldTotalSpace Circle P}
    (hF : MDifferentiableAt (I.prod (𝓡 1)) (I.prod (𝓡 1)).tangent
      (fun y ↦ (F y : TangentBundle (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P))) p)
    (hG : MDifferentiableAt (I.prod (𝓡 1)) (I.prod (𝓡 1)).tangent
      (fun y ↦ (G y : TangentBundle (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P))) p)
    (hFa : ∀ y, circleGroupLieAlgebraEquiv (A.val y ![F y]) = f (πP y) / ℏ)
    (hGa : ∀ y, circleGroupLieAlgebraEquiv (A.val y ![G y]) = g (πP y) / ℏ)
    (hFX : ∀ y, mfderiv (I.prod (𝓡 1)) I πP y (F y) = σ.hamiltonianVectorField f (πP y))
    (hGX : ∀ y, mfderiv (I.prod (𝓡 1)) I πP y (G y) = σ.hamiltonianVectorField g (πP y)) :
    mlieBracket (I.prod (𝓡 1)) F G p =
      hA.prequantumLift σ ℏ (σ.poissonBracket f g) p -
        (4 * σ.poissonBracket f g (πP p) / ℏ) • V p := by
  -- The bracket of `π`-related fields needs `C²` manifolds, which `C^∞` ones are.
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  have : IsManifold (I.prod (𝓡 1)) (minSmoothness ℝ 2) (ManifoldTotalSpace Circle P) := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  have hXf := hσ.contMDiff_hamiltonianVectorField (n := 1) (by simp) (f := f) hf
  have hXg := hσ.contMDiff_hamiltonianVectorField (n := 1) (by simp) (f := g) hg
  have hf' : MDifferentiableAt I 𝓘(ℝ) f (πP p) := hf.contMDiffAt.mdifferentiableAt two_ne_zero
  have hg' : MDifferentiableAt I 𝓘(ℝ) g (πP p) := hg.contMDiffAt.mdifferentiableAt two_ne_zero
  have hV :=
    hA.circleGroupLieAlgebraEquiv_apply_rightFundamentalVectorField_circleGroupLieAlgebraGenerator
  refine hA.eq_of_mfderiv_proj_eq_of_apply_eq ?_ (circleGroupLieAlgebraEquiv.injective ?_)
  · rw [mfderiv_mlieBracket_of_eventually_related
        (ManifoldTotalSpace.contMDiff_proj ∞ Circle P I (𝓡 1) p) (by simp) hF hG
        ((hXf _).mdifferentiableAt one_ne_zero) ((hXg _).mdifferentiableAt one_ne_zero)
        (Filter.Eventually.of_forall hFX) (Filter.Eventually.of_forall hGX),
      map_sub, map_smul, mfderiv_proj_prequantumLift,
      mfderiv_proj_rightFundamentalVectorField (IB := I) (IG := 𝓡 1) p _, smul_zero, sub_zero,
      hσ.hamiltonianVectorField_poissonBracket hσc hf hg, Pi.neg_apply, neg_neg]
  · rw [circleGroupLieAlgebraEquiv_apply_mlieBracket_of_mfderiv_proj_eq hcurv hF hG hf' hg' hFa hGa
        (hFX p) (hGX p), ContinuousAlternatingMap.map_vecCons_sub, map_sub,
      circleGroupLieAlgebraEquiv_apply_prequantumLift, ContinuousAlternatingMap.vecCons_smul,
      map_smul, hV, smul_eq_mul, mul_one]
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
