/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.InvariantPolynomial
public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Curvature
public import TauCeti.Geometry.Manifold.DifferentialForm.HomotopyOperator
public import TauCeti.Geometry.Manifold.DifferentialForm.RayForm
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.MultilinearPow
public import TauCeti.Topology.Algebra.Module.Multilinear.Symmetric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Multilinear.Interior
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.TwoForm
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# The transgression form of a potential

Let `𝔨` be a space with a continuous bilinear bracket `β`, let `A` be a `𝔨`-valued one-form on a
manifold `M`, for instance on an open subset of `ℝ^d`, and let `f` be a symmetric continuous
`(k + 1)`-linear map on `𝔨`. The curvature of `t A` is `F_t = t dA + ½ t² [A ∧ A]`. The
**transgression form** of `A` is the `(2k + 1)`-form

`T_f(A) = (k + 1) ∫₀¹ f(F_t ∧ ⋯ ∧ F_t ∧ A) dt`.

As `F_t` has even degree, this is also `(k + 1) ∫₀¹ f(A ∧ F_t ∧ ⋯ ∧ F_t) dt`. For `k = 1` it is the
Chern–Simons form `f(dA ∧ A) + ⅓ f([A ∧ A] ∧ A)`.

We define it as an integral along the fibres of `M × [0, 1] → M`. The one-form `t A` on `M × ℝ`,
where `t` is the coordinate of `ℝ` (`TauCeti.SmoothForm.rayForm`), has a curvature `F` which
restricts to `F_t` on the slice at `t` and satisfies `F(∂ₜ, ·) = A`. So the contraction of
`f(F ∧ ⋯ ∧ F)` with `∂ₜ` is `(k + 1) f(F_t ∧ ⋯ ∧ F_t ∧ A)`. If `f(F ∧ ⋯ ∧ F)` is closed, then the
homotopy formula gives `d T_f(A) = f(F_A ∧ ⋯ ∧ F_A)`. For an invariant polynomial `f` on the Lie
algebra of a Lie group it is closed: see
`TauCeti.Geometry.Manifold.FiberBundle.Principal.ChernWeil.Trivial`.

## Main definitions

* `TauCeti.gaugeTransgression β f A`: the transgression form `T_f(A)`.

## Main results

* `TauCeti.gaugeCurvature_rayForm_apply`: the curvature of `t A` contracted with `∂ₜ` is `A`.
* `TauCeti.gaugeTransgression_apply`: the integral formula for `T_f(A)`.
* `TauCeti.gaugeTransgression_eq_of_bilinear`: `T_f(A) = f(dA ∧ A) + ⅓ f([A ∧ A] ∧ A)` for
  bilinear `f`.
* `TauCeti.gaugeTransgression_val_of_bilinear`: the value of `T_f(A)` on three tangent vectors, for
  bilinear `f`.
* `TauCeti.mextDerivₗ_gaugeTransgression_of_isClosed`: `d T_f(A) = f(F_A ∧ ⋯ ∧ F_A)`.
* `TauCeti.mpullback_gaugeTransgression`, `TauCeti.gaugeTransgression_mapCoeff`: naturality under
  pullback and in the coefficients.
* `TauCeti.gaugeTransgression_mapCoeff_adjoint`: `T_f(Ad(g) A) = T_f(A)` for an invariant
  polynomial `f`.

## References

* Johan L. Dupont, *Fibre Bundles and Chern–Weil Theory*, Lecture Notes Series 69, Aarhus
  University, 2003, Chapter 9, Theorem 9.5 and Lemma 9.6.
-/

public section

noncomputable section

open Bundle Manifold Set
open ContinuousMultilinearMap (symmetric)
open scoped ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
  {𝔨 : Type*} [NormedAddCommGroup 𝔨] [NormedSpace ℝ 𝔨]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ}

/-! ### The curvature of `t A` on `M × ℝ` -/

section Curvature

variable [IsManifold I 2 M] (β : 𝔨 →L[ℝ] 𝔨 →L[ℝ] 𝔨)

/-- On the slice `M × {t}`, the curvature of `t A` on `M × ℝ` is the curvature of `t • A`. -/
theorem mpullback_slice_gaugeCurvature_rayForm (A : SmoothForm I M 𝔨 1) (t : ℝ) :
    SmoothForm.mpullback (fun x : M ↦ (x, t)) (contMDiff_id.prodMk contMDiff_const)
      (gaugeCurvature β A.rayForm) = gaugeCurvature β (t • A) := by
  rw [mpullback_gaugeCurvature, SmoothForm.mpullback_slice_rayForm]

/-- **The curvature of `t A` on `M × ℝ` contracted with `∂ₜ` is `A`.** -/
theorem gaugeCurvature_rayForm_apply (A : SmoothForm I M 𝔨 1) (x : M) (t : ℝ) (w : E × ℝ) :
    (gaugeCurvature β A.rayForm).val (x, t) ![((0 : E), (1 : ℝ)), w] = A.val x ![w.1] := by
  have h0 : A.rayForm.val (x, t) ![((0 : E), (1 : ℝ))] = 0 :=
    (SmoothForm.rayForm_apply A x t ![((0 : E), (1 : ℝ))]).trans
      ((congrArg (t • ·) ((A.val x).map_coord_zero 0 rfl)).trans (smul_zero t))
  exact (gaugeCurvature_val_eq_mextDeriv_of_apply_eq_zero β A.rayForm h0 w).trans
    (SmoothForm.mextDeriv_rayForm_apply A x t w)

/-- **The contraction of `f(F ∧ ⋯ ∧ F)` with `∂ₜ`**, for the curvature `F` of `t A` on `M × ℝ`, is
`(k + 1) f(F_t ∧ ⋯ ∧ F_t ∧ A)` with `F_t` the curvature of `t • A`. -/
theorem multilinearWedgePow_gaugeCurvature_rayForm_apply {f : 𝔨 [×(k + 1)]→L[ℝ] W}
    (hf : f ∈ symmetric ℝ 𝔨 W (Fin (k + 1))) (A : SmoothForm I M 𝔨 1) (x : M) (t : ℝ)
    (v : Fin (2 * k + 1) → E) :
    (SmoothForm.multilinearWedgePow f (gaugeCurvature β A.rayForm)).val (x, t)
        (Matrix.vecCons ((0 : E), (1 : ℝ)) fun i ↦ (v i, (0 : ℝ))) =
      ((k : ℝ) + 1) • (SmoothForm.wedgeWith (.id ℝ (𝔨 →L[ℝ] W))
        (SmoothForm.multilinearWedgePow (k := k) f.curryRight (gaugeCurvature β (t • A)))
          A).val x v := by
  -- The tangent space of `M × ℝ` at `(x, t)` is `E × ℝ`, and that of `M` at `x` is `E`, only by
  -- definition. The algebraic lemmas are about forms on `E × ℝ` and `E`, so the value of the
  -- curvature is retyped here, and the identities below are composed as terms: a rewrite would not
  -- see through the two types.
  let Φ : (E × ℝ) [⋀^Fin 2]→L[ℝ] 𝔨 := (gaugeCurvature β A.rayForm).val (x, t)
  have h₁ : Φ.compContinuousLinearMap (.inl ℝ E ℝ) = (gaugeCurvature β (t • A)).val x := by
    rw [← mpullback_slice_gaugeCurvature_rayForm]
    exact ContinuousAlternatingMap.ext fun w ↦ ((SmoothForm.mpullback_apply _ _ _ x w).trans
      (congrArg Φ (funext fun i ↦ mfderiv_prod_left_apply (I := I) (J := 𝓘(ℝ)) x t (w i)))).symm
  have h₂ : (ContinuousAlternatingMap.curryLeftTopological (n := 1) Φ
      ((0 : E), (1 : ℝ))).compContinuousLinearMap (.inl ℝ E ℝ) = A.val x := by
    refine ContinuousAlternatingMap.ext fun w ↦
      (ContinuousAlternatingMap.curryLeftTopological_apply_apply (n := 1) Φ ((0 : E), (1 : ℝ))
        fun i ↦ (w i, (0 : ℝ))).trans ((congrArg Φ ?_).trans
          ((gaugeCurvature_rayForm_apply β A x t (w 0, 0)).trans (congrArg (A.val x) ?_)))
    · refine congrArg (Matrix.vecCons ((0 : E), (1 : ℝ))) (funext fun i ↦ ?_)
      rw [Subsingleton.elim i 0]
      -- `Matrix.cons_val_zero`, on a family of tangent vectors of `M × ℝ` given in `E × ℝ`.
      rfl
    · refine funext fun i ↦ ?_
      rw [Subsingleton.elim i 0]
      -- `Matrix.cons_val_zero`, on a family of tangent vectors of `M` given in `E`.
      rfl
  have h := f.multilinearWedgePow_succ_apply_vecCons (m := 1) hf even_two Φ ((0 : E), (1 : ℝ))
    fun i ↦ (v i, (0 : ℝ))
  have hw := DFunLike.congr_fun (ContinuousAlternatingMap.pairedWedge_compContinuousLinearMap
    (.id ℝ (𝔨 →L[ℝ] W)) (ContinuousLinearMap.id ℝ (𝔨 →L[ℝ] W)).continuous₂
    (ContinuousMultilinearMap.multilinearWedgePow (k := k) f.curryRight Φ)
    (ContinuousAlternatingMap.curryLeftTopological (n := 1) Φ ((0 : E), (1 : ℝ)))
    (.inl ℝ E ℝ)) v
  have hR := DFunLike.congr_fun ((congrFun (SmoothForm.coe_wedgeWith (.id ℝ (𝔨 →L[ℝ] W))
    (SmoothForm.multilinearWedgePow (k := k) f.curryRight (gaugeCurvature β (t • A))) A) x).trans
      (RoughForm.wedgeWith_apply' _ _ _ x)) v
  rw [ContinuousMultilinearMap.compContinuousLinearMap_multilinearWedgePow, h₁, h₂] at hw
  rw [SmoothForm.multilinearWedgePow_apply] at hR
  exact (DFunLike.congr_fun (SmoothForm.multilinearWedgePow_apply f _ (x, t)) _).trans
    (h.trans (congrArg (((k : ℝ) + 1) • ·) (hw.trans hR.symm)))

end Curvature

/-! ### The transgression form -/

section Transgression

variable [IsManifold I ∞ M] [IsManifold I' ∞ M'] (β : 𝔨 →L[ℝ] 𝔨 →L[ℝ] 𝔨)

/-- The **transgression form** `T_f(A) = (k + 1) ∫₀¹ f(F_t ∧ ⋯ ∧ F_t ∧ A) dt` of a `𝔨`-valued
one-form `A`, where `F_t = t dA + ½ t² [A ∧ A]` is the curvature of `t A` and `f` is a symmetric
`(k + 1)`-linear map (`TauCeti.gaugeTransgression_apply`). It is defined as the integral over
`t ∈ [0, 1]` of the contraction with `∂ₜ` of `f(F ∧ ⋯ ∧ F)`, for the curvature `F` of the form `t A`
on `M × ℝ`. -/
def gaugeTransgression (f : 𝔨 [×(k + 1)]→L[ℝ] W) (A : SmoothForm I M 𝔨 1) :
    SmoothForm I M W (2 * k + 1) :=
  homotopyOperatorₗ (k := 2 * k + 1) (SmoothForm.mpullback (Prod.map id ((↑) : Icc (0 : ℝ) 1 → ℝ))
    (contMDiff_id.prodMap contMDiff_subtypeVal_Icc)
    (SmoothForm.multilinearWedgePow (m := 2) (k := k + 1) f (gaugeCurvature β A.rayForm)))

theorem gaugeTransgression_def (f : 𝔨 [×(k + 1)]→L[ℝ] W) (A : SmoothForm I M 𝔨 1) :
    gaugeTransgression β f A =
      homotopyOperatorₗ (k := 2 * k + 1) (SmoothForm.mpullback
        (Prod.map id ((↑) : Icc (0 : ℝ) 1 → ℝ)) (contMDiff_id.prodMap contMDiff_subtypeVal_Icc)
        (SmoothForm.multilinearWedgePow (m := 2) (k := k + 1) f (gaugeCurvature β A.rayForm))) :=
  (rfl)

/-- The transgression form of the zero potential vanishes. -/
@[simp]
theorem gaugeTransgression_zero (f : 𝔨 [×(k + 1)]→L[ℝ] W) :
    gaugeTransgression β f (0 : SmoothForm I M 𝔨 1) = 0 := by
  rw [gaugeTransgression_def, SmoothForm.rayForm_zero, gaugeCurvature_zero,
    SmoothForm.multilinearWedgePow_zero_right (Nat.succ_ne_zero k), _root_.map_zero,
    _root_.map_zero]

/-- The transgression form is additive in `f`. -/
@[simp]
theorem add_gaugeTransgression (f f' : 𝔨 [×(k + 1)]→L[ℝ] W) (A : SmoothForm I M 𝔨 1) :
    gaugeTransgression β (f + f') A = gaugeTransgression β f A + gaugeTransgression β f' A := by
  simp only [gaugeTransgression_def, SmoothForm.add_multilinearWedgePow, map_add]

/-- The transgression form is homogeneous in `f`. -/
@[simp]
theorem smul_gaugeTransgression (c : ℝ) (f : 𝔨 [×(k + 1)]→L[ℝ] W) (A : SmoothForm I M 𝔨 1) :
    gaugeTransgression β (c • f) A = c • gaugeTransgression β f A := by
  simp only [gaugeTransgression_def, SmoothForm.smul_multilinearWedgePow, map_smul]

/-- **The integral formula for the transgression form**,
`T_f(A) = (k + 1) ∫₀¹ f(F_t ∧ ⋯ ∧ F_t ∧ A) dt` with `F_t` the curvature of `t A`. -/
theorem gaugeTransgression_apply [CompleteSpace W] {f : 𝔨 [×(k + 1)]→L[ℝ] W}
    (hf : f ∈ symmetric ℝ 𝔨 W (Fin (k + 1))) (A : SmoothForm I M 𝔨 1) (x : M)
    (v : Fin (2 * k + 1) → E) :
    (gaugeTransgression β f A).val x v =
      ((k : ℝ) + 1) • ∫ t in (0 : ℝ)..1, (SmoothForm.wedgeWith (.id ℝ (𝔨 →L[ℝ] W))
        (SmoothForm.multilinearWedgePow (k := k) f.curryRight (gaugeCurvature β (t • A)))
          A).val x v := by
  rw [gaugeTransgression_def, homotopyOperatorₗ_apply]
  refine (homotopyOperator_apply_apply ((SmoothForm.isSmoothForm _).of_le (by simp)) x v).trans ?_
  rw [← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  rw [projIcc_of_mem zero_le_one ht, ← multilinearWedgePow_gaugeCurvature_rayForm_apply β hf]
  refine (SmoothForm.mpullback_apply _ _ _ _ _).trans ?_
  rw [mfderiv_prodMap (p := (x, (⟨t, ht⟩ : Icc (0 : ℝ) 1))) mdifferentiableAt_id
    (contMDiff_subtypeVal_Icc.mdifferentiableAt (n := 1) one_ne_zero), mfderiv_id]
  refine congrArg _ (funext fun i ↦ ?_)
  -- The derivative of `id × (↑)` acts on `(u, s)` as `(u, d(↑) s)`. The tangent space of
  -- `M × [0, 1]` is a product only by definition, so the components are compared by `Prod.ext`; the
  -- first one is the identity.
  induction i using Fin.cases with
  | zero => exact Prod.ext rfl (mfderiv_subtypeVal_Icc_one ⟨t, ht⟩)
  | succ i =>
    exact Prod.ext rfl (mfderiv (𝓡∂ 1) 𝓘(ℝ) ((↑) : Icc (0 : ℝ) 1 → ℝ) ⟨t, ht⟩).map_zero

/-- **The derivative of the transgression form.** If `f(F ∧ ⋯ ∧ F)` is closed on `M × ℝ` for the
curvature `F` of `t A`, then `d T_f(A) = f(F_A ∧ ⋯ ∧ F_A)`. -/
theorem mextDerivₗ_gaugeTransgression_of_isClosed [CompleteSpace W] (f : 𝔨 [×(k + 1)]→L[ℝ] W)
    (A : SmoothForm I M 𝔨 1)
    (h : (SmoothForm.multilinearWedgePow f (gaugeCurvature β A.rayForm)).IsClosed) :
    mextDerivₗ I (2 * k + 1) (gaugeTransgression β f A) =
      SmoothForm.multilinearWedgePow f (gaugeCurvature β A) := by
  have hslice (t : ℝ) : SmoothForm.mpullback (fun x : M ↦ (x, t))
      (contMDiff_id.prodMk contMDiff_const)
      (SmoothForm.multilinearWedgePow f (gaugeCurvature β A.rayForm)) =
        SmoothForm.multilinearWedgePow f (gaugeCurvature β (t • A)) := by
    rw [SmoothForm.mpullback_multilinearWedgePow, mpullback_slice_gaugeCurvature_rayForm]
  -- The ends of the cylinder `M × [0, 1]` map to the slices of `M × ℝ` at `0` and `1`.
  have hend {s : Icc (0 : ℝ) 1} {t : ℝ} (hs : (s : ℝ) = t) :
      (fun x : M ↦ Prod.map id ((↑) : Icc (0 : ℝ) 1 → ℝ) (x, s)) = fun x ↦ (x, t) :=
    funext fun x ↦ by rw [Prod.map_apply, id_eq, hs]
  have hsm (t : ℝ) : ContMDiff I (I.prod 𝓘(ℝ)) ∞ fun x : M ↦ (x, t) :=
    contMDiff_id.prodMk contMDiff_const
  have h1 := hslice 1
  have h0 := hslice 0
  rw [one_smul] at h1
  rw [zero_smul, gaugeCurvature_zero,
    SmoothForm.multilinearWedgePow_zero_right (Nat.succ_ne_zero k)] at h0
  rw [gaugeTransgression_def, mextDerivₗ_homotopyOperatorₗ_mpullback (k := 2 * k + 1) _
    ((SmoothForm.isClosed_def _).1 h), SmoothForm.mpullback_congr _ (hsm 1) (hend Icc.coe_one),
    SmoothForm.mpullback_congr _ (hsm 0) (hend Icc.coe_zero), h1, h0, sub_zero]

/-- **Naturality of the transgression form under pullback**: `g^* T_f(A) = T_f(g^* A)`. -/
@[simp]
theorem mpullback_gaugeTransgression [CompleteSpace W] (f : 𝔨 [×(k + 1)]→L[ℝ] W) (g : M' → M)
    (hg : ContMDiff I' I ∞ g) (A : SmoothForm I M 𝔨 1) :
    SmoothForm.mpullback g hg (gaugeTransgression β f A) =
      gaugeTransgression β f (SmoothForm.mpullback g hg A) := by
  have h : SmoothForm.mpullback (Prod.map g (id : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1))
      (hg.prodMap contMDiff_id)
      (SmoothForm.mpullback (Prod.map id ((↑) : Icc (0 : ℝ) 1 → ℝ))
        (contMDiff_id.prodMap contMDiff_subtypeVal_Icc)
        (SmoothForm.multilinearWedgePow f (gaugeCurvature β A.rayForm))) =
      SmoothForm.mpullback (Prod.map id ((↑) : Icc (0 : ℝ) 1 → ℝ))
        (contMDiff_id.prodMap contMDiff_subtypeVal_Icc)
        (SmoothForm.multilinearWedgePow f
          (gaugeCurvature β (SmoothForm.mpullback g hg A).rayForm)) := by
    rw [← SmoothForm.mpullback_prodMap_id_rayForm, ← mpullback_gaugeCurvature,
      ← SmoothForm.mpullback_multilinearWedgePow, SmoothForm.mpullback_mpullback,
      SmoothForm.mpullback_mpullback]
    exact SmoothForm.mpullback_congr _ _ rfl _
  refine Subtype.ext ?_
  rw [gaugeTransgression_def β f (SmoothForm.mpullback g hg A), ← h, SmoothForm.coe_mpullback,
    gaugeTransgression_def, homotopyOperatorₗ_apply, homotopyOperatorₗ_apply]
  exact (homotopyOperator_mpullback_prodMap_id_of_isSmoothForm (k := 2 * k + 1)
    (hg.mdifferentiable (by simp))
    ((SmoothForm.mpullback (Prod.map id ((↑) : Icc (0 : ℝ) 1 → ℝ))
      (contMDiff_id.prodMap contMDiff_subtypeVal_Icc) (SmoothForm.multilinearWedgePow f
        (gaugeCurvature β A.rayForm))).isSmoothForm.of_le (by simp))).symm.trans
          (congrArg (homotopyOperator (k := 2 * k + 1)) (SmoothForm.coe_mpullback _ _ _).symm)

/-- **Naturality of the transgression form in the coefficients**: for a map `L` that intertwines
the brackets, `T_f(L A) = T_(f ∘ L)(A)`. -/
theorem gaugeTransgression_mapCoeff {𝔩 : Type*} [NormedAddCommGroup 𝔩] [NormedSpace ℝ 𝔩]
    (β' : 𝔩 →L[ℝ] 𝔩 →L[ℝ] 𝔩) (L : 𝔨 →L[ℝ] 𝔩) (hL : ∀ a b, L (β a b) = β' (L a) (L b))
    (f : 𝔩 [×(k + 1)]→L[ℝ] W) (A : SmoothForm I M 𝔨 1) :
    gaugeTransgression β' f (SmoothForm.mapCoeff L A) =
      gaugeTransgression β (f.compContinuousLinearMap fun _ ↦ L) A := by
  rw [gaugeTransgression_def, gaugeTransgression_def, ← SmoothForm.mapCoeff_rayForm,
    ← mapCoeff_gaugeCurvature β β' L hL, SmoothForm.multilinearWedgePow_mapCoeff]

/-- **The transgression form of a bilinear map** is the Chern–Simons form
`T_f(A) = B(dA ∧ A) + ⅓ B([A ∧ A] ∧ A)`, for `f(X, Y) = B X Y` symmetric. -/
theorem gaugeTransgression_eq_of_bilinear [CompleteSpace W] {f : 𝔨 [×2]→L[ℝ] W}
    (hf : f ∈ symmetric ℝ 𝔨 W (Fin 2)) {B : 𝔨 →L[ℝ] 𝔨 →L[ℝ] W}
    (hB : ∀ v, f v = B (v 0) (v 1)) (A : SmoothForm I M 𝔨 1) :
    gaugeTransgression (k := 1) β f A =
      SmoothForm.wedgeWith B (mextDerivₗ I 1 A) A +
        (3 : ℝ)⁻¹ • SmoothForm.wedgeWith B (SmoothForm.wedgeWith β A A) A := by
  -- The form `f(·, F_t)` is the coefficient map `B` applied to `F_t`.
  have hpow (Φ : SmoothForm I M 𝔨 2) :
      SmoothForm.wedgeWith (.id ℝ (𝔨 →L[ℝ] W))
        (SmoothForm.multilinearWedgePow (k := 1) f.curryRight Φ) A =
          SmoothForm.wedgeWith B Φ A := by
    have hcurry (v : Fin 1 → 𝔨) : f.curryRight v = B (v 0) :=
      ContinuousLinearMap.ext fun a ↦ (f.curryRight_apply v a).trans (hB _)
    -- The degree `2 * 1` reduces to `2`, so the transport of the degree is the identity.
    have h : SmoothForm.multilinearWedgePow (k := 1) f.curryRight Φ = SmoothForm.mapCoeff B Φ :=
      SmoothForm.multilinearWedgePow_one hcurry Φ
    rw [h]
    have h' := SmoothForm.mapCoeff_wedgeWith B (.id ℝ (𝔨 →L[ℝ] W)) B (.id ℝ 𝔨) (.id ℝ W)
      (fun _ _ ↦ rfl) Φ A
    simpa only [SmoothForm.mapCoeff_id, LinearMap.id_apply] using h'.symm
  refine SmoothBundleForm.ext fun x v ↦ ?_
  refine (gaugeTransgression_apply (k := 1) β hf A x v).trans ?_
  let a : W := (SmoothForm.wedgeWith B (mextDerivₗ I 1 A) A).val x v
  let b : W := (SmoothForm.wedgeWith B (SmoothForm.wedgeWith β A A) A).val x v
  have hint (t : ℝ) : (SmoothForm.wedgeWith (.id ℝ (𝔨 →L[ℝ] W))
      (SmoothForm.multilinearWedgePow (k := 1) f.curryRight (gaugeCurvature β (t • A)))
        A).val x v = t • a + (t ^ 2 / 2) • b := by
    rw [hpow, gaugeCurvature_smul, map_add, map_smul, map_smul]
    simp only [a, b, LinearMap.add_apply, LinearMap.smul_apply, Submodule.coe_add,
      Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, _root_.add_apply, _root_.smul_apply]
  have hI : ∫ t in (0 : ℝ)..1, (t • a + (t ^ 2 / 2) • b) = (2 : ℝ)⁻¹ • a + (6 : ℝ)⁻¹ • b := by
    rw [intervalIntegral.integral_add (f := fun t : ℝ ↦ t • a) (g := fun t : ℝ ↦ (t ^ 2 / 2) • b)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const,
      intervalIntegral.integral_div, integral_id, integral_pow]
    norm_num
  rw [intervalIntegral.integral_congr fun t _ ↦ hint t, hI, Nat.cast_one]
  simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, _root_.add_apply,
    _root_.smul_apply]
  module

/-- **The transgression form of a bilinear map on three tangent vectors**: `T_f(A)(u, v, w)` is
`B(A(u), Φ(v, w)) - B(A(v), Φ(u, w)) + B(A(w), Φ(u, v))` for the two-form `Φ = dA + ⅓ [A ∧ A]`,
where `[A ∧ A](v, w) = β(A(v), A(w)) - β(A(w), A(v))` and `f(X, Y) = B X Y` is symmetric. -/
theorem gaugeTransgression_val_of_bilinear [CompleteSpace W] {f : 𝔨 [×2]→L[ℝ] W}
    (hf : f ∈ symmetric ℝ 𝔨 W (Fin 2)) {B : 𝔨 →L[ℝ] 𝔨 →L[ℝ] W}
    (hB : ∀ v, f v = B (v 0) (v 1)) (A : SmoothForm I M 𝔨 1) (x : M) (u v w : TangentSpace I x) :
    (gaugeTransgression (k := 1) β f A).val x ![u, v, w] =
      B (A.val x ![u]) (mextDeriv A.val x ![v, w] +
          (3 : ℝ)⁻¹ • (β (A.val x ![v]) (A.val x ![w]) - β (A.val x ![w]) (A.val x ![v]))) -
        B (A.val x ![v]) (mextDeriv A.val x ![u, w] +
          (3 : ℝ)⁻¹ • (β (A.val x ![u]) (A.val x ![w]) - β (A.val x ![w]) (A.val x ![u]))) +
        B (A.val x ![w]) (mextDeriv A.val x ![u, v] +
          (3 : ℝ)⁻¹ • (β (A.val x ![u]) (A.val x ![v]) - β (A.val x ![v]) (A.val x ![u]))) := by
  have hsymm (X Y : 𝔨) : B X Y = B Y X := by
    simpa only [hB, Matrix.cons_val_zero, Matrix.cons_val_one] using
      ContinuousMultilinearMap.mem_symmetric_fin_two.1 hf X Y
  -- The two-form `dA + ⅓ [A ∧ A]`, which is paired with `A`.
  let Φ : SmoothForm I M 𝔨 2 := mextDerivₗ I 1 A + (3 : ℝ)⁻¹ • SmoothForm.wedgeWith β A A
  have hΦ (v w : TangentSpace I x) : Φ.val x ![v, w] = mextDeriv A.val x ![v, w] +
      (3 : ℝ)⁻¹ • (β (A.val x ![v]) (A.val x ![w]) - β (A.val x ![w]) (A.val x ![v])) := by
    simp only [Φ, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply,
      _root_.add_apply, _root_.smul_apply, mextDerivₗ_apply, SmoothForm.wedgeWith_apply_one_one]
  have hT : gaugeTransgression (k := 1) β f A = SmoothForm.wedgeWith B Φ A := by
    rw [gaugeTransgression_eq_of_bilinear β hf hB, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply]
  rw [hT, SmoothForm.wedgeWith_apply_two_one, hΦ, hΦ, hΦ, hsymm _ (A.val x ![u]),
    hsymm _ (A.val x ![v]), hsymm _ (A.val x ![w])]
  abel

end Transgression

section Adjoint

variable [IsManifold I ∞ M]
  {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [Group G] [TopologicalSpace G]
  [ChartedSpace HG G] [LieGroup IG ∞ G]

/-- **The transgression form is invariant under constant gauge transformations**:
`T_f(Ad(g) a) = T_f(a)`. -/
theorem gaugeTransgression_mapCoeff_adjoint {β : EG →L[ℝ] EG →L[ℝ] EG}
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (f : Lie.invariantPolynomials IG G W (k + 1)) (g : G) (a : SmoothForm I M EG 1) :
    gaugeTransgression β f.val
        (SmoothForm.mapCoeff (F := EG) (G := EG)
          (Lie.adjointContinuousLinearMap (I := IG) g : EG →L[ℝ] EG) a) =
      gaugeTransgression β f.val a := by
  have : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  have : LieGroup IG (minSmoothness ℝ 3) G :=
    have : LieGroup IG 3 G := .of_le (n := ∞) (by norm_cast)
    LieGroup.minSmoothness_of_isRCLikeNormedField
  -- The Lie algebra `GroupLieAlgebra IG G` is the model space `EG` only by definition, so the
  -- identities about `Ad(g)` are composed as terms.
  exact (gaugeTransgression_mapCoeff β β _
    (Lie.adjointContinuousLinearMap_apply_of_eq_lie hβ g) f.val a).trans
      (congrArg (gaugeTransgression β · a)
        (Lie.invariantPolynomials_compContinuousLinearMap_adjoint f g))

end Adjoint

end TauCeti
