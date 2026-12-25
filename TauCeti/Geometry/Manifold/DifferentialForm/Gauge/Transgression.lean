/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Curvature
public import TauCeti.Geometry.Manifold.DifferentialForm.HomotopyOperator
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.MultilinearPow
public import TauCeti.Topology.Algebra.Module.Multilinear.Symmetric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Multilinear.Interior
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality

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

* `TauCeti.SmoothForm.rayForm A`: the form `t A` on `M × ℝ`.
* `TauCeti.gaugeTransgression β f A`: the transgression form `T_f(A)`.

## Main results

* `TauCeti.gaugeCurvature_rayForm_apply`: the curvature of `t A` contracted with `∂ₜ` is `A`.
* `TauCeti.gaugeTransgression_apply`: the integral formula for `T_f(A)`.
* `TauCeti.gaugeTransgression_eq_of_bilinear`: `T_f(A) = f(dA ∧ A) + ⅓ f([A ∧ A] ∧ A)` for
  bilinear `f`.
* `TauCeti.mextDerivₗ_gaugeTransgression_of_isClosed`: `d T_f(A) = f(F_A ∧ ⋯ ∧ F_A)`.
* `TauCeti.mpullback_gaugeTransgression`, `TauCeti.gaugeTransgression_mapCoeff`: naturality under
  pullback and in the coefficients.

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
  {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {𝔨 : Type*} [NormedAddCommGroup 𝔨] [NormedSpace ℝ 𝔨]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ}

/-! ### The form `t φ` on `M × ℝ` -/

namespace SmoothForm

section RayForm

variable [IsManifold I 1 M]

private theorem mpullback_fst_val (φ : SmoothForm I M F k) (x : M) (t : ℝ) (v : Fin k → E × ℝ) :
    (mpullback (I := I.prod 𝓘(ℝ)) (M := M × ℝ) Prod.fst contMDiff_fst φ).val (x, t) v =
      φ.val x fun i ↦ (v i).1 :=
  (mpullback_fst_apply (I' := 𝓘(ℝ)) φ (x, t) v).trans (congrArg (φ.val x)
    (funext fun i ↦ congrArg Prod.fst (Manifold.tangentSpaceProdEquiv_apply (x, t) (v i))))

omit [IsManifold I 1 M] in
private theorem mfderiv_slice_apply (x : M) (t : ℝ) (w : E) :
    mfderiv I (I.prod 𝓘(ℝ)) (fun y : M ↦ (y, t)) x w = (w, (0 : ℝ)) :=
  DFunLike.congr_fun (mfderiv_prod_left (I := I) (I' := 𝓘(ℝ)) (x₀ := x) (y₀ := t)) w

/-- The form `t φ` on `M × ℝ`, where `t` is the coordinate of `ℝ`. Its restriction to the slice
at `t` is `t • φ` (`TauCeti.SmoothForm.mpullback_slice_rayForm`). -/
def rayForm (φ : SmoothForm I M F k) : SmoothForm (I.prod 𝓘(ℝ)) (M × ℝ) F k :=
  funSMulₗ ContMDiffMap.snd (mpullback Prod.fst contMDiff_fst φ)

theorem rayForm_def (φ : SmoothForm I M F k) :
    φ.rayForm = funSMulₗ ContMDiffMap.snd (mpullback Prod.fst contMDiff_fst φ) :=
  (rfl)

theorem rayForm_apply (φ : SmoothForm I M F k) (x : M) (t : ℝ) (v : Fin k → E × ℝ) :
    φ.rayForm.val (x, t) v = t • φ.val x fun i ↦ (v i).1 := by
  rw [rayForm_def, coe_funSMulₗ]
  exact congrArg (t • ·) (mpullback_fst_val φ x t v)

/-- On the slice `M × {t}`, the form `rayForm φ` is `t • φ`. -/
@[simp]
theorem mpullback_slice_rayForm (φ : SmoothForm I M F k) (t : ℝ) :
    mpullback (fun x : M ↦ (x, t)) (contMDiff_id.prodMk contMDiff_const) φ.rayForm = t • φ := by
  refine SmoothBundleForm.ext fun x v ↦ (mpullback_apply _ _ _ x v).trans ?_
  exact (congrArg (φ.rayForm.val (x, t))
    (funext fun i ↦ mfderiv_slice_apply (E := E) x t (v i))).trans
      (rayForm_apply φ x t fun i ↦ ((v i : E), (0 : ℝ)))

/-- `rayForm` is natural under pullback: `(g × id)^* (t φ) = t g^* φ`. -/
theorem mpullback_prodMap_id_rayForm [IsManifold I' 1 M'] (g : M' → M) (hg : ContMDiff I' I ∞ g)
    (φ : SmoothForm I M F k) :
    mpullback (Prod.map g id) (hg.prodMap contMDiff_id) φ.rayForm = (mpullback g hg φ).rayForm := by
  refine SmoothBundleForm.ext fun p v ↦ ?_
  obtain ⟨x, t⟩ := p
  have hd := mfderiv_prodMap (I := I') (I' := 𝓘(ℝ)) (p := (x, t))
    (hg.mdifferentiable (by simp) x) (mdifferentiableAt_id (I := 𝓘(ℝ)) (x := t))
  refine (mpullback_apply _ _ _ (x, t) v).trans ((congrArg (φ.rayForm.val (g x, t))
    (funext fun i ↦ DFunLike.congr_fun hd (v i))).trans ((rayForm_apply φ (g x) t _).trans
      (Eq.trans ?_ (rayForm_apply _ x t v).symm)))
  exact congrArg (t • ·) (mpullback_apply g hg φ x _).symm

/-- `rayForm` is natural in the coefficients. -/
theorem mapCoeff_rayForm (L : F →L[ℝ] F') (φ : SmoothForm I M F k) :
    mapCoeff L φ.rayForm = (mapCoeff L φ).rayForm := by
  refine SmoothBundleForm.ext fun p v ↦ ?_
  obtain ⟨x, t⟩ := p
  have h (w : Fin k → E) : (mapCoeff L φ).val x w = L (φ.val x w) :=
    DFunLike.congr_fun (mapCoeff_val_apply L φ x) w
  refine (DFunLike.congr_fun (mapCoeff_val_apply L φ.rayForm (x, t)) v).trans ?_
  exact (congrArg L (rayForm_apply φ x t v)).trans ((L.map_smul t _).trans
    ((congrArg (t • ·) (h _).symm).trans (rayForm_apply _ x t v).symm))

end RayForm

/-- The derivative of `t A` contracted with `∂ₜ` is `A`, for a real one-form `A`. -/
private theorem mextDeriv_rayForm_apply_real [IsManifold I 2 M] (A : SmoothForm I M ℝ 1) (x : M)
    (t : ℝ) (w : E × ℝ) :
    mextDeriv A.rayForm.val (x, t) ![((0 : E), (1 : ℝ)), w] = A.val x ![w.1] := by
  let B : SmoothForm (I.prod 𝓘(ℝ)) (M × ℝ) ℝ 1 := mpullback Prod.fst contMDiff_fst A
  have hB (u : E × ℝ) : B.val (x, t) ![u] = A.val x ![u.1] := by
    refine (mpullback_fst_val A x t ![u]).trans (congrArg _ (funext fun i ↦ ?_))
    fin_cases i
    rfl
  have hdB : mextDeriv B.val (x, t) ![((0 : E), (1 : ℝ)), w] = 0 := by
    have h : mextDerivₗ (I.prod 𝓘(ℝ)) 1 B = mpullback Prod.fst contMDiff_fst (mextDerivₗ I 1 A) :=
      mextDerivₗ_mpullback _ _ _ _
    rw [← mextDerivₗ_apply, h]
    exact (mpullback_fst_val (mextDerivₗ I 1 A) x t _).trans
      (((mextDerivₗ I 1 A).val x).map_coord_zero 0 rfl)
  have hsnd (u : E × ℝ) :
      mvfderiv (I.prod 𝓘(ℝ)) (ContMDiffMap.snd : C^∞⟮I.prod 𝓘(ℝ), M × ℝ; 𝓘(ℝ), ℝ⟯) (x, t) u =
        u.2 :=
    congrArg (fun L : E × ℝ →L[ℝ] ℝ ↦ L u) (mfderiv_snd (I := I) (I' := 𝓘(ℝ)) (x := (x, t)))
  have h := mextDeriv_fun_smul_apply (I := I.prod 𝓘(ℝ)) (x := (x, t))
    ((ContMDiffMap.snd : C^∞⟮I.prod 𝓘(ℝ), M × ℝ; 𝓘(ℝ), ℝ⟯).contMDiff.mdifferentiableAt (by simp))
    (B.mdifferentiableAt (x, t)) ((0 : E), (1 : ℝ)) w
  have h0 : A.val x ![(0 : E)] = 0 := (A.val x).map_coord_zero 0 rfl
  have hray : A.rayForm.val =
      fun y ↦ (ContMDiffMap.snd : C^∞⟮I.prod 𝓘(ℝ), M × ℝ; 𝓘(ℝ), ℝ⟯) y • B.val y := by
    rw [rayForm_def, coe_funSMulₗ]
  rw [hray]
  refine h.trans ?_
  rw [hsnd, hsnd, hB, hB, hdB, h0]
  simp

/-- **The derivative of `t A` contracted with `∂ₜ` is `A`**, for a one-form `A` on `M`. -/
theorem mextDeriv_rayForm_apply [IsManifold I 2 M] (A : SmoothForm I M F 1) (x : M) (t : ℝ)
    (w : E × ℝ) :
    mextDeriv A.rayForm.val (x, t) ![((0 : E), (1 : ℝ)), w] = A.val x ![w.1] := by
  -- Continuous linear functionals separate the points of `F`.
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun ℓ ↦ ?_
  calc ℓ (mextDeriv A.rayForm.val (x, t) ![((0 : E), (1 : ℝ)), w])
      = (mapCoeff ℓ (mextDerivₗ (I.prod 𝓘(ℝ)) 1 A.rayForm)).val (x, t) ![((0 : E), (1 : ℝ)), w] :=
        by rw [mapCoeff_val_apply, mextDerivₗ_apply,
          ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply]
    _ = mextDeriv (mapCoeff ℓ A).rayForm.val (x, t) ![((0 : E), (1 : ℝ)), w] := by
        rw [← mextDerivₗ_mapCoeff, mapCoeff_rayForm, mextDerivₗ_apply]
    _ = (mapCoeff ℓ A).val x ![w.1] := mextDeriv_rayForm_apply_real (mapCoeff ℓ A) x t w
    _ = ℓ (A.val x ![w.1]) := DFunLike.congr_fun (mapCoeff_val_apply ℓ A x) _

end SmoothForm

/-! ### The curvature of `t A` on `M × ℝ` -/

section Curvature

variable [IsManifold I 2 M] (β : 𝔨 →L[ℝ] 𝔨 →L[ℝ] 𝔨)

/-- The curvature of `t A` is `t dA + ½ t² [A ∧ A]`. -/
theorem gaugeCurvature_smul (t : ℝ) (A : SmoothForm I M 𝔨 1) :
    gaugeCurvature β (t • A) =
      t • mextDerivₗ I 1 A + (t ^ 2 / 2) • SmoothForm.wedgeWith β A A := by
  rw [gaugeCurvature_def, map_smul, map_smul, map_smul, LinearMap.smul_apply, smul_smul, smul_smul]
  congr 2
  ring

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
  let Φ : (E × ℝ) [⋀^Fin 2]→L[ℝ] 𝔨 := (gaugeCurvature β A.rayForm).val (x, t)
  have h₁ : Φ.compContinuousLinearMap (.inl ℝ E ℝ) = (gaugeCurvature β (t • A)).val x := by
    rw [← mpullback_slice_gaugeCurvature_rayForm]
    exact ContinuousAlternatingMap.ext fun w ↦ ((SmoothForm.mpullback_apply _ _ _ x w).trans
      (congrArg Φ (funext fun i ↦ SmoothForm.mfderiv_slice_apply x t (w i)))).symm
  have h₂ : (ContinuousAlternatingMap.curryLeftTopological (n := 1) Φ
      ((0 : E), (1 : ℝ))).compContinuousLinearMap (.inl ℝ E ℝ) = A.val x := by
    refine ContinuousAlternatingMap.ext fun w ↦
      (ContinuousAlternatingMap.curryLeftTopological_apply_apply (n := 1) Φ ((0 : E), (1 : ℝ))
        fun i ↦ (w i, (0 : ℝ))).trans ((congrArg Φ ?_).trans
          ((gaugeCurvature_rayForm_apply β A x t (w 0, 0)).trans (congrArg (A.val x) ?_)))
    · refine congrArg (Matrix.vecCons ((0 : E), (1 : ℝ))) (funext fun i ↦ ?_)
      rw [Subsingleton.elim i 0]
      rfl
    · refine funext fun i ↦ ?_
      rw [Subsingleton.elim i 0]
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
  have h0 : SmoothForm.multilinearWedgePow f (gaugeCurvature β ((0 : ℝ) • A)) = 0 := by
    rw [zero_smul, gaugeCurvature_zero, SmoothForm.multilinearWedgePow_succ, _root_.map_zero]
  rw [← sub_zero (SmoothForm.multilinearWedgePow f (gaugeCurvature β A)), ← h0]
  conv_rhs => rw [← one_smul ℝ A, smul_smul, zero_mul, ← hslice 1, ← hslice 0]
  refine Subtype.ext ?_
  rw [mextDerivₗ_apply, gaugeTransgression_def, homotopyOperatorₗ_apply, SmoothForm.coe_mpullback,
    Submodule.coe_sub, SmoothForm.coe_mpullback, SmoothForm.coe_mpullback]
  exact mextDeriv_homotopyOperator_mpullback (k := 2 * k + 1)
    ((contMDiff_id.prodMap contMDiff_subtypeVal_Icc).of_le (mod_cast le_top))
    ((SmoothForm.multilinearWedgePow f (gaugeCurvature β A.rayForm)).isSmoothForm.of_le (by simp))
    ((SmoothForm.isClosed_def _).1 h)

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
    have h : SmoothForm.multilinearWedgePow (k := 1) f.curryRight Φ = SmoothForm.mapCoeff B Φ := by
      refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦
        ContinuousLinearMap.ext fun a ↦ ?_)
      refine (congrArg (· a) ((DFunLike.congr_fun
        (SmoothForm.multilinearWedgePow_apply (k := 1) f.curryRight Φ x) v).trans
          (ContinuousMultilinearMap.multilinearWedgePow_one_apply (E := E) f.curryRight (Φ.val x)
            v))).trans ?_
      refine ((ContinuousMultilinearMap.curryRight_apply f _ a).trans (hB _)).trans ?_
      exact (DFunLike.congr_fun (DFunLike.congr_fun
        (SmoothForm.mapCoeff_val_apply B Φ x) v) a).symm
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
    rfl
  have hI : ∫ t in (0 : ℝ)..1, (t • a + (t ^ 2 / 2) • b) = (2 : ℝ)⁻¹ • a + (6 : ℝ)⁻¹ • b := by
    rw [intervalIntegral.integral_add (f := fun t : ℝ ↦ t • a) (g := fun t : ℝ ↦ (t ^ 2 / 2) • b)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const,
      intervalIntegral.integral_div, integral_id, integral_pow]
    norm_num
  rw [intervalIntegral.integral_congr fun t _ ↦ hint t, hI]
  refine Eq.trans (b := a + (3 : ℝ)⁻¹ • b) ?_ rfl
  rw [Nat.cast_one]
  module

end Transgression

end TauCeti
