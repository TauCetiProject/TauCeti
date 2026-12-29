/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# The form `t φ` on `M × ℝ`

Let `φ` be a differential form on a manifold `M`. The form `t φ` on `M × ℝ`, where `t` is the
coordinate of `ℝ` (`TauCeti.SmoothForm.rayForm`), collects the ray `t ↦ t • φ` in one form: its
restriction to the slice at `t` is `t • φ`. For a one-form `φ`, the contraction of `d(t φ)` with
`∂ₜ` is `φ`.

## Main definitions

* `TauCeti.SmoothForm.rayForm φ`: the form `t φ` on `M × ℝ`.

## Main results

* `TauCeti.SmoothForm.rayForm_apply`: the values of `t φ`.
* `TauCeti.SmoothForm.mpullback_slice_rayForm`: the restriction of `t φ` to the slice at `t`.
* `TauCeti.SmoothForm.mpullback_prodMap_id_rayForm`, `TauCeti.SmoothForm.mapCoeff_rayForm`:
  naturality under pullback and in the coefficients.
* `TauCeti.SmoothForm.mextDeriv_rayForm_apply`: `d(t A)` contracted with `∂ₜ` is `A`, for a one-form
  `A`.
-/

public section

noncomputable section

open Manifold
open scoped ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
  {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {k : ℕ}

namespace SmoothForm

section RayForm

variable [IsManifold I 1 M]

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
  exact congrArg (t • ·) ((mpullback_fst_apply φ (x, t) v).trans (congrArg (φ.val x)
    (funext fun i ↦ congrArg Prod.fst (Manifold.tangentSpaceProdEquiv_apply (x, t) (v i)))))

/-- The form `t φ` vanishes for `φ = 0`. -/
@[simp]
theorem rayForm_zero : (0 : SmoothForm I M F k).rayForm = 0 := by
  rw [rayForm_def, map_zero, map_zero]

/-- The form `t φ` is additive in `φ`. -/
@[simp]
theorem rayForm_add (φ ψ : SmoothForm I M F k) : (φ + ψ).rayForm = φ.rayForm + ψ.rayForm := by
  simp only [rayForm_def, map_add]

/-- The form `t φ` is homogeneous in `φ`. -/
@[simp]
theorem rayForm_smul (c : ℝ) (φ : SmoothForm I M F k) : (c • φ).rayForm = c • φ.rayForm := by
  simp only [rayForm_def, map_smul]

/-- On the slice `M × {t}`, the form `rayForm φ` is `t • φ`. -/
@[simp]
theorem mpullback_slice_rayForm (φ : SmoothForm I M F k) (t : ℝ) :
    mpullback (fun x : M ↦ (x, t)) (contMDiff_id.prodMk contMDiff_const) φ.rayForm = t • φ := by
  refine SmoothBundleForm.ext fun x v ↦ (mpullback_apply _ _ _ x v).trans ?_
  -- `rayForm_apply` takes vectors of `E × ℝ`, which is the tangent space of `M × ℝ` only by
  -- definition, so the values are compared by terms and not by rewriting.
  exact (congrArg (φ.rayForm.val (x, t))
    (funext fun i ↦ mfderiv_prod_left_apply (I := I) (J := 𝓘(ℝ)) x t (v i))).trans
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
  -- The derivative of `g × id` acts on `(u, s)` as `(dg u, s)`, so its first component on `v i` is
  -- `dg (v i).1`. The tangent space of `M' × ℝ` is a product only by definition, so this reduction
  -- is left to `exact`, as a rewrite would not see through the two types.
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
    refine (mpullback_fst_apply A (x, t) ![u]).trans (congrArg _ (funext fun i ↦ ?_))
    rw [Manifold.tangentSpaceProdEquiv_apply, Subsingleton.elim i 0]
    -- Both sides are `u.1`. Here `u : E × ℝ` is a tangent vector of `M × ℝ` only by definition.
    rfl
  have hdB : mextDeriv B.val (x, t) ![((0 : E), (1 : ℝ)), w] = 0 := by
    have h : mextDerivₗ (I.prod 𝓘(ℝ)) 1 B = mpullback Prod.fst contMDiff_fst (mextDerivₗ I 1 A) :=
      mextDerivₗ_mpullback _ _ _ _
    rw [← mextDerivₗ_apply, h]
    refine (mpullback_fst_apply (mextDerivₗ I 1 A) (x, t) _).trans
      (((mextDerivₗ I 1 A).val x).map_coord_zero 0 ?_)
    rw [Manifold.tangentSpaceProdEquiv_apply]
    -- The first component of `(0, 1)`, a vector of `E × ℝ`, is the zero tangent vector of `M`.
    rfl
  -- `mfderiv_snd` is an equation of maps on the product of the tangent spaces, which is `E × ℝ`
  -- only by definition, so it is applied to `u` by `congrArg`.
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

end TauCeti
