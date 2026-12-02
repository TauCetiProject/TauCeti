/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.WittenLaplacian.DifferentialForm
public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian

/-!
# The Witten Laplacian of a Euclidean space

Let `V` be a finite-dimensional real inner product space of dimension `n`, regarded as a manifold
with its standard Riemannian metric (`riemannianMetricVectorSpace`) and the constant orientation
`Manifold.Orientation.model o` of an orientation `o` of `V`. This file shows that the Hodge star,
the codifferential and the Witten operators of this oriented Riemannian manifold, defined from the
tangent spaces with their Riemannian inner products, are the operators of the oriented inner product
space `V` acting on forms `V → V [⋀^Fin k]→L[ℝ] ℝ`:

* the Hodge star is `Orientation.formHodgeStar` applied pointwise
  (`TauCeti.RoughForm.hodgeStar_model_apply`), since the standard metric makes the identity of `V`
  an isometry onto each tangent space and the Hodge star is natural under isometries;
* the codifferential `d* = ± ⋆ d ⋆` is `Orientation.codifferential`
  (`TauCeti.SmoothForm.codifferential_model_apply`), since on the model space the exterior
  derivative of forms is Mathlib's `extDeriv`;
* the Witten differential `d_t = e^{-t f} d e^{t f}` is `TauCeti.wittenExtDeriv`
  (`TauCeti.wittenExtDerivₗ_modelSpace_apply`), and the Witten codifferential
  `d_t^* = e^{t f} d^* e^{-t f}` is `Orientation.wittenCodifferential`
  (`TauCeti.wittenCodifferential_model_apply`);
* the Witten Laplacian `Δ_t = d_t^* d_t + d_t d_t^*` is `δ_t d_t + d_t δ_t` for these operators
  (`TauCeti.wittenLaplacian_model_apply`), with only `δ_t d_t` in degree `0` and only `d_t δ_t` in
  the top degree.

So Witten's frame formula of `TauCeti.Analysis.Calculus.WittenLaplacian.DifferentialForm` computes
the Witten Laplacian of `V`. In particular the Hessian term `K_f(x)` of the Witten Laplacian, the
coefficient of `t` in `Δ_t = Δ + t K_f + t² |df|²` (`TauCeti.wittenHessianEnd`), is

`K_f(x) a = ∑_{i,j} Hess f(eᵢ, eⱼ) [ε_{eᵢ}, ι_{eⱼ}] a`

in an orthonormal basis `(eᵢ)` of `V`, where `ε_{eᵢ}` is exterior multiplication by `eⁱ`, `ι_{eⱼ}`
the interior product with `eⱼ` and `[ε_{eᵢ}, ι_{eⱼ}] = ε_{eᵢ} ι_{eⱼ} - ι_{eⱼ} ε_{eᵢ}`
(`TauCeti.wittenHessianEnd_model_apply`): comparing the two expansions of `Δ_t` at `t = 1` and
`t = -1` on a constant form isolates it. This is the local model of the Witten Laplacian near a
critical point where the metric is Euclidean. In degree `0` and in the top degree `K_f(x)` is
multiplication by `(Δf)(x)` and by `-(Δf)(x)`, for the Hodge Laplacian `Δf` of `f`, on every
oriented Riemannian manifold (`TauCeti.wittenHessianEnd_zero`, `TauCeti.wittenHessianEnd_top`).

## Main results

* `TauCeti.RoughForm.hodgeStar_model_apply`: the Hodge star of `V` as a Riemannian manifold is the
  Hodge star of the inner product space `V`.
* `TauCeti.SmoothForm.codifferential_model_apply`: so is its codifferential.
* `TauCeti.wittenExtDerivₗ_modelSpace_apply`, `TauCeti.wittenCodifferential_model_apply`: so are
  its Witten differential and Witten codifferential.
* `TauCeti.wittenLaplacian_model_apply`, `TauCeti.wittenLaplacian_model_apply_of_degree_zero`,
  `TauCeti.wittenLaplacian_model_apply_of_eq_finrank`: so is its Witten Laplacian, in intermediate
  degrees, in degree `0` and in the top degree.
* `TauCeti.wittenHessianEnd_model_apply`: Witten's frame formula for the Hessian term.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692, §2.
* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV: étude du
  complexe de Witten*, Comm. Partial Differential Equations **10** (1985), 245–340, §2.
-/

public section

noncomputable section

open Bundle Module Set Laplacian InnerProductSpace
open scoped Manifold ContDiff RealInnerProductSpace

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ} [Fact (finrank ℝ V = n)] (o : _root_.Orientation ℝ V (Fin n))
  (hn : Fintype.card (Fin n) = finrank ℝ V) {k l : ℕ}

/-- The Hodge star of a form on `V`, for the constant orientation `o` and the standard Riemannian
metric, is the Hodge star `Orientation.formHodgeStar` of the oriented inner product space `V`
applied to its values. -/
theorem RoughForm.hodgeStar_model_apply (hkl : k + l = n) (φ : RoughForm 𝓘(ℝ, V) V ℝ k)
    (x : V) :
    RoughForm.hodgeStar (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o hn) hkl φ x =
      o.formHodgeStar (hkl.trans (Fact.out : finrank ℝ V = n).symm) (φ x) := by
  have hm := (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o hn).fact_finrank_tangentSpace x
  -- The standard metric makes the identity of `V` an isometry onto the tangent space at `x`, and
  -- the Hodge star is natural under isometries.
  let D : V ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, V) x :=
    { toLinearEquiv := LinearEquiv.refl ℝ V, norm_map' := fun _ ↦ norm_tangentSpace_vectorSpace }
  have h := o.formHodgeStar_compContinuousLinearMap D
    (hkl.trans (Fact.out : finrank ℝ V = n).symm) (hkl.trans hm.out.symm) (φ x)
  have hmap : _root_.Orientation.map (Fin n) D.toLinearEquiv o = o :=
    Equiv.ext_iff.1 (_root_.Orientation.map_refl (R := ℝ) (M := V) (Fin n)) o
  have hid {j : ℕ} (a : TangentSpace 𝓘(ℝ, V) x [⋀^Fin j]→L[ℝ] ℝ) :
      a.compContinuousLinearMap D.toLinearIsometry.toContinuousLinearMap = a :=
    ContinuousAlternatingMap.ext fun _ ↦ rfl
  rw [hmap, hid, hid] at h
  rw [RoughForm.hodgeStar_apply, Manifold.Orientation.orientationAt_model]
  exact h

/-- The codifferential of a form on `V`, for the constant orientation `o` and the standard
Riemannian metric, is the codifferential `Orientation.codifferential` of the oriented inner product
space `V`. -/
theorem SmoothForm.codifferential_model_apply (hkl : k + 1 + l = n)
    (β : SmoothForm 𝓘(ℝ, V) V ℝ (k + 1)) (x : V) :
    (SmoothForm.codifferential (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o hn) hkl β).val x =
      o.codifferential (hkl.trans (Fact.out : finrank ℝ V = n).symm) β.val x := by
  have hstar : (RoughForm.hodgeStar (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o hn) hkl β.val :
      V → V [⋀^Fin l]→L[ℝ] ℝ) =
        fun y ↦ o.formHodgeStar (hkl.trans (Fact.out : finrank ℝ V = n).symm) (β.val y) :=
    funext fun y ↦ RoughForm.hodgeStar_model_apply o hn hkl β.val y
  have hV : finrank ℝ V = n := Fact.out
  refine Eq.trans ?_ (Orientation.codifferential_apply o _
    (by omega : l + 1 + k = finrank ℝ V) (β.val : V → V [⋀^Fin (k + 1)]→L[ℝ] ℝ) x).symm
  rw [SmoothForm.codifferential_apply _ hkl (by omega : l + 1 + k = n)]
  simp only [Submodule.coe_smul, Pi.smul_apply, SmoothForm.coe_hodgeStar, mextDerivₗ_apply,
    RoughForm.hodgeStar_model_apply, mextDeriv_eq_extDeriv]
  rw [hstar]
  rfl

/-- The Witten differential of a form on `V` is the Witten differential `TauCeti.wittenExtDeriv`
of the inner product space `V`. -/
theorem wittenExtDerivₗ_modelSpace_apply (f : C^∞⟮𝓘(ℝ, V), V; ℝ⟯) (t : ℝ)
    (φ : SmoothForm 𝓘(ℝ, V) V ℝ k) (x : V) :
    (wittenExtDerivₗ f t k φ).val x = wittenExtDeriv f t φ.val x := by
  have hf : ContDiff ℝ ∞ (f : V → ℝ) := contMDiff_iff_contDiff.1 f.contMDiff
  refine Eq.trans ?_ (wittenExtDeriv_apply_eq_exp_smul (hf.differentiable (by simp) x)
    ((isSmoothForm_modelSpace_iff.1 φ.isSmoothForm).differentiable (by simp) x) t).symm
  simp only [wittenExtDerivₗ_def, coe_expSMulEquiv, mextDerivₗ_apply, neg_mul]
  exact congrArg (Real.exp (-(t * f x)) • ·) (mextDeriv_eq_extDeriv _ x)

/-- The Witten codifferential of a form on `V`, for the constant orientation `o` and the standard
Riemannian metric, is the Witten codifferential `Orientation.wittenCodifferential` of the oriented
inner product space `V`. -/
theorem wittenCodifferential_model_apply (f : C^∞⟮𝓘(ℝ, V), V; ℝ⟯) (t : ℝ) (hkl : k + 1 + l = n)
    (β : SmoothForm 𝓘(ℝ, V) V ℝ (k + 1)) (x : V) :
    (wittenCodifferential (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o hn) f t hkl β).val x =
      o.wittenCodifferential (hkl.trans (Fact.out : finrank ℝ V = n).symm) f t β.val x := by
  have hf : ContDiff ℝ ∞ (f : V → ℝ) := contMDiff_iff_contDiff.1 f.contMDiff
  refine Eq.trans ?_ (o.wittenCodifferential_apply_eq_exp_smul _ (hf.differentiable (by simp) x)
    ((isSmoothForm_modelSpace_iff.1 β.isSmoothForm).differentiable (by simp) x) t).symm
  simp only [wittenCodifferential_def, coe_expSMulEquiv]
  rw [SmoothForm.codifferential_model_apply]
  congr 2
  funext y
  simp only [coe_expSMulEquiv, neg_mul]
  rfl

/-- **The Witten Laplacian of a Euclidean space.** Strictly between degree `0` and the top degree,
the Witten Laplacian `Δ_t = d_t^* d_t + d_t d_t^*` of a form on `V`, for the constant orientation
`o` and the standard Riemannian metric, is computed by the Witten differential
`TauCeti.wittenExtDeriv` and the Witten codifferential `Orientation.wittenCodifferential` of the
oriented inner product space `V`. -/
theorem wittenLaplacian_model_apply (f : C^∞⟮𝓘(ℝ, V), V; ℝ⟯) (t : ℝ)
    (hkl : k + 1 + (l + 1) = n) (α : SmoothForm 𝓘(ℝ, V) V ℝ (k + 1)) (x : V) :
    (wittenLaplacian (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o hn) f t hkl α).val x =
      o.wittenCodifferential
          (show k + 1 + 1 + l = finrank ℝ V by rw [(Fact.out : finrank ℝ V = n)]; omega)
          f t (wittenExtDeriv f t (α.val : V → V [⋀^Fin (k + 1)]→L[ℝ] ℝ)) x +
        wittenExtDeriv f t (o.wittenCodifferential (hkl.trans (Fact.out : finrank ℝ V = n).symm)
          f t (α.val : V → V [⋀^Fin (k + 1)]→L[ℝ] ℝ)) x := by
  have hD : ((wittenExtDerivₗ f t (k + 1) α).val : V → V [⋀^Fin (k + 1 + 1)]→L[ℝ] ℝ) =
      wittenExtDeriv f t (α.val : V → V [⋀^Fin (k + 1)]→L[ℝ] ℝ) :=
    funext (wittenExtDerivₗ_modelSpace_apply f t α)
  have hδ : ((wittenCodifferential (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o hn) f t hkl
      α).val : V → V [⋀^Fin k]→L[ℝ] ℝ) =
        o.wittenCodifferential (hkl.trans (Fact.out : finrank ℝ V = n).symm) f t
          (α.val : V → V [⋀^Fin (k + 1)]→L[ℝ] ℝ) :=
    funext (wittenCodifferential_model_apply o hn f t hkl α)
  rw [wittenLaplacian_def, SmoothForm.laplacian_add_one_add_one _ _ hkl (by omega)]
  simp only [Submodule.coe_add, Pi.add_apply]
  rw [wittenCodifferential_model_apply, wittenExtDerivₗ_modelSpace_apply, hD, hδ]
  rfl

/-- In degree `0` the Witten Laplacian `Δ_t = d_t^* d_t` of a function on `V`, for the constant
orientation `o` and the standard Riemannian metric, is `δ_t d_t` for the Witten operators of the
oriented inner product space `V`. -/
theorem wittenLaplacian_model_apply_of_degree_zero (f : C^∞⟮𝓘(ℝ, V), V; ℝ⟯) (t : ℝ)
    (hl : 0 + (l + 1) = n) (α : SmoothForm 𝓘(ℝ, V) V ℝ 0) (x : V) :
    (wittenLaplacian (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o hn) f t hl α).val x =
      o.wittenCodifferential
          (show 0 + 1 + l = finrank ℝ V by rw [(Fact.out : finrank ℝ V = n)]; omega)
          f t (wittenExtDeriv f t (α.val : V → V [⋀^Fin 0]→L[ℝ] ℝ)) x := by
  have hD : ((wittenExtDerivₗ f t 0 α).val : V → V [⋀^Fin (0 + 1)]→L[ℝ] ℝ) =
      wittenExtDeriv f t (α.val : V → V [⋀^Fin 0]→L[ℝ] ℝ) :=
    funext (wittenExtDerivₗ_modelSpace_apply f t α)
  rw [wittenLaplacian_def, SmoothForm.laplacian_zero_add_one _ _ hl (by omega),
    wittenCodifferential_model_apply, hD]

/-- In the top degree the Witten Laplacian `Δ_t = d_t d_t^*` of a form on `V`, for the constant
orientation `o` and the standard Riemannian metric, is `d_t δ_t` for the Witten operators of the
oriented inner product space `V`. -/
theorem wittenLaplacian_model_apply_of_eq_finrank (f : C^∞⟮𝓘(ℝ, V), V; ℝ⟯) (t : ℝ)
    (hk : k + 1 + 0 = n) (α : SmoothForm 𝓘(ℝ, V) V ℝ (k + 1)) (x : V) :
    (wittenLaplacian (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o hn) f t hk α).val x =
      wittenExtDeriv f t (o.wittenCodifferential (hk.trans (Fact.out : finrank ℝ V = n).symm)
        f t (α.val : V → V [⋀^Fin (k + 1)]→L[ℝ] ℝ)) x := by
  have hδ : ((wittenCodifferential (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o hn) f t hk
      α).val : V → V [⋀^Fin k]→L[ℝ] ℝ) =
        o.wittenCodifferential (hk.trans (Fact.out : finrank ℝ V = n).symm) f t
          (α.val : V → V [⋀^Fin (k + 1)]→L[ℝ] ℝ) :=
    funext (wittenCodifferential_model_apply o hn f t hk α)
  rw [wittenLaplacian_def, SmoothForm.laplacian_add_one_zero _ _ hk,
    wittenExtDerivₗ_modelSpace_apply, hδ]

variable {ι : Type*} [Fintype ι]

/-- **Witten's frame formula for the Hessian term of a Euclidean space.** Strictly between degree
`0` and the top degree, for an orthonormal basis `(eᵢ)` of `V`, the Hessian term `K_f(x)` of the
Witten Laplacian (`TauCeti.wittenHessianEnd`) of `V`, for the constant orientation `o` and the
standard Riemannian metric, is

`K_f(x) a = ∑_{i,j} Hess f(eᵢ, eⱼ) [ε_{eᵢ}, ι_{eⱼ}] a`

on alternating forms `a` at `x`, where `[ε_{eᵢ}, ι_{eⱼ}] = ε_{eᵢ} ι_{eⱼ} - ι_{eⱼ} ε_{eᵢ}`. -/
theorem wittenHessianEnd_model_apply (b : OrthonormalBasis ι ℝ V) (f : C^∞⟮𝓘(ℝ, V), V; ℝ⟯)
    (hkl : k + 1 + (l + 1) = n) (x : V) (a : V [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    wittenHessianEnd (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o hn) f hkl x a =
      ∑ i, ∑ j, fderiv ℝ (fderiv ℝ (f : V → ℝ)) x (b i) (b j) •
        (wedgeCovector (b i) k (a.curryLeft (b j)) -
          (wedgeCovector (b i) (k + 1) a).curryLeft (b j)) := by
  -- Compare the coefficients of `t` in the two expansions of `Δ_t` at `t = 1` and `t = -1`,
  -- applied to the constant form `a`, all read as alternating forms on `V`.
  have hV : finrank ℝ V = n := Fact.out
  set 𝔬 := Manifold.Orientation.model (I := 𝓘(ℝ, V)) o hn
  set α : SmoothForm 𝓘(ℝ, V) V ℝ (k + 1) := SmoothForm.const a
  have hαx : α.val x = a := ContinuousAlternatingMap.ext fun v ↦ SmoothForm.const_apply a x v
  have hf : ContDiff ℝ ∞ (f : V → ℝ) := contMDiff_iff_contDiff.1 f.contMDiff
  set L : ℝ → V [⋀^Fin (k + 1)]→L[ℝ] ℝ := fun t ↦ (wittenLaplacian 𝔬 f t hkl α).val x
  set H : V [⋀^Fin (k + 1)]→L[ℝ] ℝ := (SmoothForm.hodgeLaplacian 𝔬 hkl α).val x
  set K : V [⋀^Fin (k + 1)]→L[ℝ] ℝ := wittenHessianEnd 𝔬 f hkl x a
  set X : V [⋀^Fin (k + 1)]→L[ℝ] ℝ :=
    -Laplacian.laplacian (E := V → V [⋀^Fin (k + 1)]→L[ℝ] ℝ) α.val x
  set S : V [⋀^Fin (k + 1)]→L[ℝ] ℝ := ∑ i, ∑ j, fderiv ℝ (fderiv ℝ (f : V → ℝ)) x (b i) (b j) •
    (wedgeCovector (b i) k (a.curryLeft (b j)) - (wedgeCovector (b i) (k + 1) a).curryLeft (b j))
  have hm (t : ℝ) :
      L t = H + t • K + (t ^ 2 * ‖Manifold.mgradient 𝓘(ℝ, V) f x‖ ^ 2) • a := by
    have := wittenLaplacian_apply_eq_wittenHessianEnd 𝔬 f t hkl α x
    rw [hαx] at this
    exact this
  have hw (t : ℝ) : L t = X + (t ^ 2 * ‖gradient (f : V → ℝ) x‖ ^ 2) • a + t • S := by
    have := (wittenLaplacian_model_apply o hn f t hkl α x).trans
      (o.wittenCodifferential_wittenExtDeriv_add_wittenExtDeriv_wittenCodifferential b
        (hkl.trans hV.symm) (by omega) (hf.contDiffAt.of_le (by simp))
        ((isSmoothForm_modelSpace_iff.1 α.isSmoothForm).contDiffAt.of_le (by simp)) t)
    rw [hαx] at this
    exact this
  -- The two sides of the goal are `K` and `S`, read as alternating forms on `V` rather than on the
  -- tangent space at `x`.
  change K = S
  linear_combination (norm := module) (1 / 2 : ℝ) • (hw 1 - hm 1 - hw (-1) + hm (-1))

end TauCeti
