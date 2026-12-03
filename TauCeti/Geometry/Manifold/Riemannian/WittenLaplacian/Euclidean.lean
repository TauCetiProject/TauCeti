/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.WittenLaplacian.DifferentialForm
public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Euclidean

/-!
# The Witten Laplacian of a Euclidean space

Let `V` be a finite-dimensional real inner product space of dimension `n`, regarded as a manifold
with its standard Riemannian metric (`riemannianMetricVectorSpace`) and the constant orientation
`Manifold.Orientation.model o` of an orientation `o` of `V`. Its Hodge star and codifferential
are those of the oriented inner product space `V` (`TauCeti.RoughForm.hodgeStar_model`,
`TauCeti.SmoothForm.codifferential_model_apply`). This file shows that so are its Witten operators,
defined from the tangent spaces with their Riemannian inner products, acting on forms
`V → V [⋀^Fin k]→L[ℝ] ℝ`:

* the Witten differential `d_t = e^{-t f} d e^{t f}` is `TauCeti.wittenExtDeriv`
  (`TauCeti.wittenExtDerivₗ_modelSpace_val`), and the Witten codifferential
  `d_t^* = e^{t f} d^* e^{-t f}` is `Orientation.wittenCodifferential`
  (`TauCeti.wittenCodifferential_model_val`);
* the Witten Laplacian `Δ_t = d_t^* d_t + d_t d_t^*` is `δ_t d_t + d_t δ_t` for these operators
  (`TauCeti.wittenLaplacian_model_add_one_add_one_apply`), with only `δ_t d_t` in degree `0` and
  only `d_t δ_t` in the top degree.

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

* `TauCeti.wittenExtDerivₗ_modelSpace_val`, `TauCeti.wittenCodifferential_model_val`: the Witten
  differential and Witten codifferential of `V` as a Riemannian manifold are those of the inner
  product space `V`, with pointwise versions `TauCeti.wittenExtDerivₗ_modelSpace_apply` and
  `TauCeti.wittenCodifferential_model_apply`.
* `TauCeti.wittenLaplacian_model_add_one_add_one_apply`,
  `TauCeti.wittenLaplacian_model_zero_add_one_apply`,
  `TauCeti.wittenLaplacian_model_add_one_zero_apply`: so is its Witten Laplacian, in intermediate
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
  {n : ℕ} [Fact (finrank ℝ V = n)] (o : _root_.Orientation ℝ V (Fin n)) {k l : ℕ}

omit [FiniteDimensional ℝ V] in
/-- A smooth function on the model space `V` is `C^∞` in the sense of `ContDiff`. -/
private theorem contDiff_of_contMDiffMap (f : C^∞⟮𝓘(ℝ, V), V; ℝ⟯) : ContDiff ℝ ∞ (f : V → ℝ) :=
  contMDiff_iff_contDiff.1 f.contMDiff

/-- The Witten differential of a form on `V` is the Witten differential `TauCeti.wittenExtDeriv`
of the inner product space `V`. -/
theorem wittenExtDerivₗ_modelSpace_apply (f : C^∞⟮𝓘(ℝ, V), V; ℝ⟯) (t : ℝ)
    (φ : SmoothForm 𝓘(ℝ, V) V ℝ k) (x : V) :
    (wittenExtDerivₗ f t k φ).val x = wittenExtDeriv f t φ.val x := by
  refine Eq.trans ?_ (wittenExtDeriv_apply_eq_exp_smul
    ((contDiff_of_contMDiffMap f).differentiable (by simp) x)
    ((isSmoothForm_modelSpace_iff.1 φ.isSmoothForm).differentiable (by simp) x) t).symm
  simp only [wittenExtDerivₗ_def, coe_expSMulEquiv, mextDerivₗ_apply, neg_mul]
  exact congrArg (Real.exp (-(t * f x)) • ·) (mextDeriv_eq_extDeriv _ x)

/-- The Witten differential of forms on `V` is the Witten differential `TauCeti.wittenExtDeriv` of
the inner product space `V`, as an equality of forms `V → V [⋀^Fin (k + 1)]→L[ℝ] ℝ`. -/
theorem wittenExtDerivₗ_modelSpace_val (f : C^∞⟮𝓘(ℝ, V), V; ℝ⟯) (t : ℝ)
    (φ : SmoothForm 𝓘(ℝ, V) V ℝ k) :
    ((wittenExtDerivₗ f t k φ).val : V → V [⋀^Fin (k + 1)]→L[ℝ] ℝ) =
      wittenExtDeriv f t (φ.val : V → V [⋀^Fin k]→L[ℝ] ℝ) :=
  funext (wittenExtDerivₗ_modelSpace_apply f t φ)

/-- The Witten codifferential of a form on `V`, for the constant orientation `o` and the standard
Riemannian metric, is the Witten codifferential `Orientation.wittenCodifferential` of the oriented
inner product space `V`. -/
theorem wittenCodifferential_model_apply (f : C^∞⟮𝓘(ℝ, V), V; ℝ⟯) (t : ℝ) (hkl : k + 1 + l = n)
    (β : SmoothForm 𝓘(ℝ, V) V ℝ (k + 1)) (x : V) :
    (wittenCodifferential (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
        ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)) f t hkl β).val x =
      o.wittenCodifferential (hkl.trans (Fact.out : finrank ℝ V = n).symm) f t β.val x := by
  refine Eq.trans ?_ (o.wittenCodifferential_apply_eq_exp_smul _
    ((contDiff_of_contMDiffMap f).differentiable (by simp) x)
    ((isSmoothForm_modelSpace_iff.1 β.isSmoothForm).differentiable (by simp) x) t).symm
  simp only [wittenCodifferential_def, coe_expSMulEquiv]
  rw [SmoothForm.codifferential_model_apply]
  congr 2
  funext y
  simp only [coe_expSMulEquiv, neg_mul]
  -- The two sides agree up to reading the value `β y`, a form on `TangentSpace 𝓘(ℝ, V) y`, as a
  -- form on `V`, which is definitional since `TangentSpace 𝓘(ℝ, V) y` is `V`.
  rfl

/-- The Witten codifferential of forms on `V`, for the constant orientation `o` and the standard
Riemannian metric, is the Witten codifferential `Orientation.wittenCodifferential` of the oriented
inner product space `V`, as an equality of forms `V → V [⋀^Fin k]→L[ℝ] ℝ`. -/
theorem wittenCodifferential_model_val (f : C^∞⟮𝓘(ℝ, V), V; ℝ⟯) (t : ℝ) (hkl : k + 1 + l = n)
    (β : SmoothForm 𝓘(ℝ, V) V ℝ (k + 1)) :
    ((wittenCodifferential (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
        ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)) f t hkl β).val :
        V → V [⋀^Fin k]→L[ℝ] ℝ) =
      o.wittenCodifferential (hkl.trans (Fact.out : finrank ℝ V = n).symm) f t
        (β.val : V → V [⋀^Fin (k + 1)]→L[ℝ] ℝ) :=
  funext (wittenCodifferential_model_apply o f t hkl β)

/-- **The Witten Laplacian of a Euclidean space.** Strictly between degree `0` and the top degree,
the Witten Laplacian `Δ_t = d_t^* d_t + d_t d_t^*` of a form on `V`, for the constant orientation
`o` and the standard Riemannian metric, is computed by the Witten differential
`TauCeti.wittenExtDeriv` and the Witten codifferential `Orientation.wittenCodifferential` of the
oriented inner product space `V`. -/
theorem wittenLaplacian_model_add_one_add_one_apply (f : C^∞⟮𝓘(ℝ, V), V; ℝ⟯) (t : ℝ)
    (hkl : k + 1 + (l + 1) = n) (α : SmoothForm 𝓘(ℝ, V) V ℝ (k + 1)) (x : V) :
    (wittenLaplacian (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
        ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)) f t hkl α).val x =
      o.wittenCodifferential
          (show k + 1 + 1 + l = finrank ℝ V by rw [(Fact.out : finrank ℝ V = n)]; omega)
          f t (wittenExtDeriv f t (α.val : V → V [⋀^Fin (k + 1)]→L[ℝ] ℝ)) x +
        wittenExtDeriv f t (o.wittenCodifferential (hkl.trans (Fact.out : finrank ℝ V = n).symm)
          f t (α.val : V → V [⋀^Fin (k + 1)]→L[ℝ] ℝ)) x := by
  rw [wittenLaplacian_def, SmoothForm.laplacian_add_one_add_one _ _ hkl (by omega)]
  simp only [Submodule.coe_add, Pi.add_apply]
  rw [wittenCodifferential_model_apply, wittenExtDerivₗ_modelSpace_apply,
    wittenExtDerivₗ_modelSpace_val, wittenCodifferential_model_val]
  -- The two sides agree up to reading forms on the tangent spaces `TangentSpace 𝓘(ℝ, V) y` as
  -- forms on `V`, which is definitional since `TangentSpace 𝓘(ℝ, V) y` is `V`.
  rfl

/-- In degree `0` the Witten Laplacian `Δ_t = d_t^* d_t` of a function on `V`, for the constant
orientation `o` and the standard Riemannian metric, is `δ_t d_t` for the Witten operators of the
oriented inner product space `V`. -/
theorem wittenLaplacian_model_zero_add_one_apply (f : C^∞⟮𝓘(ℝ, V), V; ℝ⟯) (t : ℝ)
    (hl : 0 + (l + 1) = n) (α : SmoothForm 𝓘(ℝ, V) V ℝ 0) (x : V) :
    (wittenLaplacian (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
        ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)) f t hl α).val x =
      o.wittenCodifferential
          (show 0 + 1 + l = finrank ℝ V by rw [(Fact.out : finrank ℝ V = n)]; omega)
          f t (wittenExtDeriv f t (α.val : V → V [⋀^Fin 0]→L[ℝ] ℝ)) x := by
  rw [wittenLaplacian_def, SmoothForm.laplacian_zero_add_one _ _ hl (by omega),
    wittenCodifferential_model_apply, wittenExtDerivₗ_modelSpace_val]

/-- In the top degree the Witten Laplacian `Δ_t = d_t d_t^*` of a form on `V`, for the constant
orientation `o` and the standard Riemannian metric, is `d_t δ_t` for the Witten operators of the
oriented inner product space `V`. -/
theorem wittenLaplacian_model_add_one_zero_apply (f : C^∞⟮𝓘(ℝ, V), V; ℝ⟯) (t : ℝ)
    (hk : k + 1 + 0 = n) (α : SmoothForm 𝓘(ℝ, V) V ℝ (k + 1)) (x : V) :
    (wittenLaplacian (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
        ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)) f t hk α).val x =
      wittenExtDeriv f t (o.wittenCodifferential (hk.trans (Fact.out : finrank ℝ V = n).symm)
        f t (α.val : V → V [⋀^Fin (k + 1)]→L[ℝ] ℝ)) x := by
  rw [wittenLaplacian_def, SmoothForm.laplacian_add_one_zero _ _ hk,
    wittenExtDerivₗ_modelSpace_apply, wittenCodifferential_model_val]

variable {ι : Type*} [Fintype ι]

/-- **Witten's frame formula for the Hessian term of a Euclidean space.** Strictly between degree
`0` and the top degree, for an orthonormal basis `(eᵢ)` of `V`, the Hessian term `K_f(x)` of the
Witten Laplacian (`TauCeti.wittenHessianEnd`) of `V`, for the constant orientation `o` and the
standard Riemannian metric, is

`K_f(x) a = ∑_{i,j} Hess f(eᵢ, eⱼ) [ε_{eᵢ}, ι_{eⱼ}] a`

on alternating forms `a` at `x`, where `[ε_{eᵢ}, ι_{eⱼ}] = ε_{eᵢ} ι_{eⱼ} - ι_{eⱼ} ε_{eᵢ}`. -/
theorem wittenHessianEnd_model_apply (b : OrthonormalBasis ι ℝ V) (f : C^∞⟮𝓘(ℝ, V), V; ℝ⟯)
    (hkl : k + 1 + (l + 1) = n) (x : V) (a : V [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    wittenHessianEnd (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
        ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)) f hkl x a =
      ∑ i, ∑ j, fderiv ℝ (fderiv ℝ (f : V → ℝ)) x (b i) (b j) •
        (wedgeCovector (b i) k (a.curryLeft (b j)) -
          (wedgeCovector (b i) (k + 1) a).curryLeft (b j)) := by
  -- Compare the coefficients of `t` in the two expansions of `Δ_t` at `t = 1` and `t = -1`,
  -- applied to the constant form `a`, all read as alternating forms on `V`.
  have hV : finrank ℝ V = n := Fact.out
  set 𝔬 := Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
    ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)
  set α : SmoothForm 𝓘(ℝ, V) V ℝ (k + 1) := SmoothForm.const a
  have hαx : α.val x = a := ContinuousAlternatingMap.ext fun v ↦ SmoothForm.const_apply a x v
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
    have := (wittenLaplacian_model_add_one_add_one_apply o f t hkl α x).trans
      (o.wittenCodifferential_wittenExtDeriv_add_wittenExtDeriv_wittenCodifferential b
        (hkl.trans hV.symm) (by omega) ((contDiff_of_contMDiffMap f).contDiffAt.of_le (by simp))
        ((isSmoothForm_modelSpace_iff.1 α.isSmoothForm).contDiffAt.of_le (by simp)) t)
    rw [hαx] at this
    exact this
  -- The two sides of the goal are `K` and `S`, read as alternating forms on `V` rather than on the
  -- tangent space at `x`.
  change K = S
  linear_combination (norm := module) (1 / 2 : ℝ) • (hw 1 - hm 1 - hw (-1) + hm (-1))

end TauCeti
