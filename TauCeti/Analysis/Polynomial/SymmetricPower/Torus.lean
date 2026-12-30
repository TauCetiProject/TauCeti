/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.Analysis.Polynomial.SymmetricPower.Cons
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.LinearAlgebra.Span.Range

/-!
# Tangent spaces of products of curves in elementary symmetric coordinates

The derivative of the elementary symmetric coordinates of the unordered tuple `Sym.ofFn x` in the
point `x i` is `TauCeti.rootDeriv x i`, the coefficient vector of `-∏_{j ≠ i} (X - xⱼ)`. The product
of `n` curves in `ℂ` with velocities `vᵢ` at the points `xᵢ` therefore has the real span of the
vectors `vᵢ • TauCeti.rootDeriv x i` as tangent space in these coordinates. This is
`TauCeti.torusTangentSpace x v`; for the attaching curves of a Heegaard diagram it is the tangent
space of the torus `T_α` or `T_β`. The case of two curves is in
`TauCeti.Analysis.Polynomial.SymmetricPower.Pair`.

The tangent space after adjoining a point `q` is the sum of the image of the smaller one under
`TauCeti.consLinear q`, multiplication by `X - q`, and a line (`TauCeti.torusTangentSpace_cons`).

## Main definitions

* `TauCeti.torusTangentSpace`: the tangent space of a product of curves.

## Main results

* `Sym.hasFDerivAt_coeffEquiv_ofFn`: the derivative of the elementary symmetric coordinates.
* `Sym.range_fderiv_coeffEquiv_ofFn`: the tangent space is the range of the derivative of the
  parametrization of the product of curves.
* `TauCeti.mem_torusTangentSpace_iff`: membership as a real combination of the derivatives in the
  points.
* `TauCeti.torusTangentSpace_cons`: the effect of adjoining a point.
* `TauCeti.torusTangentSpace_comp_perm`: the tangent space does not depend on the order of the
  curves.
* `TauCeti.finrank_torusTangentSpace`: at distinct points of immersed curves it has real dimension
  `n`.
-/

public section

noncomputable section

open Module

namespace TauCeti

variable {n : ℕ}

/-- The tangent space at the unordered tuple `Sym.ofFn x` of a product of `n` curves in `ℂ`, with
velocity `v i` at the point `x i`, in elementary symmetric coordinates. -/
def torusTangentSpace (x v : Fin n → ℂ) : Submodule ℝ (Fin n → ℂ) :=
  Submodule.span ℝ (Set.range fun i ↦ v i • rootDeriv x i)

/-- `TauCeti.torusTangentSpace x v` is the real span of the derivatives in the points `x i`, in the
directions `v i`. -/
theorem torusTangentSpace_def (x v : Fin n → ℂ) :
    torusTangentSpace x v = Submodule.span ℝ (Set.range fun i ↦ v i • rootDeriv x i) := (rfl)

/-- A vector lies in `TauCeti.torusTangentSpace x v` if and only if it is a real combination of the
derivatives in the points `x i`, in the directions `v i`. -/
theorem mem_torusTangentSpace_iff {x v u : Fin n → ℂ} :
    u ∈ torusTangentSpace x v ↔ ∃ c : Fin n → ℝ, ∑ i, c i • (v i • rootDeriv x i) = u := by
  rw [torusTangentSpace_def, Submodule.mem_span_range_iff_exists_fun]

/-- The tangent space does not depend on the order of the curves. -/
theorem torusTangentSpace_comp_perm (x v : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) :
    torusTangentSpace (x ∘ σ) (v ∘ σ) = torusTangentSpace x v := by
  simp only [torusTangentSpace, rootDeriv_comp_perm, Function.comp_apply]
  exact congrArg _ (σ.surjective.range_comp fun i ↦ v i • rootDeriv x i)

/-- Adjoining a curve with velocity `p` at `q` applies `TauCeti.consLinear q` to the tangent space
and adds the real line spanned by `p • Sym.consDeriv (Sym.ofFn x)`. -/
theorem torusTangentSpace_cons (q p : ℂ) (x v : Fin n → ℂ) :
    torusTangentSpace (Fin.cons q x) (Fin.cons p v) =
      Submodule.span ℝ {p • Sym.consDeriv (Sym.ofFn x)} ⊔
        (torusTangentSpace x v).map ((consLinear q).restrictScalars ℝ) := by
  have h : (fun i ↦ (Fin.cons p v : Fin (n + 1) → ℂ) i • rootDeriv (Fin.cons q x) i) =
      Fin.cons (p • Sym.consDeriv (Sym.ofFn x))
        ((consLinear q).restrictScalars ℝ ∘ fun i ↦ v i • rootDeriv x i) := by
    funext i
    cases i using Fin.cases <;> simp
  rw [torusTangentSpace, torusTangentSpace, h, Submodule.span_range_fin_cons, Set.range_comp,
    Submodule.map_span]

/-- At distinct points of immersed curves the tangent space has real dimension `n`. -/
theorem finrank_torusTangentSpace {x v : Fin n → ℂ} (hx : Function.Injective x)
    (hv : ∀ i, v i ≠ 0) : finrank ℝ (torusTangentSpace x v) = n := by
  have h := (linearIndependent_rootDeriv hx).units_smul fun i ↦ Units.mk0 (v i) (hv i)
  have hfun : ((fun i ↦ Units.mk0 (v i) (hv i)) • rootDeriv x) = fun i ↦ v i • rootDeriv x i := by
    funext i
    simp [Units.smul_def]
  rw [hfun] at h
  rw [torusTangentSpace_def, finrank_span_eq_card (h.restrict_scalars' ℝ), Fintype.card_fin]

end TauCeti

namespace Sym

open TauCeti

variable {𝕜 K : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField K] [IsAlgClosed K]
  [NormedAlgebra 𝕜 K] {n : ℕ}

/-- The derivative of the elementary symmetric coordinates of the unordered tuple of the values of
`x₁, …, xₙ` is `∑ xᵢ' • TauCeti.rootDeriv x i`. -/
theorem hasFDerivAt_coeffEquiv_ofFn {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {x : Fin n → E → K} {x' : Fin n → E →L[𝕜] K} {y : E}
    (hx : ∀ i, HasFDerivAt (x i) (x' i) y) :
    HasFDerivAt (fun y ↦ coeffEquiv K n (ofFn fun i ↦ x i y))
      (∑ i, (x' i).smulRight (rootDeriv (fun i ↦ x i y) i)) y := by
  induction n with
  | zero => exact hasFDerivAt_pi'.2 fun i ↦ i.elim0
  | succ n ih =>
    have hcons (y : E) : (fun i ↦ x i y) = Fin.cons (x 0 y) fun i : Fin n ↦ x i.succ y := by
      funext i
      cases i using Fin.cases <;> simp
    simp only [hcons, ofFn_cons]
    refine (hasFDerivAt_coeffEquiv_cons (hx 0) (ih fun i ↦ hx i.succ)).congr_fderiv
      (ContinuousLinearMap.ext fun u ↦ ?_)
    simp [Fin.sum_univ_succ, rootDeriv_cons_zero, rootDeriv_cons_succ, add_comm]

/-- `TauCeti.torusTangentSpace` is the range of the derivative of the parametrization of a product
of curves. -/
theorem range_fderiv_coeffEquiv_ofFn {γ : Fin n → ℝ → ℂ} {τ : Fin n → ℝ}
    (hγ : ∀ i, DifferentiableAt ℝ (γ i) (τ i)) :
    (fderiv ℝ (fun t : Fin n → ℝ ↦ coeffEquiv ℂ n (ofFn fun i ↦ γ i (t i))) τ).range =
      torusTangentSpace (fun i ↦ γ i (τ i)) fun i ↦ deriv (γ i) (τ i) := by
  have h := hasFDerivAt_coeffEquiv_ofFn (x := fun i (t : Fin n → ℝ) ↦ γ i (t i)) fun i ↦
    (hγ i).hasDerivAt.hasFDerivAt.comp τ (hasFDerivAt_apply (𝕜 := ℝ) i τ)
  rw [h.fderiv, torusTangentSpace_def, ← Fintype.range_linearCombination]
  congr 1
  refine LinearMap.ext fun t ↦ ?_
  simp [Fintype.linearCombination_apply, ← Complex.coe_smul, smul_smul]

end Sym
