/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import TauCeti.Analysis.PDE.SeibergWitten.CliffordRestriction
public import TauCeti.LinearAlgebra.BilinearForm.Complexification
public import TauCeti.LinearAlgebra.Complex.Module

/-!
# The complex-linear Clifford map on complexified self-dual forms

Let `V` be an oriented Euclidean four-space and `W` a Hermitian Clifford module over it whose
positive half `W⁺` has complex dimension two, as in
`TauCeti.Analysis.PDE.SeibergWitten.CliffordRestriction`. The Clifford map
`C(iα) = i c₂(α)|W⁺` (`TauCeti.SeibergWitten.cliffordRestriction`) is real linear on the self-dual
forms `Λ⁺`. Its **complex-linear extension**
`C_ℂ : ℂ ⊗[ℝ] Λ⁺ → End_ℂ W⁺`, `C_ℂ (z ⊗ α) = z C(iα)`
(`TauCeti.SeibergWitten.cliffordRestrictionComplex`), is the Clifford action of complex-valued
self-dual forms on `W⁺`.

On `ℂ ⊗[ℝ] Λ⁺` we use the Hermitian form `h` induced by the metric, conjugate-linear in the first
slot (`LinearMap.BilinForm.sesqComplexification` of `innerₗ`), and on `End_ℂ W⁺` the complex
Hilbert–Schmidt product `tr (T* U)`. The adjoint of `C_ℂ` for these two products is
`τ_ℂ T = 1 ⊗ τ(T) - i ⊗ τ(i T)` (`TauCeti.SeibergWitten.cliffordRestrictionComplexAdjoint`),
built from the adjoint `τ` of the real Clifford map for the real pairing `Re tr (T* U)`
(`TauCeti.SeibergWitten.cliffordRestrictionAdjoint`): `tr (T* C_ℂ x) = h (τ_ℂ T, x)`.

The two composites are the complex counterparts of `C* C = 4` and of `C C* = 4` times the
projection onto the trace-free self-adjoint endomorphisms: `C_ℂ* C_ℂ = 4` and
`C_ℂ C_ℂ* = 4 traceFreePart`, four times the projection `T ↦ T - (tr T / 2) Id` onto the
trace-free endomorphisms (`TauCeti.traceFreePart`), which is orthogonal for the Hilbert–Schmidt
product (`TauCeti.trace_adjoint_sub_traceFreePart_mul`). In particular `C_ℂ` is, up to the factor
`2`, an isometry for the Hermitian and Hilbert–Schmidt products, `tr (C_ℂ(x)* C_ℂ(y)) = 4 h (x, y)`.

## Main definitions

* `TauCeti.SeibergWitten.cliffordRestrictionComplex o ρ hkl`: the complex-linear Clifford map
  `C_ℂ : ℂ ⊗[ℝ] Λ⁺ →ₗ[ℂ] End_ℂ W⁺`.
* `TauCeti.SeibergWitten.cliffordRestrictionComplexAdjoint o ρ hkl`: its adjoint
  `τ_ℂ : End_ℂ W⁺ →ₗ[ℂ] ℂ ⊗[ℝ] Λ⁺`.

## Main results

* `TauCeti.SeibergWitten.trace_cliffordRestrictionComplex`: every `C_ℂ x` is trace free.
* `TauCeti.SeibergWitten.adjoint_cliffordRestrictionComplex`: `C_ℂ (conj x) = C_ℂ(x)*`, so `C_ℂ`
  maps real forms to self-adjoint endomorphisms.
* `TauCeti.SeibergWitten.trace_adjoint_mul_cliffordRestrictionComplex`: the adjunction
  `tr (T* C_ℂ x) = h (τ_ℂ T, x)`.
* `TauCeti.SeibergWitten.cliffordRestrictionComplexAdjoint_cliffordRestrictionComplex`:
  `C_ℂ* C_ℂ = 4`.
* `TauCeti.SeibergWitten.cliffordRestrictionComplex_cliffordRestrictionComplexAdjoint`:
  `C_ℂ C_ℂ* = 4 traceFreePart`.
* `TauCeti.SeibergWitten.trace_adjoint_cliffordRestrictionComplex_mul`: the Hilbert–Schmidt
  normalization `tr (C_ℂ(x)* C_ℂ(y)) = 4 h (x, y)`.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §4.1.
-/

public section

noncomputable section

namespace TauCeti.SeibergWitten

open CliffordAlgebra Module TensorProduct
open scoped RealInnerProductSpace InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} (o : Orientation ℝ V (Fin 4))
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W)
  (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  (hkl : 2 + 2 = finrank ℝ V)

/-- The dimension `Fact` makes the oriented four-space finite-dimensional. -/
local instance : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ 3

/-! ### The complex-linear Clifford map -/

/-- **The complex-linear Clifford map** `C_ℂ : ℂ ⊗[ℝ] Λ⁺ → End_ℂ W⁺`: the complex-linear
extension `C_ℂ (z ⊗ α) = z C(iα)` of the Clifford map on the self-dual two-forms. -/
def cliffordRestrictionComplex :
    ℂ ⊗[ℝ] Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1 →ₗ[ℂ]
      (positiveHalfSpinors o ρ →L[ℂ] positiveHalfSpinors o ρ) :=
  ((cliffordRestriction o ρ).domRestrict _).liftBaseChange ℂ

/-- `C_ℂ (z ⊗ α) = z C(iα)`. -/
@[simp]
theorem cliffordRestrictionComplex_tmul (z : ℂ)
    (α : Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1) :
    cliffordRestrictionComplex o ρ hkl (z ⊗ₜ α) = z • cliffordRestriction o ρ α :=
  (rfl)

section Trace

include hQ

/-- `C_ℂ x` is trace free. -/
@[simp]
theorem trace_cliffordRestrictionComplex
    (x : ℂ ⊗[ℝ] Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1) :
    LinearMap.trace ℂ (positiveHalfSpinors o ρ) (cliffordRestrictionComplex o ρ hkl x) = 0 := by
  induction x with
  | tmul z α => simp [trace_cliffordRestriction o ρ hQ]
  | add x y hx hy => simp [hx, hy]

end Trace

section Conj

variable {ρ}
include hρ

/-- `C_ℂ` intertwines the conjugation of `ℂ ⊗[ℝ] Λ⁺` with the adjoint: `C_ℂ (conj x) = C_ℂ(x)*`.
In particular `C_ℂ` sends the real forms `1 ⊗ α` to self-adjoint endomorphisms. -/
theorem adjoint_cliffordRestrictionComplex
    (x : ℂ ⊗[ℝ] Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1) :
    ContinuousLinearMap.adjoint (cliffordRestrictionComplex o ρ hkl x) =
      cliffordRestrictionComplex o ρ hkl (tmulConj _ x) := by
  induction x with
  | tmul z α =>
    rw [cliffordRestrictionComplex_tmul, tmulConj_tmul, cliffordRestrictionComplex_tmul,
      map_smulₛₗ, ← ContinuousLinearMap.star_eq_adjoint,
      (isSelfAdjoint_cliffordRestriction o hρ α).star_eq]
  | add x y hx hy => simp only [map_add, hx, hy]

end Conj

/-! ### The adjoint of the complex-linear Clifford map -/

/-- `τ_ℂ` as a real-linear map: `T ↦ 1 ⊗ τ(T) - i ⊗ τ(i T)`. -/
private def cliffordRestrictionComplexAdjointReal :
    (positiveHalfSpinors o ρ →L[ℂ] positiveHalfSpinors o ρ) →ₗ[ℝ]
      ℂ ⊗[ℝ] Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1 :=
  TensorProduct.mk ℝ ℂ _ 1 ∘ₗ (cliffordRestrictionAdjoint o ρ hkl).toLinearMap -
    TensorProduct.mk ℝ ℂ _ Complex.I ∘ₗ (cliffordRestrictionAdjoint o ρ hkl).toLinearMap ∘ₗ
      (Complex.I • LinearMap.id :
        (positiveHalfSpinors o ρ →L[ℂ] positiveHalfSpinors o ρ) →ₗ[ℂ] _).restrictScalars ℝ

private theorem cliffordRestrictionComplexAdjointReal_apply
    (T : positiveHalfSpinors o ρ →L[ℂ] positiveHalfSpinors o ρ) :
    cliffordRestrictionComplexAdjointReal o ρ hkl T =
      1 ⊗ₜ cliffordRestrictionAdjoint o ρ hkl T -
        Complex.I ⊗ₜ cliffordRestrictionAdjoint o ρ hkl (Complex.I • T) :=
  rfl

private theorem cliffordRestrictionComplexAdjointReal_I_smul
    (T : positiveHalfSpinors o ρ →L[ℂ] positiveHalfSpinors o ρ) :
    cliffordRestrictionComplexAdjointReal o ρ hkl (Complex.I • T) =
      Complex.I • cliffordRestrictionComplexAdjointReal o ρ hkl T := by
  -- `τ_ℂ (i T) = 1 ⊗ τ(i T) + i ⊗ τ(T) = i τ_ℂ T`, as `i (i T) = -T`.
  have hII : Complex.I • Complex.I • T = -T := by
    rw [smul_smul, Complex.I_mul_I]
    exact neg_one_smul ℂ T
  rw [cliffordRestrictionComplexAdjointReal_apply, cliffordRestrictionComplexAdjointReal_apply, hII,
    map_neg, tmul_neg, smul_sub, smul_tmul', smul_tmul', smul_eq_mul, smul_eq_mul, mul_one,
    Complex.I_mul_I, neg_tmul]
  abel

/-- **The adjoint `τ_ℂ` of the complex-linear Clifford map** for the Hermitian form of
`ℂ ⊗[ℝ] Λ⁺` and the complex Hilbert–Schmidt product `tr (T* U)` on `End_ℂ W⁺`:
`τ_ℂ T = 1 ⊗ τ(T) - i ⊗ τ(i T)`, where `τ` is the adjoint of the real Clifford map
(`trace_adjoint_mul_cliffordRestrictionComplex`). -/
def cliffordRestrictionComplexAdjoint :
    (positiveHalfSpinors o ρ →L[ℂ] positiveHalfSpinors o ρ) →ₗ[ℂ]
      ℂ ⊗[ℝ] Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1 :=
  (cliffordRestrictionComplexAdjointReal o ρ hkl).complexOfMapISmul
    (cliffordRestrictionComplexAdjointReal_I_smul o ρ hkl)

/-- `τ_ℂ T = 1 ⊗ τ(T) - i ⊗ τ(i T)`. -/
theorem cliffordRestrictionComplexAdjoint_apply
    (T : positiveHalfSpinors o ρ →L[ℂ] positiveHalfSpinors o ρ) :
    cliffordRestrictionComplexAdjoint o ρ hkl T =
      1 ⊗ₜ cliffordRestrictionAdjoint o ρ hkl T -
        Complex.I ⊗ₜ cliffordRestrictionAdjoint o ρ hkl (Complex.I • T) := by
  simp [cliffordRestrictionComplexAdjoint, cliffordRestrictionComplexAdjointReal_apply]

section Adjunction

variable {ρ}
include hρ

/-- The imaginary part of the Hilbert–Schmidt pairing with `C(iβ)`:
`⟪τ(i T), β⟫ = Im tr (T* C(iβ))`. -/
private theorem inner_cliffordRestrictionAdjoint_I_smul
    (T : positiveHalfSpinors o ρ →L[ℂ] positiveHalfSpinors o ρ)
    (β : Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1) :
    ⟪cliffordRestrictionAdjoint o ρ hkl (Complex.I • T), β⟫ =
      (LinearMap.trace ℂ (positiveHalfSpinors o ρ)
        (ContinuousLinearMap.adjoint T * cliffordRestriction o ρ β)).im := by
  rw [← re_trace_adjoint_mul_cliffordRestriction o hρ hkl, map_smulₛₗ,
    ContinuousLinearMap.toLinearMap_smul, smul_mul_assoc, map_smul]
  simp

/-- **`τ_ℂ` is the adjoint of `C_ℂ`**: `tr (T* C_ℂ x) = h (τ_ℂ T, x)`, where `h` is the Hermitian
form of `ℂ ⊗[ℝ] Λ⁺`, conjugate-linear in the first slot. -/
theorem trace_adjoint_mul_cliffordRestrictionComplex
    (T : positiveHalfSpinors o ρ →L[ℂ] positiveHalfSpinors o ρ)
    (x : ℂ ⊗[ℝ] Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1) :
    LinearMap.trace ℂ (positiveHalfSpinors o ρ)
        (ContinuousLinearMap.adjoint T * cliffordRestrictionComplex o ρ hkl x) =
      LinearMap.BilinForm.sesqComplexification (innerₗ _)
        (cliffordRestrictionComplexAdjoint o ρ hkl T) x := by
  induction x with
  | tmul z β =>
    -- Both sides are `z (Re w + i Im w)` for `w = tr (T* C(iβ))`.
    rw [cliffordRestrictionComplex_tmul, ContinuousLinearMap.toLinearMap_smul, mul_smul_comm,
      map_smul, cliffordRestrictionComplexAdjoint_apply, map_sub, LinearMap.sub_apply,
      LinearMap.BilinForm.sesqComplexification_tmul_tmul,
      LinearMap.BilinForm.sesqComplexification_tmul_tmul, innerₗ_apply_apply, innerₗ_apply_apply,
      ← re_trace_adjoint_mul_cliffordRestriction o hρ hkl,
      inner_cliffordRestrictionAdjoint_I_smul o hρ hkl, smul_eq_mul, map_one, Complex.conj_I]
    -- `w = Re w + i Im w`.
    conv_lhs => rw [← Complex.re_add_im (LinearMap.trace ℂ _ _)]
    ring
  | add x y hx hy => simp only [map_add, ContinuousLinearMap.toLinearMap_add, mul_add, hx, hy]

end Adjunction

section Composites

include hQ

/-- `τ` kills `i C(iα)`: the endomorphism `i C(iα)` is skew-adjoint, so it is orthogonal to
every `C(iβ)` for the real pairing. -/
private theorem cliffordRestrictionAdjoint_I_smul_cliffordRestriction
    (α : Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1) :
    cliffordRestrictionAdjoint o ρ hkl (Complex.I • cliffordRestriction o ρ α) = 0 :=
  ext_inner_right ℝ fun β ↦ by
    rw [inner_cliffordRestrictionAdjoint_left, ContinuousLinearMap.toLinearMap_smul, smul_mul_assoc,
      map_smul, trace_cliffordRestriction_mul o ρ hQ hkl]
    simp

/-- **`C_ℂ* C_ℂ = 4`**: on a positive half-spinor space of complex dimension two,
`τ_ℂ (C_ℂ x) = 4 x`. -/
theorem cliffordRestrictionComplexAdjoint_cliffordRestrictionComplex
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (x : ℂ ⊗[ℝ] Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1) :
    cliffordRestrictionComplexAdjoint o ρ hkl (cliffordRestrictionComplex o ρ hkl x) =
      (4 : ℂ) • x := by
  induction x with
  | tmul z α =>
    rw [cliffordRestrictionComplex_tmul, map_smul, cliffordRestrictionComplexAdjoint_apply,
      cliffordRestrictionAdjoint_cliffordRestriction o ρ hQ hkl h₂,
      cliffordRestrictionAdjoint_I_smul_cliffordRestriction o ρ hQ hkl, tmul_zero, sub_zero,
      ← smul_tmul, smul_tmul', smul_tmul', smul_eq_mul, smul_eq_mul, Complex.real_smul]
    push_cast
    ring_nf
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]

variable {ρ}
include hρ

/-- **`C_ℂ C_ℂ* = 4 traceFreePart`**: on a positive half-spinor space of complex dimension two,
`C_ℂ (τ_ℂ T) = 4 (T - (tr T / 2) Id)`, four times the orthogonal projection onto the trace-free
endomorphisms for the Hilbert–Schmidt product. -/
theorem cliffordRestrictionComplex_cliffordRestrictionComplexAdjoint
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (T : positiveHalfSpinors o ρ →L[ℂ] positiveHalfSpinors o ρ) :
    cliffordRestrictionComplex o ρ hkl (cliffordRestrictionComplexAdjoint o ρ hkl T) =
      (4 : ℂ) • traceFreePart ℂ (positiveHalfSpinors o ρ) T := by
  -- `C(τ T) = 2 (T + T*)₀` and `C(τ (i T)) = 2 i (T - T*)₀`.
  rw [cliffordRestrictionComplexAdjoint_apply, map_sub, cliffordRestrictionComplex_tmul,
    cliffordRestrictionComplex_tmul, one_smul,
    cliffordRestriction_cliffordRestrictionAdjoint_eq_traceFreePart o hQ hρ hkl h₂,
    cliffordRestriction_cliffordRestrictionAdjoint_eq_traceFreePart o hQ hρ hkl h₂,
    map_smulₛₗ, map_add, map_add, map_smul, map_smul]
  simp only [Complex.conj_I, ← Complex.coe_smul, smul_smul]
  match_scalars
  · linear_combination (-2 : ℂ) * Complex.I_mul_I
  · linear_combination (2 : ℂ) * Complex.I_mul_I

/-- **The Hilbert–Schmidt normalization of `C_ℂ`**: on a positive half-spinor space of complex
dimension two, `tr (C_ℂ(x)* C_ℂ(y)) = 4 h (x, y)`, where `h` is the Hermitian form of
`ℂ ⊗[ℝ] Λ⁺`. -/
theorem trace_adjoint_cliffordRestrictionComplex_mul
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (x y : ℂ ⊗[ℝ] Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1) :
    LinearMap.trace ℂ (positiveHalfSpinors o ρ)
        (ContinuousLinearMap.adjoint (cliffordRestrictionComplex o ρ hkl x) *
          cliffordRestrictionComplex o ρ hkl y) =
      4 * LinearMap.BilinForm.sesqComplexification (innerₗ _) x y := by
  rw [trace_adjoint_mul_cliffordRestrictionComplex o hρ hkl,
    cliffordRestrictionComplexAdjoint_cliffordRestrictionComplex o ρ hQ hkl h₂, map_smulₛₗ,
    LinearMap.smul_apply, smul_eq_mul, map_ofNat]

end Composites

end TauCeti.SeibergWitten
