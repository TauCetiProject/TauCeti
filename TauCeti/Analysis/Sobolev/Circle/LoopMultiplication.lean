/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Extend
public import TauCeti.Analysis.Calculus.ContinuousMap.Basic
public import TauCeti.Analysis.Sobolev.Circle.OfContinuousMap
import Mathlib.Topology.ContinuousMap.Units

/-!
# Multiplication by a loop of real-linear maps on `H⁰`

Let `F` be a finite-dimensional complex inner product space and `S : AddCircle T → (F →L[ℝ] F)` a
continuous loop of *real*-linear maps, such as a loop `J_t` of almost complex structures or the
linearization `S_t` of a Hamiltonian vector field along a periodic orbit. This file constructs the
operator of pointwise multiplication by `S` on the whole space `H⁰(F) = L²` of
`TauCeti/Analysis/Sobolev/Circle/Basic.lean`,

`a ↦ (t ↦ S t (a t))`,

as a bounded real-linear operator `TauCeti.CircleSobolev.mulLoopL2 T S : H⁰(F) → H⁰(F)`.
Elements of `H⁰` need not be continuous, and `S` need not be complex linear, so this is neither a
Fourier multiplier nor a pointwise product of continuous representatives. It is the continuous
extension of the map sending the class of a continuous loop `f` to the class of the continuous loop
`t ↦ S t (f t)` (`TauCeti.CircleSobolev.mulLoopL2_ofContinuousMap`). The classes of continuous
loops are dense in `H⁰` (`TauCeti.CircleSobolev.denseRange_ofContinuousMap`), and by Parseval's
identity pointwise domination of loops is domination in `H⁰`
(`TauCeti.CircleSobolev.norm_ofContinuousMap_le_of_forall_norm_le`), so the map extends, with
operator norm at most `sup_t ‖S t‖` (`TauCeti.CircleSobolev.opNorm_mulLoopL2_le`).

The operator is the bounded unital algebra homomorphism
`C(AddCircle T, F →L[ℝ] F) → (H⁰(F) →L[ℝ] H⁰(F))` (`TauCeti.CircleSobolev.mulLoopL2AlgHom`):
multiplication by a pointwise product is the composite of the multiplications. So a loop of
invertible maps acts invertibly (`TauCeti.CircleSobolev.isUnit_mulLoopL2`); for instance, when
`J_t ^ 2 = -1` for every `t`, multiplication by `-J_t` is invertible on `H⁰`, with inverse the
multiplication by `J_t`. Pointwise adjoints for the real inner product of `F` give adjoints for the
real inner product of `H⁰` (`TauCeti.CircleSobolev.inner_mulLoopL2_left`), and a loop of
isometries acts isometrically (`TauCeti.CircleSobolev.norm_mulLoopL2_apply`). So a loop of complex
structures `J_t` that are orthogonal for the real inner product of `F`, such as the constant
multiplication by `i`, satisfies `J_t* = J_t⁻¹ = -J_t` pointwise, and acts on `H⁰` by an orthogonal
and skew-adjoint operator.

This is the pointwise factor of the weak `L²` gradient `-J_t (γ' - X_H)` of the symplectic action
functional, a map `H¹ → H⁰`: on `H^s` with `s > 1/2` the operator is the multiplication of
continuous representatives `TauCeti.CircleSobolev.mulLoop`
(`TauCeti.CircleSobolev.mulLoopL2_inclusion`, in
`TauCeti/Analysis/Sobolev/Circle/LinearODE/Basic.lean`), and it extends that multiplication to the
whole of `H⁰`, where the expression `γ' - X_H` of a loop `γ ∈ H¹` takes its values.

## Main definitions

* `TauCeti.CircleSobolev.mulLoopL2 T S`: multiplication by the loop `S` on `H⁰(F)`.
* `TauCeti.CircleSobolev.mulLoopL2AlgHom T`: the same, as an algebra homomorphism in `S`.

## Main statements

* `TauCeti.CircleSobolev.mulLoopL2_ofContinuousMap`: on the class of a continuous loop `f` it is
  the class of the loop `t ↦ S t (f t)`.
* `TauCeti.CircleSobolev.norm_mulLoopL2_apply_le`,
  `TauCeti.CircleSobolev.opNorm_mulLoopL2_le`: the bound by the uniform norm of the loop.
* `TauCeti.CircleSobolev.mulLoopL2_one`, `TauCeti.CircleSobolev.mulLoopL2_mul`: it is unital
  and multiplicative in the loop, and `TauCeti.CircleSobolev.continuous_mulLoopL2`: it depends
  continuously on the loop.
* `TauCeti.CircleSobolev.isUnit_mulLoopL2`: a loop of invertible maps acts invertibly.
* `TauCeti.CircleSobolev.inner_mulLoopL2_left`: pointwise adjoint loops act by adjoint operators.
* `TauCeti.CircleSobolev.norm_mulLoopL2_apply`: a loop of isometries acts isometrically.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1 (the `L²` metric `∫ ω(ξ, J_t η) dt` on loops and the gradient
  `-J_t (γ' - X_H)` of the symplectic action).
-/

public section

noncomputable section

open ContinuousMap (applyContinuousLinearMap applyContinuousLinearMap_apply)

namespace TauCeti

namespace CircleSobolev

variable (T : ℝ) [Fact (0 < T)] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F]

/-- A finite-dimensional complex space is complete, as the extension to `H⁰` needs. -/
local instance instCompleteSpaceLoopMultiplication : CompleteSpace F :=
  FiniteDimensional.completeSpace ℂ F

/-- Pointwise domination `‖S t‖ ≤ M` of a loop of real-linear maps gives the same domination of the
classes in `H⁰` of the loops `t ↦ S t (f t)` and `f`. -/
private theorem norm_ofContinuousMap_apply_le {S : C(AddCircle T, F →L[ℝ] F)} {M : ℝ}
    (hM : ∀ t, ‖S t‖ ≤ M) (f : C(AddCircle T, F)) :
    ‖ofContinuousMap T (applyContinuousLinearMap S f)‖ ≤ M * ‖ofContinuousMap T f‖ :=
  norm_ofContinuousMap_le_of_forall_norm_le T ((norm_nonneg _).trans (hM 0)) fun x ↦ by
    rw [applyContinuousLinearMap_apply]
    exact (S x).le_of_opNorm_le (hM x) (f x)

/-- **Multiplication by a loop of real-linear maps on `H⁰`.** For a continuous loop `S` of
real-linear maps of `F`, the bounded real-linear operator `a ↦ (t ↦ S t (a t))` on `H⁰(F) = L²`. It
is the continuous extension, from the dense classes of continuous loops, of the map sending the
class of `f` to the class of `t ↦ S t (f t)` (`CircleSobolev.mulLoopL2_ofContinuousMap`). -/
def mulLoopL2 (S : C(AddCircle T, F →L[ℝ] F)) :
    CircleSobolev 0 F →L[ℝ] CircleSobolev 0 F :=
  (((ofContinuousMap T).restrictScalars ℝ ∘L applyContinuousLinearMap S).toLinearMap).extendOfNorm
    ((ofContinuousMap T).restrictScalars ℝ).toLinearMap

/-- **Characteristic equation of `mulLoopL2`.** On the class of a continuous loop `f`,
multiplication by `S` is the class of the continuous loop `t ↦ S t (f t)`. -/
@[simp]
theorem mulLoopL2_ofContinuousMap (S : C(AddCircle T, F →L[ℝ] F)) (f : C(AddCircle T, F)) :
    mulLoopL2 T S (ofContinuousMap T f) = ofContinuousMap T (applyContinuousLinearMap S f) :=
  LinearMap.extendOfNorm_eq (denseRange_ofContinuousMap T)
    ⟨‖S‖, norm_ofContinuousMap_apply_le T S.norm_coe_le_norm⟩ f

/-- If `‖S t‖ ≤ M` for every `t`, multiplication by `S` changes the `H⁰` norm by a factor at most
`M`. -/
theorem norm_mulLoopL2_apply_le {S : C(AddCircle T, F →L[ℝ] F)} {M : ℝ} (hM : ∀ t, ‖S t‖ ≤ M)
    (a : CircleSobolev 0 F) : ‖mulLoopL2 T S a‖ ≤ M * ‖a‖ :=
  LinearMap.norm_extendOfNorm_apply_le (denseRange_ofContinuousMap T) M
    (norm_ofContinuousMap_apply_le T hM) a

/-- The operator norm of multiplication by `S` on `H⁰` is at most the uniform norm of `S`. -/
theorem opNorm_mulLoopL2_le (S : C(AddCircle T, F →L[ℝ] F)) : ‖mulLoopL2 T S‖ ≤ ‖S‖ :=
  (mulLoopL2 T S).opNorm_le_bound (norm_nonneg S) (norm_mulLoopL2_apply_le T S.norm_coe_le_norm)

/-! ### Dependence on the loop -/

@[simp]
theorem mulLoopL2_zero : mulLoopL2 T (0 : C(AddCircle T, F →L[ℝ] F)) = 0 :=
  continuousLinearMap_ext_ofContinuousMap T fun f ↦ by simp

@[simp]
theorem mulLoopL2_add (S₁ S₂ : C(AddCircle T, F →L[ℝ] F)) :
    mulLoopL2 T (S₁ + S₂) = mulLoopL2 T S₁ + mulLoopL2 T S₂ :=
  continuousLinearMap_ext_ofContinuousMap T fun f ↦ by simp

@[simp]
theorem mulLoopL2_neg (S : C(AddCircle T, F →L[ℝ] F)) :
    mulLoopL2 T (-S) = -mulLoopL2 T S :=
  continuousLinearMap_ext_ofContinuousMap T fun f ↦ by simp

@[simp]
theorem mulLoopL2_sub (S₁ S₂ : C(AddCircle T, F →L[ℝ] F)) :
    mulLoopL2 T (S₁ - S₂) = mulLoopL2 T S₁ - mulLoopL2 T S₂ :=
  continuousLinearMap_ext_ofContinuousMap T fun f ↦ by simp

@[simp]
theorem mulLoopL2_smul (c : ℝ) (S : C(AddCircle T, F →L[ℝ] F)) :
    mulLoopL2 T (c • S) = c • mulLoopL2 T S :=
  continuousLinearMap_ext_ofContinuousMap T fun f ↦ by simp

/-- Multiplication by the constant identity loop is the identity of `H⁰`. -/
@[simp]
theorem mulLoopL2_one : mulLoopL2 T (1 : C(AddCircle T, F →L[ℝ] F)) = 1 :=
  continuousLinearMap_ext_ofContinuousMap T fun f ↦ by
    rw [mulLoopL2_ofContinuousMap, one_apply_eq_self]
    congr 1
    ext x
    simp [applyContinuousLinearMap_apply]

/-- Multiplication by a pointwise product of loops is the composite of the multiplications. -/
@[simp]
theorem mulLoopL2_mul (S₁ S₂ : C(AddCircle T, F →L[ℝ] F)) :
    mulLoopL2 T (S₁ * S₂) = mulLoopL2 T S₁ * mulLoopL2 T S₂ :=
  continuousLinearMap_ext_ofContinuousMap T fun f ↦ by
    rw [mul_apply_eq_comp, mulLoopL2_ofContinuousMap, mulLoopL2_ofContinuousMap,
      mulLoopL2_ofContinuousMap]
    congr 1
    ext x
    simp [applyContinuousLinearMap_apply]

/-- Multiplication by loops on `H⁰`, as a unital algebra homomorphism
`C(AddCircle T, F →L[ℝ] F) → (H⁰(F) →L[ℝ] H⁰(F))`. -/
def mulLoopL2AlgHom :
    C(AddCircle T, F →L[ℝ] F) →ₐ[ℝ] (CircleSobolev 0 F →L[ℝ] CircleSobolev 0 F) where
  toFun := mulLoopL2 T
  map_one' := mulLoopL2_one T
  map_mul' := mulLoopL2_mul T
  map_zero' := mulLoopL2_zero T
  map_add' := mulLoopL2_add T
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, mulLoopL2_smul,
      mulLoopL2_one]

@[simp]
theorem coe_mulLoopL2AlgHom : ⇑(mulLoopL2AlgHom (F := F) T) = mulLoopL2 T :=
  (rfl)

/-- Multiplication by loops on `H⁰` depends continuously on the loop, for the uniform norm. -/
@[fun_prop]
theorem continuous_mulLoopL2 : Continuous (mulLoopL2 (F := F) T) :=
  (LipschitzWith.of_dist_le_mul (K := 1) (f := mulLoopL2 (F := F) T) fun S S' ↦ by
    rw [dist_eq_norm, dist_eq_norm S S', NNReal.coe_one, one_mul, ← mulLoopL2_sub]
    exact opNorm_mulLoopL2_le T (S - S')).continuous

/-- **A loop of invertible maps acts invertibly on `H⁰`.** If every `S t` is invertible, so is
multiplication by `S`. -/
theorem isUnit_mulLoopL2 {S : C(AddCircle T, F →L[ℝ] F)} (hS : ∀ t, IsUnit (S t)) :
    IsUnit (mulLoopL2 T S) :=
  ((ContinuousMap.isUnit_iff_forall_isUnit S).2 hS).map (mulLoopL2AlgHom T).toMonoidHom

/-! ### The real inner product -/

/-- **Pointwise adjoints act by adjoint operators.** If `S' t` is the adjoint of `S t` for the real
inner product `Re ⟪x, y⟫` of `F` at every `t`, multiplication by `S'` is the adjoint of
multiplication by `S` for the real inner product of `H⁰`. -/
theorem inner_mulLoopL2_left {S S' : C(AddCircle T, F →L[ℝ] F)}
    (h : ∀ t x y, (inner ℂ (S t x) y).re = (inner ℂ x (S' t y)).re) (a b : CircleSobolev 0 F) :
    inner ℝ (mulLoopL2 T S a) b = inner ℝ a (mulLoopL2 T S' b) := by
  refine (denseRange_ofContinuousMap T).induction_on₂
    (p := fun a b ↦ inner ℝ (mulLoopL2 T S a) b = inner ℝ a (mulLoopL2 T S' b))
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun f g ↦ ?_) a b
  simp only [mulLoopL2_ofContinuousMap, real_inner_ofContinuousMap,
    applyContinuousLinearMap_apply]
  congr 1
  funext x
  exact h x (f x) (g x)

/-- **A loop of isometries acts isometrically on `H⁰`.** -/
theorem norm_mulLoopL2_apply {S : C(AddCircle T, F →L[ℝ] F)} (hS : ∀ t x, ‖S t x‖ = ‖x‖)
    (a : CircleSobolev 0 F) : ‖mulLoopL2 T S a‖ = ‖a‖ := by
  refine (denseRange_ofContinuousMap T).induction_on a
    (isClosed_eq (by fun_prop) continuous_norm) fun f ↦ ?_
  rw [mulLoopL2_ofContinuousMap]
  have h x : ‖applyContinuousLinearMap S f x‖ = ‖f x‖ := by
    rw [applyContinuousLinearMap_apply, hS]
  refine le_antisymm ?_ ?_
  · simpa only [one_mul] using norm_ofContinuousMap_le_of_forall_norm_le T
      (f := applyContinuousLinearMap S f) (g := f) zero_le_one fun x ↦ by rw [h, one_mul]
  · simpa only [one_mul] using norm_ofContinuousMap_le_of_forall_norm_le T
      (f := f) (g := applyContinuousLinearMap S f) zero_le_one fun x ↦ by rw [h, one_mul]

end CircleSobolev

end TauCeti
