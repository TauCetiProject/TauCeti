/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.AffinePoisson
public import TauCeti.RingTheory.Poisson.CompletedCotangent

/-!
# Continuous differentials on the space of connections

Let `L` be a Lie algebra with a finite basis `b` over a commutative ring `k`, and let `κ` be an
invariant symmetric form on `L`. The functions on the connections `d + A dt`, in the coordinates
`κ(A, b i)`, carry the affine Poisson bracket (`TauCeti.CurrentAlgebra.affinePoisson`), so their
continuous differentials form a Lie–Rinehart algebra (`TauCeti.PoissonBracket.CompletedCotangent`).
This file computes its anchor and its bracket at a connection.

The value at `d + A dt` of a continuous differential `ξ` is a current `x`, the gradient current of
`g` for `ξ = dg` (`TauCeti.CurrentAlgebra.differentialCurrent`). Write `∇ x = x' + [A, x]`. The
Hamiltonian vector field of `ξ` has the value `∇ x` at `A`, and for a second differential `η` with
current `y`, the current of `[ξ, η]` is

`[x, y] + ∂_(∇ x) y - ∂_(∇ y) x`,

where `∂_B y` is the derivative of the current of `η` in the direction `B`. So the constant sections
have the bracket of the current algebra, and the bracket is that of an action algebroid: the vector
field `∇ x` is minus the infinitesimal left gauge action of `x`.

**Proof.** The brackets of the linear functions `H_x` are affine linear, so the formula holds for
the differentials of the coordinates, whose currents are constant. The general case is the criterion
`TauCeti.PoissonBracket.coeff_valueAt_completedKoszulBracket`.

## Main definitions

* `TauCeti.CurrentAlgebra.differentialCurrent`: the current of a continuous differential at a
  connection.
* `TauCeti.CurrentAlgebra.differentialCurrentDeriv`: its derivative in the connection.

## Main results

* `TauCeti.CurrentAlgebra.evalFirstOrder_adConnection_differentialCurrent`: the anchor.
* `TauCeti.CurrentAlgebra.evalFirstOrder_adConnection_gradientCurrent`,
  `TauCeti.CurrentAlgebra.evalConnection_affinePoisson`: the Hamiltonian vector field of a function
  `f` is the covariant derivative of its gradient current `X`, and
  `{f, g}(A) = Res κ(X' + [A, X], Y) dt` if `Y` is the gradient current of `g`.
* `TauCeti.CurrentAlgebra.differentialCurrent_completedKoszulBracket`: the bracket.
* `TauCeti.CurrentAlgebra.gradientCurrent_affinePoisson`: the gradient current of the affine Poisson
  bracket of two functions.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §4.3, for the Poisson
  structure on the space of connections and its algebroid of differentials.
-/

public section

noncomputable section

open Module TrivSqZeroExt
open scoped TensorProduct LaurentSeries

namespace TauCeti.CurrentAlgebra

open LaurentCoordinateAlgebra

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

variable {ι k L : Type*} [CommRing k] [Fintype ι]

local notation "Ω" => CompletedDifferential ι k
local notation "𝒞" => currentAlgebra k L

/-! ### The current of a continuous differential -/

section Current

variable [AddCommGroup L] [Module k L] (b : Basis ι k L) (κ : LinearMap.BilinForm k L)

/-- **The current of a continuous differential** `ξ` at the connection `d + A dt`: the current
`x = ∑ i, ξ(A)_i ⊗ b i`, where `ξ(A)_i` are the components of the value of `ξ` in the coordinates
`κ(A, b i)`. For an exact differential `dg` it is the gradient current of `g`
(`TauCeti.CurrentAlgebra.differentialCurrent_d`). -/
def differentialCurrent (A : 𝒞) :
    Ω →ₛₗ[(evalConnection b κ A : LaurentCoordinateAlgebra ι k →+* k)] 𝒞 where
  toAddHom := (((b.baseChange k⸨X⸩).equivFun.symm.toLinearMap.restrictScalars k).comp
    (CompletedDifferential.valueAt (connectionCoordinates b κ A)
      (exists_isPoleBound_connectionCoordinates b κ A))).toAddHom
  map_smul' f ξ := by
    simp [evalConnection_eq_eval b κ rfl (exists_isPoleBound_connectionCoordinates b κ A)]

theorem differentialCurrent_apply (A : 𝒞) (ξ : Ω) :
    differentialCurrent b κ A ξ = ∑ i, CompletedDifferential.valueAt (connectionCoordinates b κ A)
      (exists_isPoleBound_connectionCoordinates b κ A) ξ i ⊗ₜ b i := by
  simp [differentialCurrent, Basis.equivFun_symm_apply, TensorProduct.smul_tmul']

/-- The current of the exact differential `dg` is the gradient current of `g`. -/
@[simp]
theorem differentialCurrent_d [DecidableEq ι] (A : 𝒞) (g : LaurentCoordinateAlgebra ι k) :
    differentialCurrent b κ A (d ι k g) = gradientCurrent b κ A g := by
  simp [differentialCurrent_apply, gradientCurrent_apply]

/-- **The derivative of the current of a continuous differential** `ξ` at the connection `d + A dt`
in the direction `B`: the coefficient of `ε` in the current of `ξ` at `d + (A + ε B) dt`. -/
def differentialCurrentDeriv (A B : 𝒞) : Ω →ₗ[k] 𝒞 :=
  (b.baseChange k⸨X⸩).equivFun.symm.toLinearMap.restrictScalars k ∘ₗ
    CompletedDifferential.valueDeriv (connectionCoordinates b κ A)
      (exists_isPoleBound_connectionCoordinates b κ A) (connectionCoordinates b κ B)
      (exists_isPoleBound_connectionCoordinates b κ B)

theorem differentialCurrentDeriv_apply (A B : 𝒞) (ξ : Ω) :
    differentialCurrentDeriv b κ A B ξ =
      ∑ i, CompletedDifferential.valueDeriv (connectionCoordinates b κ A)
        (exists_isPoleBound_connectionCoordinates b κ A) (connectionCoordinates b κ B)
        (exists_isPoleBound_connectionCoordinates b κ B) ξ i ⊗ₜ b i := by
  simp [differentialCurrentDeriv, Basis.equivFun_symm_apply, TensorProduct.smul_tmul']

/-- The components of the current of `ξ` in the basis `b` are those of the value of `ξ`. -/
theorem equivFun_differentialCurrent (A : 𝒞) (ξ : Ω) :
    (b.baseChange k⸨X⸩).equivFun (differentialCurrent b κ A ξ) =
      CompletedDifferential.valueAt (connectionCoordinates b κ A)
        (exists_isPoleBound_connectionCoordinates b κ A) ξ := by
  simp [differentialCurrent, -Basis.equivFun_symm_apply]

/-- The components of the derivative of the current of `ξ` in the basis `b` are those of the
derivative of the value of `ξ`. -/
theorem equivFun_differentialCurrentDeriv (A B : 𝒞) (ξ : Ω) :
    (b.baseChange k⸨X⸩).equivFun (differentialCurrentDeriv b κ A B ξ) =
      CompletedDifferential.valueDeriv (connectionCoordinates b κ A)
        (exists_isPoleBound_connectionCoordinates b κ A) (connectionCoordinates b κ B)
        (exists_isPoleBound_connectionCoordinates b κ B) ξ := by
  simp [differentialCurrentDeriv, -Basis.equivFun_symm_apply]

/-- The derivative of the current of a differential is additive in the direction. -/
theorem differentialCurrentDeriv_add_direction (A B B' : 𝒞) (ξ : Ω) :
    differentialCurrentDeriv b κ A (B + B') ξ =
      differentialCurrentDeriv b κ A B ξ + differentialCurrentDeriv b κ A B' ξ := by
  refine (b.baseChange k⸨X⸩).equivFun.injective ?_
  simp only [map_add, equivFun_differentialCurrentDeriv]
  exact CompletedDifferential.valueDeriv_add_direction ..

/-- The derivative of the current of a differential is homogeneous in the direction. -/
theorem differentialCurrentDeriv_smul_direction (c : k) (A B : 𝒞) (ξ : Ω) :
    differentialCurrentDeriv b κ A (c • B) ξ = c • differentialCurrentDeriv b κ A B ξ := by
  refine (b.baseChange k⸨X⸩).equivFun.injective ?_
  simp only [LinearMapClass.map_smul_of_tower (b.baseChange k⸨X⸩).equivFun,
    LinearMap.map_smul_of_tower, equivFun_differentialCurrentDeriv]
  exact CompletedDifferential.valueDeriv_smul_direction ..

/-- The derivative of the current of a differential is zero in the direction `0`. -/
@[simp]
theorem differentialCurrentDeriv_zero_direction (A : 𝒞) (ξ : Ω) :
    differentialCurrentDeriv b κ A 0 ξ = 0 := by
  simpa using differentialCurrentDeriv_smul_direction b κ 0 A 0 ξ

/-- **The Leibniz rule** `∂_B (f x) = f(A) ∂_B x + (d_A f)(B) x` for the current `x` of a continuous
differential. -/
theorem differentialCurrentDeriv_smul (A B : 𝒞) (f : LaurentCoordinateAlgebra ι k) (ξ : Ω) :
    differentialCurrentDeriv b κ A B (f • ξ) =
      evalConnection b κ A f • differentialCurrentDeriv b κ A B ξ +
        (evalFirstOrder b κ A B f).snd • differentialCurrent b κ A ξ := by
  refine (b.baseChange k⸨X⸩).equivFun.injective ?_
  simp only [map_add, LinearMapClass.map_smul_of_tower (b.baseChange k⸨X⸩).equivFun,
    equivFun_differentialCurrentDeriv, equivFun_differentialCurrent, evalFirstOrder_def,
    evalConnection_eq_eval b κ rfl (exists_isPoleBound_connectionCoordinates b κ A)]
  exact CompletedDifferential.valueDeriv_smul ..

/-- The current of the differential of a linear function is constant. -/
@[simp]
theorem differentialCurrentDeriv_d_hamiltonian (A B x : 𝒞) :
    differentialCurrentDeriv b κ A B (d ι k (hamiltonian b x)) = 0 := by
  let : TopologicalSpace k := ⊥
  have : DiscreteTopology k := ⟨rfl⟩
  let : TopologicalSpace (DualNumber k) := ⊥
  have : DiscreteTopology (DualNumber k) := ⟨rfl⟩
  rw [differentialCurrentDeriv_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  refine (congrArg (· ⊗ₜ b i) (?_ : _ = (0 : k⸨X⸩))).trans (TensorProduct.zero_tmul _ _)
  ext n
  rw [CompletedDifferential.coeff_valueDeriv, HahnSeries.coeff_zero]
  -- both sides are continuous in `x`, and the differentials of the coordinates are constant
  refine apply_hamiltonian_eq_of_continuous b (φ := sndHom k k ∘ₗ
    (LaurentCoordinateAlgebra.evalFirstOrder _ _ _ _).toLinearMap ∘ₗ
      (CompletedDifferential.coeff (i, -1 - n)).restrictScalars k ∘ₗ (d ι k).toLinearMap)
    (ℓ := 0) ?_ continuous_const (fun i' j ↦ ?_) x
  · exact (continuous_of_discreteTopology (f := snd)).comp
      ((LaurentCoordinateAlgebra.continuous_evalFirstOrder _ _).comp
        ((CompletedDifferential.continuous_coeff _).comp continuous_d))
  · classical
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, Derivation.coeFn_coe,
      coeff_d_coord]
    split_ifs <;> simp

end Current

/-! ### Anchor and bracket -/

section Bracket

variable [LieRing L] [LieAlgebra k L] (b : Basis ι k L) {κ : LinearMap.BilinForm k L}
  (hκ : κ.lieInvariant L) (hκs : κ.IsSymm)

/-- **The Hamiltonian vector field of a continuous differential is the covariant derivative of its
current**: `f(A + ε (x' + [A, x])) = f(A) + ε (ρ♯ξ)(f)(A)` for the current `x` of `ξ`. -/
theorem evalFirstOrder_adConnection_differentialCurrent (A : 𝒞) (ξ : Ω)
    (f : LaurentCoordinateAlgebra ι k) :
    evalFirstOrder b κ A
        ((vectorFieldDerivation k L 1).adConnection A (differentialCurrent b κ A ξ)) f =
      inl (evalConnection b κ A f) + inr (evalConnection b κ A
        ((affinePoisson b hκ hκs).completedSharp (continuous_affinePoisson b hκ hκs) ξ f)) := by
  refine evalFirstOrder_eq_of_derivation_hamiltonian b
    (((affinePoisson b hκ hκs).continuous_completedSharp_uncurry
      (continuous_affinePoisson b hκ hκs)).comp (.prodMk_right ξ)) (fun y ↦ ?_) f
  refine (AlgHom.congr_fun (evalConnection_eq_eval b κ rfl
    (exists_isPoleBound_connectionCoordinates b κ A)) _).trans ?_
  rw [PoissonBracket.eval_completedSharp_eq_sum_residueProductPairing
    (u := -connectionCoordinates b κ ((vectorFieldDerivation k L 1).adConnection A y)) _ _ _
    (fun i j ↦ ?_), residueProductPairing_adConnection_left_eq_neg_swap hκ hκs,
    differentialCurrent_apply, map_sum, ← Finset.sum_neg_distrib]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [residueProductPairing_tmul_right, Pi.neg_apply, map_neg, connectionCoordinates_apply,
      LaurentSeries.residueProductPairing_apply, LaurentSeries.residueProductPairing_apply,
      mul_comm]
  · -- the coefficient of `ε` of a coordinate at `A + ε ∇ y` is `{H_y, q_(i,j)}(A)`
    have h := congrArg snd (evalFirstOrder_vectorFieldDerivation_add_lie b hκ hκs A y (coord i j))
    simp only [evalFirstOrder_coord, snd_add, snd_inl, snd_inr, zero_add] at h
    rw [← evalConnection_eq_eval b κ rfl, ← PoissonBracket.apply_skew, map_neg, ← h,
      ← LieDerivation.adConnection_apply]
    simp only [Pi.neg_apply, HahnSeries.coeff_neg, coeff_connectionCoordinates]

/-- **The Hamiltonian vector field of a function is the covariant derivative of its gradient
current.** Let `X` be the gradient current of `f` at `d + A dt`. Then
`g(A + ε (X' + [A, X])) = g(A) + ε {f, g}(A)` for every function `g`. For `f = H_x` this is
`TauCeti.CurrentAlgebra.evalFirstOrder_vectorFieldDerivation_add_lie`. -/
theorem evalFirstOrder_adConnection_gradientCurrent [DecidableEq ι] (A : currentAlgebra k L)
    (f g : LaurentCoordinateAlgebra ι k) :
    evalFirstOrder b κ A
        ((vectorFieldDerivation k L 1).adConnection A (gradientCurrent b κ A f)) g =
      inl (evalConnection b κ A g) + inr (evalConnection b κ A (affinePoisson b hκ hκs f g)) := by
  simpa [PoissonBracket.completedSharp_d] using
    evalFirstOrder_adConnection_differentialCurrent b hκ hκs A (d ι k f) g

/-- **The affine Poisson bracket in terms of gradient currents**:
`{f, g}(A) = Res κ(X' + [A, X], Y) dt`, where `X` and `Y` are the gradient currents of `f` and `g`
at `d + A dt`. -/
theorem evalConnection_affinePoisson [DecidableEq ι] (A : currentAlgebra k L)
    (f g : LaurentCoordinateAlgebra ι k) :
    evalConnection b κ A (affinePoisson b hκ hκs f g) = residueProductPairing k L κ
      ((vectorFieldDerivation k L 1).adConnection A (gradientCurrent b κ A f))
        (gradientCurrent b κ A g) := by
  rw [← snd_evalFirstOrder_eq_residueProductPairing_gradientCurrent,
    evalFirstOrder_adConnection_gradientCurrent b hκ hκs]
  simp

/-- **The bracket of continuous differentials on the space of connections**: let `x` and `y` be the
currents of `ξ` and `η` at `d + A dt`. Then the current of `[ξ, η]` is
`[x, y] + ∂_(∇ x) y - ∂_(∇ y) x`, where `∇ x = x' + [A, x]` and `∂_B y` is the derivative of the
current of `η` in the direction `B`. -/
theorem differentialCurrent_completedKoszulBracket (A : 𝒞) (ξ η : Ω) :
    differentialCurrent b κ A ((affinePoisson b hκ hκs).completedKoszulBracket
        (continuous_affinePoisson b hκ hκs) ξ η) =
      ⁅differentialCurrent b κ A ξ, differentialCurrent b κ A η⁆ +
        differentialCurrentDeriv b κ A ((vectorFieldDerivation k L 1).adConnection A
          (differentialCurrent b κ A ξ)) η -
        differentialCurrentDeriv b κ A ((vectorFieldDerivation k L 1).adConnection A
          (differentialCurrent b κ A η)) ξ := by
  classical
  let B := b.baseChange k⸨X⸩
  have hB (ζ : Ω) : B.equivFun (differentialCurrent b κ A ζ) = _ :=
    equivFun_differentialCurrent b κ A ζ
  have hB' (C : 𝒞) (ζ : Ω) : B.equivFun (differentialCurrentDeriv b κ A C ζ) = _ :=
    equivFun_differentialCurrentDeriv b κ A C ζ
  -- the coefficients of `[x, y]` are residue pairings with the value of `ξ`
  have key (i : ι) (n : ℤ) (y : 𝒞) : ∃ u : ι → k⸨X⸩, ∀ ζ,
      (B.equivFun ⁅differentialCurrent b κ A ζ, y⁆ i).coeff n =
        ∑ l, LaurentSeries.residueProductPairing k (CompletedDifferential.valueAt _
          (exists_isPoleBound_connectionCoordinates b κ A) ζ l) (u l) := by
    refine ⟨fun l ↦ HahnSeries.single (-1 - n) 1 * B.equivFun ⁅(1 : k⸨X⸩) ⊗ₜ[k] b l, y⁆ i,
      fun ζ ↦ ?_⟩
    have h (v : k⸨X⸩) (l : ι) : B.equivFun ⁅v ⊗ₜ[k] b l, y⁆ i =
        v * B.equivFun ⁅(1 : k⸨X⸩) ⊗ₜ[k] b l, y⁆ i := by
      simpa [TensorProduct.smul_tmul'] using
        congrFun (congrArg B.equivFun (smul_lie v ((1 : k⸨X⸩) ⊗ₜ[k] b l) y)) i
    simp only [differentialCurrent_apply, sum_lie, map_sum, Finset.sum_apply, HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [h, LaurentSeries.residueProductPairing_apply, mul_left_comm, HahnSeries.coeff_single_mul]
    simp
  have hsnd (ζ : Ω) (f : LaurentCoordinateAlgebra ι k) :
      (LaurentCoordinateAlgebra.evalFirstOrder (connectionCoordinates b κ A)
        (connectionCoordinates b κ ((vectorFieldDerivation k L 1).adConnection A
          (differentialCurrent b κ A ζ))) (exists_isPoleBound_connectionCoordinates b κ A)
        (exists_isPoleBound_connectionCoordinates b κ _) f).snd =
      eval (connectionCoordinates b κ A) (exists_isPoleBound_connectionCoordinates b κ A)
        ((affinePoisson b hκ hκs).completedSharp (continuous_affinePoisson b hκ hκs) ζ f) := by
    rw [← evalFirstOrder_def, evalFirstOrder_adConnection_differentialCurrent b hκ hκs,
      ← evalConnection_eq_eval b κ rfl, snd_add, snd_inl, snd_inr, zero_add]
  refine B.equivFun.injective (funext fun i ↦ HahnSeries.ext (funext fun n ↦ ?_))
  simp only [map_sub, map_add, Pi.sub_apply, Pi.add_apply, HahnSeries.coeff_sub,
    HahnSeries.coeff_add, hB, hB']
  refine PoissonBracket.coeff_valueAt_completedKoszulBracket _ _ _
    (φ := fun ξ η ↦
      (B.equivFun ⁅differentialCurrent b κ A ξ, differentialCurrent b κ A η⁆ i).coeff n)
    (fun η ↦ key i n _) (fun ξ ↦ ?_) (fun l m l' m' ↦ ?_) _ _ (hsnd ξ) (hsnd η)
  · obtain ⟨u, hu⟩ := key i n (differentialCurrent b κ A ξ)
    exact ⟨-u, fun η ↦ by
      rw [← lie_skew, map_neg, Pi.neg_apply, HahnSeries.coeff_neg, hu]; simp⟩
  · -- the current of the differential of a linear function `H_x` is `x`
    rw [← hB]
    simp [← hamiltonian_single_tmul b]

/-- **The gradient current of the affine Poisson bracket** of two functions with the gradient
currents `X` and `Y` at `d + A dt` is `[X, Y] + ∂_(∇ X) Y - ∂_(∇ Y) X`. -/
theorem gradientCurrent_affinePoisson [DecidableEq ι] (A : 𝒞)
    (f g : LaurentCoordinateAlgebra ι k) :
    gradientCurrent b κ A (affinePoisson b hκ hκs f g) =
      ⁅gradientCurrent b κ A f, gradientCurrent b κ A g⁆ +
        differentialCurrentDeriv b κ A ((vectorFieldDerivation k L 1).adConnection A
          (gradientCurrent b κ A f)) (d ι k g) -
        differentialCurrentDeriv b κ A ((vectorFieldDerivation k L 1).adConnection A
          (gradientCurrent b κ A g)) (d ι k f) := by
  simpa using differentialCurrent_completedKoszulBracket b hκ hκs A (d ι k f) (d ι k g)

end Bracket

end TauCeti.CurrentAlgebra
