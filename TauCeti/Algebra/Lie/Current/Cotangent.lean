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
* `TauCeti.CurrentAlgebra.differentialCurrent_completedKoszulBracket`: the bracket.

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
  toFun ξ := ∑ i, CompletedDifferential.valueAt (connectionCoordinates b κ A)
    (exists_isPoleBound_connectionCoordinates b κ A) ξ i ⊗ₜ b i
  map_add' ξ η := by simp [TensorProduct.add_tmul, Finset.sum_add_distrib]
  map_smul' f ξ := by
    simp [evalConnection_eq_eval b κ rfl (exists_isPoleBound_connectionCoordinates b κ A),
      TensorProduct.smul_tmul', Finset.smul_sum]

theorem differentialCurrent_apply (A : 𝒞) (ξ : Ω) :
    differentialCurrent b κ A ξ = ∑ i, CompletedDifferential.valueAt (connectionCoordinates b κ A)
      (exists_isPoleBound_connectionCoordinates b κ A) ξ i ⊗ₜ b i :=
  (rfl)

/-- The current of the exact differential `dg` is the gradient current of `g`. -/
@[simp]
theorem differentialCurrent_d [DecidableEq ι] (A : 𝒞) (g : LaurentCoordinateAlgebra ι k) :
    differentialCurrent b κ A (d ι k g) = gradientCurrent b κ A g := by
  simp [differentialCurrent_apply, gradientCurrent_apply]

/-- **The derivative of the current of a continuous differential** `ξ` at the connection `d + A dt`
in the direction `B`: the coefficient of `ε` in the current of `ξ` at `d + (A + ε B) dt`. -/
def differentialCurrentDeriv (A B : 𝒞) : Ω →ₗ[k] 𝒞 where
  toFun ξ := ∑ i, CompletedDifferential.valueDeriv (connectionCoordinates b κ A)
    (exists_isPoleBound_connectionCoordinates b κ A) (connectionCoordinates b κ B)
    (exists_isPoleBound_connectionCoordinates b κ B) ξ i ⊗ₜ b i
  map_add' ξ η := by simp [TensorProduct.add_tmul, Finset.sum_add_distrib]
  map_smul' r ξ := by simp [TensorProduct.smul_tmul', Finset.smul_sum]

theorem differentialCurrentDeriv_apply (A B : 𝒞) (ξ : Ω) :
    differentialCurrentDeriv b κ A B ξ =
      ∑ i, CompletedDifferential.valueDeriv (connectionCoordinates b κ A)
        (exists_isPoleBound_connectionCoordinates b κ A) (connectionCoordinates b κ B)
        (exists_isPoleBound_connectionCoordinates b κ B) ξ i ⊗ₜ b i :=
  (rfl)

/-- The derivative of the current of a differential is additive in the direction. -/
theorem differentialCurrentDeriv_add_direction (A B B' : 𝒞) (ξ : Ω) :
    differentialCurrentDeriv b κ A (B + B') ξ =
      differentialCurrentDeriv b κ A B ξ + differentialCurrentDeriv b κ A B' ξ := by
  have h := CompletedDifferential.valueDeriv_add_direction _
    (exists_isPoleBound_connectionCoordinates b κ A) _
    (exists_isPoleBound_connectionCoordinates b κ B)
    (exists_isPoleBound_connectionCoordinates b κ B')
    (map_add (connectionCoordinates b κ) B B' ▸
      exists_isPoleBound_connectionCoordinates b κ (B + B')) ξ
  simp only [differentialCurrentDeriv_apply, map_add, h, Pi.add_apply, TensorProduct.add_tmul,
    Finset.sum_add_distrib]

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
current**: `f(A + ε (x' + [A, x])) = f(A) + ε (ρ♯ξ)(f)(A)` for the current `x` of `ξ`. For `ξ = dg`
this is `TauCeti.CurrentAlgebra.evalFirstOrder_adConnection_gradientCurrent`. -/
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
  · rw [← evalConnection_eq_eval b κ rfl, ← PoissonBracket.apply_skew, map_neg,
      ← hamiltonian_single_tmul b, evalConnection_affinePoisson_hamiltonian_hamiltonian,
      ← LieDerivation.adConnection_apply,
      residueProductPairing_single_tmul_right, one_mul, sub_sub_cancel, Pi.neg_apply,
      HahnSeries.coeff_neg, coeff_connectionCoordinates]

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
  have hB (v : ι → k⸨X⸩) (i : ι) : B.equivFun (∑ l, v l ⊗ₜ[k] b l) i = v i := by
    simp [B, Finsupp.single_apply]
  -- the coefficients of `[x, y]` are residue pairings with the value of `ξ`
  have key (i : ι) (n : ℤ) (y : 𝒞) : ∃ u : ι → k⸨X⸩, ∀ ζ,
      (B.equivFun ⁅differentialCurrent b κ A ζ, y⁆ i).coeff n =
        ∑ l, LaurentSeries.residueProductPairing k (CompletedDifferential.valueAt _
          (exists_isPoleBound_connectionCoordinates b κ A) ζ l) (u l) := by
    refine ⟨fun l ↦ HahnSeries.single (-1 - n) 1 * B.equivFun ⁅(1 : k⸨X⸩) ⊗ₜ[k] b l, y⁆ i,
      fun ζ ↦ ?_⟩
    have h (v : k⸨X⸩) (l : ι) : ⁅v ⊗ₜ[k] b l, y⁆ = v • ⁅(1 : k⸨X⸩) ⊗ₜ[k] b l, y⁆ := by
      rw [← smul_lie, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [differentialCurrent_apply, sum_lie, map_sum, Finset.sum_apply, HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [h, map_smul, Pi.smul_apply, smul_eq_mul, LaurentSeries.residueProductPairing_apply,
      mul_left_comm, HahnSeries.coeff_single_mul]
    simp
  have hsnd (ζ : Ω) (f : LaurentCoordinateAlgebra ι k) :=
    congrArg snd (evalFirstOrder_adConnection_differentialCurrent b hκ hκs A ζ f)
  simp only [evalFirstOrder_def, snd_add, snd_inl, snd_inr, zero_add,
    evalConnection_eq_eval b κ rfl (exists_isPoleBound_connectionCoordinates b κ A)] at hsnd
  refine B.equivFun.injective (funext fun i ↦ HahnSeries.ext (funext fun n ↦ ?_))
  rw [map_sub, map_add, Pi.sub_apply, Pi.add_apply, HahnSeries.coeff_sub, HahnSeries.coeff_add]
  simp only [differentialCurrentDeriv_apply, hB]
  rw [differentialCurrent_apply, hB]
  refine PoissonBracket.coeff_valueAt_completedKoszulBracket _ _ _
    (φ := fun ξ η ↦
      (B.equivFun ⁅differentialCurrent b κ A ξ, differentialCurrent b κ A η⁆ i).coeff n)
    (fun η ↦ key i n _) (fun ξ ↦ ?_) (fun l m l' m' ↦ ?_) _ _ (hsnd ξ) (hsnd η)
  · obtain ⟨u, hu⟩ := key i n (differentialCurrent b κ A ξ)
    exact ⟨-u, fun η ↦ by
      rw [← lie_skew, map_neg, Pi.neg_apply, HahnSeries.coeff_neg, hu]; simp⟩
  · -- the current of the differential of a linear function `H_x` is `x`
    rw [← hB (CompletedDifferential.valueAt _ _ _), ← differentialCurrent_apply]
    simp [← hamiltonian_single_tmul b]

end Bracket

end TauCeti.CurrentAlgebra
