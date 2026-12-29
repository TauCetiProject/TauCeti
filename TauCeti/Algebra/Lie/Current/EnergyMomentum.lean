/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.AffinePoisson
public import TauCeti.Algebra.Lie.Derivation.Gauge.Pullback
import TauCeti.Algebra.Lie.BaseChange.Basic
import TauCeti.LinearAlgebra.BilinearForm.BaseChange

/-!
# The energy–momentum series of a formal connection

Let `L` be a Lie algebra over a commutative ring `k` in which `2` is invertible, with an invariant
symmetric form `κ` which identifies `L` with its dual, and let `ρ ∈ L`. The **energy–momentum
series** of the connection `d + A dt`, for a current `A` in `L((t))`, is the Laurent series

`T(A) = (1/2) κ(A, A) + (κ(A, ρ))'`.

It is the classical limit of the Sugawara field, with the improvement term given by `ρ`. This file
computes the Hamiltonian vector fields of the functions of `T` for the affine Poisson bracket
`TauCeti.CurrentAlgebra.affinePoisson` on the functions on connections.

Substituting `T(A)` for the variable makes a function `u` of one Laurent series into a function
`u ∘ T` on connections (`TauCeti.CurrentAlgebra.energyMomentumHom`). Let `a = ∇u(T(A))` be the
gradient of `u` at `T(A)`. The main result is that the derivation `{u ∘ T, ·}` is at `A` the
derivative in the direction

`a A' + a' (A + [ρ, A]) - a'' ρ`

(`TauCeti.CurrentAlgebra.evalFirstOrder_gradedLieDeriv_sub`). This is the infinitesimal change of
the connection under the vector field `a(t) ∂_t`, for the action on connections in which `ρ` gives
the grading: it is the first-order part of the rescaled pullback `TauCeti.connectionPullback`. So
the functions of `T` generate the infinitesimal changes of the coordinate `t`.

**Proof.** The derivative of `T` at `A` in the direction `B` is `κ(A, B) + (κ(B, ρ))'`. After
integration by parts, the derivative of `u ∘ T` in the direction `B` is `Res κ(B, x) dt` with
`x = a A - a' ρ`. So `u ∘ T` and the linear function `H_x` have the same bracket at `A` with every
linear function, and the Hamiltonian vector field of `H_x` at `A` is `x' + [A, x]`, which is the
direction above because `[A, A] = 0`.

## Main definitions

* `TauCeti.CurrentAlgebra.energyMomentum`: the series `T(A)`, for a connection over any commutative
  `k`-algebra.
* `TauCeti.CurrentAlgebra.energyMomentumHom`: the homomorphism `u ↦ u ∘ T`.

## Main results

* `TauCeti.CurrentAlgebra.energyMomentum_map`: the series is natural in the coefficient algebra.
* `TauCeti.CurrentAlgebra.evalConnection_energyMomentumHom`: the values of `u ∘ T`.
* `TauCeti.CurrentAlgebra.evalFirstOrder_energyMomentumHom`: the chain rule for `u ∘ T`.
* `TauCeti.CurrentAlgebra.evalConnection_affinePoisson_energyMomentumHom_hamiltonian` and
  `TauCeti.CurrentAlgebra.evalFirstOrder_gradedLieDeriv_sub`: the Hamiltonian vector field of
  `u ∘ T`.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103 (2007), §3.1 for the Sugawara field, and §4.2.3 and §8.3.2.
* V. G. Drinfeld and V. V. Sokolov, *Lie algebras and equations of Korteweg–de Vries type*,
  J. Soviet Math. **30** (1985), 1975–2036.
-/

public section

noncomputable section

open Module TrivSqZeroExt
open scoped TensorProduct LaurentSeries

namespace TauCeti.CurrentAlgebra

open LaurentCoordinateAlgebra _root_.LieAlgebra

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

variable {ι k L : Type*} [CommRing k] [Invertible (2 : k)] [LieRing L] [LieAlgebra k L]

/-! ### The series -/

section Series

variable (κ : LinearMap.BilinForm k L) (ρ : L) {S T : Type*} [CommRing S] [Algebra k S]
  [CommRing T] [Algebra k T]

/-- **The energy–momentum series** `T(A) = (1/2) κ(A, A) + (κ(A, ρ))'` of the connection `d + A dt`,
where `A` is a current over a commutative `k`-algebra `S`. -/
def energyMomentum (A : S⸨X⸩ ⊗[k] L) : S⸨X⸩ :=
  (⅟2 : k) • κ.baseChange S⸨X⸩ A A +
    relativeLaurentSeriesDerivation k S (κ.baseChange S⸨X⸩ A (1 ⊗ₜ ρ))

/-- The defining formula of the energy–momentum series. -/
theorem energyMomentum_def (A : S⸨X⸩ ⊗[k] L) :
    energyMomentum κ ρ A = (⅟2 : k) • κ.baseChange S⸨X⸩ A A +
      relativeLaurentSeriesDerivation k S (κ.baseChange S⸨X⸩ A (1 ⊗ₜ ρ)) :=
  (rfl)

omit [Invertible (2 : k)] in
/-- The pairing of a current with a constant is natural in the coefficient algebra. -/
private theorem baseChange_map_one_tmul (g : S →ₐ[k] T) (A : S⸨X⸩ ⊗[k] L) :
    κ.baseChange T⸨X⸩ (ExtendScalars.map (HahnSeries.mapAlgHom g) LieHom.id A) (1 ⊗ₜ ρ) =
      HahnSeries.mapAlgHom g (κ.baseChange S⸨X⸩ A (1 ⊗ₜ ρ)) := by
  simpa using ExtendScalars.bilinForm_baseChange_map_id κ (HahnSeries.mapAlgHom g) A (1 ⊗ₜ ρ)

/-- The energy–momentum series is natural in the coefficient algebra. -/
@[simp]
theorem energyMomentum_map (g : S →ₐ[k] T) (A : S⸨X⸩ ⊗[k] L) :
    energyMomentum κ ρ (ExtendScalars.map (HahnSeries.mapAlgHom g) LieHom.id A) =
      (energyMomentum κ ρ A).map g := by
  rw [energyMomentum_def, energyMomentum_def, ExtendScalars.bilinForm_baseChange_map_id,
    baseChange_map_one_tmul, relativeLaurentSeriesDerivation_mapAlgHom,
    ← HahnSeries.mapAlgHom_apply, map_add, map_smul]

variable {κ}

/-- **The first variation of the energy–momentum series**: `T(A + s B) = T(A) + s (κ(A, B) +
(κ(B, ρ))')` for a constant `s` with `s² = 0`. -/
theorem energyMomentum_add_smul (hκs : κ.IsSymm) (A B : S⸨X⸩ ⊗[k] L) {s : S⸨X⸩} (hs : s ^ 2 = 0)
    (hs' : relativeLaurentSeriesDerivation k S s = 0) :
    energyMomentum κ ρ (A + s • B) = energyMomentum κ ρ A +
      s * (κ.baseChange S⸨X⸩ A B +
        relativeLaurentSeriesDerivation k S (κ.baseChange S⸨X⸩ B (1 ⊗ₜ ρ))) := by
  have hBA : κ.baseChange S⸨X⸩ B A = κ.baseChange S⸨X⸩ A B :=
    (LinearMap.BilinForm.isSymm_baseChange S⸨X⸩ hκs).eq _ _
  have h2 (x : S⸨X⸩) : (⅟2 : k) • (x + x) = x := by
    rw [← two_smul k x, smul_smul, invOf_mul_self, one_smul]
  have hq : κ.baseChange S⸨X⸩ (A + s • B) (A + s • B) = κ.baseChange S⸨X⸩ A A +
      (s * κ.baseChange S⸨X⸩ A B + s * κ.baseChange S⸨X⸩ A B) := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hBA]
    linear_combination κ.baseChange S⸨X⸩ B B * hs
  rw [energyMomentum_def, energyMomentum_def, hq, smul_add, h2]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    Derivation.leibniz, hs', mul_zero, add_zero]
  ring

end Series

/-! ### Functions of the energy–momentum series -/

section Functions

variable (c : Basis ι k L) {κ : LinearMap.BilinForm k L} (hκb : Function.Bijective κ) (ρ : L)

/-- **Functions of the energy–momentum series.** The homomorphism `u ↦ u ∘ T` from the functions of
one Laurent series to the functions on connections
(`TauCeti.CurrentAlgebra.evalConnection_energyMomentumHom`). -/
def energyMomentumHom : LaurentCoordinateAlgebra Unit k →ₐ[k] LaurentCoordinateAlgebra ι k :=
  pullback (fun N _ ↦ energyMomentum κ ρ (genericConnection c hκb N))
    (fun _ ↦ exists_isPoleBound _) fun N _ ↦ by
      rw [← energyMomentum_map, map_genericConnection hκb _ (A := genericConnection c hκb N)]
      simp [connectionCoordinates_genericConnection]

/-- The homomorphism `u ↦ u ∘ T` is continuous. -/
theorem continuous_energyMomentumHom : Continuous (energyMomentumHom c hκb ρ) :=
  continuous_pullback _ _ _

/-- The value of `u ∘ T` at the connection `d + A dt` is the value of `u` at `T(A)`. -/
@[simp]
theorem evalConnection_energyMomentumHom {S : Type*} [CommRing S] [Algebra k S]
    (A : S⸨X⸩ ⊗[k] L) (u : LaurentCoordinateAlgebra Unit k) :
    evalConnection c κ A (energyMomentumHom c hκb ρ u) =
      eval (fun _ ↦ energyMomentum κ ρ A) (exists_isPoleBound _) u := by
  obtain ⟨N, hN⟩ := exists_isPoleBound_connectionCoordinates c κ A
  rw [evalConnection_eq_eval c κ rfl ⟨N, hN⟩, energyMomentumHom, eval_pullback _ _ _ _ hN]
  simp only [← energyMomentum_map, map_genericConnection hκb _ (map_stageEval_genericTuple hN)]

/-- **The chain rule for `u ∘ T`**: its value at the first-order deformation `A + ε B` is the
value of `u` at `T(A) + ε (κ(A, B) + (κ(B, ρ))')`. -/
theorem evalFirstOrder_energyMomentumHom (hκs : κ.IsSymm) (A B : currentAlgebra k L)
    (u : LaurentCoordinateAlgebra Unit k) :
    evalFirstOrder c κ A B (energyMomentumHom c hκb ρ u) =
      LaurentCoordinateAlgebra.evalFirstOrder (fun _ ↦ energyMomentum κ ρ A)
        (fun _ ↦ κ.baseChange k⸨X⸩ A B +
          relativeLaurentSeriesDerivation k k (κ.baseChange k⸨X⸩ B (1 ⊗ₜ ρ)))
        (exists_isPoleBound _) (exists_isPoleBound _) u := by
  let _ : TopologicalSpace (DualNumber k) := ⊥
  have : DiscreteTopology (DualNumber k) := ⟨rfl⟩
  refine AlgHom.congr_fun (algHom_ext_of_continuous
    (φ := (evalFirstOrder c κ A B).comp (energyMomentumHom c hκb ρ))
    ((continuous_evalFirstOrder c κ A B).comp (continuous_energyMomentumHom c hκb ρ))
    (LaurentCoordinateAlgebra.continuous_evalFirstOrder _ _) fun i j ↦ ?_) u
  have hε : (HahnSeries.single 0 DualNumber.eps : (DualNumber k)⸨X⸩) ^ 2 = 0 := by
    rw [HahnSeries.single_pow, DualNumber.eps_pow_two]; simp
  have hε' : relativeLaurentSeriesDerivation k (DualNumber k)
      (HahnSeries.single 0 DualNumber.eps) = 0 := by simp
  have h := AlgHom.congr_fun (evalConnection_map_add_smul_map c κ (.id k (DualNumber k)) A B)
    (energyMomentumHom c hκb ρ (coord i j))
  rw [evalConnection_energyMomentumHom, AlgHom.id_apply, energyMomentum_add_smul ρ hκs _ _ hε hε',
    ExtendScalars.bilinForm_baseChange_map_id, baseChange_map_one_tmul, energyMomentum_map,
    relativeLaurentSeriesDerivation_mapAlgHom, ← map_add] at h
  rw [AlgHom.comp_apply, ← AlgHom.id_apply (R := k) (evalFirstOrder c κ A B _), ← AlgHom.comp_apply,
    ← h]
  ext <;> simp [algebraMap_eq_inl', mul_add, add_mul]

end Functions

/-! ### The Hamiltonian vector fields -/

section Bracket

variable (c : Basis ι k L) {κ : LinearMap.BilinForm k L} (hκ : κ.lieInvariant L) (hκs : κ.IsSymm)
  (hκb : Function.Bijective κ) (ρ : L)

/-- **The bracket of `u ∘ T` with a linear function.** For the gradient `a` of `u` at `T(A)`,
`{u ∘ T, H_y}(A) = Res κ(a A' + a' (A + [ρ, A]) - a'' ρ, y) dt`. -/
theorem evalConnection_affinePoisson_energyMomentumHom_hamiltonian (A y : currentAlgebra k L)
    (u : LaurentCoordinateAlgebra Unit k) :
    let a := gradient (fun _ ↦ energyMomentum κ ρ A) (exists_isPoleBound _) u ()
    let D := relativeLaurentSeriesDerivation k k
    evalConnection c κ A (affinePoisson c hκ hκs (energyMomentumHom c hκb ρ u) (hamiltonian c y)) =
      residueProductPairing k L κ (gradedLieDeriv ρ D a A - D (D a) • 1 ⊗ₜ ρ) y := by
  intro a D
  -- The gradient of `u ∘ T` at `A` is the current `x`.
  let x : currentAlgebra k L := a • A - D a • 1 ⊗ₜ ρ
  have hx : vectorFieldDerivation k L 1 x + ⁅A, x⁆ = gradedLieDeriv ρ D a A - D (D a) • 1 ⊗ₜ ρ := by
    simp only [x, vectorFieldDerivation_one, gradedLieDeriv_apply, D]
    have h0 : Lie.Derivation.ofDerivation L (relativeLaurentSeriesDerivation k k)
        ((1 : k⸨X⸩) ⊗ₜ[k] ρ) = 0 := by simp
    rw [map_sub, Lie.Derivation.ofDerivation_leibniz, Lie.Derivation.ofDerivation_leibniz, h0,
      lie_sub, lie_smul, lie_smul, lie_self, ← lie_skew A, smul_zero, smul_zero, smul_neg, smul_add]
    abel
  have h₁ := congrArg snd (evalFirstOrder_vectorFieldDerivation_add_lie c hκ hκs A y
    (energyMomentumHom c hκb ρ u))
  rw [evalFirstOrder_energyMomentumHom c hκb ρ hκs,
    snd_evalFirstOrder_eq_sum_residueProductPairing, Fintype.sum_unique] at h₁
  -- So `u ∘ T` and `H_x` have the same bracket with `H_y` at `A`.
  rw [← hx, ← evalConnection_affinePoisson_hamiltonian_hamiltonian c hκ hκs,
    ← PoissonBracket.apply_skew, ← PoissonBracket.apply_skew _ (hamiltonian c x), map_neg, map_neg,
    evalConnection_affinePoisson_hamiltonian_hamiltonian, neg_inj]
  set B := vectorFieldDerivation k L 1 y + ⁅A, y⁆
  have key : κ.baseChange k⸨X⸩ B x = a * (κ.baseChange k⸨X⸩ A B +
      D (κ.baseChange k⸨X⸩ B (1 ⊗ₜ ρ))) +
        LaurentSeries.derivative k (-(a * κ.baseChange k⸨X⸩ B (1 ⊗ₜ ρ))) := by
    have hBx : κ.baseChange k⸨X⸩ B x =
        a * κ.baseChange k⸨X⸩ A B - D a * κ.baseChange k⸨X⸩ B (1 ⊗ₜ ρ) := by
      have hAB : κ.baseChange k⸨X⸩ B A = κ.baseChange k⸨X⸩ A B :=
        (LinearMap.BilinForm.isSymm_baseChange k⸨X⸩ hκs).eq _ _
      rw [← hAB]
      simp only [x]
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [hBx, ← relativeLaurentSeriesDerivation_apply k k, map_neg, Derivation.leibniz]
    simp only [smul_eq_mul, D]
    ring
  rw [LaurentSeries.residueProductPairing_apply] at h₁
  rw [residueProductPairing_apply_eq_coeff_baseChange,
    LaurentSeries.coeff_neg_one_eq_of_eq_add_derivative key]
  exact .trans (by simp) h₁.symm

/-- **The functions of the energy–momentum series generate the changes of coordinate.** For the
gradient `a` of `u` at `T(A)`, the derivation `{u ∘ T, ·}` is at the connection `d + A dt` the
derivative in the direction `a A' + a' (A + [ρ, A]) - a'' ρ`, which is the infinitesimal change of
the connection along the vector field `a(t) ∂_t`. -/
theorem evalFirstOrder_gradedLieDeriv_sub (A : currentAlgebra k L)
    (u : LaurentCoordinateAlgebra Unit k) (g : LaurentCoordinateAlgebra ι k) :
    let a := gradient (fun _ ↦ energyMomentum κ ρ A) (exists_isPoleBound _) u ()
    let D := relativeLaurentSeriesDerivation k k
    evalFirstOrder c κ A (gradedLieDeriv ρ D a A - D (D a) • 1 ⊗ₜ ρ) g =
      inl (evalConnection c κ A g) +
        inr (evalConnection c κ A (affinePoisson c hκ hκs (energyMomentumHom c hκb ρ u) g)) := by
  intro _ _
  exact evalFirstOrder_eq_of_derivation_hamiltonian c
    ((continuous_affinePoisson c hκ hκs).comp (.prodMk_right _))
    (fun y ↦ evalConnection_affinePoisson_energyMomentumHom_hamiltonian c hκ hκs hκb ρ A y u) g

end Bracket

end TauCeti.CurrentAlgebra
