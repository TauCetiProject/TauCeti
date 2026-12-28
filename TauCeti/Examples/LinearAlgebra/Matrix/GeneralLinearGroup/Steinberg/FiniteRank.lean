/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.FiniteRank

/-!
# Checks for the normalized lifts of Steinberg generators

For a central extension `q : Y →* Stₙ(R)` with `n ≥ 5` and its section `σ`, the lift
`MonoidHom.IsUniversalCentralExtension.lift` from the identity of `Stₙ(R)`, the normalized lift of
`x_{ij}(a)` is `σ (x_{ij}(a))`.

* For the identity of `Stₙ(R)` the normalized lift of `x_{ij}(a)` is `x_{ij}(a)`.
* The normalized lift of `x_{ij}(0)` is `1`.
* In rank five, the auxiliary indices `k = 2` and `k = 3` give the same lift of `x_{01}(a)`.
* Multiplying a chosen preimage by an element of the kernel of `q` does not change the commutator.
* Over `M₂(ℤ)`, the commutator of preimages of `x_{02}(E₁₂)` and `x_{21}(E₂₁)` is the normalized
  lift of `x_{01}(E₁₁)`, which differs from that of `x_{01}(E₂₂)`.
-/

open TauCeti TauCeti.Steinberg TauCeti.Steinberg.FiniteRank
open scoped commutatorElement

variable {R : Type*} [Ring R] {Y : Type*} [Group Y]

/-- For the identity of `Stₙ(R)`, the normalized lift of `x_{ij}(a)` is `x_{ij}(a)`. -/
example {n : ℕ} (hn : 5 ≤ n) (hq : (MonoidHom.id (FiniteRank R n)).IsCentralExtension)
    {i j : Fin n} (hij : i ≠ j) (a : R) :
    (isUniversalCentralExtension_id_of_five_le R hn).lift hq (x hij a) = x hij a := by
  simp

/-- The normalized lift of `x_{ij}(0)` is `1`, whatever lifts were chosen to construct it. -/
example {n : ℕ} (hn : 5 ≤ n) {q : Y →* FiniteRank R n} (hq : q.IsCentralExtension)
    {i j : Fin n} (hij : i ≠ j) :
    (isUniversalCentralExtension_id_of_five_le R hn).lift hq (x hij (0 : R)) = 1 := by
  simp

/-- In rank five, the auxiliary indices `k = 2` and `k = 3` give the same normalized lift of
`x_{01}(a)`. -/
example {q : Y →* FiniteRank R 5} (hq : q.IsCentralExtension) (a : R) {u₂ v₂ u₃ v₃ : Y}
    (hu₂ : q u₂ = x (i := 0) (j := 2) (by decide) 1)
    (hv₂ : q v₂ = x (i := 2) (j := 1) (by decide) a)
    (hu₃ : q u₃ = x (i := 0) (j := 3) (by decide) 1)
    (hv₃ : q v₃ = x (i := 3) (j := 1) (by decide) a) :
    ⁅u₂, v₂⁆ = ⁅u₃, v₃⁆ := by
  rw [commutatorElement_eq_lift_x le_rfl hq _ _ (by decide) hu₂ hv₂,
    commutatorElement_eq_lift_x le_rfl hq _ _ (by decide) hu₃ hv₃]

/-- Multiplying a preimage by an element of the kernel of `q` does not change the commutator. -/
example {n : ℕ} (hn : 5 ≤ n) {q : Y →* FiniteRank R n} (hq : q.IsCentralExtension)
    {i k j : Fin n} (hik : i ≠ k) (hkj : k ≠ j) (hij : i ≠ j) {a b : R} {u v z : Y}
    (hu : q u = x hik a) (hv : q v = x hkj b) (hz : q z = 1) : ⁅u * z, v⁆ = ⁅u, v⁆ := by
  rw [commutatorElement_eq_lift_x hn hq hik hkj hij (by rw [map_mul, hz, mul_one, hu]) hv,
    commutatorElement_eq_lift_x hn hq hik hkj hij hu hv]

/-- Over `M₂(ℤ)`, the commutator of preimages of `x_{02}(E₁₂)` and `x_{21}(E₂₁)` is the normalized
lift of `x_{01}(E₁₁)`, the parameter being `E₁₂ * E₂₁ = E₁₁`. -/
example {q : Y →* FiniteRank (Matrix (Fin 2) (Fin 2) ℤ) 5} (hq : q.IsCentralExtension) {u v : Y}
    (hu : q u = x (i := 0) (j := 2) (by decide) (Matrix.single 0 1 1))
    (hv : q v = x (i := 2) (j := 1) (by decide) (Matrix.single 1 0 1)) :
    ⁅u, v⁆ = (isUniversalCentralExtension_id_of_five_le _ le_rfl).lift hq
      (x (i := 0) (j := 1) (by decide) (Matrix.single 0 0 1)) := by
  rw [commutatorElement_eq_lift_x le_rfl hq _ _ _ hu hv, Matrix.single_mul_single_same,
    mul_one]

/-- Over `M₂(ℤ)`, the normalized lifts of `x_{01}(E₁₁)` and `x_{01}(E₂₂)` differ: their images in
`GL₅(M₂(ℤ))` already differ. -/
example {q : Y →* FiniteRank (Matrix (Fin 2) (Fin 2) ℤ) 5} (hq : q.IsCentralExtension) :
    (isUniversalCentralExtension_id_of_five_le _ le_rfl).lift hq
        (x (i := 0) (j := 1) (by decide) (Matrix.single 0 0 1)) ≠
      (isUniversalCentralExtension_id_of_five_le _ le_rfl).lift hq
        (x (i := 0) (j := 1) (by decide) (Matrix.single 1 1 1)) := by
  intro h
  have h' := congrArg (fun y ↦
    ((toGL (q y) : Matrix (Fin 5) (Fin 5) (Matrix (Fin 2) (Fin 2) ℤ)) 0 1) 0 0) h
  simp [toGL_x] at h'
