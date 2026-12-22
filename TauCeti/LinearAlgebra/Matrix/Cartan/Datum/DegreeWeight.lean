/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Basic

/-!
# The weight of a positive degree

Let `D` be a Cartan datum with weight lattice `X` and simple roots `αᵢ`. A positive degree is an
element `ν` of `ι →₀ ℕ`, and its weight is `∑ᵢ νᵢ αᵢ`. The map `ν ↦ ∑ᵢ νᵢ αᵢ` is injective, and its
image is the positive cone `Q⁺` of the root lattice. `CartanDatum.degreeTorus` is the analogous map
`ν ↦ ∑ᵢ νᵢ dᵢ hᵢ` to the coweight lattice.

## Main definitions

* `TauCeti.CartanDatum.degreeWeight`: the map `ν ↦ ∑ᵢ νᵢ αᵢ`.

## Main results

* `TauCeti.CartanDatum.degreeWeight_injective`: a positive degree is determined by its weight.
* `TauCeti.CartanDatum.addChar_degreeWeight_eq_zpow`: a character of `X` with the values
  `q^(dᵢ⟨μ, hᵢ⟩)` at the simple roots has the value `q^⟨μ, κ(ν)⟩` at the weight of `ν`, where
  `κ(ν) = ∑ᵢ νᵢ dᵢ hᵢ`.
-/

public section

namespace TauCeti

namespace CartanDatum

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum ι X Y)

/-- The weight `∑ᵢ νᵢ αᵢ` of a positive degree `ν`. -/
noncomputable def degreeWeight : (ι →₀ ℕ) →+ X :=
  (Finsupp.linearCombination ℤ D.root).toAddMonoidHom.comp
    (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ))

/-- `degreeWeight` as a linear combination of the simple roots. -/
theorem degreeWeight_apply (ν : ι →₀ ℕ) : D.degreeWeight ν =
    Finsupp.linearCombination ℤ D.root
      (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) ν) := (rfl)

/-- `degreeWeight` sends `n εᵢ` to `n αᵢ`. -/
@[simp]
theorem degreeWeight_single (i : ι) (n : ℕ) :
    D.degreeWeight (Finsupp.single i n) = n • D.root i := by
  simp [degreeWeight_apply]

/-- A positive degree is determined by its weight. -/
theorem degreeWeight_injective : Function.Injective D.degreeWeight :=
  Function.Injective.comp (g := Finsupp.linearCombination ℤ D.root) D.linearIndependent_root
    (Finsupp.mapRange_injective _ Nat.cast_zero Nat.cast_injective)

/-- If a character `χ` of the weight lattice has the value `q^(dᵢ⟨μ, hᵢ⟩)` at every simple root
`αᵢ`, then its value at `∑ᵢ νᵢ αᵢ` is `q^⟨μ, κ(ν)⟩`, where `κ(ν) = ∑ᵢ νᵢ dᵢ hᵢ`. -/
theorem addChar_degreeWeight_eq_zpow {G : Type*} [Group G] {q : G} {μ : X} (χ : AddChar X G)
    (h : ∀ i, χ (D.root i) = q ^ D.pairing μ (D.simpleTorus i)) (ν : ι →₀ ℕ) :
    χ (D.degreeWeight ν) = q ^ D.pairing μ (D.degreeTorus ν) := by
  induction ν using Finsupp.induction_linear with
  | zero => simp
  | add ν ν' hν hν' =>
    rw [map_add, AddChar.map_add_eq_mul, hν, hν', D.degreeTorus_add, map_add, zpow_add]
  | single i n =>
    rw [D.degreeWeight_single, D.degreeTorus_single, AddChar.map_nsmul_eq_pow, h, map_nsmul,
      nsmul_eq_mul, mul_comm, zpow_mul, zpow_natCast]

end CartanDatum

end TauCeti
