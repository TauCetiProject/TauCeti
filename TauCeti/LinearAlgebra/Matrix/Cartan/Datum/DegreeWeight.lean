/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Basic
import TauCeti.Data.Finsupp.Weight
import TauCeti.LinearAlgebra.Finsupp.LinearCombination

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
* `TauCeti.CartanDatum.linearCombination_root_mapRange_natCast`: the weight of `ν` as an integer
  linear combination of the simple roots.
* `TauCeti.CartanDatum.pairing_degreeWeight_simpleTorus`: `⟨∑ⱼ νⱼ αⱼ, dᵢ hᵢ⟩ = ⟨αᵢ, κ(ν)⟩`.
-/

public section

namespace TauCeti

namespace CartanDatum

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum ι X Y)

/-- The weight `∑ᵢ νᵢ αᵢ` of a positive degree `ν`. This is Mathlib's `Finsupp.weight` for the
family of simple roots. -/
noncomputable def degreeWeight : (ι →₀ ℕ) →+ X :=
  Finsupp.weight D.root

/-- `degreeWeight` as a linear combination of the simple roots with coefficients in `ℕ`. -/
theorem degreeWeight_def (ν : ι →₀ ℕ) :
    D.degreeWeight ν = Finsupp.linearCombination ℕ D.root ν :=
  Finsupp.weight_eq_linearCombination D.root ν

/-- `degreeWeight` sends `n εᵢ` to `n αᵢ`. -/
@[simp]
theorem degreeWeight_single (i : ι) (n : ℕ) :
    D.degreeWeight (Finsupp.single i n) = n • D.root i :=
  Finsupp.weight_single D.root i n

/-- The linear combination of the simple roots whose integer coefficients are the casts of the `νᵢ`
is `degreeWeight ν`. The quantized enveloping algebra is graded by `ι →₀ ℤ`, so its weights have
this form. -/
theorem linearCombination_root_mapRange_natCast (ν : ι →₀ ℕ) :
    Finsupp.linearCombination ℤ D.root
      (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) ν) = D.degreeWeight ν := by
  have h : Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) ν =
      ν.mapRange (algebraMap ℕ ℤ) (map_zero _) := by
    ext
    simp
  rw [h, Finsupp.linearCombination_mapRange_algebraMap, degreeWeight_def]

/-- A positive degree is determined by its weight. -/
theorem degreeWeight_injective : Function.Injective D.degreeWeight := fun ν ν' h =>
  D.linearIndependent_root.restrict_scalars' ℕ <| by
    rwa [degreeWeight_def, degreeWeight_def] at h

/-- The pairing with `∑ᵢ νᵢ αᵢ` as a sum over the simple roots. -/
theorem pairing_degreeWeight (ν : ι →₀ ℕ) (y : Y) :
    D.pairing (D.degreeWeight ν) y =
      Finsupp.linearCombination ℕ (fun i => D.pairing (D.root i) y) ν := by
  rw [degreeWeight_def]
  exact Finsupp.apply_linearCombination ℕ (D.pairing.flip y).toAddMonoidHom.toNatLinearMap D.root ν

/-- The pairing with `κ(ν) = ∑ᵢ νᵢ dᵢ hᵢ` as a sum over the simple coroots. -/
theorem pairing_degreeTorus (μ : X) (ν : ι →₀ ℕ) :
    D.pairing μ (D.degreeTorus ν) =
      Finsupp.linearCombination ℕ (fun i => D.pairing μ (D.simpleTorus i)) ν := by
  rw [degreeTorus_def]
  exact Finsupp.apply_linearCombination ℕ (D.pairing μ).toAddMonoidHom.toNatLinearMap
    D.simpleTorus ν

/-- `⟨Σ νⱼ αⱼ, dᵢ hᵢ⟩ = ⟨αᵢ, Σ νⱼ dⱼ hⱼ⟩`. -/
theorem pairing_degreeWeight_simpleTorus (ν : ι →₀ ℕ) (i : ι) :
    D.pairing (D.degreeWeight ν) (D.simpleTorus i) = D.pairing (D.root i) (D.degreeTorus ν) := by
  rw [pairing_degreeWeight, pairing_degreeTorus]
  simp only [D.pairing_root_simpleTorus_comm i]

end CartanDatum

end TauCeti
