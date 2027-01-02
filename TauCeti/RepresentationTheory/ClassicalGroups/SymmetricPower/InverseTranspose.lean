/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Adjugate

/-!
# Inverse transpose on symmetric powers of the standard representation of `GL₂`

Over a commutative ring, the inverse transpose in size two is an inner automorphism up to the
determinant:
`(g⁻¹)ᵀ = det(g)⁻¹ · S⁻¹ g S` for the image `S = !![0, -1; 1, 0]` of `ModularGroup.S`, because
`S adj(g)ᵀ = g S` (`Matrix.GeneralLinearGroup.mapGL_S_mul_adjugateTranspose`). On the `d`th
symmetric power of the standard representation the scalar acts by its `d`th power, so `Symᵈ(S)`
intertwines `Symᵈ((g⁻¹)ᵀ)` with `det(g)^{-d} · Symᵈ(g)`.

## Main results

* `TauCeti.symPowerRep_mapGL_S_inverseTranspose`: on `Symᵈ(K²)`,
  `S (g⁻¹)ᵀ = det(g)^{-d} g S`.
-/

public section

open Matrix
open scoped TensorProduct

namespace TauCeti

variable {k : Type*} [CommRing k]

/-- **Inverse transpose on `Symᵈ(k²)` is conjugation by `S`, up to the determinant**: for
`S = !![0, -1; 1, 0]`, the image of `ModularGroup.S`, `Symᵈ(S) Symᵈ((g⁻¹)ᵀ) = det(g)^{-d} Symᵈ(g)
Symᵈ(S)`. -/
theorem symPowerRep_mapGL_S_inverseTranspose (d : ℕ) (g : GL (Fin 2) k)
    (x : Sym[k]^d(Fin 2 → k)) :
    symPowerRep k 2 d (SpecialLinearGroup.mapGL k ModularGroup.S)
        (symPowerRep k 2 d (GeneralLinearGroup.inverseTranspose g) x) =
      (((GeneralLinearGroup.det g)⁻¹ : kˣ) : k) ^ d •
        symPowerRep k 2 d g (symPowerRep k 2 d (SpecialLinearGroup.mapGL k ModularGroup.S) x) := by
  have h : SpecialLinearGroup.mapGL k ModularGroup.S * GeneralLinearGroup.inverseTranspose g =
      GeneralLinearGroup.scalar (Fin 2) (GeneralLinearGroup.det g)⁻¹ *
        (g * SpecialLinearGroup.mapGL k ModularGroup.S) := by
    rw [← GeneralLinearGroup.mapGL_S_mul_adjugateTranspose,
      GeneralLinearGroup.adjugateTranspose_eq_scalar_mul_inverseTranspose]
    simp [← mul_assoc, ← GeneralLinearGroup.scalar_commute _ (SpecialLinearGroup.mapGL k _)]
  have := congrArg (fun γ ↦ symPowerRep k 2 d γ x) h
  simpa only [map_mul, mul_apply_eq_comp, symPowerRep_scalar] using this

end TauCeti
