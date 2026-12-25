/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Action
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicAction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.AdelicVectors

/-!
# Adelic frames of a splitting moved by a rational isometry

Let `D` be an isotropic splitting of a framed hermitian space `V = (J, x)` over a CM field `E`
over a framed hermitian space `V₀`, along `p`, and `γ` an element of the unitary group of `J`
(a rational isometry of `V`). The adelic frame `x⁻¹ k` of the moved splitting `γ • D`
(`TauCeti.IsotropicSplitting.smul_def`) is the frame `x⁻¹ k` of `D` moved by the rational point
`x⁻¹ γ x` of `γ` (`TauCeti.FramedHermitianSpace.rationalEmbedding`).

## Main results

* `TauCeti.IsotropicSplitting.smul_kVec`: `(γ • D).kVec b = x⁻¹ γ x • D.kVec b`.
-/

public section

noncomputable section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.IsotropicSplitting

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p) (γ : unitaryGroupOf V.gram)

/-- The adelic frame `k` of the splitting moved by a rational isometry `γ` is the frame `k` moved
by the rational point of `γ`. -/
theorem smul_kVec (b : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    (γ • D).kVec b = V.rationalEmbedding γ • D.kVec b := by
  rw [kVec_apply, kVec_apply, adelicUnitaryGroup.smul_eq_mulVec,
    FramedHermitianSpace.coe_rationalEmbedding]
  simp only [infiniteSplitting_k, finiteSplitting_k, smul_k, mulVec_mulVec, Units.val_mul,
    Matrix.map_mul, ← coe_units_inv, ← Matrix.mul_assoc, Units.mul_inv_cancel_right,
    GeneralLinearGroup.val_map_apply]

end TauCeti.IsotropicSplitting
