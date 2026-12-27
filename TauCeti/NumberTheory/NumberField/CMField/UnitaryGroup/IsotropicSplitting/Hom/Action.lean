/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.Action
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.Hom.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose

/-!
# Splittings of spaces of maps moved by a rational isometry

Let `D` be an isotropic splitting of a framed hermitian space `V` over a CM field `E` over a
framed hermitian space `V₀`, along `p`, and `T` a framed hermitian space. Moving `D` by a rational
isometry `γ` of `V` moves the induced splitting of `Hom(V, T)`
(`TauCeti.IsotropicSplitting.homSource`) by the rational isometry `x ↦ x γ⁻¹` of `Hom(V, T)`, and
its adelic frame `k` by the corresponding adelic isometry.

## Main results

* `TauCeti.IsotropicSplitting.homSource_smul`: the splitting of `Hom(V, T)` induced by `γ • D` is
  the induced splitting moved by `x ↦ x γ⁻¹`.
* `TauCeti.IsotropicSplitting.smul_homSource_kVec`: the adelic frame `k` of the splitting of
  `Hom(V, T)` induced by `γ • D`.
-/

public section

noncomputable section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.IsotropicSplitting

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ n' p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n'] [DecidableEq n'] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s' : n' → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)
  (T : FramedHermitianSpace E s') (γ : unitaryGroupOf V.gram)

/-- The splitting of `Hom(V, T)` induced by the splitting moved by a rational isometry `γ` of `V`
is the induced splitting moved by the rational isometry `x ↦ x γ⁻¹` of `Hom(V, T)`, that is
`1 ⊗ (γ⁻¹)ᵀ`. -/
theorem homSource_smul : (γ • D).homSource T = V.homIsometry T (γ, 1) • D.homSource T := by
  refine IsotropicSplitting.ext ?_ ?_ ?_ <;>
    simp [GeneralLinearGroup.coe_kroneckerHom, GeneralLinearGroup.coe_inverseTranspose,
      transpose_mul, ← mul_kronecker_mul]

/-- The splitting of `Hom(V, T)` induced by the splitting moved by a rational isometry `γ` of `V`
has its adelic frame `k` moved by `x ↦ x γ⁻¹`. -/
theorem smul_homSource_kVec (b : (n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) :
    ((γ • D).homSource T).kVec b =
      adelicUnitaryGroup.onHom E s s' (V.rationalEmbedding γ, 1) • (D.homSource T).kVec b := by
  rw [homSource_smul, smul_kVec, FramedHermitianSpace.rationalEmbedding_homIsometry, map_one]

end TauCeti.IsotropicSplitting
