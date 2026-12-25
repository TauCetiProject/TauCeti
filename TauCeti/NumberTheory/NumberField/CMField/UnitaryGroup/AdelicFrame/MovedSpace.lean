/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicAction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors

/-!
# Frame coordinates and rational vectors of a moved space

Let `V = (J, x)` be a hermitian space over a CM field `E` with an adelic frame of signs `s`
(`TauCeti.FramedHermitianSpace`) and `g ∈ G(s)`. The moved space `V · g = (J, x g)` has frame
`x g`, so the adelic vector with frame coordinates `w` in `V · g` is `(x g)⁻¹ w = g⁻¹ (x⁻¹ w)`,
for the action of `G(s)` on `𝔸^ι = E_∞^ι × 𝔸_f^ι` (`TauCeti.adelicUnitaryGroup.smul_def`).
In particular the rational vectors of `V · g` are `g⁻¹ • Λ_V`.
A rational point `x⁻¹ γ x` of `V` acts in frame coordinates by the matrix `γ`.

## Main results

* `TauCeti.FramedHermitianSpace.frameCoords_smul_symm_apply`: the coordinates of the moved space
  `V · g` are `g⁻¹ x⁻¹`.
* `TauCeti.FramedHermitianSpace.rationalVectors_smul`: the rational vectors of `V · g` are
  `g⁻¹ (x⁻¹ y)`.
* `TauCeti.FramedHermitianSpace.mapsTo_inv_smul_rationalVectors_smul`: so `g⁻¹` carries `Λ_V` into
  `Λ_{V · g}`.
* `TauCeti.FramedHermitianSpace.rationalEmbedding_smul_frameCoords_symm`: the rational point
  `x⁻¹ γ x` maps `x⁻¹ a` to `x⁻¹ (γ a)`.

## Provenance

Adapted from `New.Space.rho_omega` in `src/Lib/Weil/DualPair/ShortIsotropicVectors.lean` of the
community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, revision `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean), whose frame-coordinate step it isolates.
-/

public section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- The coordinates of the moved space `V · g = (J, x g)` are `g⁻¹ x⁻¹`. As a `simp` lemma it
fires before the matrix expansion `frameCoords_symm_apply`. -/
@[simp high]
theorem frameCoords_smul_symm_apply (g : (adelicUnitaryGroup E s)ᵐᵒᵖ) (w : ι → 𝔸[E]) :
    (g • V).frameCoords.symm w = g.unop⁻¹ • V.frameCoords.symm w := by
  rw [frameCoords_symm_apply, frameCoords_symm_apply, adelicUnitaryGroup.smul_def, frame_smul]
  simp [Subgroup.smul_def, Units.smul_def, mulVec_mulVec, _root_.mul_inv_rev]

/-- The rational vectors of the moved space `V · g` are those of `V` moved by `g⁻¹`:
`(x g)⁻¹ y = g⁻¹ (x⁻¹ y)`. -/
@[simp]
theorem rationalVectors_smul (g : (adelicUnitaryGroup E s)ᵐᵒᵖ) (y : ι → E) :
    (g • V).rationalVectors y = g.unop⁻¹ • V.rationalVectors y := by
  rw [rationalVectors_eq_frameCoords_symm, rationalVectors_eq_frameCoords_symm,
    frameCoords_smul_symm_apply]

/-- `g⁻¹` carries the rational vectors of `V` into those of the moved space `V · g`. -/
theorem mapsTo_inv_smul_rationalVectors_smul (g : adelicUnitaryGroup E s) :
    Set.MapsTo (g⁻¹ • ·)
      (V.rationalVectors.range : Set ((ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])))
      (MulOpposite.op g • V).rationalVectors.range := by
  rintro _ ⟨y, rfl⟩
  exact ⟨y, by rw [rationalVectors_smul, MulOpposite.unop_op]⟩

/-- In frame coordinates the rational point `x⁻¹ γ x` acts by the matrix `γ`:
`(x⁻¹ γ x) (x⁻¹ a) = x⁻¹ (γ a)`. -/
theorem rationalEmbedding_smul_frameCoords_symm (γ : unitaryGroupOf V.gram) (a : ι → 𝔸[E]) :
    V.rationalEmbedding γ • V.frameCoords.symm a =
      V.frameCoords.symm (γ.val.val.map (algebraMap E 𝔸[E]) *ᵥ a) := by
  have h₁ : (fun i ↦ ((γ.val.val.map (algebraMap E 𝔸[E]) *ᵥ a) i).1) =
      γ.val.val.map (algebraMap E (InfiniteAdeleRing E)) *ᵥ fun i ↦ (a i).1 := by
    ext1 i
    simp [mulVec, dotProduct]
  have h₂ : (fun i ↦ ((γ.val.val.map (algebraMap E 𝔸[E]) *ᵥ a) i).2) =
      γ.val.val.map (algebraMap E 𝔸ᶠ[E]) *ᵥ fun i ↦ (a i).2 := by
    ext1 i
    simp [mulVec, dotProduct]
  rw [adelicUnitaryGroup.smul_eq_mulVec, frameCoords_symm_apply, frameCoords_symm_apply, h₁, h₂]
  simp [mulVec_mulVec, Matrix.mul_assoc]

end TauCeti.FramedHermitianSpace
