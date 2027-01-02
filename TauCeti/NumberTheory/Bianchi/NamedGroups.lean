/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Bianchi.Index
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Four.GaussianField
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Three.EisensteinField

/-!
# Named Bianchi groups and congruence subgroups

This file names the full Bianchi groups `PSL(2, ℤ[i])` and `PSL(2, ℤ[ω])` attached to the Gaussian
field `GaussianField = ℚ(i)` and the Eisenstein field `EisensteinField = ℚ(ω)`, together with their
principal congruence subgroups `Γ(2 + i)` and `Γ(3 + ω)`. Each group is built from a fixed but
unspecified complex embedding of the corresponding field, chosen noncomputably from the number-field
embedding instance.

The index theorems `relIndex_gammaGaussian_bianchiGaussian` and
`relIndex_gammaEisenstein_bianchiEisenstein` specialize
`relIndex_bianchiGamma_span_two_add_bianchi` and `relIndex_bianchiGamma_span_three_add_bianchi`
to the named roots `gaussianI` and `eisensteinOmega`. The indices `60 = |PSL(2, 𝔽₅)|` and
`168 = |PSL(2, 𝔽₇)|` convert covolumes of the Bianchi groups into covolumes of these principal
congruence subgroups.
-/

public section

open TauCeti
open scoped NumberField MatrixGroups

namespace TauCeti

/-! ### The Gaussian group -/

/-- The chosen complex embedding of `GaussianField`. -/
noncomputable def gaussianEmbedding : GaussianField →+* ℂ := by
  classical
  exact Classical.choice (inferInstance : Nonempty (GaussianField →+* ℂ))

/-- The Gaussian Bianchi group `PSL(2, ℤ[i])`. -/
noncomputable def bianchiGaussian : Subgroup PSL(2, ℂ) :=
  bianchi GaussianField gaussianEmbedding

/-- The defining formula of `bianchiGaussian`. -/
@[simp]
theorem bianchiGaussian_def : bianchiGaussian = bianchi GaussianField gaussianEmbedding := (rfl)

/-- The principal congruence subgroup `Γ(2 + i)` of `PSL(2, ℤ[i])`. -/
noncomputable def gammaGaussian : Subgroup PSL(2, ℂ) :=
  bianchiGamma GaussianField gaussianEmbedding (Ideal.span {2 + gaussianI})

/-- The defining formula of `gammaGaussian`. -/
@[simp]
theorem gammaGaussian_def :
    gammaGaussian = bianchiGamma GaussianField gaussianEmbedding (Ideal.span {2 + gaussianI}) :=
  (rfl)

/-- **The index of `Γ(2 + i)` in `PSL(2, ℤ[i])` is `60`.** -/
theorem relIndex_gammaGaussian_bianchiGaussian :
    gammaGaussian.relIndex bianchiGaussian = 60 := by
  have hζ : IsPrimitiveRoot (gaussianI : GaussianField) 4 :=
    isPrimitiveRoot_gaussianI.map_of_injective NumberField.RingOfIntegers.coe_injective
  have h := relIndex_bianchiGamma_span_two_add_bianchi (K := GaussianField)
    (ζ := (gaussianI : GaussianField)) hζ gaussianEmbedding
  simpa only [gammaGaussian_def, bianchiGaussian_def, IsPrimitiveRoot.toInteger_coe] using h

/-! ### The Eisenstein group -/

/-- The chosen complex embedding of `EisensteinField`. -/
noncomputable def eisensteinEmbedding : EisensteinField →+* ℂ := by
  classical
  exact Classical.choice (inferInstance : Nonempty (EisensteinField →+* ℂ))

/-- The Eisenstein Bianchi group `PSL(2, ℤ[ω])`. -/
noncomputable def bianchiEisenstein : Subgroup PSL(2, ℂ) :=
  bianchi EisensteinField eisensteinEmbedding

/-- The defining formula of `bianchiEisenstein`. -/
@[simp]
theorem bianchiEisenstein_def :
    bianchiEisenstein = bianchi EisensteinField eisensteinEmbedding := (rfl)

/-- The principal congruence subgroup `Γ(3 + ω)` of `PSL(2, ℤ[ω])`. -/
noncomputable def gammaEisenstein : Subgroup PSL(2, ℂ) :=
  bianchiGamma EisensteinField eisensteinEmbedding (Ideal.span {3 + eisensteinOmega})

/-- The defining formula of `gammaEisenstein`. -/
@[simp]
theorem gammaEisenstein_def :
    gammaEisenstein =
      bianchiGamma EisensteinField eisensteinEmbedding (Ideal.span {3 + eisensteinOmega}) :=
  (rfl)

/-- **The index of `Γ(3 + ω)` in `PSL(2, ℤ[ω])` is `168`.** -/
theorem relIndex_gammaEisenstein_bianchiEisenstein :
    gammaEisenstein.relIndex bianchiEisenstein = 168 := by
  have hζ : IsPrimitiveRoot (eisensteinOmega : EisensteinField) 3 :=
    isPrimitiveRoot_eisensteinOmega.map_of_injective NumberField.RingOfIntegers.coe_injective
  have h := relIndex_bianchiGamma_span_three_add_bianchi (K := EisensteinField)
    (ζ := (eisensteinOmega : EisensteinField)) hζ eisensteinEmbedding
  simpa only [gammaEisenstein_def, bianchiEisenstein_def, IsPrimitiveRoot.toInteger_coe] using h

end TauCeti
