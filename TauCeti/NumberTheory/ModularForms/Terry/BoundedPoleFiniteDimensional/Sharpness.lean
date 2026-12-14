/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.BoundedPoleFiniteDimensional.FiniteDimensionality

/-!
# Sharpness of the negative-weight vanishing range

The inverse discriminant gives an actual nonzero member at weight `-12` and pole cutoff one for
the trivial one-dimensional representation.  Thus vanishing depends on the cleared weight being
negative; negative original weight alone is not enough.
-/

public noncomputable section

open UpperHalfPlane
open scoped Manifold MatrixGroups ModularForm

namespace TauCeti.BoundedPoleFiniteDimensional

/-- The inverse discriminant as an actual bounded-pole vector-valued form. -/
def invDiscriminantCarrier :
    boundedPoleSubmodule (Module.finBasis ℂ ℂ) (1 : Representation ℂ) (-12) 1 := by
  refine ⟨ModularForm.discriminant⁻¹, ?_⟩
  rw [mem_boundedPoleSubmodule]
  refine ⟨⟨TauCeti.isWeakForm_inv_discriminant.mdifferentiable,
    IsWeakForm.isCovariant_trivial TauCeti.isWeakForm_inv_discriminant⟩, ?_⟩
  intro i δ
  rw [scalarAtCusp]
  have hcoord : coordinate (Module.finBasis ℂ ℂ) i ModularForm.discriminant⁻¹ =
      ((Module.finBasis ℂ ℂ).repr 1 i) • ModularForm.discriminant⁻¹ := by
    funext τ
    simp only [coordinate, Pi.inv_apply, Pi.smul_apply, smul_eq_mul]
    rw [show (ModularForm.discriminant τ)⁻¹ =
      (ModularForm.discriminant τ)⁻¹ • (1 : ℂ) by simp, map_smul,
      Finsupp.smul_apply, smul_eq_mul, mul_comm]
    simp
  rw [hcoord, ModularForm.SL_smul_slash,
    TauCeti.isWeakForm_inv_discriminant.slash_eq δ (Subgroup.mem_top δ)]
  rw [cuspWidth_one]
  simpa using hasPoleBound_inv_discriminant.const_smul ((Module.finBasis ℂ ℂ).repr 1 i)

/-- The inverse-discriminant carrier is nonzero. -/
theorem invDiscriminantCarrier_ne_zero : invDiscriminantCarrier ≠ 0 := by
  intro hzero
  have hI := congrFun (congrArg Subtype.val hzero) UpperHalfPlane.I
  change (ModularForm.discriminant UpperHalfPlane.I)⁻¹ = 0 at hI
  exact inv_ne_zero (ModularForm.discriminant_ne_zero UpperHalfPlane.I) hI

/-- At weight `-12` and cutoff one, the bounded-pole carrier for the trivial representation is
nontrivial, even though the original weight is negative. -/
theorem nontrivial_boundedPoleSubmodule_neg_twelve_cutoff_one :
    Nontrivial
      (boundedPoleSubmodule (Module.finBasis ℂ ℂ) (1 : Representation ℂ) (-12) 1) :=
  ⟨⟨invDiscriminantCarrier, 0, invDiscriminantCarrier_ne_zero⟩⟩

end TauCeti.BoundedPoleFiniteDimensional
