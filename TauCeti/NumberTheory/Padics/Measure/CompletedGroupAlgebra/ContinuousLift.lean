/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.ProperSpace
public import TauCeti.NumberTheory.Padics.Measure.CompletedGroupAlgebra.Basic
public import TauCeti.NumberTheory.Padics.Measure.ExtendCoefficients.Algebra
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.ContinuousLift

/-!
# Continuous lifts of characters to `ℤ_p[[Γ]]` are integrals

Let `Γ` be a profinite group and `K` a complete ultrametric normed commutative ring. An integral
measure `ν ∈ D(Γ, ℤ_p)` can be integrated against a continuous function `f : Γ → K` after
extending its coefficients along a bounded continuous ring homomorphism `j : ℤ_p → K`
(`AbstractMeasure.extendCoefficients`). Through the identification
`AbstractMeasure.completedGroupAlgebraEquiv : D(Γ, ℤ_p) ≃ₐ[ℤ_p] ℤ_p[[Γ]]`, this integral is a
continuous function on the completed group algebra with its inverse-limit topology
(`AbstractMeasure.continuous_extendCoefficients_completedGroupAlgebraEquiv_symm_apply`).

When `K` is a `ℤ_p`-algebra with continuous scalar action and `χ : Γ → K` is a continuous
character, integration against `χ` is therefore a continuous `ℤ_p`-algebra homomorphism
`ℤ_p[[Γ]] → K` sending each group element `[γ]` to `χ γ`. By the universal property of the
completed group algebra it is the continuous lift of `χ`
(`TauCeti.completedGroupAlgebra.continuousLiftOfCompleteSpace`):

```text
∫ χ dν = (continuous lift of χ)(ν)
```

(`ContinuousMonoidHom.extendedCharacterRingHom_eq_continuousLiftOfCompleteSpace`). This is how
the values of an integral measure at characters, for instance the values of a `p`-adic
`L`-function at weights, are read off from its element of the completed group algebra.

## Main results

* `ContinuousMonoidHom.extendedCharacterRingHom_eq_continuousLiftOfCompleteSpace`: the integral of
  a continuous character is its continuous lift to `ℤ_p[[Γ]]`.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*, §3.6 and
  Remark 3.47.
* L. Ribes and P. Zalesskii, *Profinite Groups*, Section 5.3.
-/

public noncomputable section

open ContinuousMap TauCeti TauCeti.completedGroupAlgebra
open scoped AbstractMeasure

variable {p : ℕ} [Fact p.Prime] {Γ K : Type*} [Group Γ] [TopologicalSpace Γ]
  [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ]
  [NormedCommRing K] [CompleteSpace K] [IsUltrametricDist K] {B : ℝ}

namespace ContinuousMonoidHom

open AbstractMeasure

variable [Algebra ℤ_[p] K] [ContinuousSMul ℤ_[p] K]

/-- **The integral of a character is its continuous lift.** For a continuous character
`χ : Γ → K` of a profinite group with values in a complete ultrametric normed commutative
`ℤ_p`-algebra, integrating `χ` against the coefficient extension of an integral measure `ν` is the
value at the element of `ν` in `ℤ_p[[Γ]]` of the unique continuous `ℤ_p`-algebra homomorphism
`ℤ_p[[Γ]] → K` sending `[γ]` to `χ γ`. -/
theorem extendedCharacterRingHom_eq_continuousLiftOfCompleteSpace (χ : Γ →ₜ* K)
    (hj : ∀ a, ‖algebraMap ℤ_[p] K a‖ ≤ B) (ν : D(Γ, ℤ_[p])) :
    χ.extendedCharacterRingHom (algebraMap ℤ_[p] K) hj ν =
      continuousLiftOfCompleteSpace (R := ℤ_[p]) (χ : Γ →* K) χ.continuous
        (completedGroupAlgebraEquiv ν) := by
  -- Integration against `χ`, read on `ℤ_p[[Γ]]`, is a continuous algebra homomorphism extending
  -- `χ`, hence the continuous lift.
  let φ : completedGroupAlgebra ℤ_[p] Γ →ₐ[ℤ_[p]] K :=
    { (χ.extendedCharacterRingHom (algebraMap ℤ_[p] K) hj).comp
        (completedGroupAlgebraEquiv (Γ := Γ) (p := p)).symm.toRingEquiv.toRingHom with
      commutes' := fun a ↦ by
        simp [Algebra.algebraMap_eq_smul_one] }
  have hφ : Continuous φ :=
    (continuous_extendCoefficients_completedGroupAlgebraEquiv_symm_apply hj
      (continuous_algebraMap ℤ_[p] K) χ.toContinuousMap).congr fun x ↦
        (χ.extendedCharacterRingHom_apply _ hj _).symm
  rw [← eq_continuousLiftOfCompleteSpace (χ : Γ →* K) χ.continuous hφ fun γ ↦ by simp [φ]]
  simp [φ]

end ContinuousMonoidHom
