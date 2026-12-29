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
import Mathlib.Topology.UniformSpace.UniformApproximation
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Continuous lifts of characters to `ℤ_p[[Γ]]` are integrals

Let `Γ` be a profinite group and `K` a complete ultrametric normed commutative ring. An integral
measure `ν ∈ D(Γ, ℤ_p)` can be integrated against a continuous function `f : Γ → K` after
extending its coefficients along a bounded continuous ring homomorphism `j : ℤ_p → K`
(`AbstractMeasure.extendCoefficients`). Through the identification
`AbstractMeasure.completedGroupAlgebraEquiv : D(Γ, ℤ_p) ≃ₐ[ℤ_p] ℤ_p[[Γ]]`, this integral is a
continuous function on the completed group algebra with its inverse-limit topology
(`AbstractMeasure.continuous_extendCoefficients_completedGroupAlgebraEquiv_symm_apply`). On a
function factoring through a finite quotient `Γ ⧸ U` it is a finite combination of the
coordinates of the image of `ν` in `ℤ_p[Γ ⧸ U]`, and integral measures integrate every continuous
function with the same bound, so these continuous functions converge uniformly.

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

* `AbstractMeasure.continuous_extendCoefficients_completedGroupAlgebraEquiv_symm_apply`: the
  integral of a fixed continuous `K`-valued function is continuous on `ℤ_p[[Γ]]`.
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

namespace AbstractMeasure

/-- Integrating a function that factors through `Γ ⧸ U` as `g` against the coefficient extension
of a measure `μ` along `j` is the finite sum of the values of `g` against the images under `j` of
the coefficients of the projection of `toCompletedGroupAlgebra μ` at level `U`, which are the
measures of the cosets of `U`. -/
theorem extendCoefficients_apply_eq_sum_coeff_proj_toCompletedGroupAlgebra {O : Type*} [CommRing O]
    [TopologicalSpace O] [IsTopologicalRing O] (j : O →+* K) (hj : ∀ a, ‖j a‖ ≤ B) (μ : D(Γ, O))
    {U : OpenNormalSubgroup Γ} [Fintype (Γ ⧸ U.toSubgroup)] {F : C(Γ, K)}
    {g : Γ ⧸ U.toSubgroup → K} (hF : g ∘ (↑) = ⇑F) :
    extendCoefficients j hj μ F =
      ∑ a, g a * j ((proj O Γ U (toCompletedGroupAlgebra μ)).coeff a) := by
  have hF' : F = (equivFnOfDiscrete.symm g).comp
      (QuotientTopGroup.mk U.toSubgroup).toContinuousMap := by
    ext y
    simp [← hF]
  rw [hF', extendCoefficients_apply_comp_eq_sum, proj_toCompletedGroupAlgebra,
    ContinuousMonoidHom.finiteProjectionAlgHom_apply, MonoidAlgebra.coeff_ofCoeff]

/-- **Integration is continuous on the completed group algebra.** For a bounded continuous ring
homomorphism `j : ℤ_p → K` into a complete ultrametric normed commutative ring and a continuous
function `f : Γ → K` on a profinite group, the integral of `f` against the coefficient extension
of the measure of `x ∈ ℤ_p[[Γ]]` depends continuously on `x`. -/
theorem continuous_extendCoefficients_completedGroupAlgebraEquiv_symm_apply {j : ℤ_[p] →+* K}
    (hj : ∀ a, ‖j a‖ ≤ B) (hjc : Continuous j) (f : C(Γ, K)) :
    Continuous fun x : completedGroupAlgebra ℤ_[p] Γ ↦
      extendCoefficients j hj (completedGroupAlgebraEquiv.symm x) f := by
  -- On functions factoring through a finite quotient, the integral is a finite combination of
  -- the continuous coordinates of `x`.
  have hcyl : ∀ F ∈ {F : C(Γ, K) |
      ∃ (U : OpenNormalSubgroup Γ) (g : Γ ⧸ U.toSubgroup → K), g ∘ (↑) = F},
      Continuous fun x : completedGroupAlgebra ℤ_[p] Γ ↦
        extendCoefficients j hj (completedGroupAlgebraEquiv.symm x) F := by
    rintro F ⟨U, g, hF⟩
    let _ := Fintype.ofFinite (Γ ⧸ U.toSubgroup)
    simp_rw [extendCoefficients_apply_eq_sum_coeff_proj_toCompletedGroupAlgebra j hj _ hF,
      toCompletedGroupAlgebra_completedGroupAlgebraEquiv_symm]
    exact continuous_finsetSum _ fun a _ ↦
      continuous_const.mul (hjc.comp (continuous_coeff_proj ℤ_[p] Γ U a))
  -- Every extended integral is bounded by `B` times the sup norm, so the density of such
  -- functions gives uniform approximation by continuous functions.
  refine continuous_of_uniform_approx_of_continuous fun u hu ↦ ?_
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.mp hu
  have hB : 0 < |B| + 1 := by positivity
  obtain ⟨F, hF, hfF⟩ :=
    (dense_setOf_comp_quotientMk K).exists_dist_lt f (div_pos hε hB)
  refine ⟨_, hcyl F hF, fun x ↦ hεu ?_⟩
  rw [dist_eq_norm, ← map_sub]
  refine (norm_extendCoefficients_apply_le _ j hj _).trans_lt ?_
  rw [← dist_eq_norm]
  calc B * dist f F ≤ |B| * dist f F := mul_le_mul_of_nonneg_right (le_abs_self B) dist_nonneg
    _ ≤ |B| * (ε / (|B| + 1)) := mul_le_mul_of_nonneg_left hfF.le (abs_nonneg B)
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ hB]
      nlinarith

end AbstractMeasure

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
