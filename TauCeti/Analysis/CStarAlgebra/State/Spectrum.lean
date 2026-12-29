/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Positive
public import TauCeti.Analysis.CStarAlgebra.State.Space
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Unitization
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.Analysis.CStarAlgebra.Multiplier.Basic
import TauCeti.Analysis.Convex.KreinMilman
import TauCeti.Analysis.CStarAlgebra.State.Extension
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic

/-!
# Spectral and norm-attaining states and positive functionals

On a unital C⋆-algebra, every Gelfand character on `StarAlgebra.elemental ℂ a` is a state, and
extending it via `StarSubalgebra.exists_mem_stateSpace_forall_apply_coe_eq` gives for every
spectral value `z ∈ spectrum ℂ a` of a normal `a` a state sending `star a ^ m * a ^ n` to
`star z ^ m * z ^ n`
(`exists_positiveContinuousLinearMap_apply_star_pow_mul_pow_eq_of_mem_spectrum`), hence a state on
any `0 ≤ a` attaining `‖a‖ ^ n` (`exists_positiveContinuousLinearMap_apply_pow_eq_norm_pow`,
`exists_positiveContinuousLinearMap_apply_eq_norm`), a state on any self-adjoint `a` attaining
`|(ω a).re| = ‖a‖` (`exists_positiveContinuousLinearMap_abs_re_apply_eq_norm`), and a state on
any normal `a` with `‖ω a‖ = ‖a‖` (`exists_positiveContinuousLinearMap_norm_apply_eq_norm`).
Pulling back along `A → 𝓜(ℂ, A)` via
`TauCeti.pullbackFunctional_mem_stateSpace_of_norm_apply_eq_norm_of_ne_zero` yields a norm-one
positive functional on any nontrivial C⋆-algebra `A` with `ω a = ‖a‖` and `ω (a * a) = ‖a‖ ^ 2`
(`exists_positiveContinuousLinearMap_apply_mul_self_eq_norm_sq`).

Applying spectral attainment on normal elements to `star x * x` or `x * star x` for
`x = algebraMap ℂ B z - b` together with Cauchy–Schwarz removes the normality hypothesis on a
unital C⋆-algebra `B`: every spectral value `z ∈ spectrum ℂ b` of any `b : B` is attained by a
state in `stateSpace B` (`TauCeti.exists_mem_stateSpace_apply_eq_of_mem_spectrum`).

Passing to the minimal unitization `A⁺¹` and restricting norm-attaining states back to `A` via
`TauCeti.pullbackFunctional_mem_stateSpace_of_norm_apply_eq_norm_of_ne_zero` yields the
`stateSpace A` norm-attainment theorem for normal elements of possibly nonunital C⋆-algebras
(`TauCeti.exists_mem_stateSpace_norm_apply_eq_norm_of_isStarNormal_of_ne_zero` and
`TauCeti.exists_mem_stateSpace_norm_apply_eq_norm_of_isStarNormal`), while
`CStarAlgebra.exists_positiveContinuousLinearMap_apply_mul_self_eq_norm_sq` gives the nonnegative
and `star a * a` results directly:

* `TauCeti.exists_mem_stateSpace_norm_apply_eq_norm_of_isStarNormal_of_ne_zero` and
  `TauCeti.exists_mem_stateSpace_norm_apply_eq_norm_of_isStarNormal`: for normal `a` (assuming
  `a ≠ 0`, or `[Nontrivial A]`), a state attains `‖a‖` in modulus.
* `TauCeti.exists_mem_stateSpace_apply_eq_norm_of_nonneg` and
  `TauCeti.exists_mem_stateSpace_apply_eq_norm_of_nonneg_of_ne_zero`: for `0 ≤ a` (assuming
  `[Nontrivial A]`, or `a ≠ 0`), a state takes the value `‖a‖` at `a`.
* `TauCeti.exists_mem_stateSpace_apply_star_mul_self_eq_norm_sq` and
  `TauCeti.exists_mem_stateSpace_apply_star_mul_self_eq_norm_sq_of_ne_zero`: assuming
  `[Nontrivial A]` (or `a ≠ 0`), a state takes the value `‖a‖ ^ 2` at `star a * a`.
* `TauCeti.norm_eq_iSup_norm_apply_stateSpace_of_isStarNormal`: for normal `a` (without
  `[Nontrivial A]`), `‖a‖ = ⨆ φ : stateSpace A, ‖φ.1 a‖`.

Pure states attain the norm too. On a unital algebra, the real part of evaluation at `a ≥ 0` attains
its maximum `‖a‖` over the weak-* compact state space at an extreme point
(`IsCompact.exists_mem_extremePoints_isMaxOn`). For nonunital `A`, a pure state of the unitization
attaining `‖a‖` at `a` restricts to a pure state of `A`
(`TauCeti.pullbackFunctional_inr_mem_extremePoints_stateSpace`):

* `TauCeti.exists_mem_extremePoints_stateSpace_apply_eq_norm_of_nonneg` and
  `TauCeti.exists_mem_extremePoints_stateSpace_apply_eq_norm_of_nonneg_of_ne_zero`: for `0 ≤ a`
  (assuming `[Nontrivial A]`, or `a ≠ 0`), a pure state takes the value `‖a‖` at `a`.
* `TauCeti.exists_mem_extremePoints_stateSpace_apply_star_mul_self_eq_norm_sq` and
  `TauCeti.exists_mem_extremePoints_stateSpace_apply_star_mul_self_eq_norm_sq_of_ne_zero`:
  assuming `[Nontrivial A]` (or `a ≠ 0`), a pure state takes the value `‖a‖ ^ 2` at
  `star a * a`.

## References

* G. J. Murphy, *C⋆-Algebras and Operator Theory*, Academic Press, 1990, Theorem 3.3.6 and
  Section 3.4.
* J. Peterson, *Notes on von Neumann algebras* (2013), Proposition 4.1.4, p. 56.
-/

public section

open Set WeakDual
open scoped CStarAlgebra ComplexOrder MultiplierAlgebra NNReal ENNReal

namespace TauCeti.CStarAlgebra

section Unital

variable {M : Type*} [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]

/-- On a unital C⋆-algebra, every spectral value `z ∈ spectrum ℂ a` of a normal element `a` admits
a state `ω` satisfying `ω (star a ^ m * a ^ n) = star z ^ m * z ^ n` for all `m n : ℕ`. -/
theorem exists_positiveContinuousLinearMap_apply_star_pow_mul_pow_eq_of_mem_spectrum {a : M}
    [IsStarNormal a] {z : ℂ} (hz : z ∈ spectrum ℂ a) :
    ∃ ω : M →P[ℂ] ℂ, ω 1 = 1 ∧ ‖(ω : M →L[ℂ] ℂ)‖ = 1 ∧
      ∀ m n : ℕ, ω (star a ^ m * a ^ n) = star z ^ m * z ^ n := by
  have : Nontrivial M :=
    nontrivial_of_ne (1 : M) 0 fun h10 => hz ⟨⟨_, 0, by simp [h10], by simp [h10]⟩, rfl⟩
  set S := StarAlgebra.elemental ℂ a
  have : IsClosed (S : Set M) := StarAlgebra.elemental.isClosed ℂ a
  let x : S := ⟨a, StarAlgebra.elemental.self_mem ℂ a⟩
  obtain ⟨χ, hχa⟩ := WeakDual.CharacterSpace.mem_spectrum_iff_exists.1
    (StarSubalgebra.spectrum_eq (S := S) (a := x) ▸ spectrum.algebraMap_mem ℂ hz)
  have hχ_strong : WeakDual.toStrongDual (χ : WeakDual ℂ S) =
      (WeakDual.CharacterSpace.toAlgHom χ : S →ₙₐ[ℂ] ℂ).toStrongDual :=
    DFunLike.ext _ _ fun _ => by simp
  have hχ_state : (χ : WeakDual ℂ S) ∈ stateSpace S :=
    mem_stateSpace_iff_norm_eq_one_and_map_one.2
      ⟨hχ_strong ▸ AlgHom.norm_toStrongDual_toNonUnitalAlgHom _, by simp⟩
  obtain ⟨ψ, hψ, hψ_ext⟩ := S.exists_mem_stateSpace_forall_apply_coe_eq hχ_state
  refine ⟨.mk₀ (WeakDual.toStrongDual ψ) fun _ => map_nonneg_of_mem_stateSpace hψ,
    (PositiveContinuousLinearMap.mk₀_apply _ _ 1).trans <|
      (WeakDual.toStrongDual_apply ψ 1).trans (map_one_of_mem_stateSpace hψ),
    (congrArg norm (PositiveContinuousLinearMap.toContinuousLinearMap_mk₀ _ _)).trans
      (norm_toStrongDual_of_mem_stateSpace hψ), fun m n => ?_⟩
  have hx : (⟨star a ^ m * a ^ n, (star x ^ m * x ^ n).prop⟩ : S) = star x ^ m * x ^ n :=
    Subtype.ext (by simp [x])
  exact (PositiveContinuousLinearMap.mk₀_apply _ _ _).trans <|
    (WeakDual.toStrongDual_apply ψ _).trans <|
      (hψ_ext ⟨star a ^ m * a ^ n, (star x ^ m * x ^ n).prop⟩).trans <|
        (congrArg χ hx).trans (by simp [map_star, hχa])

variable [Nontrivial M]

/-- On a nontrivial unital C⋆-algebra, every nonnegative element `a` admits a state `ω` satisfying
`ω (a ^ n) = ‖a‖ ^ n` for every `n : ℕ`. -/
theorem exists_positiveContinuousLinearMap_apply_pow_eq_norm_pow {a : M} (ha : 0 ≤ a) :
    ∃ ω : M →P[ℂ] ℂ, ω 1 = 1 ∧ ‖(ω : M →L[ℂ] ℂ)‖ = 1 ∧
      ∀ n : ℕ, ω (a ^ n) = (‖a‖ : ℂ) ^ n := by
  have := ha.isSelfAdjoint.isStarNormal
  obtain ⟨ω, h1, hn, hp⟩ :=
    exists_positiveContinuousLinearMap_apply_star_pow_mul_pow_eq_of_mem_spectrum
      (_root_.CStarAlgebra.norm_mem_spectrum_of_nonneg a ha)
  exact ⟨ω, h1, hn, fun n => by simpa using hp 0 n⟩

/-- On a nontrivial unital C⋆-algebra, every nonnegative element `a` admits a state `ω` with
`ω a = ‖a‖`. -/
theorem exists_positiveContinuousLinearMap_apply_eq_norm {a : M} (ha : 0 ≤ a) :
    ∃ ω : M →P[ℂ] ℂ, ω 1 = 1 ∧ ‖(ω : M →L[ℂ] ℂ)‖ = 1 ∧ ω a = ‖a‖ :=
  let ⟨ω, h1, hn, hp⟩ := exists_positiveContinuousLinearMap_apply_pow_eq_norm_pow ha
  ⟨ω, h1, hn, by simpa using hp 1⟩

/-- On a nontrivial unital C⋆-algebra, every normal element `a` admits a state `ω` with
`‖ω a‖ = ‖a‖`: evaluate at a spectral value of maximal modulus. -/
theorem exists_positiveContinuousLinearMap_norm_apply_eq_norm (a : M) [IsStarNormal a] :
    ∃ ω : M →P[ℂ] ℂ, ω 1 = 1 ∧ ‖(ω : M →L[ℂ] ℂ)‖ = 1 ∧ ‖ω a‖ = ‖a‖ := by
  obtain ⟨z, hz, hza⟩ :=
    exists_eNorm_spectrum_eq_spectralRadius_of_nonempty (Complex.nonempty_spectrum a)
  rw [IsStarNormal.spectralRadius_eq_nnNorm, eNorm_eq_nnNorm, ENNReal.coe_inj] at hza
  obtain ⟨ω, h1, hn, hp⟩ :=
    exists_positiveContinuousLinearMap_apply_star_pow_mul_pow_eq_of_mem_spectrum hz
  refine ⟨ω, h1, hn, ?_⟩
  have hωa : ω a = z := by simpa using hp 0 1
  rw [hωa, ← coe_nnNorm, ← coe_nnNorm, hza]

/-- On a nontrivial unital C⋆-algebra, every self-adjoint element `a` admits a state `ω` with
`|(ω a).re| = ‖a‖`. -/
theorem exists_positiveContinuousLinearMap_abs_re_apply_eq_norm {a : M}
    (ha : IsSelfAdjoint a) :
    ∃ ω : M →P[ℂ] ℂ, ω 1 = 1 ∧ ‖(ω : M →L[ℂ] ℂ)‖ = 1 ∧ |(ω a).re| = ‖a‖ := by
  have : IsStarNormal a := ha.isStarNormal
  obtain ⟨ω, h1, hω_norm, hωa⟩ := exists_positiveContinuousLinearMap_norm_apply_eq_norm a
  refine ⟨ω, h1, hω_norm, ?_⟩
  have him : (ω a).im = 0 := by
    have hstar : star (ω a) = ω a := by rw [← map_star, ha.star_eq]
    have h := congrArg Complex.im hstar
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  rwa [← Complex.re_add_im (ω a), him, Complex.ofReal_zero, zero_mul, add_zero,
    Complex.norm_real, Real.norm_eq_abs] at hωa

end Unital

section NonUnital

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private theorem exists_positiveContinuousLinearMap_of_ne_zero {x : A} (hx : 0 ≤ x) (hx0 : x ≠ 0) :
    ∃ ω : A →P[ℂ] ℂ, ‖(ω : A →L[ℂ] ℂ)‖ = 1 ∧ ω x = ‖x‖ ∧ ω (x * x) = (‖x‖ : ℂ) ^ 2 := by
  let := _root_.CStarAlgebra.spectralOrder 𝓜(ℂ, A)
  have := _root_.CStarAlgebra.spectralOrderedRing 𝓜(ℂ, A)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have : Nontrivial 𝓜(ℂ, A) := ⟨(x : 𝓜(ℂ, A)), 0, fun h0 => hx_pos.ne' <| by
    rw [← DoubleCentralizer.norm_coe (𝕜 := ℂ), h0, norm_zero]⟩
  obtain ⟨ω₀, -, hω₀_norm, hω₀⟩ := exists_positiveContinuousLinearMap_apply_pow_eq_norm_pow
    (map_nonneg (DoubleCentralizer.coeHom (𝕜 := ℂ) : A →⋆ₙₐ[ℂ] 𝓜(ℂ, A)) hx)
  let ω : A →P[ℂ] ℂ :=
    ω₀.comp (.ofClass (DoubleCentralizer.coeHom (𝕜 := ℂ) : A →⋆ₙₐ[ℂ] 𝓜(ℂ, A)))
  have h1 : ω x = ‖x‖ := by simpa [ω, DoubleCentralizer.norm_coe] using hω₀ 1
  have h2 : ω (x * x) = (‖x‖ : ℂ) ^ 2 := by
    simpa [ω, sq, ← DoubleCentralizer.coe_mul, DoubleCentralizer.norm_coe] using hω₀ 2
  have hω_mem := pullbackFunctional_mem_stateSpace_of_norm_apply_eq_norm_of_ne_zero
    (DoubleCentralizer.coeHom (𝕜 := ℂ) : A →⋆ₙₐ[ℂ] 𝓜(ℂ, A))
    (ω₀.toWeakDual_mem_stateSpace_iff.2 hω₀_norm) hx0
    (by simpa [ω] using congrArg norm h1)
  exact ⟨ω, ω.toWeakDual_mem_stateSpace_iff.1
    (by simpa only [pullbackFunctional_toWeakDual, ω] using hω_mem), h1, h2⟩

/-- On a nontrivial C⋆-algebra, every nonnegative element `a` admits a positive continuous linear
functional `ω` of norm `1` satisfying `ω a = ‖a‖` and `ω (a * a) = ‖a‖ ^ 2`. -/
theorem exists_positiveContinuousLinearMap_apply_mul_self_eq_norm_sq [Nontrivial A]
    {a : A} (ha : 0 ≤ a) :
    ∃ ω : A →P[ℂ] ℂ, ‖(ω : A →L[ℂ] ℂ)‖ = 1 ∧ ω a = ‖a‖ ∧ ω (a * a) = (‖a‖ : ℂ) ^ 2 := by
  rcases ne_or_eq a 0 with ha0 | rfl
  · exact exists_positiveContinuousLinearMap_of_ne_zero ha ha0
  · obtain ⟨b, hb⟩ := exists_ne (0 : A)
    obtain ⟨ω, hnorm, -, -⟩ := exists_positiveContinuousLinearMap_of_ne_zero
      (star_mul_self_nonneg b) (star_mul_self_eq_zero.not.2 hb)
    exact ⟨ω, hnorm, by simp, by simp⟩

end NonUnital

end TauCeti.CStarAlgebra

namespace TauCeti

section UnitalStateSpace

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

private theorem exists_mem_stateSpace_apply_eq_of_isStarNormal_of_mem_spectrum (b : B)
    [IsStarNormal b] {z : ℂ} (hz : z ∈ spectrum ℂ b) : ∃ φ ∈ stateSpace B, φ b = z := by
  obtain ⟨ω, -, hnorm, hp⟩ :=
    CStarAlgebra.exists_positiveContinuousLinearMap_apply_star_pow_mul_pow_eq_of_mem_spectrum hz
  exact ⟨StrongDual.toWeakDual (ω : B →L[ℂ] ℂ), ω.toWeakDual_mem_stateSpace_iff.2 hnorm,
    by simpa using hp 0 1⟩

private theorem exists_mem_stateSpace_apply_eq_zero_of_not_isUnit_star_mul_self {y : B}
    (hy : ¬ IsUnit (star y * y)) : ∃ φ ∈ stateSpace B, φ y = 0 := by
  have : IsStarNormal (star y * y) := (star_mul_self_nonneg y).isSelfAdjoint.isStarNormal
  have h0 : (0 : ℂ) ∈ spectrum ℂ (star y * y) := by rw [spectrum.mem_iff]; simpa using hy
  obtain ⟨φ, hφ, hφ0⟩ :=
    exists_mem_stateSpace_apply_eq_of_isStarNormal_of_mem_spectrum (star y * y) h0
  have hle : ‖φ y‖ ^ 2 ≤ 0 := by simpa [hφ0] using norm_apply_sq_le_of_mem_stateSpace hφ y
  exact ⟨φ, hφ, norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hle (sq_nonneg _)))⟩

/-- **Spectral attainment by states.** For every element `b` of a unital C⋆-algebra `B`, every
spectral value `z ∈ spectrum ℂ b` is attained by some state `φ ∈ stateSpace B`. -/
theorem exists_mem_stateSpace_apply_eq_of_mem_spectrum (b : B) {z : ℂ}
    (hz : z ∈ spectrum ℂ b) : ∃ φ ∈ stateSpace B, φ b = z := by
  rw [spectrum.mem_iff] at hz
  set x : B := algebraMap ℂ B z - b
  obtain ⟨φ, hφ, hφx⟩ : ∃ φ ∈ stateSpace B, φ x = 0 := by
    by_cases h₁ : IsUnit (star x * x)
    · by_cases h₂ : IsUnit (x * star x)
      · exact absurd (isUnit_of_isUnit_mul_of_isUnit_mul h₁ h₂) hz
      · obtain ⟨φ, hφ, hφsx⟩ := exists_mem_stateSpace_apply_eq_zero_of_not_isUnit_star_mul_self
          (y := star x) (by simpa [star_star] using h₂)
        have hstar : φ (star x) = star (φ x) := by
          simpa using map_star (StateSpace.toPositiveLinearMap ⟨φ, hφ⟩) x
        exact ⟨φ, hφ, star_eq_zero.1 (hstar.symm.trans hφsx)⟩
    · exact exists_mem_stateSpace_apply_eq_zero_of_not_isUnit_star_mul_self h₁
  refine ⟨φ, hφ, ?_⟩
  have hsub : z - φ b = 0 := by
    simpa [x, map_sub, map_algebraMap_of_mem_stateSpace hφ] using hφx
  exact (sub_eq_zero.1 hsub).symm

end UnitalStateSpace

section NonUnitalStateSpace

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- On a nontrivial C⋆-algebra, every nonnegative element `a` (including `0`) has a state taking
the value `‖a‖` at `a`. -/
theorem exists_mem_stateSpace_apply_eq_norm_of_nonneg [Nontrivial A] {a : A} (ha : 0 ≤ a) :
    ∃ φ ∈ stateSpace A, φ a = ‖a‖ := by
  obtain ⟨ω, hn, h1, -⟩ :=
    CStarAlgebra.exists_positiveContinuousLinearMap_apply_mul_self_eq_norm_sq ha
  exact ⟨StrongDual.toWeakDual (ω : A →L[ℂ] ℂ), ω.toWeakDual_mem_stateSpace_iff.2 hn,
    by simpa using h1⟩

/-- **Norm attainment on nonnegative elements.** For any nonzero nonnegative element `a` of a
possibly nonunital C⋆-algebra `A`, there is a state `φ ∈ stateSpace A` with `φ a = ‖a‖`. -/
theorem exists_mem_stateSpace_apply_eq_norm_of_nonneg_of_ne_zero {a : A} (ha : 0 ≤ a)
    (ha0 : a ≠ 0) : ∃ φ ∈ stateSpace A, φ a = ‖a‖ :=
  have : Nontrivial A := ⟨a, 0, ha0⟩
  exists_mem_stateSpace_apply_eq_norm_of_nonneg ha

/-- On a nontrivial C⋆-algebra, every element `a` has a state taking the value `‖a‖ ^ 2` at
`star a * a`. -/
theorem exists_mem_stateSpace_apply_star_mul_self_eq_norm_sq [Nontrivial A] (a : A) :
    ∃ φ ∈ stateSpace A, φ (star a * a) = ‖a‖ ^ 2 := by
  obtain ⟨φ, hφ, hφa⟩ := exists_mem_stateSpace_apply_eq_norm_of_nonneg (star_mul_self_nonneg a)
  exact ⟨φ, hφ, by simpa [CStarRing.norm_star_mul_self, sq] using hφa⟩

/-- For any nonzero element `a` of a possibly nonunital C⋆-algebra `A`, there is a state
`φ ∈ stateSpace A` with `φ (star a * a) = ‖a‖ ^ 2`. -/
theorem exists_mem_stateSpace_apply_star_mul_self_eq_norm_sq_of_ne_zero {a : A} (ha : a ≠ 0) :
    ∃ φ ∈ stateSpace A, φ (star a * a) = ‖a‖ ^ 2 :=
  have : Nontrivial A := ⟨a, 0, ha⟩
  exists_mem_stateSpace_apply_star_mul_self_eq_norm_sq a

/-- **Norm attainment on normal elements.** For any nonzero normal element `a` of a possibly
nonunital C⋆-algebra `A`, there is a state `φ ∈ stateSpace A` with `‖φ a‖ = ‖a‖`. -/
theorem exists_mem_stateSpace_norm_apply_eq_norm_of_isStarNormal_of_ne_zero {a : A}
    [IsStarNormal a] (ha : a ≠ 0) : ∃ φ ∈ stateSpace A, ‖φ a‖ = ‖a‖ := by
  obtain ⟨ω, -, hω_norm, hωa⟩ :=
    CStarAlgebra.exists_positiveContinuousLinearMap_norm_apply_eq_norm (a : A⁺¹)
  have hωa' : ‖StrongDual.toWeakDual (ω : A⁺¹ →L[ℂ] ℂ) (a : A⁺¹)‖ = ‖a‖ := by
    simpa [Unitization.norm_inr] using hωa
  exact ⟨pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A)
      (StrongDual.toWeakDual (ω : A⁺¹ →L[ℂ] ℂ)),
    pullbackFunctional_mem_stateSpace_of_norm_apply_eq_norm_of_ne_zero
      (Unitization.inrNonUnitalStarAlgHom ℂ A)
      (ω.toWeakDual_mem_stateSpace_iff.2 hω_norm) ha hωa',
    by simpa using hωa'⟩

/-- On a nontrivial C⋆-algebra, every normal element `a` (including `0`) has a state attaining
`‖a‖` in modulus. -/
theorem exists_mem_stateSpace_norm_apply_eq_norm_of_isStarNormal [Nontrivial A] (a : A)
    [IsStarNormal a] : ∃ φ ∈ stateSpace A, ‖φ a‖ = ‖a‖ := by
  rcases eq_or_ne a 0 with rfl | ha
  · obtain ⟨φ, hφ, -⟩ := exists_mem_stateSpace_apply_eq_norm_of_nonneg (le_refl (0 : A))
    exact ⟨φ, hφ, by simp⟩
  · exact exists_mem_stateSpace_norm_apply_eq_norm_of_isStarNormal_of_ne_zero ha

/-- **Norm recovery from states.** For every normal element `a` of a C⋆-algebra `A` (possibly
nonunital or trivial), `‖a‖` is the supremum of `‖φ a‖` over all states `φ ∈ stateSpace A`. -/
theorem norm_eq_iSup_norm_apply_stateSpace_of_isStarNormal (a : A) [IsStarNormal a] :
    ‖a‖ = ⨆ φ : stateSpace A, ‖φ.val a‖ := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [Real.iSup_const_zero]
  · have hbdd : BddAbove (range fun φ : stateSpace A => ‖φ.val a‖) :=
      ⟨‖a‖, by rintro _ ⟨φ, rfl⟩; exact norm_apply_le_of_mem_stateSpace φ.property a⟩
    obtain ⟨φ, hφ, hφa⟩ :=
      exists_mem_stateSpace_norm_apply_eq_norm_of_isStarNormal_of_ne_zero ha
    refine le_antisymm ?_ (Real.iSup_le (fun ψ => norm_apply_le_of_mem_stateSpace ψ.property a)
      (norm_nonneg a))
    exact hφa ▸ le_ciSup hbdd ⟨φ, hφ⟩

end NonUnitalStateSpace

section PureState

/-- On a nonzero unital C⋆-algebra, every nonnegative element `a` has a pure state taking the value
`‖a‖` at `a`: the real part of evaluation at `a` attains its maximum `‖a‖` over the weak-* compact
state space at an extreme point. -/
private theorem exists_mem_extremePoints_stateSpace_apply_eq_norm_of_nonneg_of_unital {M : Type*}
    [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M] [Nontrivial M] {a : M} (ha : 0 ≤ a) :
    ∃ φ ∈ extremePoints ℝ (stateSpace M), φ a = ‖a‖ := by
  obtain ⟨ψ, hψ, hmax⟩ := isCompact_stateSpace.exists_mem_extremePoints_isMaxOn stateSpace_nonempty
    (Complex.reCLM.comp ((LinearMap.IsWeak.eval (WeakDual.pairing ℂ M) a).restrictScalars ℝ))
  obtain ⟨φ, hφ, hφa⟩ := exists_mem_stateSpace_apply_eq_norm_of_nonneg ha
  have hψa : 0 ≤ ψ a := map_nonneg_of_mem_stateSpace hψ.1 ha
  refine ⟨ψ, hψ, Complex.ext (le_antisymm ?_ ?_) (by simpa using (Complex.nonneg_iff.1 hψa).2.symm)⟩
  · simpa using (Complex.re_le_norm _).trans (norm_apply_le_of_mem_stateSpace hψ.1 a)
  · simpa [hφa, WeakDual.pairing_apply_apply] using hmax hφ

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **Pure states attain the norm on nonnegative elements.** For any nonzero nonnegative element `a`
of a possibly nonunital C⋆-algebra, there is a pure state taking the value `‖a‖` at `a`. -/
theorem exists_mem_extremePoints_stateSpace_apply_eq_norm_of_nonneg_of_ne_zero {a : A}
    (ha : 0 ≤ a) (ha₀ : a ≠ 0) : ∃ φ ∈ extremePoints ℝ (stateSpace A), φ a = ‖a‖ := by
  -- restrict a pure state of the unitization attaining the norm at `a`
  obtain ⟨ψ, hψ, hψa⟩ := exists_mem_extremePoints_stateSpace_apply_eq_norm_of_nonneg_of_unital
    ((Unitization.inr_nonneg_iff ℂ).2 ha)
  rw [Unitization.norm_inr] at hψa
  have hnorm : ‖ψ (Unitization.inrNonUnitalStarAlgHom ℂ A a)‖ = ‖a‖ := by
    simp [hψa]
  have hstate := pullbackFunctional_mem_stateSpace_of_norm_apply_eq_norm_of_ne_zero
    (Unitization.inrNonUnitalStarAlgHom ℂ A) hψ.1 ha₀ hnorm
  exact ⟨_, pullbackFunctional_inr_mem_extremePoints_stateSpace hψ hstate, by simpa using hψa⟩

/-- On a nonzero, possibly nonunital C⋆-algebra, every nonnegative element `a` (including `0`) has
a pure state taking the value `‖a‖` at `a`. -/
theorem exists_mem_extremePoints_stateSpace_apply_eq_norm_of_nonneg [Nontrivial A] {a : A}
    (ha : 0 ≤ a) : ∃ φ ∈ extremePoints ℝ (stateSpace A), φ a = ‖a‖ := by
  rcases eq_or_ne a 0 with rfl | ha₀
  · -- any pure state will do; one exists because some `star b * b` is nonzero
    obtain ⟨b, hb⟩ := exists_ne (0 : A)
    obtain ⟨φ, hφ, -⟩ := exists_mem_extremePoints_stateSpace_apply_eq_norm_of_nonneg_of_ne_zero
      (star_mul_self_nonneg b) (star_mul_self_ne_zero.2 hb)
    exact ⟨φ, hφ, by simp⟩
  · exact exists_mem_extremePoints_stateSpace_apply_eq_norm_of_nonneg_of_ne_zero ha ha₀

/-- On a nonzero C⋆-algebra, every element `a` has a pure state taking the value `‖a‖ ^ 2` at
`star a * a`. -/
theorem exists_mem_extremePoints_stateSpace_apply_star_mul_self_eq_norm_sq [Nontrivial A]
    (a : A) : ∃ φ ∈ extremePoints ℝ (stateSpace A), φ (star a * a) = ‖a‖ ^ 2 := by
  obtain ⟨φ, hφ, hφa⟩ :=
    exists_mem_extremePoints_stateSpace_apply_eq_norm_of_nonneg (star_mul_self_nonneg a)
  exact ⟨φ, hφ, by simpa [CStarRing.norm_star_mul_self, sq] using hφa⟩

/-- For any nonzero element `a` of a possibly nonunital C⋆-algebra, there is a pure state taking
the value `‖a‖ ^ 2` at `star a * a`. -/
theorem exists_mem_extremePoints_stateSpace_apply_star_mul_self_eq_norm_sq_of_ne_zero {a : A}
    (ha : a ≠ 0) : ∃ φ ∈ extremePoints ℝ (stateSpace A), φ (star a * a) = ‖a‖ ^ 2 :=
  have : Nontrivial A := ⟨a, 0, ha⟩
  exists_mem_extremePoints_stateSpace_apply_star_mul_self_eq_norm_sq a

end PureState

end TauCeti
