/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.LaplacianKernel
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Reducing
public import TauCeti.MeasureTheory.Function.L2Space.MeanZero

/-!
# The mean-zero subspace of `L²(Γ \ ℍ)`

Let `Γ ≤ SL(2, ℤ)` have finite index, so that `Γ \ ℍ` has finite hyperbolic area, and let
`Δ = Subgroup.friedrichsLaplacian Γ` be the self-adjoint hyperbolic Laplacian on
`H = L²(Γ \ ℍ, μ_Γ)`. The mean-zero subspace `H⁰ = Γ.quotientVolume.meanZeroL2 ℂ` consists of the
`u ∈ H` with `∫ u dμ_Γ = 0`; it is closed, and it is the orthogonal complement of the line of the
complex constants. This file shows that `H⁰` reduces `Δ`, so that `Δ` splits into the zero map on
the constants and its part on `H⁰`, which carries the rest of the spectrum.

Since the kernel of `Δ` is the line of the constants (`Subgroup.ker_friedrichsLaplacian`), `H⁰` is
the orthogonal complement of `ker Δ` (`Subgroup.meanZeroL2_eq_orthogonal_ker_friedrichsLaplacian`).
A subspace of the kernel of a symmetric operator reduces it
(`LinearPMap.IsFormalAdjoint.isReducing_of_le_ker`), and so does its orthogonal complement; hence
`H⁰` reduces `Δ` (`Subgroup.isReducing_meanZeroL2_friedrichsLaplacian`). Concretely:

* the orthogonal projection `u ↦ u - ⨍ u dμ_Γ` onto `H⁰` maps the domain of `Δ` into itself and
  does not change `Δ u` (`Subgroup.friedrichsLaplacian_starProjection_meanZeroL2`);
* `Δ u ∈ H⁰` for every `u` in the domain, that is `∫ Δ u dμ_Γ = 0`
  (`Subgroup.integral_friedrichsLaplacian`);
* the projection onto `H⁰` commutes with every spectral projection of `Δ`
  (`Subgroup.commute_spectralPVM_proj_starProjection_meanZeroL2`).

The subspace `H⁰` contains neither `1` nor `i`, since the complex integral of the constant `c` is
`c μ_Γ(Γ \ ℍ)` and the area is positive (`MeasureTheory.Measure.const_mem_meanZeroL2_iff`). It
contains a vector of the domain of `Δ` on which `Δ` does not vanish
(`Subgroup.exists_mem_meanZeroL2_friedrichsLaplacian_ne_zero`): project onto `H⁰` the periodized
test function of `Subgroup.exists_friedrichsLaplacian_ne_zero`. In particular the Rayleigh
quotients of `Δ` over the nonzero mean-zero vectors of its domain form a nonempty set.

## Main declarations

* `Subgroup.meanZeroL2_eq_orthogonal_ker_friedrichsLaplacian`,
  `Subgroup.orthogonal_meanZeroL2_eq_ker_friedrichsLaplacian`: `H⁰ = (ker Δ)ᗮ` and `H⁰ᗮ = ker Δ`.
* `Subgroup.isReducing_meanZeroL2_friedrichsLaplacian`: `H⁰` reduces `Δ`.
* `Subgroup.friedrichsLaplacian_starProjection_meanZeroL2`: removing the mean does not change
  `Δ u`.
* `Subgroup.friedrichsLaplacian_mem_meanZeroL2`, `Subgroup.integral_friedrichsLaplacian`:
  `∫ Δ u dμ_Γ = 0`.
* `Subgroup.commute_spectralPVM_proj_starProjection_meanZeroL2`: the projection onto `H⁰`
  commutes with the spectral projections of `Δ`.
* `Subgroup.exists_mem_meanZeroL2_friedrichsLaplacian_ne_zero`: a mean-zero vector of the domain
  with `Δ u ≠ 0`.

## References

* H. Iwaniec, *Spectral Methods of Automorphic Forms*, second edition, Graduate Studies in
  Mathematics 53, American Mathematical Society, 2002, §4.1.
* G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., AMS (2014), §4.3.
-/

public section

open MeasureTheory
open scoped MatrixGroups InnerProductSpace

namespace Subgroup

variable (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]

/-- **The mean-zero subspace of `L²(Γ \ ℍ)` is the orthogonal complement of the kernel of the
hyperbolic Laplacian**, for `Γ` of finite index. -/
theorem meanZeroL2_eq_orthogonal_ker_friedrichsLaplacian :
    Γ.quotientVolume.meanZeroL2 ℂ = Γ.friedrichsLaplacian.kerᗮ := by
  rw [Measure.meanZeroL2_eq_orthogonal_span_const_one, ker_friedrichsLaplacian]

/-- **The orthogonal complement of the mean-zero subspace of `L²(Γ \ ℍ)` is the kernel of the
hyperbolic Laplacian**, for `Γ` of finite index: both are the line of the constants. -/
theorem orthogonal_meanZeroL2_eq_ker_friedrichsLaplacian :
    (Γ.quotientVolume.meanZeroL2 ℂ)ᗮ = Γ.friedrichsLaplacian.ker := by
  rw [ker_friedrichsLaplacian, Measure.meanZeroL2_eq_orthogonal_span_const_one,
    Submodule.orthogonal_orthogonal]

/-- **The mean-zero subspace reduces the hyperbolic Laplacian of `Γ \ ℍ`**, for `Γ` of finite
index: the projection onto it preserves the domain, and both the subspace and the line of the
constants are invariant. -/
theorem isReducing_meanZeroL2_friedrichsLaplacian :
    Γ.friedrichsLaplacian.IsReducing (Γ.quotientVolume.meanZeroL2 ℂ) := by
  have h := (Γ.isSelfAdjoint_friedrichsLaplacian.isFormalAdjoint.isReducing_of_le_ker
    Γ.ker_friedrichsLaplacian.ge).orthogonal
  -- `Submodule.HasOrthogonalProjection` is a `Prop`, so `simp_rw` unifies the projection instances.
  simp_rw [Measure.meanZeroL2_eq_orthogonal_span_const_one]
  exact h

/-- The orthogonal projection onto the mean-zero subspace maps the domain of the hyperbolic
Laplacian of `Γ \ ℍ` into itself. -/
theorem starProjection_meanZeroL2_mem_domain_friedrichsLaplacian
    (u : Γ.friedrichsLaplacian.domain) :
    (Γ.quotientVolume.meanZeroL2 ℂ).starProjection (u : Lp ℂ 2 Γ.quotientVolume) ∈
      Γ.friedrichsLaplacian.domain :=
  Γ.isReducing_meanZeroL2_friedrichsLaplacian.starProjection_mem_domain u.property

/-- **Removing the mean does not change the Laplacian**: the hyperbolic Laplacian of `Γ \ ℍ` takes
the same value at `u` and at its orthogonal projection onto the mean-zero subspace. -/
@[simp]
theorem friedrichsLaplacian_starProjection_meanZeroL2 (u : Γ.friedrichsLaplacian.domain) :
    Γ.friedrichsLaplacian
        ⟨_, Γ.starProjection_meanZeroL2_mem_domain_friedrichsLaplacian u⟩ =
      Γ.friedrichsLaplacian u := by
  rw [← LinearPMap.sub_mem_ker_iff, Γ.ker_friedrichsLaplacian,
    ← Submodule.orthogonal_orthogonal (ℂ ∙ Lp.const 2 Γ.quotientVolume (1 : ℂ)),
    ← Measure.meanZeroL2_eq_orthogonal_span_const_one, Submodule.coe_sub, ← neg_mem_iff,
    neg_sub]
  exact (Γ.quotientVolume.meanZeroL2 ℂ).sub_starProjection_mem_orthogonal
    (u : Lp ℂ 2 Γ.quotientVolume)

/-- **The hyperbolic Laplacian of `Γ \ ℍ` takes values in the mean-zero subspace**, for `Γ` of
finite index. -/
theorem friedrichsLaplacian_mem_meanZeroL2 (u : Γ.friedrichsLaplacian.domain) :
    Γ.friedrichsLaplacian u ∈ Γ.quotientVolume.meanZeroL2 ℂ := by
  rw [meanZeroL2_eq_orthogonal_ker_friedrichsLaplacian]
  exact Γ.isSelfAdjoint_friedrichsLaplacian.isFormalAdjoint.apply_mem_orthogonal_ker u

/-- **The integral of `Δ u` over `Γ \ ℍ` vanishes** for every `u` in the domain of the hyperbolic
Laplacian, for `Γ` of finite index. -/
@[simp]
theorem integral_friedrichsLaplacian (u : Γ.friedrichsLaplacian.domain) :
    ∫ x, Γ.friedrichsLaplacian u x ∂Γ.quotientVolume = 0 :=
  Measure.mem_meanZeroL2_iff.1 (Γ.friedrichsLaplacian_mem_meanZeroL2 u)

/-- **The projection onto the mean-zero subspace commutes with the spectral projections** of the
hyperbolic Laplacian of `Γ \ ℍ`, for `Γ` of finite index. -/
theorem commute_spectralPVM_proj_starProjection_meanZeroL2 (B : Set ℝ) (hB : MeasurableSet B) :
    Commute ((Γ.friedrichsLaplacian.spectralPVM Γ.isSelfAdjoint_friedrichsLaplacian).proj B hB)
      (Γ.quotientVolume.meanZeroL2 ℂ).starProjection :=
  (Γ.isSelfAdjoint_friedrichsLaplacian.isReducing_iff_forall_commute_spectralPVM_proj _).1
    Γ.isReducing_meanZeroL2_friedrichsLaplacian B hB

/-- **A mean-zero vector on which the hyperbolic Laplacian of `Γ \ ℍ` does not vanish**: for `Γ` of
finite index, some `u` in the domain has `∫ u dμ_Γ = 0` and `Δ u ≠ 0`, so in particular `u ≠ 0`. -/
theorem exists_mem_meanZeroL2_friedrichsLaplacian_ne_zero :
    ∃ u : Γ.friedrichsLaplacian.domain,
      (u : Lp ℂ 2 Γ.quotientVolume) ∈ Γ.quotientVolume.meanZeroL2 ℂ ∧
        Γ.friedrichsLaplacian u ≠ 0 := by
  obtain ⟨φ, hφ⟩ := Γ.exists_friedrichsLaplacian_ne_zero
  set v : Γ.friedrichsLaplacian.domain :=
    ⟨_, Γ.periodizeLp_restrictTestFunction_mem_domain_friedrichsLaplacian φ⟩
  refine ⟨⟨_, Γ.starProjection_meanZeroL2_mem_domain_friedrichsLaplacian v⟩,
    Submodule.starProjection_apply_mem _ _, ?_⟩
  rw [friedrichsLaplacian_starProjection_meanZeroL2]
  exact hφ

end Subgroup
