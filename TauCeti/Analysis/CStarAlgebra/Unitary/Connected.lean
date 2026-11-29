/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Topology.Algebra.Star.Unitary
import TauCeti.Analysis.RCLike.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.RealImaginaryPart
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Separation.Connected
import TauCeti.Analysis.CStarAlgebra.Exponential

/-!
# Unitary paths from spectral cuts and exponentials

A unitary with nonnegative real part is joined to the identity via a spectral cut excluding `-1`
(`Unitary.joined_one_of_nonneg_realPart`). That continuous-functional-calculus proof is adapted
from [AtiyahSinger/Analysis/FredholmPaths.lean][fredholm-paths] in Lean-Atiyah-Singer, where it
supplies the reflection factor of the invertible path-connectedness argument in *Spin Geometry*,
III §7, Lemma 7.7, p. 203.

Any self-adjoint unitary in a complete normed complex algebra with continuous conjugate-linear
involution is joined to the identity by an explicit exponential path (`selfAdjoint.expUnitaryPath`,
giving `Unitary.joined_one_of_isSelfAdjoint`). Neither result asserts connectedness of the unitary
group of a general C⋆-algebra.

Separately, multiplying a unitary by a unimodular scalar other than `-1` stays in its path
component (`Unitary.joined_smul`). Hence a unitary whose spectrum misses a point `z` of the unit
circle is joined to the identity (`Unitary.joined_one_of_notMem_spectrum`): rotating, `-1` is not
in the spectrum of `-z⋆ u`, so `‖-z⋆ u - 1‖ < 2` and Mathlib's exponential path
`Unitary.joined` joins `-z⋆ u` to `1`, while scalar rotations join `u` to `-z⋆ u`. In particular
every unitary with finite spectrum is joined to the identity
(`Unitary.joined_one_of_finite_spectrum`). This scalar-rotation argument is the
path-connectedness step behind the vanishing of `K₁` for finite-dimensional C⋆-algebras
(Blackadar, §8.1).

## References

* H. B. Lawson, Jr., and M.-L. Michelsohn, *Spin Geometry*, Princeton Mathematical Series 38,
  Princeton University Press, 1989, Chapter III, §7, Lemma 7.7, p. 203,
  [DOI](https://doi.org/10.1515/9781400883912).
* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed., Cambridge University Press (1998),
  §8.1.

[fredholm-paths]: https://github.com/alpha-squared-labs/Lean-Atiyah-Singer/blob/09fc7bab3f9ff606901bde4b5a5580470da63a70/AtiyahSinger/Analysis/FredholmPaths.lean
-/

public section

open Complex
open scoped ComplexOrder ComplexStarModule

/-- A unitary with nonnegative real part lies in the path component of the identity. -/
theorem Unitary.joined_one_of_nonneg_realPart
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (u : unitary A) (hu : 0 ≤ (ℜ (u : A) : A)) :
    Joined (1 : unitary A) u := by
  -- Positivity of the real part excludes the branch cut at -1.
  have hgap : -(1 : ℂ) ∉ spectrum ℂ (u : A) := by
    intro h
    have hmem : (-1 : ℝ) ∈ spectrum ℝ (ℜ (u : A) : A) := by
      rw [spectrum_realPart' (u : A) (by infer_instance)]
      exact ⟨-1, h, by simp⟩
    have hnonneg := spectrum_nonneg_of_nonneg hu hmem
    norm_num at hnonneg
  exact Unitary.joined 1 u ((Unitary.norm_sub_one_lt_two_iff u.property).mpr hgap)

/-- For a self-adjoint element `x` in a complete normed complex algebra with continuous
conjugate-linear involution, the continuous path `t ↦ selfAdjoint.expUnitary ((t : ℝ) • x)` from
`1` to `selfAdjoint.expUnitary x`. -/
noncomputable def selfAdjoint.expUnitaryPath
    {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [StarRing A] [ContinuousStar A]
    [CompleteSpace A] [StarModule ℂ A] (x : selfAdjoint A) :
    Path 1 (selfAdjoint.expUnitary x) where
  toFun t := selfAdjoint.expUnitary ((t : ℝ) • x)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- Pointwise evaluation of `selfAdjoint.expUnitaryPath`. -/
@[simp]
theorem selfAdjoint.expUnitaryPath_apply
    {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [StarRing A] [ContinuousStar A]
    [CompleteSpace A] [StarModule ℂ A] (x : selfAdjoint A) (t : unitInterval) :
    selfAdjoint.expUnitaryPath x t = selfAdjoint.expUnitary ((t : ℝ) • x) := (rfl)

/-- A self-adjoint unitary in a complete normed complex algebra with continuous conjugate-linear
involution lies in the path component of the identity. -/
theorem Unitary.joined_one_of_isSelfAdjoint
    {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [StarRing A] [ContinuousStar A]
    [CompleteSpace A] [StarModule ℂ A]
    (u : unitary A) (hu : IsSelfAdjoint (u : A)) : Joined (1 : unitary A) u :=
  -- Mathlib's `selfAdjoint.expUnitaryPathToOne` requires `[CStarAlgebra A]`.
  ⟨(selfAdjoint.expUnitaryPath (Real.pi • ⟨(2⁻¹ : ℝ) • (1 - (u : A)),
    (Unitary.isStarProjection_half_one_sub u hu).isSelfAdjoint⟩)).cast rfl
    (Unitary.expUnitary_pi_smul_half_one_sub u hu).symm⟩


section Spectrum

variable {A : Type*} [CStarAlgebra A]

/-- Multiplying a unitary by a unimodular scalar `w ≠ -1` stays in its path component. -/
theorem Unitary.joined_smul (v : unitary A) {w : ℂ} (hw : w ∈ unitary ℂ) (hw₁ : w ≠ -1) :
    Joined v ⟨w • (v : A), Unitary.smul_mem_of_mem hw v.prop⟩ := by
  refine Unitary.joined _ _ ?_
  have h : ‖w - 1‖ < 2 := by
    rw [Unitary.norm_sub_one_lt_two_iff hw]
    have : spectrum ℂ w = {w} := by simpa using spectrum.scalar_eq (A := ℂ) w
    rw [this, Set.mem_singleton_iff]
    exact hw₁.symm
  have hv : ‖(v : A)‖ ≤ 1 := by
    rcases subsingleton_or_nontrivial A with _ | _
    · simp [Subsingleton.elim (v : A) 0]
    · exact (CStarRing.norm_coe_unitary v).le
  calc ‖w • (v : A) - v‖ = ‖(w - 1) • (v : A)‖ := by rw [sub_smul, one_smul]
    _ ≤ ‖w - 1‖ * ‖(v : A)‖ := norm_smul_le _ _
    _ ≤ ‖w - 1‖ * 1 := by gcongr
    _ < 2 := by rwa [mul_one]

/-- **Unitaries whose spectrum misses a point of the circle are joined to `1`.** If `z` is a
unitary scalar and `z ∉ σ(u)`, then `u` lies in the path component of the identity. -/
theorem Unitary.joined_one_of_notMem_spectrum (u : unitary A) {z : ℂ} (hz : z ∈ unitary ℂ)
    (hzu : z ∉ spectrum ℂ (u : A)) : Joined 1 u := by
  set c : ℂ := -star z
  have hc : c ∈ unitary ℂ := TauCeti.RCLike.mem_unitary_iff_norm_eq_one.2 (by
    rw [norm_neg, norm_star, TauCeti.RCLike.mem_unitary_iff_norm_eq_one.1 hz])
  have hcz : star c * c = 1 := Unitary.star_mul_self_of_mem hc
  set v : unitary A := ⟨c • (u : A), Unitary.smul_mem_of_mem hc u.prop⟩
  -- `-1 ∉ σ(c u) = c σ(u)`, since `-1 = c w` forces `w = z`.
  have hv : Joined 1 v := by
    refine Unitary.joined _ _ ?_
    rw [OneMemClass.coe_one, Unitary.norm_sub_one_lt_two_iff v.prop]
    have hc₀ : c ≠ 0 := by rintro h; simp [h] at hcz
    rw [show (v : A) = (Units.mk0 c hc₀ : ℂˣ) • (u : A) by rw [Units.smul_mk0],
      spectrum.unit_smul_eq_smul]
    rintro ⟨w, hw, hcw⟩
    refine hzu ?_
    have hzz : star z * z = 1 := Unitary.star_mul_self_of_mem hz
    have : w = z := by
      simp only [Units.val_mk0, smul_eq_mul, c] at hcw
      linear_combination (-w) * hzz - z * hcw
    exact this ▸ hw
  -- `u = c⋆ v`, reached from `v` by one or two scalar rotations.
  have hu : (u : A) = star c • (v : A) := by
    simp only [v, smul_smul, hcz, one_smul]
  refine hv.trans ?_
  by_cases hc₁ : star c = -1
  · have hI : Complex.I ∈ unitary ℂ := TauCeti.RCLike.mem_unitary_iff_norm_eq_one.2 (by simp)
    refine (Unitary.joined_smul v hI (by simp [Complex.ext_iff])).trans ?_
    convert Unitary.joined_smul _ hI (by simp [Complex.ext_iff]) using 1
    ext
    simp only [hu, hc₁, smul_smul, Complex.I_mul_I]
  · convert Unitary.joined_smul v (Unitary.star_mem hc) hc₁ using 1
    exact Subtype.ext hu

/-- A unitary with finite spectrum is joined to `1` by a path of unitaries. -/
theorem Unitary.joined_one_of_finite_spectrum (u : unitary A)
    (h : (spectrum ℂ (u : A)).Finite) : Joined 1 u := by
  have hinf : (Metric.sphere (0 : ℂ) 1).Infinite :=
    IsPreconnected.infinite_of_nontrivial (isConnected_sphere (E := ℂ)
      (by rw [Complex.rank_real_complex]; norm_num) 0 zero_le_one).isPreconnected
      ⟨1, by simp, -1, by simp, by norm_num⟩
  obtain ⟨z, hz, hzu⟩ := hinf.exists_notMem_finite h
  exact Unitary.joined_one_of_notMem_spectrum u
    (TauCeti.RCLike.mem_unitary_iff_norm_eq_one.2 (by simpa using hz)) hzu

end Spectrum
