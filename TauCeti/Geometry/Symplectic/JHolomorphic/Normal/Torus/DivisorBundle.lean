/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Pi
public import TauCeti.Analysis.Normed.Operator.Banach
public import TauCeti.Geometry.Symplectic.AlmostComplex.Pi
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Flat

/-!
# The leading operator of the divisor bundle of a flat torus

Let `C = ℂ ⧸ Λ` be a square-zero torus whose normal line `N` carries a flat unitary connection, so
that in a periodic unitary frame its normal Cauchy–Riemann operator is `∂bar + c` with a constant
`c ∈ ℂ` (`TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Flat`). In Taubes's construction
of Seiberg–Witten solutions near the torus taken with multiplicity `m`, the vortices of degree `m`
in the fibres of `N` are parametrized by the divisors of degree `m` of the fibres, and the
coefficients of the monic polynomial with these roots identify the bundle of such divisors with
the *divisor bundle* `N ⊕ N² ⊕ ⋯ ⊕ Nᵐ`: the `j`-th coefficient is a section of `Nʲ`. In the frame
`eʲ` of `Nʲ` induced by the frame `e` of `N`, the Cauchy–Riemann operator of the flat line `Nʲ` is
`∂bar + j c`. That identification of divisors with coefficients is the motivation and is not
constructed here; this file treats the operator. The *leading operator* of the divisor bundle is
their direct sum

`⊕_{j=1}^m (∂bar + j c) : ⊕_{j=1}^m W^{1,p}(C, ℂ) → ⊕_{j=1}^m Lᵖ(C, Λ^{0,1})`

(`TauCeti.torusDivisorOperator`), indexed by `j - 1 : Fin m`. Its inverse on square-integrable
sections in lattice coordinates is `TauCeti.divisorBundleCRInverse`. Here the operator is realized
on the Sobolev sections `W^{1,p} → Lᵖ` of the torus, the scale on which the normal operators of
tori are Fredholm and their determinant lines are oriented
(`TauCeti.torusCanonicalDetLineOrientation`), and this file proves:

* it is Fredholm for `1 < p < ∞` (`TauCeti.isFredholm_torusDivisorOperator`), and complex linear
  for multiplication by `i` in every summand (`TauCeti.isComplexLinearMap_torusDivisorOperator`),
  so its determinant line carries its complex orientation;
* it is bijective exactly when every power `Nʲ`, `1 ≤ j ≤ m`, has nontrivial holonomy
  (`TauCeti.bijective_torusDivisorOperator_iff`);
* if the holonomy of `N` is irrational, `Im (c conj ω₀) / π ∉ ℚ` for a period `ω₀`, Taubes's
  normalization of the reference structure near a square-zero torus, it is bijective on `C` and on
  every finite covering torus, for every multiplicity `m`
  (`TauCeti.bijective_torusDivisorOperator_of_irrational`): every power `Nʲ`, `j ≥ 1`, is a flat
  line of nontrivial holonomy, also on the covers
  (`TauCeti.bijective_torusCauchyRiemannSobolevL_of_irrational`);
* its inverse, the *leading complex inverse* of the divisor bundle, is a bounded operator
  (`TauCeti.isInvertible_torusDivisorOperator_of_irrational`), by the open mapping theorem;
* its determinant sign for the complex orientation is `1`
  (`TauCeti.detLineSign_complexDetLineOrientation_torusDivisorOperator_of_irrational`): the
  complex orientation of a bijective complex-linear operator is the orientation given by
  bijectivity.

## Main definitions

* `TauCeti.torusDivisorOperator`: the leading operator `⊕_{j=1}^m (∂bar + j c)` of the divisor
  bundle.

## Main results

* `TauCeti.isFredholm_torusDivisorOperator`, `TauCeti.isComplexLinearMap_torusDivisorOperator`:
  the leading operator is a complex-linear Fredholm operator.
* `TauCeti.bijective_torusDivisorOperator_iff`: it is bijective exactly when every power of the
  flat line has nontrivial holonomy.
* `TauCeti.bijective_torusDivisorOperator_of_irrational`,
  `TauCeti.isInvertible_torusDivisorOperator_of_irrational`: for irrational holonomy it is
  bijective, with bounded inverse, on every finite cover.
* `TauCeti.detLineSign_complexDetLineOrientation_torusDivisorOperator_of_irrational`: its
  determinant sign is `1`.

## References

* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. **52** (1999),
  453–609.
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal ComplexConjugate

namespace TauCeti

variable {Λ : AddSubgroup ℂ} [DiscreteTopology Λ]
  (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ)) (c : ℂ) (m : ℕ)
  (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The **leading operator of the divisor bundle** `N ⊕ N² ⊕ ⋯ ⊕ Nᵐ` of a flat line `N` over the
torus `ℂ ⧸ Λ` with normal operator `∂bar + c`: the direct sum of the realizations
`W^{1,p}(ℂ ⧸ Λ, ℂ) → Lᵖ(ℂ ⧸ Λ, Λ^{0,1})` of the Cauchy–Riemann operators `∂bar + j c` of the
powers `Nʲ`, `1 ≤ j ≤ m`, the summand `Nʲ` indexed by `j - 1 : Fin m`. -/
def torusDivisorOperator :
    (Fin m → SobolevSection A volume p 1) →L[ℝ] (Fin m → zeroOneSobolevSections A volume p 0) :=
  ContinuousLinearMap.piMap fun j : Fin m ↦
    torusCauchyRiemannSobolevL A (ν := fun _ ↦ ((j : ℕ) + 1 : ℂ) * c) (μ := fun _ ↦ 0)
      contMDiff_const contMDiff_const p

/-- The summand of index `j - 1` of the leading operator of the divisor bundle is the realization
of `∂bar + j c`. -/
@[simp]
theorem torusDivisorOperator_apply (σ : Fin m → SobolevSection A volume p 1) (j : Fin m) :
    torusDivisorOperator A c m p σ j =
      torusCauchyRiemannSobolevL A (ν := fun _ ↦ ((j : ℕ) + 1 : ℂ) * c) (μ := fun _ ↦ 0)
        contMDiff_const contMDiff_const p (σ j) :=
  (rfl)

/-- **The leading operator of the divisor bundle is Fredholm** on `W^{1,p}`, `1 < p < ∞`, as a
finite direct sum of the Fredholm realizations of Cauchy–Riemann operators. -/
theorem isFredholm_torusDivisorOperator {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (torusDivisorOperator A c m p).IsFredholm :=
  (ContinuousLinearMap.isFredholm_piMap_iff _).2 fun _ ↦
    isFredholm_torusCauchyRiemannSobolevL A _ _ p hp hp_top

/-- **The leading operator of the divisor bundle is complex linear** for multiplication by `i` in
every summand, the coordinatewise almost complex structures on the Sobolev sections and on the
Sobolev `(0,1)`-forms (`TauCeti.AlmostComplexStructure.pi`). -/
theorem isComplexLinearMap_torusDivisorOperator :
    IsComplexLinearMap
      (AlmostComplexStructure.pi fun _ : Fin m ↦ SobolevSection.almostComplexStructure A volume p 1)
      (AlmostComplexStructure.pi fun _ : Fin m ↦
        zeroOneSobolevSections.almostComplexStructure A volume p 0)
      (torusDivisorOperator A c m p :
        (Fin m → SobolevSection A volume p 1) →ₗ[ℝ] Fin m → zeroOneSobolevSections A volume p 0) :=
  AlmostComplexStructure.isComplexLinearMap_piMap fun _ ↦
    isComplexLinearMap_torusCauchyRiemannSobolevL A _ p

variable [IsZLattice ℝ Λ.toIntSubmodule] {L : AddSubgroup ℂ} {c} {ω₀ : ℂ}

/-- **Invertibility of the leading operator of the divisor bundle.** For a full lattice `Λ` and
`1 < p < ∞`, the realization of `⊕_{j=1}^m (∂bar + j c)` on `ℂ ⧸ Λ` is bijective exactly when every
power `Nʲ`, `1 ≤ j ≤ m`, of the flat line has nontrivial holonomy: `Im (j c conj γ)` is not an
integer multiple of `π` for some `γ ∈ Λ`, as for a single power
(`TauCeti.bijective_torusCauchyRiemannSobolevL_const_iff`). -/
theorem bijective_torusDivisorOperator_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ⊤) :
    Function.Bijective (torusDivisorOperator A c m p) ↔
      ∀ j : Fin m, ∃ γ ∈ Λ, ∀ n : ℤ, (((j : ℕ) + 1 : ℂ) * c * conj γ).im ≠ n * Real.pi := by
  rw [torusDivisorOperator, ContinuousLinearMap.coe_piMap']
  refine ⟨fun h j ↦ (bijective_torusCauchyRiemannSobolevL_const_iff A _ hp hp_top).1
    ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩, fun h ↦ Function.Bijective.piMap fun j ↦
      (bijective_torusCauchyRiemannSobolevL_const_iff A _ hp hp_top).2 (h j)⟩
  · -- The summand `j` of the product sends `x` and `y` placed in coordinate `j` to the same image.
    have hsingle := h.1 (a₁ := Pi.single j x) (a₂ := Pi.single j y) <| funext fun i ↦ by
      rcases eq_or_ne i j with rfl | hi
      · simpa using hxy
      · simp [Pi.single_eq_of_ne hi]
    simpa using congrFun hsingle j
  · obtain ⟨σ, hσ⟩ := h.2 (Pi.single j z)
    exact ⟨σ j, by simpa using congrFun hσ j⟩

/-- **The leading operator of the divisor bundle of a flat line of irrational holonomy is
bijective**, on every finite cover. Let `Im (c conj ω₀) / π` be irrational for a period `ω₀` of a
subgroup `L ⊆ ℂ` in which the full lattice `Λ` has finite index. Then for every `m` the realization
of `⊕_{j=1}^m (∂bar + j c)` on `ℂ ⧸ Λ`, `1 < p < ∞`, is bijective: every power `Nʲ` of the flat
line has nontrivial holonomy on `ℂ ⧸ Λ`. -/
theorem bijective_torusDivisorOperator_of_irrational (hω₀L : ω₀ ∈ L)
    (hω₀ : Irrational ((c * conj ω₀).im / Real.pi)) (hidx : Λ.relIndex L ≠ 0) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Function.Bijective (torusDivisorOperator A c m p) := by
  rw [torusDivisorOperator, ContinuousLinearMap.coe_piMap']
  refine Function.Bijective.piMap fun j ↦ ?_
  have h := bijective_torusCauchyRiemannSobolevL_of_irrational A hω₀L hω₀ hidx
    (j := (j : ℤ) + 1) (by omega) (κ := 0) (fun _ _ ↦ ⟨0, by simp⟩) hp hp_top
  simpa using h

/-- **The leading complex inverse of the divisor bundle.** For irrational holonomy, the leading
operator `⊕_{j=1}^m (∂bar + j c)` of the divisor bundle on `ℂ ⧸ Λ`, `1 < p < ∞`, is invertible as a
bounded operator: its inverse `⊕_{j=1}^m Lᵖ(ℂ ⧸ Λ, Λ^{0,1}) → ⊕_{j=1}^m W^{1,p}(ℂ ⧸ Λ, ℂ)` is
bounded, by the open mapping theorem. -/
theorem isInvertible_torusDivisorOperator_of_irrational (hω₀L : ω₀ ∈ L)
    (hω₀ : Irrational ((c * conj ω₀).im / Real.pi)) (hidx : Λ.relIndex L ≠ 0) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (torusDivisorOperator A c m p).IsInvertible :=
  ContinuousLinearMap.isInvertible_iff_bijective.2
    (bijective_torusDivisorOperator_of_irrational A m hω₀L hω₀ hidx hp hp_top)

/-- **The leading operator of the divisor bundle has determinant sign `1`.** For irrational
holonomy, the complex orientation of the determinant line of the complex-linear leading operator
`⊕_{j=1}^m (∂bar + j c)` on `ℂ ⧸ Λ`, `1 < p < ∞`, is the orientation given by its bijectivity, on
every finite cover and for every multiplicity `m`. -/
theorem detLineSign_complexDetLineOrientation_torusDivisorOperator_of_irrational (hω₀L : ω₀ ∈ L)
    (hω₀ : Irrational ((c * conj ω₀).im / Real.pi)) (hidx : Λ.relIndex L ≠ 0) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    haveI hF := isFredholm_torusDivisorOperator A c m hp hp_top
    haveI := hF.finite_ker
    haveI := hF.finite_coker
    (isComplexLinearMap_torusDivisorOperator A c m p).complexDetLineOrientation.detLineSign =
      1 := by
  have hF := isFredholm_torusDivisorOperator A c m hp hp_top
  have := hF.finite_ker
  have := hF.finite_coker
  have hb := bijective_torusDivisorOperator_of_irrational A m hω₀L hω₀ hidx hp hp_top
  rw [(isComplexLinearMap_torusDivisorOperator A c m p).complexDetLineOrientation_of_bijective hb,
    Module.Ray.detLineSign_rayOfNeZero hb, LinearEquiv.apply_symm_apply, sign_one]

end TauCeti
