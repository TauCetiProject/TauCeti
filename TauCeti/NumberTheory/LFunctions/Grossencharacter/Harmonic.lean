/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Grossencharacter.Basic
public import TauCeti.NumberTheory.LFunctions.Theta.Harmonic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.RealParity

/-!
# Harmonic polynomials and Hecke's Fourier lemma for Grossencharacters

A presentation `χ : Grossencharacter K 𝔪` of an algebraic Hecke character determines an
archimedean harmonic polynomial `χ.harmonicFactor` on `mixedSpace K`, its local and total degrees
`χ.harmonicExponent` and `χ.harmonicDegree`, the parameter weight `χ.archWeight`, and the constant
term `χ.heckeEpsilon` of Hecke's twisted theta series.

At a real place `w`, `χ.harmonicFactor` carries the parity of `χ.toHeckeCharacter.infinityType`
rather than that of `χ.infinityType` (so a finite-order character ramified at `w ∈ 𝔪.infinitePart`
retains the odd factor `x_w`). At a complex place `w`, `χ.agreesOnIdentityComponent` identifies the
angular frequency of `χ.toHeckeCharacter.infinityType` with `n τ - n (conj τ)`, so all four
archimedean quantities agree with their `ContinuousInfinityType` counterparts on
`χ.toHeckeCharacter.infinityType` and are independent of the presentation modulus `𝔪`:

* `χ.harmonicFactor * archGaussian y` transforms under `mixedFourier K` into
  `χ.harmonicFactor * archGaussian y⁻¹` up to
  `(-i) ^ χ.harmonicDegree * N(y)^(-1/2) * ∏_w y_w^(-P_w)`;
* multiplying `χ.harmonicFactor (mixedEmbedding K x)` by the archimedean components of
  `χ.toHeckeCharacter.unitaryPart` clears all signs and phases on `Kˣ`, leaving `∏_w |x_w| ^ P_w`
  (and likewise for the unnormalized `χ.toHeckeCharacter` on `(𝓞 K)ˣ`).

## Main definitions

* `TauCeti.LFunctions.Grossencharacter.harmonicExponent`, `harmonicDegree`, `harmonicFactor`,
  `archWeight`, `heckeEpsilon`: local/total harmonic degrees, harmonic polynomial, weight, and
  theta constant term.

## Main results

* `TauCeti.LFunctions.Grossencharacter.mixedFourier_harmonicFactor_mul_archGaussian`: Hecke's
  Fourier eigenfunction lemma for `χ`.
* `TauCeti.LFunctions.Grossencharacter.integral_archGaussian_mul_archWeight_mul_archNorm_cpow`:
  the shifted archimedean gamma integral for `χ`.
* `TauCeti.LFunctions.Grossencharacter.prod_unitaryPart_infiniteComponent_mul_harmonicFactor` and
  `TauCeti.LFunctions.Grossencharacter.prod_infiniteComponent_unit_mul_harmonicFactor`: archimedean
  sign and phase cancellation on `Kˣ` and `(𝓞 K)ˣ`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §§3, 7–8.
-/

public noncomputable section

open Complex ComplexConjugate MeasureTheory NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding TauCeti.NumberField.mixedEmbedding
open scoped FourierTransform NumberField Real

namespace TauCeti.LFunctions

open GlobalNumberFields

namespace Grossencharacter

variable {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K}

/-! ### Local and total harmonic degrees -/

open scoped Classical in
/-- The local harmonic degree `P_w` of `χ` at an infinite place `w`: the parity of the archimedean
restriction at a real place, and the absolute angular frequency `|n τ - n (conj τ)|` at a complex
place. -/
def harmonicExponent (χ : Grossencharacter K 𝔪) (w : InfinitePlace K) : ℕ :=
  if h : w.IsReal then (χ.toHeckeCharacter.infinityType.realParity ⟨w, h⟩).val
  else ((AlgebraicInfinityType.toContinuous χ.infinityType).complexAngularFrequency
    ⟨w, not_isReal_iff_isComplex.mp h⟩).natAbs

open scoped Classical in
/-- The defining formula of `Grossencharacter.harmonicExponent`. -/
theorem harmonicExponent_def (χ : Grossencharacter K 𝔪) (w : InfinitePlace K) :
    χ.harmonicExponent w =
      if h : w.IsReal then (χ.toHeckeCharacter.infinityType.realParity ⟨w, h⟩).val
      else ((AlgebraicInfinityType.toContinuous χ.infinityType).complexAngularFrequency
        ⟨w, not_isReal_iff_isComplex.mp h⟩).natAbs :=
  (rfl)

/-- `Grossencharacter.harmonicExponent` agrees with the `ContinuousInfinityType` harmonic exponent
of `χ.toHeckeCharacter.infinityType`. -/
theorem harmonicExponent_eq_infinityType (χ : Grossencharacter K 𝔪) (w : InfinitePlace K) :
    χ.harmonicExponent w = χ.toHeckeCharacter.infinityType.harmonicExponent w := by
  classical
  have hfreq :=
    ((χ.toHeckeCharacter.infinityType.agreesOnIdentityComponent_iff _).mp
      χ.agreesOnIdentityComponent).2.2
  simp only [harmonicExponent_def, ContinuousInfinityType.harmonicExponent_def, hfreq]

@[simp]
theorem harmonicExponent_of_isReal (χ : Grossencharacter K 𝔪) {w : InfinitePlace K}
    (hw : w.IsReal) :
    χ.harmonicExponent w = (χ.toHeckeCharacter.infinityType.realParity ⟨w, hw⟩).val := by
  rw [harmonicExponent_eq_infinityType, ContinuousInfinityType.harmonicExponent_of_isReal _ hw]

@[simp]
theorem harmonicExponent_of_isComplex (χ : Grossencharacter K 𝔪) {w : InfinitePlace K}
    (hw : w.IsComplex) :
    χ.harmonicExponent w =
      (χ.infinityType w.embedding -
        χ.infinityType (ComplexEmbedding.conjugate w.embedding)).natAbs := by
  rw [harmonicExponent_eq_infinityType,
    ContinuousInfinityType.harmonicExponent_eq_of_agreesOnIdentityComponent
      χ.agreesOnIdentityComponent hw,
    ContinuousInfinityType.toContinuous_harmonicExponent_of_isComplex _ hw]

/-- At a real place, `χ.harmonicExponent w` is `0` or `1`. -/
theorem harmonicExponent_le_one_of_isReal (χ : Grossencharacter K 𝔪) {w : InfinitePlace K}
    (hw : w.IsReal) :
    χ.harmonicExponent w ≤ 1 := by
  rw [harmonicExponent_eq_infinityType]
  exact χ.toHeckeCharacter.infinityType.harmonicExponent_le_one_of_isReal hw

/-- At a real place outside `𝔪.infinitePart`, the harmonic exponent is the parity of the algebraic
exponent `χ.infinityType w.embedding`. -/
theorem harmonicExponent_of_notMem_infinitePart (χ : Grossencharacter K 𝔪)
    (w : {w : InfinitePlace K // w.IsReal}) (hw : w ∉ 𝔪.infinitePart) :
    χ.harmonicExponent w.val = (χ.infinityType w.val.embedding : ZMod 2).val := by
  rw [χ.harmonicExponent_of_isReal w.property, χ.realParity_eq w hw,
    AlgebraicInfinityType.toContinuous_realParity]

/-- Neukirch's `Tr(p)`: the total degree `∑_w P_w` of the harmonic polynomial of `χ`. -/
def harmonicDegree (χ : Grossencharacter K 𝔪) : ℕ :=
  ∑ w : InfinitePlace K, χ.harmonicExponent w

/-- The defining equation of `Grossencharacter.harmonicDegree`. -/
theorem harmonicDegree_def (χ : Grossencharacter K 𝔪) :
    χ.harmonicDegree = ∑ w : InfinitePlace K, χ.harmonicExponent w :=
  (rfl)

/-- If the total harmonic degree is zero, the local harmonic degree is zero at every place. -/
theorem harmonicExponent_eq_zero_of_harmonicDegree_eq_zero (χ : Grossencharacter K 𝔪)
    (h : χ.harmonicDegree = 0) (w : InfinitePlace K) : χ.harmonicExponent w = 0 := by
  rw [harmonicDegree_def, Finset.sum_eq_zero_iff] at h
  exact h w (Finset.mem_univ _)

/-- `Grossencharacter.harmonicDegree` agrees with the `ContinuousInfinityType` harmonic degree of
`χ.toHeckeCharacter.infinityType`. -/
theorem harmonicDegree_eq_infinityType (χ : Grossencharacter K 𝔪) :
    χ.harmonicDegree = χ.toHeckeCharacter.infinityType.harmonicDegree := by
  simp only [harmonicDegree_def, ContinuousInfinityType.harmonicDegree_def,
    harmonicExponent_eq_infinityType]

/-! ### The harmonic polynomial and parameter weight -/

open scoped Classical in
/-- **The harmonic polynomial of the theta kernel** (Neukirch VII §7, p. 489): at a real place `w`
it is `x_w ^ ε_w`, where `ε_w` is the parity of the archimedean restriction; at a complex place `w`
with angular frequency `k_w = n τ - n (conj τ)` it is `conj(z_w) ^ k_w` for `k_w ≥ 0` and
`z_w ^ (-k_w)` for `k_w < 0`. Because the ideal-side value in `Grossencharacter.compatibility` is
the inverse of the idelic archimedean value, positive angular frequency places the conjugate
coordinate in the polynomial. -/
def harmonicFactor (χ : Grossencharacter K 𝔪) (x : mixedSpace K) : ℂ :=
  (∏ w : {w : InfinitePlace K // w.IsReal},
      ((x.1 w : ℝ) : ℂ) ^ (χ.toHeckeCharacter.infinityType.realParity w).val) *
    ∏ w : {w : InfinitePlace K // w.IsComplex},
      TauCeti.complexHarmonicMonomial
        ((AlgebraicInfinityType.toContinuous χ.infinityType).complexAngularFrequency w) (x.2 w)

open scoped Classical in
/-- The defining formula of `Grossencharacter.harmonicFactor`. -/
theorem harmonicFactor_def (χ : Grossencharacter K 𝔪) (x : mixedSpace K) :
    χ.harmonicFactor x =
      (∏ w : {w : InfinitePlace K // w.IsReal},
          ((x.1 w : ℝ) : ℂ) ^ (χ.toHeckeCharacter.infinityType.realParity w).val) *
        ∏ w : {w : InfinitePlace K // w.IsComplex},
          TauCeti.complexHarmonicMonomial
            ((AlgebraicInfinityType.toContinuous χ.infinityType).complexAngularFrequency w)
            (x.2 w) :=
  (rfl)

open scoped Classical in
/-- Explicit piecewise formula for `χ.harmonicFactor` in terms of `conj(z_w) ^ k_w` (`k_w ≥ 0`)
and `z_w ^ (-k_w)` (`k_w < 0`). -/
theorem harmonicFactor_eq_prod_mul_prod_ite (χ : Grossencharacter K 𝔪) (x : mixedSpace K) :
    χ.harmonicFactor x =
      (∏ w : {w : InfinitePlace K // w.IsReal},
          ((x.1 w : ℝ) : ℂ) ^ (χ.toHeckeCharacter.infinityType.realParity w).val) *
        ∏ w : {w : InfinitePlace K // w.IsComplex},
          if 0 ≤ (AlgebraicInfinityType.toContinuous χ.infinityType).complexAngularFrequency w then
            conj (x.2 w) ^
              ((AlgebraicInfinityType.toContinuous χ.infinityType).complexAngularFrequency w).toNat
          else
            x.2 w ^
              (-(AlgebraicInfinityType.toContinuous
                χ.infinityType).complexAngularFrequency w).toNat := by
  simp only [harmonicFactor_def, TauCeti.complexHarmonicMonomial_def]

/-- `Grossencharacter.harmonicFactor` agrees with the `ContinuousInfinityType` harmonic polynomial
of `χ.toHeckeCharacter.infinityType`. -/
theorem harmonicFactor_eq_infinityType (χ : Grossencharacter K 𝔪) (x : mixedSpace K) :
    χ.harmonicFactor x = χ.toHeckeCharacter.infinityType.harmonicFactor x := by
  classical
  have hfreq :=
    ((χ.toHeckeCharacter.infinityType.agreesOnIdentityComponent_iff _).mp
      χ.agreesOnIdentityComponent).2.2
  simp only [harmonicFactor_def, ContinuousInfinityType.harmonicFactor_def, hfreq]

@[simp]
theorem harmonicFactor_one (χ : Grossencharacter K 𝔪) : χ.harmonicFactor 1 = 1 := by
  rw [harmonicFactor_eq_infinityType, ContinuousInfinityType.harmonicFactor_one]

/-- `χ.harmonicFactor` is completely multiplicative on `mixedSpace K`. -/
theorem harmonicFactor_mul (χ : Grossencharacter K 𝔪) (x z : mixedSpace K) :
    χ.harmonicFactor (x * z) = χ.harmonicFactor x * χ.harmonicFactor z := by
  simp only [harmonicFactor_eq_infinityType, ContinuousInfinityType.harmonicFactor_mul]

/-- The norm of `χ.harmonicFactor x` is `∏_w normAtPlace w x ^ χ.harmonicExponent w`. -/
theorem norm_harmonicFactor (χ : Grossencharacter K 𝔪) (x : mixedSpace K) :
    ‖χ.harmonicFactor x‖ = ∏ w : InfinitePlace K, normAtPlace w x ^ χ.harmonicExponent w := by
  simp only [harmonicFactor_eq_infinityType, ContinuousInfinityType.norm_harmonicFactor,
    harmonicExponent_eq_infinityType]

/-- When the total harmonic degree vanishes, `χ.harmonicFactor` is the constant `1`. -/
theorem harmonicFactor_eq_one_of_harmonicDegree_eq_zero (χ : Grossencharacter K 𝔪)
    (h : χ.harmonicDegree = 0) (x : mixedSpace K) : χ.harmonicFactor x = 1 := by
  rw [harmonicFactor_eq_infinityType]
  exact ContinuousInfinityType.harmonicFactor_eq_one_of_harmonicDegree_eq_zero _
    (by rwa [← harmonicDegree_eq_infinityType]) x

/-- At `0`, `χ.harmonicFactor` takes the value `1` if `χ.harmonicDegree = 0` and `0` otherwise. -/
theorem harmonicFactor_zero_right (χ : Grossencharacter K 𝔪) :
    χ.harmonicFactor 0 = if χ.harmonicDegree = 0 then 1 else 0 := by
  rw [harmonicFactor_eq_infinityType, harmonicDegree_eq_infinityType,
    ContinuousInfinityType.harmonicFactor_zero_right]

/-- Scaling by `mixedSpaceOfRealSpace r` multiplies `χ.harmonicFactor` by `∏_w r_w ^ P_w`. -/
theorem harmonicFactor_mixedSpaceOfRealSpace_mul (χ : Grossencharacter K 𝔪) (r : realSpace K)
    (x : mixedSpace K) :
    χ.harmonicFactor (mixedSpaceOfRealSpace r * x) =
      ((∏ w : InfinitePlace K, r w ^ χ.harmonicExponent w : ℝ) : ℂ) * χ.harmonicFactor x := by
  simp only [harmonicFactor_eq_infinityType,
    ContinuousInfinityType.harmonicFactor_mixedSpaceOfRealSpace_mul,
    harmonicExponent_eq_infinityType]

/-- The action of a unit `u` on `mixedSpace K` multiplies `χ.harmonicFactor` by its value at
`mixedEmbedding K u`. -/
theorem harmonicFactor_unit_smul (χ : Grossencharacter K 𝔪) (u : (𝓞 K)ˣ) (x : mixedSpace K) :
    χ.harmonicFactor (u • x) = χ.harmonicFactor (mixedEmbedding K u) * χ.harmonicFactor x := by
  simp only [harmonicFactor_eq_infinityType, ContinuousInfinityType.harmonicFactor_unit_smul]

/-- The archimedean parameter weight `∏_w y_w ^ (P_w / 2)` of Neukirch VII (8.2)–(8.3). -/
def archWeight (χ : Grossencharacter K 𝔪) (y : realSpace K) : ℝ :=
  ∏ w : InfinitePlace K, y w ^ ((χ.harmonicExponent w : ℝ) / 2)

/-- The defining equation of `Grossencharacter.archWeight`. -/
theorem archWeight_def (χ : Grossencharacter K 𝔪) (y : realSpace K) :
    χ.archWeight y = ∏ w : InfinitePlace K, y w ^ ((χ.harmonicExponent w : ℝ) / 2) :=
  (rfl)

/-- `Grossencharacter.archWeight` agrees with the `ContinuousInfinityType` parameter weight of
`χ.toHeckeCharacter.infinityType`. -/
theorem archWeight_eq_infinityType (χ : Grossencharacter K 𝔪) (y : realSpace K) :
    χ.archWeight y = χ.toHeckeCharacter.infinityType.archWeight y := by
  simp only [archWeight_def, ContinuousInfinityType.archWeight_def,
    harmonicExponent_eq_infinityType]

@[simp]
theorem archWeight_one (χ : Grossencharacter K 𝔪) : χ.archWeight 1 = 1 := by
  rw [archWeight_eq_infinityType, ContinuousInfinityType.archWeight_one]

/-- For nonnegative parameters, `χ.archWeight` is nonnegative. -/
theorem archWeight_nonneg (χ : Grossencharacter K 𝔪) {y : realSpace K} (hy : ∀ w, 0 ≤ y w) :
    0 ≤ χ.archWeight y := by
  rw [archWeight_eq_infinityType]
  exact χ.toHeckeCharacter.infinityType.archWeight_nonneg hy

/-- A common upper bound for nonnegative parameter coordinates bounds the archimedean weight. -/
theorem archWeight_le_of_le_const (χ : Grossencharacter K 𝔪) {y : realSpace K} {C : ℝ}
    (hy : ∀ w, 0 ≤ y w) (hC : ∀ w, y w ≤ C) :
    χ.archWeight y ≤ ∏ w : InfinitePlace K, C ^ ((χ.harmonicExponent w : ℝ) / 2) := by
  rw [archWeight_def]
  exact Finset.prod_le_prod₀ (fun w _ ↦ Real.rpow_nonneg (hy w) _)
    (fun w _ ↦ Real.rpow_le_rpow (hy w) (hC w) (by positivity))

/-- For positive parameters, `χ.archWeight` is strictly positive. -/
theorem archWeight_pos (χ : Grossencharacter K 𝔪) {y : realSpace K} (hy : ∀ w, 0 < y w) :
    0 < χ.archWeight y := by
  rw [archWeight_eq_infinityType]
  exact χ.toHeckeCharacter.infinityType.archWeight_pos hy

/-- `χ.archWeight` distributes over a product whose first factor is nonnegative, with no sign
condition on the second factor. -/
theorem archWeight_mul (χ : Grossencharacter K 𝔪) {y : realSpace K} (hy : ∀ w, 0 ≤ y w)
    (z : realSpace K) :
    χ.archWeight (y * z) = χ.archWeight y * χ.archWeight z := by
  simp only [archWeight_eq_infinityType, ContinuousInfinityType.archWeight_mul _ hy z]

/-- `χ.archWeight` commutes with coordinatewise parameter inversion. -/
theorem archWeight_inv (χ : Grossencharacter K 𝔪) (y : realSpace K) :
    χ.archWeight y⁻¹ = (χ.archWeight y)⁻¹ := by
  simp only [archWeight_eq_infinityType, ContinuousInfinityType.archWeight_inv]

/-- For nonnegative parameters, squaring `χ.archWeight y` gives `∏_w y_w ^ P_w`. -/
theorem archWeight_sq (χ : Grossencharacter K 𝔪) {y : realSpace K} (hy : ∀ w, 0 ≤ y w) :
    χ.archWeight y ^ 2 = ∏ w : InfinitePlace K, y w ^ χ.harmonicExponent w := by
  simp only [archWeight_eq_infinityType, ContinuousInfinityType.archWeight_sq _ hy,
    harmonicExponent_eq_infinityType]

/-- Under `unitScale u`, `χ.archWeight` multiplies by `∏_w |u_w| ^ P_w`. -/
theorem archWeight_unitScale (χ : Grossencharacter K 𝔪) (u : (𝓞 K)ˣ) (y : realSpace K) :
    χ.archWeight (unitScale u y) =
      (∏ w : InfinitePlace K, normAtPlace w (mixedEmbedding K u) ^ χ.harmonicExponent w) *
        χ.archWeight y := by
  simp only [archWeight_eq_infinityType, ContinuousInfinityType.archWeight_unitScale,
    harmonicExponent_eq_infinityType]

/-- When `harmonicDegree` vanishes, `archWeight` is identically `1`. -/
theorem archWeight_of_harmonicDegree_eq_zero {χ : Grossencharacter K 𝔪}
    (h : χ.harmonicDegree = 0) (y : realSpace K) : χ.archWeight y = 1 := by
  rw [archWeight_eq_infinityType]
  exact χ.toHeckeCharacter.infinityType.archWeight_of_harmonicDegree_eq_zero
    (χ.harmonicDegree_eq_infinityType ▸ h) y

/-- `archWeight` is continuous on `realSpace K`. -/
@[fun_prop]
theorem continuous_archWeight (χ : Grossencharacter K 𝔪) : Continuous χ.archWeight := by
  simpa only [funext χ.archWeight_eq_infinityType] using
    χ.toHeckeCharacter.infinityType.continuous_archWeight

/-- On any bounded surface set, `χ.archWeight` is uniformly bounded in norm. -/
theorem exists_archWeight_le_on_surface (χ : Grossencharacter K 𝔪)
    {D : Set (realSpace K)} (hD : Bornology.IsBounded D) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ x : normOneSurface K, (x : realSpace K) ∈ D →
      ‖(χ.archWeight (x : realSpace K) : ℂ)‖ ≤ W := by
  obtain ⟨S, hS, hsub⟩ := exists_isCompact_superset_preimage hD
  obtain ⟨W, hW⟩ := hS.exists_bound_of_continuousOn
    (Complex.continuous_ofReal.comp
      (χ.continuous_archWeight.comp continuous_subtypeVal)).continuousOn
  exact ⟨max W 0, le_max_right _ _, fun x hx ↦ (hW x (hsub hx)).trans (le_max_left _ _)⟩

/-- **Radial scaling of `archWeight`** (Neukirch VII (8.3)): for `0 ≤ t`, scaling by
`surfaceScale x t` multiplies `archWeight x` by `t ^ (Tr(p) / (2 [K : ℚ]))`. -/
theorem archWeight_surfaceScale (χ : Grossencharacter K 𝔪) (x : realSpace K) {t : ℝ}
    (ht : 0 ≤ t) :
    χ.archWeight (surfaceScale x t) =
      χ.archWeight x * t ^ ((χ.harmonicDegree : ℝ) / (2 * Module.finrank ℚ K)) := by
  simp only [archWeight_eq_infinityType, harmonicDegree_eq_infinityType]
  exact χ.toHeckeCharacter.infinityType.archWeight_surfaceScale x ht

/-! ### Constant term of Hecke's theta series -/

/-- Neukirch's `ε(χ)`: the constant term of the twisted theta series, equal to `1` when the finite
conductor `χ.toHeckeCharacter.finiteConductor` is trivial (`⊤`) and `χ.harmonicDegree = 0`, and `0`
otherwise. It uses `finiteConductor` rather than a full modulus conductor because odd norm powers
of `ℚ` have real places in their modulus discrepancy while still having `ε(χ) = 1`. -/
def heckeEpsilon (χ : Grossencharacter K 𝔪) : ℂ :=
  if χ.toHeckeCharacter.finiteConductor = ⊤ ∧ χ.harmonicDegree = 0 then 1 else 0

/-- The defining equation of `Grossencharacter.heckeEpsilon`. -/
theorem heckeEpsilon_def (χ : Grossencharacter K 𝔪) :
    χ.heckeEpsilon =
      if χ.toHeckeCharacter.finiteConductor = ⊤ ∧ χ.harmonicDegree = 0 then 1 else 0 :=
  (rfl)

/-- The constant term of the twisted theta series is either zero or one. -/
theorem heckeEpsilon_eq_zero_or_eq_one (χ : Grossencharacter K 𝔪) :
    χ.heckeEpsilon = 0 ∨ χ.heckeEpsilon = 1 := by
  rw [heckeEpsilon_def]
  split <;> simp

@[simp]
theorem heckeEpsilon_eq_one_iff (χ : Grossencharacter K 𝔪) :
    χ.heckeEpsilon = 1 ↔ χ.toHeckeCharacter.finiteConductor = ⊤ ∧ χ.harmonicDegree = 0 := by
  simp [heckeEpsilon_def]

/-- The archimedean weight fixes the constant term of the twisted theta series. -/
theorem archWeight_mul_heckeEpsilon (χ : Grossencharacter K 𝔪) (y : realSpace K) :
    (χ.archWeight y : ℂ) * χ.heckeEpsilon = χ.heckeEpsilon := by
  rcases χ.heckeEpsilon_eq_zero_or_eq_one with h | h
  · simp [h]
  have hdeg := (χ.heckeEpsilon_eq_one_iff.mp h).2
  simp [h, archWeight_def, χ.harmonicExponent_eq_zero_of_harmonicDegree_eq_zero hdeg]

@[simp]
theorem heckeEpsilon_eq_zero_iff (χ : Grossencharacter K 𝔪) :
    χ.heckeEpsilon = 0 ↔ χ.toHeckeCharacter.finiteConductor ≠ ⊤ ∨ χ.harmonicDegree ≠ 0 := by
  simp only [heckeEpsilon_def, ite_eq_right_iff, one_ne_zero, imp_false, not_and_or]

/-- When `χ.toHeckeCharacter.finiteConductor ≠ ⊤`, the constant term `χ.heckeEpsilon` vanishes. -/
theorem heckeEpsilon_eq_zero_of_finiteConductor_ne_top (χ : Grossencharacter K 𝔪)
    (h : χ.toHeckeCharacter.finiteConductor ≠ ⊤) : χ.heckeEpsilon = 0 :=
  χ.heckeEpsilon_eq_zero_iff.mpr (Or.inl h)

/-- When `χ.harmonicDegree ≠ 0`, the constant term `χ.heckeEpsilon` vanishes. -/
theorem heckeEpsilon_eq_zero_of_harmonicDegree_ne_zero (χ : Grossencharacter K 𝔪)
    (h : χ.harmonicDegree ≠ 0) : χ.heckeEpsilon = 0 :=
  χ.heckeEpsilon_eq_zero_iff.mpr (Or.inr h)

/-! ### Modulus independence and inverse symmetry -/

section Congruence

variable {𝔫 : Modulus K}

/-- Two presentations with the same underlying `HeckeCharacter` have the same `harmonicExponent`. -/
theorem harmonicExponent_congr {χ : Grossencharacter K 𝔪} {ψ : Grossencharacter K 𝔫}
    (h : χ.toHeckeCharacter = ψ.toHeckeCharacter) (w : InfinitePlace K) :
    χ.harmonicExponent w = ψ.harmonicExponent w := by
  rw [harmonicExponent_eq_infinityType, harmonicExponent_eq_infinityType, h]

/-- Two presentations with the same underlying `HeckeCharacter` have the same `harmonicDegree`. -/
theorem harmonicDegree_congr {χ : Grossencharacter K 𝔪} {ψ : Grossencharacter K 𝔫}
    (h : χ.toHeckeCharacter = ψ.toHeckeCharacter) :
    χ.harmonicDegree = ψ.harmonicDegree := by
  rw [harmonicDegree_eq_infinityType, harmonicDegree_eq_infinityType, h]

/-- Two presentations with the same underlying `HeckeCharacter` have the same `harmonicFactor`. -/
theorem harmonicFactor_congr {χ : Grossencharacter K 𝔪} {ψ : Grossencharacter K 𝔫}
    (h : χ.toHeckeCharacter = ψ.toHeckeCharacter) (x : mixedSpace K) :
    χ.harmonicFactor x = ψ.harmonicFactor x := by
  rw [harmonicFactor_eq_infinityType, harmonicFactor_eq_infinityType, h]

/-- Two presentations with the same underlying `HeckeCharacter` have the same `archWeight`. -/
theorem archWeight_congr {χ : Grossencharacter K 𝔪} {ψ : Grossencharacter K 𝔫}
    (h : χ.toHeckeCharacter = ψ.toHeckeCharacter) (y : realSpace K) :
    χ.archWeight y = ψ.archWeight y := by
  rw [archWeight_eq_infinityType, archWeight_eq_infinityType, h]

/-- Two presentations with the same underlying `HeckeCharacter` have the same `heckeEpsilon`. -/
theorem heckeEpsilon_congr {χ : Grossencharacter K 𝔪} {ψ : Grossencharacter K 𝔫}
    (h : χ.toHeckeCharacter = ψ.toHeckeCharacter) :
    χ.heckeEpsilon = ψ.heckeEpsilon := by
  rw [heckeEpsilon_def, heckeEpsilon_def, h, harmonicDegree_congr h]

/-- Inverting the underlying Hecke character preserves every local harmonic exponent. -/
theorem harmonicExponent_of_toHeckeCharacter_eq_inv {χ : Grossencharacter K 𝔪}
    {ψ : Grossencharacter K 𝔫} (h : ψ.toHeckeCharacter = χ.toHeckeCharacter⁻¹)
    (w : InfinitePlace K) :
    ψ.harmonicExponent w = χ.harmonicExponent w := by
  rw [harmonicExponent_eq_infinityType, harmonicExponent_eq_infinityType, h,
    HeckeCharacter.infinityType_inv, ContinuousInfinityType.neg_harmonicExponent]

/-- Inverting the underlying Hecke character preserves `harmonicDegree`. -/
theorem harmonicDegree_of_toHeckeCharacter_eq_inv {χ : Grossencharacter K 𝔪}
    {ψ : Grossencharacter K 𝔫} (h : ψ.toHeckeCharacter = χ.toHeckeCharacter⁻¹) :
    ψ.harmonicDegree = χ.harmonicDegree := by
  rw [harmonicDegree_eq_infinityType, harmonicDegree_eq_infinityType, h,
    HeckeCharacter.infinityType_inv, ContinuousInfinityType.neg_harmonicDegree]

/-- Inverting the underlying Hecke character conjugates `harmonicFactor`. -/
theorem harmonicFactor_of_toHeckeCharacter_eq_inv {χ : Grossencharacter K 𝔪}
    {ψ : Grossencharacter K 𝔫} (h : ψ.toHeckeCharacter = χ.toHeckeCharacter⁻¹)
    (x : mixedSpace K) :
    ψ.harmonicFactor x = conj (χ.harmonicFactor x) := by
  rw [harmonicFactor_eq_infinityType, harmonicFactor_eq_infinityType, h,
    HeckeCharacter.infinityType_inv, ContinuousInfinityType.neg_harmonicFactor]

/-- Inverting the underlying Hecke character preserves `archWeight`. -/
theorem archWeight_of_toHeckeCharacter_eq_inv {χ : Grossencharacter K 𝔪}
    {ψ : Grossencharacter K 𝔫} (h : ψ.toHeckeCharacter = χ.toHeckeCharacter⁻¹)
    (y : realSpace K) :
    ψ.archWeight y = χ.archWeight y := by
  rw [archWeight_eq_infinityType, archWeight_eq_infinityType, h,
    HeckeCharacter.infinityType_inv, ContinuousInfinityType.neg_archWeight]

/-- Inverting the underlying Hecke character preserves `heckeEpsilon`. -/
theorem heckeEpsilon_of_toHeckeCharacter_eq_inv {χ : Grossencharacter K 𝔪}
    {ψ : Grossencharacter K 𝔫} (h : ψ.toHeckeCharacter = χ.toHeckeCharacter⁻¹) :
    ψ.heckeEpsilon = χ.heckeEpsilon := by
  rw [heckeEpsilon_def, heckeEpsilon_def, h, HeckeCharacter.finiteConductor_inv,
    harmonicDegree_of_toHeckeCharacter_eq_inv h]

end Congruence

/-! ### Hecke's Fourier lemma, Poisson summation, and gamma integral -/

/-- Uniformly over all positive parameters, the archimedean weight times the harmonic
Gaussian of `χ` is bounded in norm by a constant times the Gaussian at half the parameter. -/
theorem exists_norm_archWeight_mul_harmonicFactor_mul_archGaussian_le
    (χ : Grossencharacter K 𝔪) :
    ∃ C ≥ 0, ∀ (y : realSpace K), (∀ w, 0 < y w) → ∀ x : mixedSpace K,
      ‖(χ.archWeight y : ℂ) * χ.harmonicFactor x * archGaussian y x‖ ≤
        C * ‖archGaussian ((1 / 2 : ℝ) • y) x‖ := by
  classical
  let f := harmonicArchGaussianSchwartz χ.toHeckeCharacter.infinityType
    (fun _ ↦ 1 / 2) (fun _ ↦ by norm_num)
  refine ⟨SchwartzMap.seminorm ℝ 0 0 f, apply_nonneg _ _, fun y hy x ↦ ?_⟩
  let z := archGaussianDilation y hy x
  have hpoly : χ.harmonicFactor z = (χ.archWeight y : ℂ) * χ.harmonicFactor x := by
    simp only [z, archGaussianDilation_apply, harmonicFactor_mixedSpaceOfRealSpace_mul,
      archWeight_def, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (hy _).le, one_div, inv_mul_eq_div]
  have hhalf : archGaussian (fun _ ↦ 1 / 2) z = archGaussian ((1 / 2 : ℝ) • y) x := by
    simp only [z, archGaussian_apply, normAtPlace_archGaussianDilation_sq, Pi.smul_apply,
      smul_eq_mul, mul_assoc]
  have hsplit : archGaussian y x =
      archGaussian (fun _ ↦ 1 / 2) z * archGaussian ((1 / 2 : ℝ) • y) x := by
    rw [← hhalf, ← archGaussian_one_archGaussianDilation y hy, archGaussian_one,
      archGaussian_const, mixedGaussian_apply, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  rw [← hpoly, hsplit, ← mul_assoc, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  simpa only [f, harmonicArchGaussianSchwartz_apply, harmonicFactor_eq_infinityType] using
    SchwartzMap.norm_le_seminorm ℝ f z

/-- For positive parameters `y`, a shifted harmonic-weighted archimedean Gaussian of `χ` is
summable over any discrete `ℤ`-submodule of `mixedSpace K`. -/
theorem summable_harmonicFactor_mul_archGaussian_add (χ : Grossencharacter K 𝔪)
    (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L] (y : realSpace K) (hy : ∀ w, 0 < y w)
    (v : mixedSpace K) :
    Summable fun x : L ↦ χ.harmonicFactor (v + x) * archGaussian y (v + x) := by
  simp_rw [harmonicFactor_eq_infinityType]
  exact TauCeti.LFunctions.summable_harmonicFactor_mul_archGaussian_add
    χ.toHeckeCharacter.infinityType L y hy v

/-- For positive parameters `y`, `χ.harmonicFactor x * archGaussian y x` is summable over any
discrete `ℤ`-submodule of `mixedSpace K`. -/
theorem summable_harmonicFactor_mul_archGaussian (χ : Grossencharacter K 𝔪)
    (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L] (y : realSpace K) (hy : ∀ w, 0 < y w) :
    Summable fun x : L ↦ χ.harmonicFactor x * archGaussian y x := by
  simpa using χ.summable_harmonicFactor_mul_archGaussian_add L y hy 0

open scoped Classical in
/-- Over a full lattice `L` of `mixedSpace K`, the shifted harmonic-weighted archimedean Gaussian of
`χ` is summable if and only if every parameter coordinate `y w` is positive. -/
theorem summable_harmonicFactor_mul_archGaussian_add_iff (χ : Grossencharacter K 𝔪)
    (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L] [IsZLattice ℝ L]
    (y : realSpace K) (v : mixedSpace K) :
    (Summable fun x : L ↦ χ.harmonicFactor (v + x) * archGaussian y (v + x)) ↔ ∀ w, 0 < y w := by
  simp_rw [harmonicFactor_eq_infinityType]
  exact TauCeti.LFunctions.summable_harmonicFactor_mul_archGaussian_add_iff
    χ.toHeckeCharacter.infinityType L y v

open scoped Classical in
/-- Over a full lattice `L` of `mixedSpace K`, `χ.harmonicFactor x * archGaussian y x` is summable
if and only if every parameter coordinate `y w` is positive. -/
theorem summable_harmonicFactor_mul_archGaussian_iff (χ : Grossencharacter K 𝔪)
    (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L] [IsZLattice ℝ L] (y : realSpace K) :
    (Summable fun x : L ↦ χ.harmonicFactor x * archGaussian y x) ↔ ∀ w, 0 < y w := by
  simpa using χ.summable_harmonicFactor_mul_archGaussian_add_iff L y 0

/-- **Hecke's Fourier eigenfunction lemma at parameter `1`** for a presented algebraic Hecke
character `χ`. -/
theorem mixedFourier_harmonicFactor_mul_archGaussian_one (χ : Grossencharacter K 𝔪)
    (ξ : mixedSpace K) :
    mixedFourier K (fun x ↦ χ.harmonicFactor x * archGaussian 1 x) ξ =
      (-I) ^ χ.harmonicDegree * χ.harmonicFactor ξ * archGaussian 1 ξ := by
  simp_rw [harmonicFactor_eq_infinityType, harmonicDegree_eq_infinityType]
  exact TauCeti.LFunctions.mixedFourier_harmonicFactor_mul_archGaussian_one
    χ.toHeckeCharacter.infinityType ξ

/-- **Hecke's Fourier eigenfunction lemma** (Neukirch VII (3.5)–(3.6) at `z = i y`): for every
presented algebraic Hecke character `χ` and positive parameter vector `y`, `χ.harmonicFactor` times
`archGaussian y` transforms under `mixedFourier K` into `χ.harmonicFactor` times `archGaussian y⁻¹`
multiplied by `(-i) ^ χ.harmonicDegree * N(y)^(-1/2) * ∏_w y_w^(-P_w)`. -/
theorem mixedFourier_harmonicFactor_mul_archGaussian (χ : Grossencharacter K 𝔪)
    (y : realSpace K) (hy : ∀ w, 0 < y w) (ξ : mixedSpace K) :
    mixedFourier K (fun x ↦ χ.harmonicFactor x * archGaussian y x) ξ =
      (-I) ^ χ.harmonicDegree * (((√(archNorm y))⁻¹ : ℝ) : ℂ) *
        ((∏ w : InfinitePlace K, (y w)⁻¹ ^ χ.harmonicExponent w : ℝ) : ℂ) *
        χ.harmonicFactor ξ * archGaussian y⁻¹ ξ := by
  simp_rw [harmonicFactor_eq_infinityType, harmonicDegree_eq_infinityType,
    harmonicExponent_eq_infinityType]
  exact TauCeti.LFunctions.mixedFourier_harmonicFactor_mul_archGaussian
    χ.toHeckeCharacter.infinityType y hy ξ

open scoped Classical in
/-- Shifted Poisson summation for `χ.harmonicFactor * archGaussian y` over a full lattice `L` of
`mixedSpace K` (when any coordinate `y w ≤ 0`, both series fail to converge absolutely and vanish).
-/
theorem tsum_harmonicFactor_mul_archGaussian_add_eq_mixedDual (χ : Grossencharacter K 𝔪)
    (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L] [IsZLattice ℝ L]
    (y : realSpace K) (v : mixedSpace K) :
    ∑' ℓ : L, χ.harmonicFactor (v + ℓ) * archGaussian y (v + ℓ) =
      (ZLattice.covolume L : ℂ)⁻¹ * (-I) ^ χ.harmonicDegree * (((√(archNorm y))⁻¹ : ℝ) : ℂ) *
        ((∏ w : InfinitePlace K, (y w)⁻¹ ^ χ.harmonicExponent w : ℝ) : ℂ) *
        ∑' m : mixedDual K L,
          χ.harmonicFactor m * archGaussian y⁻¹ m * cexp (2 * π * I * mixedInner K v m) := by
  simp_rw [harmonicFactor_eq_infinityType, harmonicDegree_eq_infinityType,
    harmonicExponent_eq_infinityType]
  exact TauCeti.LFunctions.tsum_harmonicFactor_mul_archGaussian_add_eq_mixedDual
    χ.toHeckeCharacter.infinityType L y v

open scoped Classical in
/-- Poisson summation for `χ.harmonicFactor * archGaussian y` over a full lattice `L` of
`mixedSpace K` at shift `0`. -/
theorem tsum_harmonicFactor_mul_archGaussian_eq_mixedDual (χ : Grossencharacter K 𝔪)
    (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L] [IsZLattice ℝ L]
    (y : realSpace K) :
    ∑' ℓ : L, χ.harmonicFactor ℓ * archGaussian y ℓ =
      (ZLattice.covolume L : ℂ)⁻¹ * (-I) ^ χ.harmonicDegree * (((√(archNorm y))⁻¹ : ℝ) : ℂ) *
        ((∏ w : InfinitePlace K, (y w)⁻¹ ^ χ.harmonicExponent w : ℝ) : ℂ) *
        ∑' m : mixedDual K L, χ.harmonicFactor m * archGaussian y⁻¹ m := by
  simpa [← mixedInnerBilin_apply] using
    χ.tsum_harmonicFactor_mul_archGaussian_add_eq_mixedDual L y 0

/-- For `x` of nonzero norm and `s` in the local convergence half-plane
`∀ w, 0 < mult w * Re s + P_w`, `archGaussian y x * χ.archWeight y * N(y)^(s / 2)` is integrable
over `archHaar K`. -/
theorem integrable_archGaussian_mul_archWeight_mul_archNorm_cpow (χ : Grossencharacter K 𝔪)
    {x : mixedSpace K} (hx : mixedEmbedding.norm x ≠ 0) {s : ℂ}
    (hs : ∀ w : InfinitePlace K, 0 < (mult w : ℝ) * s.re + χ.harmonicExponent w) :
    Integrable (fun y ↦ archGaussian y x * (χ.archWeight y : ℂ) * (archNorm y : ℂ) ^ (s / 2))
      (archHaar K) := by
  simp_rw [archWeight_eq_infinityType]
  refine TauCeti.LFunctions.integrable_archGaussian_mul_archWeight_mul_archNorm_cpow
    χ.toHeckeCharacter.infinityType hx fun w ↦ ?_
  simpa only [← harmonicExponent_eq_infinityType] using hs w

/-- **The weighted archimedean gamma integral** for a presented algebraic Hecke character `χ` on the
half-plane `∀ w, 0 < mult w * Re s + P_w` (when `mixedEmbedding.norm x = 0`, both sides vanish). -/
theorem integral_archGaussian_mul_archWeight_mul_archNorm_cpow (χ : Grossencharacter K 𝔪)
    (x : mixedSpace K) {s : ℂ}
    (hs : ∀ w : InfinitePlace K, 0 < (mult w : ℝ) * s.re + χ.harmonicExponent w) :
    ∫ y, archGaussian y x * (χ.archWeight y : ℂ) * (archNorm y : ℂ) ^ (s / 2) ∂archHaar K =
      (∏ w : InfinitePlace K, Gammaℝ (mult w * s + χ.harmonicExponent w)) *
        ((∏ w : InfinitePlace K, normAtPlace w x ^ χ.harmonicExponent w : ℝ) : ℂ)⁻¹ *
        (mixedEmbedding.norm x : ℂ) ^ (-s) := by
  simp_rw [archWeight_eq_infinityType, harmonicExponent_eq_infinityType]
  refine TauCeti.LFunctions.integral_archGaussian_mul_archWeight_mul_archNorm_cpow
    χ.toHeckeCharacter.infinityType x fun w ↦ ?_
  simpa only [← harmonicExponent_eq_infinityType] using hs w

/-! ### Archimedean sign and phase cancellation on `Kˣ` and `(𝓞 K)ˣ` -/

private theorem unitaryPart_real_mul_pow (χ : Grossencharacter K 𝔪)
    (w : {w : InfinitePlace K // w.IsReal}) (x : Kˣ) :
    (χ.toHeckeCharacter.unitaryPart.infiniteComponent w.val
        (Units.map (algebraMap K w.val.Completion).toMonoidHom x) : ℂ) *
      (((mixedEmbedding K (x : K)).1 w : ℝ) : ℂ) ^
        (χ.toHeckeCharacter.infinityType.realParity w).val =
      ((normAtPlace w.val (mixedEmbedding K (x : K)) ^ χ.harmonicExponent w.val : ℝ) : ℂ) := by
  rw [HeckeCharacter.infiniteComponent_map_algebraMap_eq_realComponent,
    HeckeCharacter.realComponent_eq, χ.infinityType_unitaryPart]
  simp only [Pi.zero_apply, TauCeti.realUnitsCharacter_zero_left]
  rw [mixedEmbedding_apply_isReal, normAtPlace_apply_of_isReal w.property,
      mixedEmbedding_apply_isReal,
    Real.norm_eq_abs, χ.harmonicExponent_of_isReal w.property]
  have hr0 : embedding_of_isReal w.property (x : K) ≠ 0 := (map_ne_zero _).mpr x.ne_zero
  have hpar := (χ.toHeckeCharacter.infinityType.realParity w).val_lt
  interval_cases (χ.toHeckeCharacter.infinityType.realParity w).val
  · simp
  · simp only [pow_one, TauCeti.coe_realSignCharacter_apply, Units.coe_map,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
    rcases lt_or_gt_of_ne hr0 with hlt | hgt
    · simp [sign_neg hlt, abs_of_neg hlt]
    · simp [sign_pos hgt, abs_of_pos hgt]

private theorem unitaryPart_complex_mul_monomial (χ : Grossencharacter K 𝔪)
    (w : {w : InfinitePlace K // w.IsComplex}) (x : Kˣ) :
    (χ.toHeckeCharacter.unitaryPart.infiniteComponent w.val
        (Units.map (algebraMap K w.val.Completion).toMonoidHom x) : ℂ) *
      TauCeti.complexHarmonicMonomial
        ((AlgebraicInfinityType.toContinuous χ.infinityType).complexAngularFrequency w)
        ((mixedEmbedding K (x : K)).2 w) =
      ((normAtPlace w.val (mixedEmbedding K (x : K)) ^ χ.harmonicExponent w.val : ℝ) : ℂ) := by
  rw [HeckeCharacter.infiniteComponent_map_algebraMap_eq_complexComponent,
    HeckeCharacter.complexComponent_eq, χ.infinityType_unitaryPart]
  simp only [Pi.zero_apply, TauCeti.coe_complexUnitsCharacter_apply, cpow_zero, one_mul,
    Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
  rw [mixedEmbedding_apply_isComplex, TauCeti.angular_mul_complexHarmonicMonomial,
    normAtPlace_apply_of_isComplex w.property, mixedEmbedding_apply_isComplex,
    χ.harmonicExponent_eq_infinityType,
    ContinuousInfinityType.harmonicExponent_eq_of_agreesOnIdentityComponent
      χ.agreesOnIdentityComponent w.property,
    ContinuousInfinityType.harmonicExponent_of_isComplex _ w.property, ofReal_pow]

/-- **Archimedean sign and phase cancellation on `Kˣ`**: for any `x : Kˣ`, multiplying the product
of the archimedean components of `χ.toHeckeCharacter.unitaryPart` at `x` by
`χ.harmonicFactor (mixedEmbedding K x)` cancels all real signs and complex angular phases, leaving
`∏_w |x_w| ^ P_w`. -/
theorem prod_unitaryPart_infiniteComponent_mul_harmonicFactor (χ : Grossencharacter K 𝔪)
    (x : Kˣ) :
    (∏ w : InfinitePlace K,
        (χ.toHeckeCharacter.unitaryPart.infiniteComponent w
          (Units.map (algebraMap K w.Completion).toMonoidHom x) : ℂ)) *
      χ.harmonicFactor (mixedEmbedding K (x : K)) =
      ((∏ w : InfinitePlace K,
        normAtPlace w (mixedEmbedding K (x : K)) ^ χ.harmonicExponent w : ℝ) : ℂ) := by
  classical
  rw [InfinitePlace.prod_eq_prod_mul_prod, χ.harmonicFactor_def,
    mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    InfinitePlace.prod_eq_prod_mul_prod, ofReal_mul, ofReal_prod, ofReal_prod]
  congr 1
  · exact Finset.prod_congr rfl fun w _ ↦ unitaryPart_real_mul_pow χ w x
  · exact Finset.prod_congr rfl fun w _ ↦ unitaryPart_complex_mul_monomial χ w x

/-- **Archimedean sign and phase cancellation on global units**: for any integer unit `u : (𝓞 K)ˣ`,
multiplying the product of the archimedean components of `χ.toHeckeCharacter` at `u` by
`χ.harmonicFactor (mixedEmbedding K u)` yields `∏_w |u_w| ^ P_w`. At `u = -1` for an odd character
modulo `4∞`, both factors are `-1` and their product is `1`. -/
theorem prod_infiniteComponent_unit_mul_harmonicFactor (χ : Grossencharacter K 𝔪) (u : (𝓞 K)ˣ) :
    (∏ w : InfinitePlace K,
        (χ.toHeckeCharacter.infiniteComponent w
          (Units.map (algebraMap K w.Completion).toMonoidHom
            (Units.map (algebraMap (𝓞 K) K).toMonoidHom u)) : ℂ)) *
      χ.harmonicFactor (mixedEmbedding K (u : K)) =
      ((∏ w : InfinitePlace K,
        normAtPlace w (mixedEmbedding K (u : K)) ^ χ.harmonicExponent w : ℝ) : ℂ) := by
  set x : Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom u
  have hx : (x : K) = algebraMap (𝓞 K) K u := rfl
  have hnorm_one :
      (∏ w : InfinitePlace K,
          ((HeckeCharacter.normPow K χ.toHeckeCharacter.shift).infiniteComponent w
            (Units.map (algebraMap K w.Completion).toMonoidHom x) : ℂ)) = 1 := by
    simp_rw [HeckeCharacter.coe_infiniteComponent_normPow_apply]
    have hcoord (w : InfinitePlace K) :
        (completionNormalizedAbsValue w
          (Units.map (algebraMap K w.Completion).toMonoidHom x) : ℝ) =
          normAtPlace w (mixedEmbedding K (u : K)) ^ mult w := by
      simp [x, normAtPlace_apply]
    simp_rw [hcoord]
    rw [← TauCeti.ofReal_prod_cpow _ fun w _ ↦ pow_nonneg (normAtPlace_nonneg w _) _,
      ← mixedEmbedding.norm_apply, norm_unit, ofReal_one, one_cpow]
  conv_lhs =>
    rw [← χ.toHeckeCharacter.unitaryPart_mul_normPow_shift]
  simp only [HeckeCharacter.infiniteComponent_mul, ContinuousMonoidHom.mul_apply,
    Units.val_mul, Finset.prod_mul_distrib, hnorm_one, mul_one, ← hx]
  exact χ.prod_unitaryPart_infiniteComponent_mul_harmonicFactor x

/-! ### Specializations to ray class characters -/

/-- For a ray class character `η`, `harmonicExponent` vanishes at every complex place `w`. -/
theorem harmonicExponent_ofRayClassCharacter_of_isComplex (η : RayClassCharacter 𝔪)
    {w : InfinitePlace K} (hw : w.IsComplex) :
    (ofRayClassCharacter η).harmonicExponent w = 0 := by
  simp [hw]

/-- For a ray class character `η`, `harmonicExponent` at a real place `w` is `1` if and only if `w`
lies in the infinite part of the conductor of `HeckeCharacter.ofRayClassCharacter 𝔪 η`. -/
theorem harmonicExponent_ofRayClassCharacter_eq_one_iff (η : RayClassCharacter 𝔪)
    {w : InfinitePlace K} (hw : w.IsReal) :
    (ofRayClassCharacter η).harmonicExponent w = 1 ↔
      ⟨w, hw⟩ ∈
        ((HeckeCharacter.ofRayClassCharacter 𝔪 η).conductor
          (HeckeCharacter.isFiniteOrder_ofRayClassCharacter η)).infinitePart := by
  rw [(ofRayClassCharacter η).harmonicExponent_of_isReal hw, toHeckeCharacter_ofRayClassCharacter,
    HeckeCharacter.mem_conductor_infinitePart_iff]
  generalize (HeckeCharacter.ofRayClassCharacter 𝔪 η).infinityType.realParity ⟨w, hw⟩ = ε
  revert ε
  decide

@[simp]
theorem harmonicExponent_ofRayClassCharacter_one (w : InfinitePlace K) :
    (ofRayClassCharacter (1 : RayClassCharacter 𝔪)).harmonicExponent w = 0 := by
  rw [harmonicExponent_eq_infinityType, toHeckeCharacter_ofRayClassCharacter, map_one,
    HeckeCharacter.infinityType_one, ContinuousInfinityType.zero_harmonicExponent]

@[simp]
theorem harmonicDegree_ofRayClassCharacter_one :
    (ofRayClassCharacter (1 : RayClassCharacter 𝔪)).harmonicDegree = 0 := by
  simp [harmonicDegree_def]

@[simp]
theorem harmonicFactor_ofRayClassCharacter_one (x : mixedSpace K) :
    (ofRayClassCharacter (1 : RayClassCharacter 𝔪)).harmonicFactor x = 1 := by
  rw [harmonicFactor_eq_infinityType, toHeckeCharacter_ofRayClassCharacter, map_one,
    HeckeCharacter.infinityType_one, ContinuousInfinityType.zero_harmonicFactor]

@[simp]
theorem archWeight_ofRayClassCharacter_one (y : realSpace K) :
    (ofRayClassCharacter (1 : RayClassCharacter 𝔪)).archWeight y = 1 := by
  rw [archWeight_eq_infinityType, toHeckeCharacter_ofRayClassCharacter, map_one,
    HeckeCharacter.infinityType_one, ContinuousInfinityType.zero_archWeight]

@[simp]
theorem heckeEpsilon_ofRayClassCharacter_one :
    (ofRayClassCharacter (1 : RayClassCharacter 𝔪)).heckeEpsilon = 1 := by
  rw [heckeEpsilon_eq_one_iff, toHeckeCharacter_ofRayClassCharacter, map_one]
  exact ⟨HeckeCharacter.finiteConductor_one, harmonicDegree_ofRayClassCharacter_one⟩

end Grossencharacter

end TauCeti.LFunctions
