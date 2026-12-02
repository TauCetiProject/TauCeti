/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Local.ZeroClass
public import TauCeti.Analysis.PDE.Vortex.Divisor.JointSmooth
public import TauCeti.Analysis.Polynomial.Monic.UniversalSection
import TauCeti.Analysis.Polynomial.Monic.OfCoeff

/-!
# The universal plane vortex section and the universal divisor

For `c ∈ ℂᵐ`, the coefficients of the monic polynomial `P_c = TauCeti.Polynomial.monicOfCoeff c`
and so the elementary symmetric coordinates of a point of `Sym ℂ m`, Taubes's normalized plane
vortex `y_c` (`TauCeti.Vortex.normalizedVortex`) is the framed vortex with zero divisor the roots
of `P_c`, collisions included. Its sections form the **universal vortex section**

`α(c, w) = α_{y_c}(w)`

(`TauCeti.Vortex.universalVortexSection`), a continuous function on `ℂᵐ × ℂ`, jointly smooth by
`TauCeti.Vortex.contDiff_normalizedVortex_uncurry`. This file identifies its zeros, with their
multiplicities, with the universal divisor of `Sym ℂ m × ℂ`, the pairs `(D, w)` with `w` a point
of `D`.

The section of `y_c` is `g_c e^(u_c) P_c`, for the unitary end-normalizing gauge `g_c`
(`TauCeti.Vortex.polynomialGauge`) and the real amplitude `u_c`
(`TauCeti.Vortex.sectionValue_normalizedVortex`), so the universal vortex section is
a nowhere vanishing multiple of the universal section `(c, w) ↦ P_c(w)`
(`TauCeti.Vortex.exists_universalVortexSection_eq_mul`), the canonical section of the universal
divisor (`TauCeti.Polynomial.universalSection`). Hence:

* the universal vortex section vanishes exactly on the universal divisor
  (`TauCeti.Vortex.universalVortexSection_coeffEquiv_eq_zero_iff`);
* it has the same zero charge as the universal section along every disc
  (`TauCeti.Vortex.zeroCharge_universalVortexSection`), so along the round disc `B(a, ρ)` of the
  fibre over `c` it counts the zeros of `y_c` in that disc with multiplicity
  (`TauCeti.Vortex.zeroCharge_universalVortexSection_eq_card_filter_roots`), and it vanishes with
  multiplicity one along the universal divisor
  (`TauCeti.Vortex.zeroCharge_universalVortexSection_add_single_zero`);
* it has the same zero class as the universal section
  (`TauCeti.Vortex.zeroClass_universalVortexSection`), the relative Euler class of the section in
  the cohomology of `ℂᵐ × ℂ` relative to the complement of the universal divisor.

So the vortex map, which sends a vortex to its zero divisor, compares the zero divisor of the
universal vortex section with the universal divisor as weighted divisors and as classes, not only
fibre by fibre. In a family of vortices inserted along the normal planes of a curve, the
configurations of `m` points in each normal plane are read in these coordinates, and the
universal vortex section is the local model of the section `α` whose zero divisor is the weighted
universal divisor of the family.

## Main definitions

* `TauCeti.Vortex.universalVortexSection m`: the section `(c, w) ↦ α_{y_c}(w)`.

## Main results

* `TauCeti.Vortex.exists_universalVortexSection_eq_mul`: it is a nowhere vanishing multiple of the
  universal section.
* `TauCeti.Vortex.zeroCharge_universalVortexSection`,
  `TauCeti.Vortex.zeroClass_universalVortexSection`: it has the zero charges and the zero class of
  the universal section.

## References

* C. H. Taubes, *Arbitrary N-vortex solutions to the first order Ginzburg–Landau equations*,
  Comm. Math. Phys. 72 (1980), 277–292.
* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609.
-/

public section

open Polynomial Metric TauCeti.Polynomial
open scoped Complex.UnitDisc

namespace TauCeti.Vortex

variable (m : ℕ)

/-- The **universal vortex section** `(c, w) ↦ α_{y_c}(w)` on `ℂᵐ × ℂ`: the section of the
normalized plane vortex `y_c` with zero divisor the roots of `P_c = monicOfCoeff c`, at the point
`w`. -/
noncomputable def universalVortexSection : C((Fin m → ℂ) × ℂ, ℂ) where
  toFun p := sectionValue (normalizedVortex p.1) p.2
  continuous_toFun := by
    have h := (contDiff_normalizedVortex_uncurry (m := m)).continuous
    simp only [sectionValue_apply]
    fun_prop

variable {m}

@[simp]
theorem universalVortexSection_apply (c : Fin m → ℂ) (w : ℂ) :
    universalVortexSection m (c, w) = sectionValue (normalizedVortex c) w :=
  (rfl)

/-- The section of the normalized vortex `y_c` is `g_c e^(u_c) P_c`, for the unitary gauge
`g_c = polynomialGauge c` and the real amplitude `u_c`. -/
theorem sectionValue_normalizedVortex (c : Fin m → ℂ) (w : ℂ) :
    sectionValue (normalizedVortex c) w =
      ((polynomialGauge c w : ℂ) * (Real.exp (backgroundAmplitude (monicOfCoeff c).eval w +
        reducedSolution (monicOfCoeff c) w) : ℂ)) * (monicOfCoeff c).eval w := by
  rw [normalizedVortex_def, sectionValue_gaugeTransform, sectionValue_polynomialVortex, mul_assoc]

/-- **The universal vortex section is a unit multiple of the universal section.** The section of
`y_c` at `w` is `g_c(w) e^(u_c(w)) P_c(w)` for a unitary gauge `g_c` and a real amplitude `u_c`,
both continuous in `(c, w)`. -/
theorem exists_universalVortexSection_eq_mul :
    ∃ u : C((Fin m → ℂ) × ℂ, ℂ), (∀ p, u p ≠ 0) ∧
      universalVortexSection m = u * universalSection ℂ m := by
  have hamp : Continuous fun p : (Fin m → ℂ) × ℂ ↦
      backgroundAmplitude (monicOfCoeff p.1).eval p.2 + reducedSolution (monicOfCoeff p.1) p.2 :=
    ((contDiff_parametric_backgroundAmplitude (f := fun c w ↦ (monicOfCoeff c).eval w)
      (contDiff_universalSection (n := ⊤).restrict_scalars ℝ)).continuous).add
      contDiff_reducedSolution_monicOfCoeff.continuous
  refine ⟨⟨fun p ↦ (polynomialGauge p.1 p.2 : ℂ) *
      (Real.exp (backgroundAmplitude (monicOfCoeff p.1).eval p.2 +
        reducedSolution (monicOfCoeff p.1) p.2) : ℂ),
    contDiff_polynomialGauge.continuous.mul
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp hamp))⟩,
    fun p ↦ mul_ne_zero (Circle.coe_ne_zero _) (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'), ?_⟩
  ext ⟨c, w⟩
  exact sectionValue_normalizedVortex c w

/-- The universal vortex section vanishes exactly where the universal section does. -/
theorem universalVortexSection_eq_zero_iff_universalSection_eq_zero (p : (Fin m → ℂ) × ℂ) :
    universalVortexSection m p = 0 ↔ universalSection ℂ m p = 0 := by
  obtain ⟨u, hu, h⟩ := exists_universalVortexSection_eq_mul (m := m)
  rw [h, ContinuousMap.mul_apply, mul_eq_zero, or_iff_right (hu _)]

/-- The universal vortex section vanishes at `(c, w)` exactly when `w` is a root of `P_c`. -/
theorem universalVortexSection_eq_zero_iff {c : Fin m → ℂ} {w : ℂ} :
    universalVortexSection m (c, w) = 0 ↔ w ∈ (monicOfCoeff c).roots := by
  rw [universalVortexSection_eq_zero_iff_universalSection_eq_zero, universalSection_eq_zero_iff]

/-- **The zero set of the universal vortex section is the universal divisor.** In the elementary
symmetric chart of `Sym ℂ m`, the section of the vortex with divisor `D` vanishes at `w` exactly
when `w` is a point of `D`. -/
theorem universalVortexSection_coeffEquiv_eq_zero_iff {D : Sym ℂ m} {w : ℂ} :
    universalVortexSection m (Sym.coeffEquiv ℂ m D, w) = 0 ↔ w ∈ D := by
  rw [universalVortexSection_eq_zero_iff, ← universalSection_eq_zero_iff,
    universalSection_coeffEquiv_eq_zero_iff]

/-- **The universal vortex section has the zero charges of the universal section.** Along every
disc in `ℂᵐ × ℂ`, the zeros of the universal vortex section and of the universal section have the
same total multiplicity. -/
theorem zeroCharge_universalVortexSection (σ : C(𝔻, (Fin m → ℂ) × ℂ)) :
    (universalVortexSection m).zeroCharge σ = (universalSection ℂ m).zeroCharge σ := by
  obtain ⟨u, hu, h⟩ := exists_universalVortexSection_eq_mul (m := m)
  rw [h, ContinuousMap.zeroCharge_mul_left _ fun z ↦ hu (σ z)]

open scoped Classical in
/-- **The zero charges of a vortex count its zeros.** The zero charge of the universal vortex
section along a round disc `z ↦ (c, a + ρ z)` in the fibre over `c` is the number of zeros of the
vortex `y_c` in the disc `B(a, ρ)`, the roots of `P_c` there, counted with multiplicity. -/
theorem zeroCharge_universalVortexSection_eq_card_filter_roots {σ : C(𝔻, (Fin m → ℂ) × ℂ)}
    {c : Fin m → ℂ} {a : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hσ : ∀ z : 𝔻, σ z = (c, a + ρ * z)) :
    (universalVortexSection m).zeroCharge σ =
      ((monicOfCoeff c).roots.filter (· ∈ ball a ρ)).card := by
  rw [zeroCharge_universalVortexSection, zeroCharge_universalSection_eq_card_filter_roots hρ hσ]

/-- **The universal vortex section vanishes to order one on the universal divisor.** At a zero
`(c, w)` of the universal vortex section, `m ≥ 1`, the disc `z ↦ (c + ρ z e₀, w)` moving the
constant coefficient, `ρ ≠ 0`, has zero charge one. -/
theorem zeroCharge_universalVortexSection_add_single_zero {n : ℕ}
    {σ : C(𝔻, (Fin (n + 1) → ℂ) × ℂ)} {c : Fin (n + 1) → ℂ} {w : ℂ}
    (h : universalVortexSection (n + 1) (c, w) = 0) {ρ : ℂ} (hρ : ρ ≠ 0)
    (hσ : ∀ z : 𝔻, σ z = (c + Pi.single 0 (ρ * z), w)) :
    (universalVortexSection (n + 1)).zeroCharge σ = 1 := by
  rw [universalVortexSection_eq_zero_iff, ← universalSection_eq_zero_iff] at h
  rw [zeroCharge_universalVortexSection, zeroCharge_universalSection_add_single_zero h hρ hσ]

/-- **The universal vortex section has the zero class of the universal section.** Relative to the
complement of any set `Z` containing the universal divisor, the zero classes of the universal
vortex section and of the universal section in `H²(ℂᵐ × ℂ, ℂᵐ × ℂ ∖ Z; ℤ)` agree. -/
theorem zeroClass_universalVortexSection {Z : Set ((Fin m → ℂ) × ℂ)}
    (hZ : ∀ p ∉ Z, universalSection ℂ m p ≠ 0) :
    (universalVortexSection m).zeroClass (fun p hp ↦
        (universalVortexSection_eq_zero_iff_universalSection_eq_zero p).not.2 (hZ p hp)) =
      (universalSection ℂ m).zeroClass hZ := by
  obtain ⟨u, hu, h⟩ := exists_universalVortexSection_eq_mul (m := m)
  simp only [h]
  exact ContinuousMap.zeroClass_mul_left u _ hu hZ

end TauCeti.Vortex
