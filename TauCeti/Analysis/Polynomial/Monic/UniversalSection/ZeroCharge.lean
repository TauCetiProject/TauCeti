/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.Monic.UniversalSection
public import TauCeti.Geometry.Symplectic.Manifold.ZeroCharge
import TauCeti.Analysis.Polynomial.ZeroCharge

/-!
# Zero charges of the universal section

This file computes the zero multiplicities of the universal section `F(c, w) = P_c(w)`
(`TauCeti.Polynomial.universalSection`), the canonical section of the universal divisor of
`Sym ℂ m × ℂ`, read through the zero charges of discs (`ContinuousMap.zeroCharge`), the number of
zeros of `F` along a disc counted with their topological multiplicities.

* **Weighted fibres.** Restricted to the fibre `{c} × ℂ`, the universal section is the polynomial
  `P_c`, so the zero charge of a round disc `z ↦ (c, a + ρ z)` in that fibre is the number of
  roots of `P_c` in the disc `B(a, ρ)`, counted with multiplicity
  (`TauCeti.Polynomial.zeroCharge_universalSection_eq_card_filter_roots`). A disc around a root
  `w₀` containing no other root has zero charge the multiplicity of `w₀`
  (`TauCeti.Polynomial.zeroCharge_universalSection_eq_rootMultiplicity`): along the fibres the
  universal divisor carries the multiplicities of the points of `D`.
* **Multiplicity one.** For `m ≥ 1` the universal section is affine in the constant coefficient
  (`TauCeti.Polynomial.universalSection_add_single_zero`), so its derivative in the constant
  coefficient is the identity. At every point of the universal divisor the disc moving the
  constant coefficient has zero charge one
  (`TauCeti.Polynomial.zeroCharge_universalSection_add_single_zero`): the universal divisor is
  reduced, and the multiplicities seen along the fibres come from the tangency of the fibres to it
  at the collisions of points.

Both computations rest on the zero charge of a disc along which the function is a polynomial: it
is the number of roots of that polynomial in the disc
(`ContinuousMap.zeroCharge_eq_card_filter_roots`,
`ContinuousMap.zeroCharge_eq_card_filter_roots_ball`, in
`TauCeti.Analysis.Polynomial.ZeroCharge`).

## Main results

* `TauCeti.Polynomial.zeroCharge_universalSection_eq_card_filter_roots`: the zero charges of the
  fibres of the universal section count roots with multiplicity.
* `TauCeti.Polynomial.zeroCharge_universalSection_add_single_zero`: the universal divisor has
  multiplicity one.

## References

* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978, Chapter 1, §1
  (the local ring of `ℂⁿ` and the Weierstrass polynomial of a divisor).
* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609.
-/

public section

open Polynomial Metric
open scoped Complex.UnitDisc

namespace TauCeti.Polynomial

variable {m : ℕ}

open scoped Classical in
/-- **The fibres of the universal divisor are weighted by multiplicity.** The zero charge of a
round disc `z ↦ (c, a + ρ z)` in the fibre over `c` is the number of roots of `P_c` in the disc
`B(a, ρ)`, counted with multiplicity. -/
theorem zeroCharge_universalSection_eq_card_filter_roots {σ : C(𝔻, (Fin m → ℂ) × ℂ)}
    {c : Fin m → ℂ} {a : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hσ : ∀ z : 𝔻, σ z = (c, a + ρ * z)) :
    (universalSection ℂ m).zeroCharge σ =
      ((monicOfCoeff c).roots.filter (· ∈ ball a ρ)).card :=
  ContinuousMap.zeroCharge_eq_card_filter_roots_ball hρ fun z ↦ by
    rw [hσ, universalSection_apply]

/-- **The zero multiplicity of a point of a fibre.** If the disc `B(w₀, ρ)` contains no root of
`P_c` other than `w₀`, the zero charge of the disc `z ↦ (c, w₀ + ρ z)` in the fibre over `c` is the
multiplicity of `w₀` as a root of `P_c`, which is zero when `w₀` is not a root. -/
theorem zeroCharge_universalSection_eq_rootMultiplicity {σ : C(𝔻, (Fin m → ℂ) × ℂ)}
    {c : Fin m → ℂ} {w₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hσ : ∀ z : 𝔻, σ z = (c, w₀ + ρ * z))
    (hroot : ∀ w ∈ ball w₀ ρ, (monicOfCoeff c).IsRoot w → w = w₀) :
    (universalSection ℂ m).zeroCharge σ = (monicOfCoeff c).rootMultiplicity w₀ := by
  classical
  -- The roots in the disc are the copies of `w₀`.
  have hfilter : (monicOfCoeff c).roots.filter (· ∈ ball w₀ ρ) =
      (monicOfCoeff c).roots.filter (· = w₀) :=
    Multiset.filter_congr fun w hw ↦ ⟨fun h ↦ hroot w h ((mem_roots
      (monic_monicOfCoeff c).ne_zero).1 hw), fun h ↦ h ▸ mem_ball_self hρ⟩
  rw [zeroCharge_universalSection_eq_card_filter_roots hρ hσ, hfilter, Multiset.filter_eq',
    Multiset.card_replicate, count_roots]

/-- **The universal divisor has multiplicity one.** At a point `(c, w)` of the universal divisor,
`m ≥ 1`, the disc `z ↦ (c + ρ z e₀, w)` moving the constant coefficient, `ρ ≠ 0`, has zero charge
one. -/
theorem zeroCharge_universalSection_add_single_zero {n : ℕ} {σ : C(𝔻, (Fin (n + 1) → ℂ) × ℂ)}
    {c : Fin (n + 1) → ℂ} {w : ℂ} (h : universalSection ℂ (n + 1) (c, w) = 0) {ρ : ℂ}
    (hρ : ρ ≠ 0) (hσ : ∀ z : 𝔻, σ z = (c + Pi.single 0 (ρ * z), w)) :
    (universalSection ℂ (n + 1)).zeroCharge σ = 1 := by
  rw [ContinuousMap.zeroCharge_eq_card_filter_roots (q := Polynomial.C ρ * X) fun z ↦ by
    rw [hσ, universalSection_add_single_zero, h, zero_add, eval_mul, eval_C, eval_X],
    roots_C_mul _ hρ, roots_X]
  simp only [Multiset.filter_singleton, norm_zero, zero_lt_one, ite_true, Multiset.card_singleton,
    Nat.cast_one]

end TauCeti.Polynomial
