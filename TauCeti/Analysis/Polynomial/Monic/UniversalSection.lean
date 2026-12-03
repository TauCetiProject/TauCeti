/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.Monic.OfCoeff
public import TauCeti.RingTheory.Polynomial.SymmetricPower

/-!
# The canonical section of the universal divisor of the plane

In the elementary symmetric chart `Sym.coeffEquiv`, the symmetric power `Sym ℂ m` is the space
`ℂᵐ` of lower coefficients `c` of monic polynomials `P_c = TauCeti.Polynomial.monicOfCoeff c` of
degree `m`, collisions of points included. The **universal divisor** of `Sym ℂ m × ℂ` is the set
of pairs `(D, w)` with `w` a point of `D`. In the chart it is the zero set of the
**universal section**

`F(c, w) = P_c(w)`

(`TauCeti.Polynomial.universalSection`), which vanishes exactly at the pairs `(c, w)` with `w` a
root of `P_c` (`TauCeti.Polynomial.universalSection_coeffEquiv_eq_zero_iff`). For `m ≥ 1` it is
affine in the constant coefficient, `F(c + t e₀, w) = F(c, w) + t`
(`TauCeti.Polynomial.universalSection_add_single_zero`).

The zero multiplicities of `F`, read through the zero charges of discs, are computed in
`TauCeti.Analysis.Polynomial.Monic.UniversalSection.ZeroCharge`: along the fibres the universal
divisor carries the multiplicities of the points of `D`, and it is reduced.

The universal section is the local model of the canonical section of the line bundle of a weighted
divisor in a family: near a curve along which `m` points of the normal plane move, the divisor of
the family is pulled back from the universal divisor by the map recording the coefficients of
those points, and so is its canonical section. The plane vortex sections over `Sym ℂ m` are
nonvanishing multiples of it
(`TauCeti.Analysis.PDE.Vortex.Divisor.UniversalSection`).

## Main definitions

* `TauCeti.Polynomial.universalSection R m`: the function `(c, w) ↦ P_c(w)` on `Rᵐ × R`.

## Main results

* `TauCeti.Polynomial.contDiff_universalSection`: it is smooth.
* `TauCeti.Polynomial.universalSection_coeffEquiv_eq_zero_iff`: its zero set is the universal
  divisor of `Sym K m × K`.

## References

* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978, Chapter 1, §1
  (the local ring of `ℂⁿ` and the Weierstrass polynomial of a divisor).
* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609.
-/

public section

open Polynomial

namespace TauCeti.Polynomial

section Semiring

variable (R : Type*) [CommSemiring R] [TopologicalSpace R] [IsTopologicalSemiring R] (m : ℕ)

/-- The **universal section** `(c, w) ↦ P_c(w)` on `Rᵐ × R`, where `P_c = monicOfCoeff c` is the
monic polynomial of degree `m` with lower coefficients `c`. Over an algebraically closed field its
zero set is the universal divisor of `Sym R m × R` in the elementary symmetric chart
(`TauCeti.Polynomial.universalSection_coeffEquiv_eq_zero_iff`). -/
noncomputable def universalSection : C((Fin m → R) × R, R) where
  toFun p := (monicOfCoeff p.1).eval p.2
  continuous_toFun := continuousOn_univ.1 <|
    continuousOn_eval_monicOfCoeff _ continuousOn_fst continuousOn_snd

/-- The universal section, as a function, is `(c, w) ↦ P_c(w)`. -/
theorem coe_universalSection :
    ⇑(universalSection R m) = fun p : (Fin m → R) × R ↦ (monicOfCoeff p.1).eval p.2 :=
  (rfl)

variable {R m}

@[simp]
theorem universalSection_apply (c : Fin m → R) (w : R) :
    universalSection R m (c, w) = (monicOfCoeff c).eval w :=
  (rfl)

/-- **The universal section is affine in the constant coefficient.** Adding `t` to the constant
coefficient adds `t` to the universal section. -/
theorem universalSection_add_single_zero {n : ℕ} (c : Fin (n + 1) → R) (t w : R) :
    universalSection R (n + 1) (c + Pi.single 0 t, w) = universalSection R (n + 1) (c, w) + t := by
  simp [monicOfCoeff_add_single_zero]

end Semiring

/-- The universal section is smooth: it is a polynomial in the coefficients and the point. -/
theorem contDiff_universalSection {𝕜 : Type*} [NontriviallyNormedField 𝕜] {m : ℕ}
    {n : WithTop ℕ∞} : ContDiff 𝕜 n (universalSection 𝕜 m) := by
  rw [coe_universalSection]
  exact contDiff_eval_monicOfCoeff contDiff_fst contDiff_snd

/-- The universal section vanishes at `(c, w)` exactly when `w` is a root of `P_c`. -/
theorem universalSection_eq_zero_iff {R : Type*} [CommRing R] [IsDomain R] [TopologicalSpace R]
    [IsTopologicalSemiring R] {m : ℕ} {c : Fin m → R} {w : R} :
    universalSection R m (c, w) = 0 ↔ w ∈ (monicOfCoeff c).roots := by
  rw [universalSection_apply, mem_roots (monic_monicOfCoeff c).ne_zero, IsRoot.def]

/-- **The zero set of the universal section is the universal divisor.** In the elementary
symmetric chart of `Sym K m`, the universal section vanishes at `(D, w)` exactly when `w` is a
point of the unordered tuple `D`. -/
theorem universalSection_coeffEquiv_eq_zero_iff {K : Type*} [Field K] [IsAlgClosed K]
    [TopologicalSpace K] [IsTopologicalSemiring K] {m : ℕ} {D : Sym K m} {w : K} :
    universalSection K m (Sym.coeffEquiv K m D, w) = 0 ↔ w ∈ D := by
  rw [universalSection_eq_zero_iff, ← Sym.coeffEquiv_symm_apply, Equiv.symm_apply_apply,
    Sym.mem_coe]

end TauCeti.Polynomial
