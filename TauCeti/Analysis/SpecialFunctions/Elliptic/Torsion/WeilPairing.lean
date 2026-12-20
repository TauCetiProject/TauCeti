/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Basic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.FunctionField.Translation
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Torsion.Basic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Torsion.Theta
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.WeilPairingFunction

/-!
# The Weil pairing under complex uniformization

On the Weierstrass curve of a period pair `L`, the algebraic Weil pairing of the points of
`m / N` and `l / N` for two periods `m, l` is `exp((η(l) m - η(m) l) / N)`, where `η` is the
quasi-period map. In particular the ordered frame `(τ / N, 1 / N)` on the lattice `ℤ τ + ℤ`
has pairing `exp(2π i / N)`. This fixes the root of unity for passing from a full level
structure to a multiplicative marking.

The function `PeriodPair.weilPairingFunction` constructed from Weierstrass sigma represents
a rational function of divisor `[N]^*(P(l / N)) - [N]^*(O)`. The comparison of places with
analytic orders identifies the divisor even when the two fibres coincide. The comparison
of translations then computes `TauCeti.Isogeny.algebraMap_weilPairing` in the field of
meromorphic functions on the torus. The same comparison applied to the theta product
gives an independent calibration without quasi-periods.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.8 and VI.3.
* B. Conrad, *Modular curves and their analytic families*, Proposition 7.16.
-/

public section

open Complex TauCeti TauCeti.Isogeny TauCeti.RiemannSurface WeierstrassCurve.Affine
open TauCeti.AlgebraicGeometry
open scoped Real UpperHalfPlane

namespace PeriodPair

variable (L : PeriodPair) (N : ℕ) [NeZero N]

open scoped Classical in
/-- An elliptic function with these orders represents a nonzero rational function with
divisor `[N]^*(P(l / N)) - [N]^*(O)` on the lattice curve. -/
theorem exists_principal_eq_weilPairingDivisor_of_order (l : L.lattice)
    {f : ℂ → ℂ}
    (hf : L.IsEllipticFunction f)
    (hord : ∀ z : ℂ, _root_.meromorphicOrderAt f z =
      ((if N * z - l / N ∈ L.lattice then 1 else 0) -
        (if N * z ∈ L.lattice then 1 else 0) : ℤ)) :
    ∃ g : L.weierstrassCurve.toAffine.FunctionFieldˣ,
      L.functionFieldEquiv g = hf.toMeromorphicFunction ∧
      Divisor.principal L.weierstrassCurve.toAffine.isFunctionField g =
        weilPairingDivisor L.weierstrassCurve
          (psiFunctionField_ne_zero _ (n := N) (by simp [NeZero.ne N]))
          (L.weierstrassPoint (l / N)) := by
  classical
  obtain ⟨g, hg⟩ := L.functionFieldEquiv.surjective hf.toMeromorphicFunction
  have horder (z : ℂ) := (hf.order_toMeromorphicFunction_mk z).trans (hord z)
  have hg₀ : g ≠ 0 := by
    intro h
    have h0 := horder 0
    rw [← hg, h, map_zero, AddValuation.map_zero] at h0
    exact WithTop.coe_ne_top h0.symm
  refine ⟨Units.mk0 g hg₀, hg, ?_⟩
  apply WeilDivisor.ext
  intro v
  obtain ⟨P, hP⟩ := L.weierstrassCurve.toAffine.pointEquivDegreeOnePlace.surjective
    ⟨v, v.degree_eq_one_of_isAlgClosed_of_isFunctionField
      L.weierstrassCurve.toAffine.isFunctionField⟩
  obtain ⟨z, rfl⟩ := L.weierstrassPoint_surjective P
  have hv := congrArg Subtype.val hP
  dsimp only at hv
  have hN : ((N : ℤ) : ℂ) ≠ 0 := by simp [NeZero.ne N]
  -- The order at P(z) counts the two fibres through Nz, with opposite signs.
  rw [← hv, Divisor.coeff_principal, Units.val_mk0,
    ord_pointEquivDegreeOnePlace_weierstrassPoint, hg, horder, WithTop.untopD_coe]
  rw [weilPairingDivisor_def, ← map_sub, coeff_divisorPullback_mulByIntIsogeny _ hN,
    ← WeilDivisor.pointDifference.eq_def, WeilDivisor.coeff_pointDifference,
    ← coe_pointEquivDegreeOnePlace_zero, ← Point.zero_def]
  simp only [Subtype.val_inj, Equiv.apply_eq_iff_eq, natCast_zsmul, ← weierstrassPoint_nsmul,
    nsmul_eq_mul, weierstrassPoint_eq_zero_iff, weierstrassPoint_eq_weierstrassPoint_iff]

/-- An analytic translation multiplier is the quotient of the translated rational
function by the original one in the function field. -/
theorem translation_div_eq_of_add {f : ℂ → ℂ} (hf : L.IsEllipticFunction f)
    {g : L.weierstrassCurve.toAffine.FunctionFieldˣ}
    (hg : L.functionFieldEquiv g = hf.toMeromorphicFunction) {s u : ℂ}
    (hu : ∀ z : ℂ, f (z + s) = u * f z) :
    translation L.weierstrassCurve.toAffine
      (Point.equivBaseChangeSelf _ (L.weierstrassPoint s)) g / g =
        algebraMap ℂ L.weierstrassCurve.toAffine.FunctionField u := by
  rw [div_eq_iff g.ne_zero]
  apply L.functionFieldEquiv.injective
  rw [functionFieldEquiv_translation, map_mul, AlgEquiv.commutes, hg,
    IsEllipticFunction.translateAlgEquiv_toMeromorphicFunction,
    ← IsEllipticFunction.toMeromorphicFunction_const,
    ← IsEllipticFunction.toMeromorphicFunction_mul]
  exact IsEllipticFunction.toMeromorphicFunction_congr _ _ (Filter.Eventually.of_forall hu)

/-- The multiplier for translation by `m / N` of the Weil pairing function for `l / N`
is the algebraic Weil pairing of the corresponding division points. -/
private theorem weilPairing_eq_of_weilPairingFunction_add_div (m l : L.lattice) (u : ℂ)
    (hu : ∀ z : ℂ, L.weilPairingFunction N l (z + m / N) = u * L.weilPairingFunction N l z) :
    (((weilPairing L.weierstrassCurve N (NeZero.ne _)
      ((L.torsionEquivLatticeQuotient N).symm (Submodule.Quotient.mk m))
      ((L.torsionEquivLatticeQuotient N).symm (Submodule.Quotient.mk l))).toMul : ℂˣ) : ℂ) = u := by
  obtain ⟨g, hg, hdiv⟩ := L.exists_principal_eq_weilPairingDivisor_of_order N l
    (L.isEllipticFunction_weilPairingFunction N l) (L.meromorphicOrderAt_weilPairingFunction N l)
  rw [← coe_torsionEquivLatticeQuotient_symm_mk] at hdiv
  apply (algebraMap ℂ L.weierstrassCurve.toAffine.FunctionField).injective
  rw [algebraMap_weilPairing _ _ _ hdiv, coe_torsionEquivLatticeQuotient_symm_mk]
  exact L.translation_div_eq_of_add (L.isEllipticFunction_weilPairingFunction N l) hg hu

/-- **The Weil pairing in periods.** For `S = P(m / N)` and `T = P(l / N)`, the value of
`e_N(S, T)` is the exponential of the alternating quasi-period form divided by `N`. -/
theorem weilPairing_torsionEquivLatticeQuotient_symm_mk (m l : L.lattice) :
    (((weilPairing L.weierstrassCurve N (NeZero.ne _)
      ((L.torsionEquivLatticeQuotient N).symm (Submodule.Quotient.mk m))
      ((L.torsionEquivLatticeQuotient N).symm (Submodule.Quotient.mk l))).toMul : ℂˣ) : ℂ) =
      cexp ((L.quasiPeriod l * m - L.quasiPeriod m * l) / N) :=
  L.weilPairing_eq_of_weilPairingFunction_add_div N m l _ (L.weilPairingFunction_add_div N l m)

end PeriodPair

namespace UpperHalfPlane

variable (τ : ℍ) (N : ℕ) [NeZero N]

/-- The theta product for `(r + sτ)/N` lifts to a rational function with the Weil
pairing divisor. Its translation quotients give the determinant character directly,
so `algebraMap_weilPairing` applies without the quasi-period formula. -/
theorem exists_torsionTheta_functionField (r s : ℤ) :
    ∃ g : τ.periodPair.weierstrassCurve.toAffine.FunctionFieldˣ,
      τ.periodPair.functionFieldEquiv g =
        (τ.isEllipticFunction_torsionTheta N r s).toMeromorphicFunction ∧
      Divisor.principal τ.periodPair.weierstrassCurve.toAffine.isFunctionField g =
        weilPairingDivisor τ.periodPair.weierstrassCurve
          (psiFunctionField_ne_zero _ (n := N) (by simp [NeZero.ne N]))
          (τ.periodPair.weierstrassPoint ((r + s * (τ : ℂ)) / N)) ∧
      ∀ a b : ℤ, translation τ.periodPair.weierstrassCurve.toAffine
        (Point.equivBaseChangeSelf _
          (τ.periodPair.weierstrassPoint ((a + b * (τ : ℂ)) / N))) g / g =
          algebraMap ℂ τ.periodPair.weierstrassCurve.toAffine.FunctionField
            (cexp (2 * π * I / N) ^ (r * b - a * s)) := by
  let l := s • τ.periodPair.latticeBasis 0 + r • τ.periodPair.latticeBasis 1
  have hl : (l : ℂ) = r + s * (τ : ℂ) := by simp [l, zsmul_eq_mul, add_comm]
  have hf := τ.isEllipticFunction_torsionTheta N r s
  obtain ⟨g, hg, hd⟩ := τ.periodPair.exists_principal_eq_weilPairingDivisor_of_order N l hf
    (fun z ↦ by rw [hl]; exact τ.meromorphicOrderAt_torsionTheta (NeZero.ne N) r s z)
  rw [hl] at hd
  exact ⟨g, hg, hd, fun a b ↦ τ.periodPair.translation_div_eq_of_add hf hg
    (τ.torsionTheta_add N r s a b)⟩

/-- **The determinant formula for the Weil pairing.** In the ordered basis `(τ, 1)`,
the pairing of the division points of `m = aτ + b` and `l = cτ + d` is `ζ_N^(ad - bc)`. -/
theorem weilPairing_periodPair (a b c d : ℤ) :
    (((weilPairing τ.periodPair.weierstrassCurve N (NeZero.ne _)
      ((τ.periodPair.torsionEquivCoordinates N).symm ![a, b])
      ((τ.periodPair.torsionEquivCoordinates N).symm ![c, d])).toMul : ℂˣ) : ℂ) =
      cexp (2 * π * I * (a * d - b * c) / N) := by
  simp only [PeriodPair.torsionEquivCoordinates_symm_intCast]
  apply PeriodPair.weilPairing_eq_of_weilPairingFunction_add_div
  exact τ.weilPairingFunction_periodPair_add_div N _ _ (by simp [zsmul_eq_mul])
    (by simp [zsmul_eq_mul])

/-- **The standard torsion frame** `(τ / N, 1 / N)` has Weil pairing `exp(2π i / N)`. -/
@[simp]
theorem weilPairing_periodPair_standard :
    (((weilPairing τ.periodPair.weierstrassCurve N (NeZero.ne _)
      ((τ.periodPair.torsionEquivCoordinates N).symm ![1, 0])
      ((τ.periodPair.torsionEquivCoordinates N).symm ![0, 1])).toMul : ℂˣ) : ℂ) =
      cexp (2 * π * I / N) := by
  simpa using τ.weilPairing_periodPair N 1 0 0 1

/-- Reversing the lattice frame inverts the distinguished root of unity. -/
@[simp]
theorem weilPairing_periodPair_standard_swap :
    (((weilPairing τ.periodPair.weierstrassCurve N (NeZero.ne _)
      ((τ.periodPair.torsionEquivCoordinates N).symm ![0, 1])
      ((τ.periodPair.torsionEquivCoordinates N).symm ![1, 0])).toMul : ℂˣ) : ℂ) =
      (cexp (2 * π * I / N))⁻¹ := by
  rw [← neg_weilPairing]
  simp

end UpperHalfPlane
