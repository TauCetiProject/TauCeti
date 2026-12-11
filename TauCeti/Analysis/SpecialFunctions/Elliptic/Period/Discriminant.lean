/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Covolume
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Lattice
public import TauCeti.NumberTheory.ModularForms.Petersson.Discriminant

/-!
# The discriminant and the covolume of a period lattice

For a lattice `Λ ⊆ ℂ` with Weierstrass curve `y² = x³ - (g₂ / 4) x - g₃ / 4`, the discriminant
`Δ(Λ) = g₂³ - 27 g₃²` has weight `12` and the covolume weight `-2` under homotheties: rescaling
`Λ` by `c` multiplies `Δ(Λ)` by `c⁻¹²` and `covol(Λ)` by `‖c‖²`. So

```text
‖Δ(Λ)‖ covol(Λ)⁶
```

is a homothety invariant of `Λ`. For `Λ = ℤ τ + ℤ` it is `(2 π)¹² ‖Δ(τ)‖ (Im τ)⁶`, since
`Δ(ℤ τ + ℤ) = (2 π)¹² Δ(τ)` for Mathlib's normalized discriminant `Δ = η²⁴` and the covolume is
`Im τ`. Every lattice is homothetic to `ℤ τ + ℤ` for each `τ` with the same `j`-invariant, so

```text
‖Δ(Λ)‖ covol(Λ)⁶ = (2 π)¹² φ(τ),    φ(τ) = ‖Δ(τ)‖ (Im τ)⁶,
```

whenever `j(Λ) = j(τ)` (`PeriodPair.norm_weierstrassCurve_Δ_mul_covolume_pow_of_j_eq`). For an
elliptic curve `E` over `ℂ` this reads `‖Δ(E)‖ covol(Λ_E)⁶ = (2 π)¹² φ(τ)`, with `Λ_E` the period
lattice of the invariant differential of the equation `E`
(`WeierstrassCurve.norm_Δ_mul_covolume_periodLattice_pow_of_j_eq`).

This is the archimedean part of the formula for the Faltings height of an elliptic curve: the
Faltings squared norm of the invariant differential `ω` of `E` at a complex embedding is the
covolume of its period lattice, and `φ` (`UpperHalfPlane.peterssonNormDiscriminant`) does not
depend on the choice of `τ`.

## Main results

* `UpperHalfPlane.norm_weierstrassCurve_Δ_periodPair_mul_covolume_pow`: for `ℤ τ + ℤ` the
  invariant is `(2 π)¹² φ(τ)`.
* `PeriodPair.norm_weierstrassCurve_Δ_smul_mul_covolume_pow`: the invariant is unchanged by
  rescaling the lattice.
* `PeriodPair.norm_weierstrassCurve_Δ_mul_covolume_pow_of_j_eq`: `‖Δ(Λ)‖ covol(Λ)⁶ = (2 π)¹² φ(τ)`
  whenever `Λ` and `ℤ τ + ℤ` have the same `j`-invariant.
* `WeierstrassCurve.norm_Δ_mul_covolume_periodLattice_pow_of_j_eq`: the same for an elliptic curve
  over `ℂ` and its period lattice.

## References

* P. Deligne, *Preuve des conjectures de Tate et de Shafarevitch (d'après G. Faltings)*,
  Séminaire Bourbaki 616 (1983/84), Exemple 1.4.
* É. Gaudron, G. Rémond, *Périodes abéliennes et hauteur de Faltings*, §7.6, proof of Lemme 7.9.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Graduate Texts in Mathematics
  106, Springer, 2009, §VI.3.
-/

public section

open Real WeierstrassCurve
open scoped UpperHalfPlane

namespace UpperHalfPlane

/-- **The invariant `‖Δ(Λ)‖ covol(Λ)⁶` of `Λ = ℤ τ + ℤ`** is `(2 π)¹² ‖Δ(τ)‖ (Im τ)⁶`, for Mathlib's
normalized discriminant `Δ = η²⁴`. -/
theorem norm_weierstrassCurve_Δ_periodPair_mul_covolume_pow (τ : ℍ) :
    ‖τ.periodPair.weierstrassCurve.Δ‖ * ZLattice.covolume τ.periodPair.lattice ^ 6 =
      (2 * π) ^ 12 * τ.peterssonNormDiscriminant := by
  rw [weierstrassCurve_Δ_periodPair, covolume_lattice_periodPair, peterssonNormDiscriminant_def,
    norm_mul, norm_pow, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg pi_pos.le]
  ring

end UpperHalfPlane

namespace PeriodPair

/-- **`‖Δ(Λ)‖ covol(Λ)⁶` is a homothety invariant**: rescaling the lattice by `c` multiplies the
discriminant by `c⁻¹²` and the covolume by `‖c‖²`. -/
theorem norm_weierstrassCurve_Δ_smul_mul_covolume_pow (L : PeriodPair) (c : ℂˣ) :
    ‖(c • L).weierstrassCurve.Δ‖ * ZLattice.covolume (c • L).lattice ^ 6 =
      ‖L.weierstrassCurve.Δ‖ * ZLattice.covolume L.lattice ^ 6 := by
  have hc : ‖(c : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr c.ne_zero
  rw [weierstrassCurve_smul, variableChange_Δ, covolume_lattice_smul, norm_mul, norm_pow,
    Units.val_inv_eq_inv_val, norm_inv]
  field_simp

/-- **`‖Δ(Λ)‖ covol(Λ)⁶ = (2 π)¹² ‖Δ(τ)‖ (Im τ)⁶` whenever `j(Λ) = j(τ)`**: then `Λ` is homothetic
to `ℤ τ + ℤ`, and the left side is a homothety invariant. -/
theorem norm_weierstrassCurve_Δ_mul_covolume_pow_of_j_eq {L : PeriodPair} {τ : ℍ}
    (h : L.weierstrassCurve.j = TauCeti.ModularForm.j τ) :
    ‖L.weierstrassCurve.Δ‖ * ZLattice.covolume L.lattice ^ 6 =
      (2 * π) ^ 12 * τ.peterssonNormDiscriminant := by
  rw [← UpperHalfPlane.weierstrassCurve_j_periodPair, weierstrassCurve_j_eq_iff,
    homothetic_def] at h
  obtain ⟨c, hc⟩ := h
  have hcov : ZLattice.covolume τ.periodPair.lattice = ZLattice.covolume (c • L).lattice := by
    -- The two covolumes are of the lattices identified by `hc`; the instance arguments of
    -- `ZLattice.covolume` are propositions.
    congr 1
  rw [← norm_weierstrassCurve_Δ_smul_mul_covolume_pow L c, ← weierstrassCurve_eq_of_lattice_eq hc,
    ← hcov, UpperHalfPlane.norm_weierstrassCurve_Δ_periodPair_mul_covolume_pow]

end PeriodPair

namespace WeierstrassCurve

/-- **`‖Δ(E)‖ covol(Λ_E)⁶ = (2 π)¹² ‖Δ(τ)‖ (Im τ)⁶` for a complex elliptic curve `E`** and any `τ`
in the upper half-plane with `j(τ) = j(E)`, where `Λ_E` is the period lattice of the invariant
differential of the equation `E`. -/
theorem norm_Δ_mul_covolume_periodLattice_pow_of_j_eq (E : WeierstrassCurve ℂ) [E.IsElliptic]
    {τ : ℍ} (h : E.j = TauCeti.ModularForm.j τ) :
    ‖E.Δ‖ * ZLattice.covolume E.periodLattice ^ 6 =
      (2 * π) ^ 12 * τ.peterssonNormDiscriminant := by
  obtain ⟨L, hL⟩ := E.exists_periodPair_lattice_eq_periodLattice
  have hcov : ZLattice.covolume E.periodLattice = ZLattice.covolume L.lattice := by
    -- The two covolumes are of the lattices identified by `hL`; the instance arguments of
    -- `ZLattice.covolume` are propositions.
    congr 1
    exact hL.symm
  rw [hcov, Δ_eq_of_periodLattice_eq hL.symm, ← PeriodPair.weierstrassCurve_Δ]
  refine PeriodPair.norm_weierstrassCurve_Δ_mul_covolume_pow_of_j_eq ?_
  rw [PeriodPair.weierstrassCurve_j, ← j_eq_of_periodLattice_eq hL.symm, h]

end WeierstrassCurve
