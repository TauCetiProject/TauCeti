/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Complex
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Topology
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The period lattice of a complex elliptic curve

A period lattice `Λ` is recovered from its Weierstrass curve
`E_Λ : y² = x³ - (g₂ / 4) x - g₃ / 4`: two lattices with the same invariants `g₂` and `g₃` are
equal (`PeriodPair.lattice_eq_iff_g₂_eq_and_g₃_eq`). Homothetic lattices `Λ' = c Λ` have
`g₂(Λ') = c⁻⁴ g₂(Λ)` and `g₃(Λ') = c⁻⁶ g₃(Λ)`, so the content is that a scalar `c` with
`c⁴ g₂ = g₂` and `c⁶ g₃ = g₃` preserves `Λ`. When `g₂ g₃ ≠ 0` this forces `c = ±1`. When
`g₃ = 0` the curve has `j = 1728`, so `Λ` is homothetic to `ℤ i + ℤ`, which is preserved by
multiplication by `i` and hence by every fourth root of unity; when `g₂ = 0` the curve has `j = 0`
and `Λ` is homothetic to `ℤ ρ + ℤ`, preserved by every sixth root of unity.

Consequently a change of variables between two lattice curves `E_Λ` and `E_{Λ'}` is a rescaling,
and `Λ' = u Λ` for its scaling factor `u` (`PeriodPair.lattice_eq_smul_of_variableChange_smul_eq`).
Every elliptic curve `E` over `ℂ` is the image of some `E_Λ` under a change of variables with
`u = 1`, and by the above this `Λ` is unique: it is the **period lattice** `E.periodLattice` of `E`.
The normalization `u = 1` is the one under which the invariant differential
`dx / (2y + a₁x + a₃)` of `E` pulls back to `dz` along the lattice point map
`z ↦ (℘(z), ℘'(z) / 2)` composed with the point isomorphism from `E_Λ` to `E` induced by
the chosen change of variables with `u = 1`, so
`E.periodLattice` is the lattice of periods of that differential; differentials themselves are not
used here. A change of variables with `u = 1` preserves `c₄` and `c₆`, and `E_Λ` has
`c₄ = 12 g₂(Λ)` and `c₆ = 216 g₃(Λ)`, so the period lattice is the unique lattice with
`g₂ = c₄(E) / 12` and `g₃ = c₆(E) / 216`; its discriminant `g₂³ - 27 g₃²` is `Δ(E)`.
The period lattice scales by `u` under a change of variables with scaling factor `u`
(`WeierstrassCurve.variableChange_periodLattice`), and its covolume by `‖u‖²`; its complex scalar
multiplier order `E.periodLattice.leftOrder` is invariant under coordinate changes and
`j`-equivalence, and `E(ℂ)` is isomorphic as a topological group to `ℂ / E.periodLattice`.

## Main definitions

* `WeierstrassCurve.periodLattice`: the period lattice of an elliptic curve over `ℂ`.

## Main results

* `PeriodPair.lattice_smul_eq_self_of_g₃_eq_zero`, `PeriodPair.lattice_smul_eq_self_of_g₂_eq_zero`:
  a lattice with `g₃ = 0` is preserved by the fourth roots of unity, one with `g₂ = 0` by the
  sixth roots of unity.
* `PeriodPair.lattice_eq_iff_g₂_eq_and_g₃_eq`,
  `PeriodPair.weierstrassCurve_eq_iff_lattice_eq`: **period-lattice recovery**, a lattice is
  determined by `g₂` and `g₃`, equivalently by its Weierstrass curve.
* `PeriodPair.lattice_eq_smul_of_variableChange_smul_eq`: a change of variables `C` taking `E_Λ`
  to `E_{Λ'}` has `Λ' = C.u Λ`.
* `WeierstrassCurve.periodLattice_eq_iff`: `E.periodLattice = Λ` exactly when `E` is the image of
  `E_Λ` under a change of variables with `u = 1`.
* `WeierstrassCurve.periodLattice_eq_iff_g₂_eq_and_g₃_eq`: `E.periodLattice` is the lattice with
  `g₂ = c₄(E) / 12` and `g₃ = c₆(E) / 216`.
* `WeierstrassCurve.Δ_eq_of_periodLattice_eq`, `WeierstrassCurve.j_eq_of_periodLattice_eq`: the
  discriminant `g₂³ - 27 g₃²` and the `j`-invariant `1728 g₂³ / (g₂³ - 27 g₃²)` of the period
  lattice are those of `E`.
* `WeierstrassCurve.variableChange_periodLattice`: rescaling naturality of the period
  lattice.
* `WeierstrassCurve.covolume_periodLattice_eq_abs_im`,
  `WeierstrassCurve.covolume_variableChange_periodLattice`: the covolume of the period lattice is
  `|Im (conj ω₁ * ω₂)|` for a period pair spanning it, and a change of variables with scaling factor
  `u` multiplies it by `‖u‖²`.
* `WeierstrassCurve.leftOrder_variableChange_periodLattice`,
  `WeierstrassCurve.leftOrder_periodLattice_eq_of_j_eq`: coordinate-change and `j`-invariance of
  the complex scalar multiplier order `leftOrder` of a period lattice.
* `WeierstrassCurve.nonempty_continuousAddEquiv_periodLattice`: `E(ℂ) ≃ₜ+ ℂ / E.periodLattice`.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Graduate Texts in Mathematics
  106, Springer, 2009, §III.1, §VI.3–6.
* J.-P. Serre, *A Course in Arithmetic*, Graduate Texts in Mathematics 7, Springer, 1973,
  §VII.3.
-/

public noncomputable section

open Complex WeierstrassCurve
open scoped ComplexConjugate Pointwise

/-! ### The period lattice of a complex elliptic curve -/

namespace WeierstrassCurve

variable (E : WeierstrassCurve ℂ) [E.IsElliptic]

/-- The **period lattice** of an elliptic curve `E` over `ℂ`: the unique lattice `Λ` whose
Weierstrass curve `y² = x³ - (g₂(Λ) / 4) x - g₃(Λ) / 4` is taken to `E` by a change of variables
with scaling factor `u = 1` (`WeierstrassCurve.periodLattice_eq_iff`). The normalization `u = 1`
makes it the lattice of periods of the invariant differential `dx / (2y + a₁x + a₃)` of `E`, which
the lattice point map `z ↦ (℘(z), ℘'(z) / 2)`, composed with the point isomorphism from `E_Λ`
to `E` induced by the chosen change of variables with `u = 1`, pulls back to `dz`. -/
def periodLattice : Submodule ℤ ℂ :=
  E.exists_periodPair_variableChange_smul_eq.choose.lattice

variable {E}

/-- `E.periodLattice = Λ` exactly when `E` is the image of the Weierstrass curve of `Λ` under a
change of variables with scaling factor `u = 1`. -/
theorem periodLattice_eq_iff {L : PeriodPair} :
    E.periodLattice = L.lattice ↔
      ∃ C : VariableChange ℂ, C.u = 1 ∧ C • L.weierstrassCurve = E := by
  obtain ⟨C₀, hu₀, h₀⟩ := E.exists_periodPair_variableChange_smul_eq.choose_spec
  refine ⟨fun h ↦ ⟨C₀, hu₀, ?_⟩, fun ⟨C, hu, hC⟩ ↦ ?_⟩
  · rwa [← PeriodPair.weierstrassCurve_eq_of_lattice_eq h]
  · have := PeriodPair.lattice_eq_smul_of_variableChange_smul_eq (C := C⁻¹ * C₀)
      (L' := L) (by rw [mul_smul, h₀, ← hC, inv_smul_smul])
    rw [periodLattice, this]
    simp [VariableChange.mul_def, VariableChange.inv_def, hu, hu₀]

/-- Every complex elliptic curve has a period lattice spanned by a period pair. -/
theorem exists_periodPair_lattice_eq_periodLattice :
    ∃ L : PeriodPair, L.lattice = E.periodLattice :=
  ⟨E.exists_periodPair_variableChange_smul_eq.choose, by rw [periodLattice]⟩

/-- The period lattice of a complex elliptic curve is discrete. -/
instance : DiscreteTopology E.periodLattice := by
  obtain ⟨L, hL⟩ := E.exists_periodPair_lattice_eq_periodLattice
  rw [← hL]
  infer_instance

/-- The period lattice of a complex elliptic curve spans `ℂ` over `ℝ`. -/
instance : IsZLattice ℝ E.periodLattice where
  span_top := by
    obtain ⟨L, hL⟩ := E.exists_periodPair_lattice_eq_periodLattice
    rw [← hL]
    exact IsZLattice.span_top

/-- The period lattice of the Weierstrass curve of `Λ` is `Λ`. -/
@[simp]
theorem _root_.PeriodPair.periodLattice_weierstrassCurve (L : PeriodPair) :
    L.weierstrassCurve.periodLattice = L.lattice :=
  periodLattice_eq_iff.mpr ⟨1, rfl, one_smul _ _⟩

/-- **Rescaling naturality of the period lattice**: a change of variables with scaling factor `u`
multiplies the period lattice by `u`. -/
theorem variableChange_periodLattice (C : VariableChange ℂ) :
    (C • E).periodLattice = E.periodLattice.map (LinearMap.mulLeft ℤ (C.u : ℂ)) := by
  obtain ⟨L, hL⟩ := E.exists_periodPair_lattice_eq_periodLattice
  obtain ⟨C₀, hu₀, h₀⟩ := periodLattice_eq_iff.mp hL.symm
  rw [← hL, ← PeriodPair.lattice_smul, periodLattice_eq_iff]
  refine ⟨C * C₀ * ⟨C.u, 0, 0, 0⟩⁻¹, ?_, ?_⟩
  · simp [VariableChange.mul_def, VariableChange.inv_def, hu₀]
  · rw [PeriodPair.weierstrassCurve_smul, mul_smul, inv_smul_smul, mul_smul, h₀]

/-- **The period lattice is pinned by `g₂` and `g₃`**: `E.periodLattice` is the lattice `Λ` with
`g₂(Λ) = c₄(E) / 12` and `g₃(Λ) = c₆(E) / 216`. -/
theorem periodLattice_eq_iff_g₂_eq_and_g₃_eq {L : PeriodPair} :
    E.periodLattice = L.lattice ↔ L.g₂ = E.c₄ / 12 ∧ L.g₃ = E.c₆ / 216 := by
  obtain ⟨L₀, hL₀⟩ := E.exists_periodPair_lattice_eq_periodLattice
  obtain ⟨C, hu, hC⟩ := periodLattice_eq_iff.mp hL₀.symm
  -- A change of variables with `u = 1` preserves `c₄` and `c₆`.
  have h₄ : E.c₄ / 12 = L₀.g₂ := by
    rw [← hC, variableChange_c₄, hu, PeriodPair.weierstrassCurve_c₄]
    simp only [inv_one, Units.val_one, one_pow, one_mul]
    ring
  have h₆ : E.c₆ / 216 = L₀.g₃ := by
    rw [← hC, variableChange_c₆, hu, PeriodPair.weierstrassCurve_c₆]
    simp only [inv_one, Units.val_one, one_pow, one_mul]
    ring
  rw [← hL₀, PeriodPair.lattice_eq_iff_g₂_eq_and_g₃_eq, h₄, h₆, eq_comm (a := L₀.g₂),
    eq_comm (a := L₀.g₃)]

/-- The discriminant of a complex elliptic curve is `g₂³ - 27 g₃²` for its period lattice. -/
theorem Δ_eq_of_periodLattice_eq {L : PeriodPair} (h : E.periodLattice = L.lattice) :
    E.Δ = L.g₂ ^ 3 - 27 * L.g₃ ^ 2 := by
  obtain ⟨h₂, h₃⟩ := periodLattice_eq_iff_g₂_eq_and_g₃_eq.mp h
  rw [h₂, h₃]
  linear_combination E.c_relation / 1728

/-- The `j`-invariant of a complex elliptic curve is `1728 g₂³ / (g₂³ - 27 g₃²)` for its period
lattice. -/
theorem j_eq_of_periodLattice_eq {L : PeriodPair} (h : E.periodLattice = L.lattice) :
    E.j = 1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) := by
  have h₄ : E.c₄ = 12 * L.g₂ := by
    rw [(periodLattice_eq_iff_g₂_eq_and_g₃_eq.mp h).1]
    ring
  rw [j_eq, ← Δ_eq_of_periodLattice_eq h, h₄]
  ring

/-- The covolume of the period lattice is `|Im (conj ω₁ * ω₂)|` for every period pair `(ω₁, ω₂)`
spanning it. -/
theorem covolume_periodLattice_eq_abs_im {L : PeriodPair} (h : E.periodLattice = L.lattice) :
    ZLattice.covolume E.periodLattice = |(conj L.ω₁ * L.ω₂).im| := by
  rw [ZLattice.covolume_eq_abs_im _ (L.latticeBasis.map (LinearEquiv.ofEq _ _ h.symm))]
  simp

/-- **Scaling law of the covolume**: a change of variables with scaling factor `u` multiplies the
covolume of the period lattice by `‖u‖²`. -/
theorem covolume_variableChange_periodLattice (C : VariableChange ℂ) :
    ZLattice.covolume (C • E).periodLattice =
      ‖(C.u : ℂ)‖ ^ 2 * ZLattice.covolume E.periodLattice := by
  obtain ⟨L, hL⟩ := E.exists_periodPair_lattice_eq_periodLattice
  have hC : (C • E).periodLattice = (C.u • L).lattice := by
    rw [variableChange_periodLattice, ← hL, PeriodPair.lattice_smul]
  have hu : conj ((C.u : ℂ) * L.ω₁) * (C.u * L.ω₂) =
      ((‖(C.u : ℂ)‖ ^ 2 : ℝ) : ℂ) * (conj L.ω₁ * L.ω₂) := by
    rw [map_mul, Complex.ofReal_pow, ← Complex.conj_mul']
    ring
  rw [covolume_periodLattice_eq_abs_im hC, covolume_periodLattice_eq_abs_im hL.symm,
    PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, hu, Complex.im_ofReal_mul, abs_mul,
    abs_of_nonneg (by positivity)]

/-- **Uniformization of a complex elliptic curve by its period lattice**: the points of an elliptic
curve `E` over `ℂ` are isomorphic as a topological group to `ℂ / E.periodLattice`. -/
theorem nonempty_continuousAddEquiv_periodLattice :
    Nonempty (ℂ ⧸ E.periodLattice.toAddSubgroup ≃ₜ+ E.toProjective.Point) := by
  obtain ⟨L, C, hu, rfl⟩ := E.exists_periodPair_variableChange_smul_eq
  rw [periodLattice_eq_iff.mpr ⟨C, hu, rfl⟩]
  exact ⟨L.weierstrassPointContinuousAddEquiv.trans
    (Projective.Point.continuousAddEquivVariableChange _ C).symm⟩

/-- Isomorphic complex elliptic curves have the same period-lattice multiplier order. -/
@[simp] theorem leftOrder_variableChange_periodLattice (E : WeierstrassCurve ℂ) [E.IsElliptic]
    (C : VariableChange ℂ) : (C • E).periodLattice.leftOrder = E.periodLattice.leftOrder := by
  rw [variableChange_periodLattice]
  exact E.periodLattice.leftOrder_smul C.u.isUnit.isRegular.left (by simp)

/-- Complex elliptic curves with the same `j`-invariant have the same period-lattice multiplier
order. -/
theorem leftOrder_periodLattice_eq_of_j_eq {E E' : WeierstrassCurve ℂ} [E.IsElliptic]
    [E'.IsElliptic] (h : E.j = E'.j) : E.periodLattice.leftOrder = E'.periodLattice.leftOrder := by
  obtain ⟨C, rfl⟩ := exists_variableChange_of_j_eq E E' h
  exact (leftOrder_variableChange_periodLattice E C).symm

end WeierstrassCurve
