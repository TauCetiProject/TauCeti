/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.AlgebraicTopology.Singular.Torus.FirstHomology
public import TauCeti.LowDimTopology.SolidTorusNeighborhood.Basic

import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import TauCeti.Algebra.Group.Coprime

/-!
# Local fibre data for a fibred solid torus

This file computes the stabilizers and oriented boundary data of the native model
`V(p, q)`, whose circle action on `D² × S¹` is
`t • (z, w) = (t ^ p * z, t ^ q * w)`.

For coprime `p, q` with `q > 0`, the core stabilizer is the kernel of the `q`-th power map
and has exactly `q` elements, while every off-core stabilizer is trivial. On the boundary, the
orbit through `(1, 1)` is the native `(p, q)` torus curve and has class `p μ + q λ`. If the
positive section class is `σ = a μ + b λ`, so `a q - b p = 1`, then
`μ = q σ - b h` and the Seifert coefficient `β = -b` satisfies `β p ≡ 1 (mod q)`.

## Main results

* `TauCeti.SolidTorus.natCard_fiberStabilizer_of_fst_eq_zero`: the core multiplicity is `q`.
* `TauCeti.SolidTorus.fiberStabilizer_eq_bot_of_fst_ne_zero`: the action is free off the core.
* `TauCeti.SolidTorus.fiberAction_boundaryInclusion_one_one_eq_torusCurve`: the boundary orbit is
  the native `(p, q)` curve.
  Together with `TauCeti.torusClass_eq`, this identifies its class as `p μ + q λ`.
* `TauCeti.SolidTorus.meridian_eq_section_sub_torusClass` and
  `TauCeti.SolidTorus.seifertBeta_mul_modEq_one`: the integral section formulas.

## Reference

P. Orlik, *Seifert Manifolds*, Lecture Notes in Mathematics 291 (1972), §1.7,
printed pp. 11–13.
-/

public noncomputable section

open Set Metric Topology

namespace TauCeti.SolidTorus

/-- The circle action defining the model fibred solid torus `V(p, q)`. -/
def fiberAction (p q : ℤ) (t : Circle) (x : SolidTorus) : SolidTorus :=
  (⟨((t ^ p : Circle) : ℂ) * x.1, by
      rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
      exact mem_closedBall_zero_iff.mp x.1.property⟩, t ^ q * x.2)

/-- The existing fibre relation on `V(p, q)` is the orbit relation of `fiberAction p q`. -/
theorem fiberSetoid_iff_exists_fiberAction_eq {p q : ℤ} {x y : SolidTorus} :
    fiberSetoid p q x y ↔ ∃ t : Circle, fiberAction p q t x = y := by
  rw [fiberSetoid_iff]
  constructor
  · rintro ⟨t, h₁, h₂⟩
    exact ⟨t, Prod.ext (Subtype.ext h₁) h₂⟩
  · rintro ⟨t, h⟩
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp h
    exact ⟨t, congrArg Subtype.val h₁, h₂⟩

/-- The defining circle action on `V(p, q)`, bundled as a multiplicative action. -/
@[instance_reducible]
def fiberMulAction (p q : ℤ) : MulAction Circle SolidTorus where
  smul := fiberAction p q
  one_smul x := by
    change fiberAction p q 1 x = x
    apply Prod.ext
    · apply Subtype.ext
      simp [fiberAction]
    · simp [fiberAction]
  mul_smul s t x := by
    change fiberAction p q (s * t) x = fiberAction p q s (fiberAction p q t x)
    apply Prod.ext
    · apply Subtype.ext
      simp [fiberAction, mul_zpow, mul_assoc]
    · simp [fiberAction, mul_zpow, mul_assoc]

/-- The stabilizer of a point of the model fibred solid torus under its defining circle action. -/
def fiberStabilizer (p q : ℤ) (x : SolidTorus) : Subgroup Circle :=
  letI := fiberMulAction p q
  MulAction.stabilizer Circle x

@[simp]
theorem mem_fiberStabilizer_iff {p q : ℤ} {x : SolidTorus} {t : Circle} :
    t ∈ fiberStabilizer p q x ↔
      ((t ^ p : Circle) : ℂ) * x.1 = x.1 ∧ t ^ q * x.2 = x.2 := by
  change fiberAction p q t x = x ↔ _
  rw [Prod.ext_iff]
  simp only [fiberAction, Subtype.ext_iff]

/-- At a core point, the stabilizer is exactly the kernel of the `q`-th power map. -/
theorem fiberStabilizer_eq_ker_zpow_of_fst_eq_zero {p q : ℤ} {x : SolidTorus}
    (hx : (x.1 : ℂ) = 0) :
    fiberStabilizer p q x = (zpowGroupHom q).ker := by
  ext t
  rw [mem_fiberStabilizer_iff, MonoidHom.mem_ker]
  constructor
  · rintro ⟨_, ht⟩
    have ht' : t ^ q * x.2 = 1 * x.2 := by simpa using ht
    exact mul_right_cancel ht'
  · intro ht
    change t ^ q = 1 at ht
    constructor
    · simp [hx]
    · rw [ht, one_mul]

private noncomputable def kerZpowEquivRootsOfUnity (q : ℤ) :
    (zpowGroupHom (α := Circle) q).ker ≃ rootsOfUnity q.natAbs Circle where
  toFun := fun t =>
    (⟨toUnits t.val, by
      rw [mem_rootsOfUnity']
      change t.val ^ q.natAbs = 1
      exact pow_natAbs_eq_one.mpr t.property⟩ : rootsOfUnity q.natAbs Circle)
  invFun := fun t =>
    (⟨t.val.val, by
      change t.val.val ^ q = 1
      apply pow_natAbs_eq_one.mp
      exact (mem_rootsOfUnity' q.natAbs t.val).mp t.property⟩ :
      (zpowGroupHom (α := Circle) q).ker)
  left_inv _ := rfl
  right_inv t := by
    apply Subtype.ext
    apply Units.ext
    rfl

/-- The `Nat.card` of a core stabilizer of `V(p, q)` is `|q|`. For `q ≠ 0` this is
the finite cardinality; for `q = 0` both sides are zero because the stabilizer is infinite. -/
theorem natCard_fiberStabilizer_of_fst_eq_zero {p q : ℤ} {x : SolidTorus}
    (hx : (x.1 : ℂ) = 0) :
    Nat.card (fiberStabilizer p q x) = q.natAbs := by
  rw [fiberStabilizer_eq_ker_zpow_of_fst_eq_zero hx]
  by_cases hq : q = 0
  · subst q
    simp [Nat.card_eq_zero_of_infinite]
  · rw [Nat.card_congr (kerZpowEquivRootsOfUnity q)]
    let _ : NeZero q.natAbs := ⟨Int.natAbs_ne_zero.mpr hq⟩
    exact HasEnoughRootsOfUnity.natCard_rootsOfUnity Circle q.natAbs

/-- The core stabilizer cardinal, cast back to the positive integer exponent, is `q`. -/
theorem natCard_fiberStabilizer_of_fst_eq_zero_intCast {p q : ℤ} (hq : 0 < q)
    {x : SolidTorus} (hx : (x.1 : ℂ) = 0) :
    (Nat.card (fiberStabilizer p q x) : ℤ) = q := by
  rw [natCard_fiberStabilizer_of_fst_eq_zero hx, Int.natCast_natAbs,
    abs_of_pos hq]

/-- Away from the core, coprime exponents make the defining circle action free. -/
theorem fiberStabilizer_eq_bot_of_fst_ne_zero {p q : ℤ} (hpq : IsCoprime p q)
    {x : SolidTorus} (hx : (x.1 : ℂ) ≠ 0) :
    fiberStabilizer p q x = ⊥ := by
  apply le_antisymm
  · intro t ht
    rw [Subgroup.mem_bot]
    rw [mem_fiberStabilizer_iff] at ht
    have hp : t ^ p = 1 := Circle.coe_injective
      (mul_right_cancel₀ hx (by simpa only [Circle.coe_one, one_mul] using ht.1))
    have hq : t ^ q = 1 := mul_right_cancel (by simpa only [one_mul] using ht.2)
    exact hpq.eq_of_zpow_eq_zpow (by simpa using hp) (by simpa using hq)
  · exact bot_le

/-- The boundary action is the coordinatewise `(p, q)` power action. -/
@[simp]
theorem fiberAction_boundaryInclusion (p q : ℤ) (t : Circle) (x : Circle × Circle) :
    fiberAction p q t (boundaryInclusion x) =
      boundaryInclusion (t ^ p * x.1, t ^ q * x.2) := by
  apply Prod.ext
  · apply Subtype.ext
    simp only [fiberAction, coe_boundaryInclusion_fst, Circle.coe_mul]
  · simp only [fiberAction, boundaryInclusion_snd]

/-- The oriented boundary orbit through `(1, 1)` is the native `(p, q)` torus curve. -/
theorem fiberAction_boundaryInclusion_one_one_eq_torusCurve (p q : ℤ) (t : unitInterval) :
    fiberAction p q (Circle.exp (2 * Real.pi * t)) (boundaryInclusion (1, 1)) =
      boundaryInclusion (torusCurve p q t) := by
  simp only [fiberAction_boundaryInclusion, torusCurve_apply, mul_one, ← Circle.exp_zsmul,
    zsmul_eq_mul]
  exact congrArg boundaryInclusion
    (Prod.ext (congrArg Circle.exp (by ring)) (congrArg Circle.exp (by ring)))

/-- If `σ = a μ + b λ` is a positive section of `h = p μ + q λ`, then
`μ = q σ - b h`. -/
theorem meridian_eq_section_sub_torusClass {p q a b : ℤ}
    (hdet : a * q - b * p = 1) :
    torusClass 1 0 = q • torusClass a b - b • torusClass p q := by
  apply (circleProdFirstHomologyEquiv (Homeomorph.refl (Circle × Circle))).injective
  simp only [map_sub, map_zsmul, circleProdFirstHomologyEquiv_torusClass]
  ext i
  fin_cases i <;> simp
  · simpa [mul_comm] using hdet.symm
  · ring

/-- For the Seifert coefficient `β = -b` of a positive section,
`β p ≡ 1 (mod q)`. -/
theorem seifertBeta_mul_modEq_one {p q a b : ℤ} (hdet : a * q - b * p = 1) :
    (-b) * p ≡ 1 [ZMOD q] := by
  rw [Int.modEq_iff_dvd]
  refine ⟨a, ?_⟩
  calc
    1 - (-b) * p = 1 + b * p := by ring
    _ = (a * q - b * p) + b * p := by rw [hdet]
    _ = q * a := by ring

end TauCeti.SolidTorus
