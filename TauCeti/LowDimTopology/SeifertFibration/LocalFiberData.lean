/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.AlgebraicTopology.Singular.Torus.FirstHomology
public import TauCeti.LowDimTopology.SolidTorusNeighborhood.Basic

import TauCeti.Analysis.Complex.RootsOfUnity.Circle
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

* `TauCeti.SolidTorus.natCard_fiberStabilizer_of_fst_eq_zero`: the core stabilizer
  has `Nat.card = |q|`.
* `TauCeti.SolidTorus.fiberStabilizer_eq_bot_of_fst_ne_zero`: the action is free off the core.
* `TauCeti.SolidTorus.fiberAction_boundaryInclusion_one_one_eq_torusCurve`: the boundary orbit is
  the native `(p, q)` curve.
  Together with `TauCeti.torusClass_eq`, this identifies its class as `p μ + q λ`.
* `TauCeti.SolidTorus.meridian_eq_section_sub_torusClass` and
  `TauCeti.SolidTorus.neg_mul_modEq_one_of_mul_sub_mul_eq_one`: the integral section formulas.

## Reference

P. Orlik, *Seifert Manifolds*, Lecture Notes in Mathematics 291 (1972), §1.7,
printed pp. 11–13.
-/

public noncomputable section

open Set Metric Topology

namespace TauCeti.SolidTorus

/-- The stabilizer of a point of the model fibred solid torus under its defining circle action. -/
def fiberStabilizer (p q : ℤ) (x : SolidTorus) : Subgroup Circle :=
  letI := fiberMulAction p q
  MulAction.stabilizer Circle x

/-- The stabilizer is Mathlib's stabilizer for the bundled defining action. -/
theorem fiberStabilizer_def (p q : ℤ) (x : SolidTorus) :
    letI := fiberMulAction p q
    fiberStabilizer p q x = MulAction.stabilizer Circle x :=
  (rfl)

@[simp]
theorem mem_fiberStabilizer_iff {p q : ℤ} {x : SolidTorus} {t : Circle} :
    t ∈ fiberStabilizer p q x ↔
      ((t ^ p : Circle) : ℂ) * x.1 = x.1 ∧ t ^ q * x.2 = x.2 := by
  let _ := fiberMulAction p q
  rw [fiberStabilizer_def, MulAction.mem_stabilizer_iff, fiberMulAction_smul, Prod.ext_iff]
  simp only [Subtype.ext_iff, coe_fiberAction_fst, fiberAction_snd]

/-- At a core point, the stabilizer is exactly the kernel of the `q`-th power map. -/
theorem fiberStabilizer_eq_ker_zpowGroupHom_of_fst_eq_zero {p q : ℤ} {x : SolidTorus}
    (hx : (x.1 : ℂ) = 0) :
    fiberStabilizer p q x = (zpowGroupHom q).ker := by
  ext t
  simp [mem_fiberStabilizer_iff, hx, MonoidHom.mem_ker]

/-- The `Nat.card` of a core stabilizer of `V(p, q)` is `|q|`. For `q ≠ 0` this is
the finite cardinality; for `q = 0` both sides are zero because the stabilizer is infinite. -/
theorem natCard_fiberStabilizer_of_fst_eq_zero {p q : ℤ} {x : SolidTorus}
    (hx : (x.1 : ℂ) = 0) :
    Nat.card (fiberStabilizer p q x) = q.natAbs := by
  rw [fiberStabilizer_eq_ker_zpowGroupHom_of_fst_eq_zero hx, Circle.natCard_ker_zpowGroupHom]

/-- Away from the core, coprime exponents make the defining circle action free. -/
theorem fiberStabilizer_eq_bot_of_fst_ne_zero {p q : ℤ} (hpq : IsCoprime p q)
    {x : SolidTorus} (hx : (x.1 : ℂ) ≠ 0) :
    fiberStabilizer p q x = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun t ht ↦ ?_
  rw [mem_fiberStabilizer_iff] at ht
  have hp : t ^ p = 1 := Circle.coe_eq_one.mp ((mul_eq_right₀ hx).mp ht.1)
  have hq : t ^ q = 1 := mul_eq_right.mp ht.2
  exact hpq.eq_of_zpow_eq_zpow (by simpa using hp) (by simpa using hq)

/-- The boundary action is the coordinatewise `(p, q)` power action. -/
@[simp]
theorem fiberAction_boundaryInclusion (p q : ℤ) (t : Circle) (x : Circle × Circle) :
    fiberAction p q t (boundaryInclusion x) =
      boundaryInclusion (t ^ p * x.1, t ^ q * x.2) := by
  apply Prod.ext
  · apply Subtype.ext
    simp only [coe_fiberAction_fst, coe_boundaryInclusion_fst, Circle.coe_mul]
  · simp only [fiberAction_snd, boundaryInclusion_snd]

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
theorem neg_mul_modEq_one_of_mul_sub_mul_eq_one {p q a b : ℤ} (hdet : a * q - b * p = 1) :
    (-b) * p ≡ 1 [ZMOD q] := by
  rw [Int.modEq_iff_dvd]
  refine ⟨a, ?_⟩
  calc
    1 - (-b) * p = 1 + b * p := by ring
    _ = (a * q - b * p) + b * p := by rw [hdet]
    _ = q * a := by ring

end TauCeti.SolidTorus
