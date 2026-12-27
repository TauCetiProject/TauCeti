/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.NoncommCoprod
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Real.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Real.Stabilization

/-!
# Multiplication by the central signs of `Spin(n)`

In positive dimension the kernel of the double cover `Spin(n) → SO(n)` is the cyclic group of order
two, embedded by `(CliffordAlgebra.realCliffordSpinDoubleCoverZero n).inl`, which sends the
generator to `-1`. This kernel is central
(`CliffordAlgebra.realCliffordSpinDoubleCoverZero_inl_commute`), so multiplication by it is a
homomorphism

`μ : Spin(n) × ℤ/2 → Spin(n)`, `(g, ε) ↦ g ε`

(`CliffordAlgebra.realCliffordSpinMulSign`), and it does not change the rotation `π(g)` of `g`
(`CliffordAlgebra.spinToSpecialOrthogonal_comp_realCliffordSpinMulSign`). Twisting a Spin
structure by a principal `ℤ/2`-bundle extends its fibre product with the bundle along `μ`
(`TauCeti.SpinStructure.twist`); since every sign squares to one, twisting twice by the same
bundle gives back the Spin structure.

The block sum `Spin(p) × Spin(q) → Spin(p + q)` (`TauCeti.realCliffordSpinBlockSum`) sends the
signs of either factor to the signs of `Spin(p + q)`
(`TauCeti.realCliffordSpinBlockSum_one_inl`, `TauCeti.realCliffordSpinBlockSum_inl_one`), so it
commutes with multiplication by the signs in either factor
(`TauCeti.realCliffordSpinBlockSum_mk_realCliffordSpinMulSign`,
`TauCeti.realCliffordSpinBlockSum_realCliffordSpinMulSign_mk`). This is what makes direct sums of
Spin structures compatible with twisting either summand by a principal `ℤ/2`-bundle.

## Main definitions

* `CliffordAlgebra.realCliffordSpinMulSign`: multiplication by the central signs,
  `Spin(n) × ℤ/2 →* Spin(n)`.

## Main results

* `CliffordAlgebra.spinToSpecialOrthogonal_comp_realCliffordSpinMulSign`: multiplying by a sign
  does not change the rotation.
* `CliffordAlgebra.range_realCliffordSpinMulSign_comp_inr_eq_ker`: the signs are the kernel of the
  vector action `Spin(n) → SO(n) ⊆ GL(ℝⁿ)`.
* `CliffordAlgebra.realCliffordSpinMulSign_comp_inl`: multiplying by the trivial sign changes
  nothing.
* `CliffordAlgebra.realCliffordSpinMulSign_comp_inr`: multiplying the identity by a sign is the
  inclusion of the kernel of the double cover.
* `CliffordAlgebra.realCliffordSpinMulSign_realCliffordSpinMulSign`: multiplying by `ε` and then by
  `ε'` is multiplying by `ε ε'`.
* `TauCeti.realCliffordSpinBlockSum_mk_realCliffordSpinMulSign`,
  `TauCeti.realCliffordSpinBlockSum_realCliffordSpinMulSign_mk`: the block sum commutes with
  multiplication by the signs of either factor.

## References

* H. B. Lawson, M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Chapter I, §2
  and Chapter II, §1.
-/

public section

namespace CliffordAlgebra

open TauCeti

variable (n : ℕ) [NeZero n]

/-- **Multiplication by the central signs** of `Spin(n)`, `Spin(n) × ℤ/2 →* Spin(n)`,
`(g, ε) ↦ g ε`, where `ℤ/2` is embedded as the kernel `{1, -1}` of the double cover
`Spin(n) → SO(n)` (`CliffordAlgebra.realCliffordSpinDoubleCoverZero`). It is a homomorphism because
the signs are central. -/
noncomputable def realCliffordSpinMulSign :
    realCliffordSpinGroupZero n × Multiplicative (ZMod 2) →* realCliffordSpinGroupZero n :=
  (MonoidHom.id _).noncommCoprod (realCliffordSpinDoubleCoverZero n).inl fun g ε ↦
    (realCliffordSpinDoubleCoverZero_inl_commute n ε g).symm

@[simp]
theorem realCliffordSpinMulSign_apply (g : realCliffordSpinGroupZero n)
    (ε : Multiplicative (ZMod 2)) :
    realCliffordSpinMulSign n (g, ε) = g * (realCliffordSpinDoubleCoverZero n).inl ε :=
  (rfl)

/-- **Multiplying by a sign does not change the rotation**: `π(g ε) = π(g)`. -/
@[simp]
theorem spinToSpecialOrthogonal_realCliffordSpinMulSign
    (g : realCliffordSpinGroupZero n × Multiplicative (ZMod 2)) :
    spinToSpecialOrthogonal (realCliffordForm n 0) (realCliffordSpinMulSign n g) =
      spinToSpecialOrthogonal (realCliffordForm n 0) g.1 := by
  rw [realCliffordSpinMulSign_apply, map_mul,
    spinToSpecialOrthogonal_realCliffordSpinDoubleCoverZero_inl, mul_one]

/-- Multiplication by the central signs lifts the first projection along the double cover
`Spin(n) → SO(n)`. -/
theorem spinToSpecialOrthogonal_comp_realCliffordSpinMulSign :
    (spinToSpecialOrthogonal (realCliffordForm n 0)).comp (realCliffordSpinMulSign n) =
      (spinToSpecialOrthogonal (realCliffordForm n 0)).comp (MonoidHom.fst _ _) :=
  MonoidHom.ext (spinToSpecialOrthogonal_realCliffordSpinMulSign n)

/-- Multiplication by the central signs lifts the first projection along the vector action
`Spin(n) → SO(n) ⊆ GL(ℝⁿ)`, along which Spin structures lift the orthonormal frame bundle. -/
theorem subtype_comp_spinToSpecialOrthogonal_comp_realCliffordSpinMulSign :
    (((QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)).subtype).comp
        (spinToSpecialOrthogonal (realCliffordForm n 0))).comp (realCliffordSpinMulSign n) =
      (((QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)).subtype).comp
        (spinToSpecialOrthogonal (realCliffordForm n 0))).comp (MonoidHom.fst _ _) := by
  rw [MonoidHom.comp_assoc, spinToSpecialOrthogonal_comp_realCliffordSpinMulSign,
    MonoidHom.comp_assoc]

/-- Multiplying the identity by a sign is the inclusion of the kernel of `Spin(n) → SO(n)`. -/
@[simp]
theorem realCliffordSpinMulSign_comp_inr :
    (realCliffordSpinMulSign n).comp (MonoidHom.inr _ _) =
      (realCliffordSpinDoubleCoverZero n).inl :=
  MonoidHom.ext fun ε ↦ by simp

/-- **The signs are the kernel of the vector action**: the elements `μ (1, ε)` of `Spin(n)` are
exactly those acting trivially on `ℝⁿ` through `Spin(n) → SO(n) ⊆ GL(ℝⁿ)`. -/
theorem range_realCliffordSpinMulSign_comp_inr_eq_ker :
    ((realCliffordSpinMulSign n).comp (MonoidHom.inr _ _)).range =
      (((QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)).subtype).comp
        (spinToSpecialOrthogonal (realCliffordForm n 0))).ker := by
  rw [realCliffordSpinMulSign_comp_inr,
    (realCliffordSpinDoubleCoverZero n).range_inl_eq_ker_rightHom,
    realCliffordSpinDoubleCoverZero_rightHom]
  ext g
  simp only [MonoidHom.mem_ker, MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype,
    OneMemClass.coe_eq_one]

/-- Multiplying by the trivial sign changes nothing: `μ (g, 1) = g`. -/
@[simp]
theorem realCliffordSpinMulSign_comp_inl :
    (realCliffordSpinMulSign n).comp (MonoidHom.inl _ _) = MonoidHom.id _ :=
  MonoidHom.ext fun g ↦ by simp

/-- Multiplying by the sign `ε` and then by `ε'` is multiplying by `ε ε'`. -/
theorem realCliffordSpinMulSign_realCliffordSpinMulSign (g : realCliffordSpinGroupZero n)
    (ε ε' : Multiplicative (ZMod 2)) :
    realCliffordSpinMulSign n (realCliffordSpinMulSign n (g, ε), ε') =
      realCliffordSpinMulSign n (g, ε * ε') := by
  simp only [realCliffordSpinMulSign_apply, map_mul, mul_assoc]

end CliffordAlgebra

namespace TauCeti

open _root_.CliffordAlgebra

variable (p q : ℕ)

/-- **The block sum sends the signs of the second factor to the signs**: for a sign `ε` of
`Spin(q)`, `realCliffordSpinBlockSum p q (1, ε) = ε` in `Spin(p + q)`. -/
@[simp]
theorem realCliffordSpinBlockSum_one_inl [NeZero q] (ε : Multiplicative (ZMod 2)) :
    realCliffordSpinBlockSum p q (1, (realCliffordSpinDoubleCoverZero q).inl ε) =
      (realCliffordSpinDoubleCoverZero (p + q)).inl ε := by
  obtain rfl | rfl : ε = 1 ∨ ε = Multiplicative.ofAdd 1 := by revert ε; decide
  · simp only [map_one, Prod.mk_one_one]
  · rw [realCliffordSpinDoubleCoverZero_inl_ofAdd_one,
      realCliffordSpinDoubleCoverZero_inl_ofAdd_one,
      realCliffordSpinBlockSum_apply, spinGroupProd_one_negOne,
      QuadraticMap.IsometryEquiv.spinGroupEquiv_apply, QuadraticMap.Isometry.spinGroupMap_negOne]

/-- **The block sum sends the signs of the first factor to the signs**: for a sign `ε` of
`Spin(p)`, `realCliffordSpinBlockSum p q (ε, 1) = ε` in `Spin(p + q)`. -/
@[simp]
theorem realCliffordSpinBlockSum_inl_one [NeZero p] (ε : Multiplicative (ZMod 2)) :
    realCliffordSpinBlockSum p q ((realCliffordSpinDoubleCoverZero p).inl ε, 1) =
      (realCliffordSpinDoubleCoverZero (p + q)).inl ε := by
  obtain rfl | rfl : ε = 1 ∨ ε = Multiplicative.ofAdd 1 := by revert ε; decide
  · simp only [map_one, Prod.mk_one_one]
  · rw [realCliffordSpinDoubleCoverZero_inl_ofAdd_one,
      realCliffordSpinDoubleCoverZero_inl_ofAdd_one,
      realCliffordSpinBlockSum_apply, spinGroupProd_negOne_one,
      QuadraticMap.IsometryEquiv.spinGroupEquiv_apply, QuadraticMap.Isometry.spinGroupMap_negOne]

/-- **The block sum commutes with multiplying the second factor by a sign**:
`(a, b ε) ↦ (a ⊕ b) ε`. -/
theorem realCliffordSpinBlockSum_mk_realCliffordSpinMulSign [NeZero q]
    (a : realCliffordSpinGroupZero p) (b : realCliffordSpinGroupZero q)
    (ε : Multiplicative (ZMod 2)) :
    realCliffordSpinBlockSum p q (a, realCliffordSpinMulSign q (b, ε)) =
      realCliffordSpinMulSign (p + q) (realCliffordSpinBlockSum p q (a, b), ε) := by
  rw [realCliffordSpinMulSign_apply, realCliffordSpinMulSign_apply,
    ← realCliffordSpinBlockSum_one_inl, ← map_mul, Prod.mk_mul_mk, mul_one]

/-- **The block sum commutes with multiplying the first factor by a sign**:
`(a ε, b) ↦ (a ⊕ b) ε`. -/
theorem realCliffordSpinBlockSum_realCliffordSpinMulSign_mk [NeZero p]
    (a : realCliffordSpinGroupZero p) (b : realCliffordSpinGroupZero q)
    (ε : Multiplicative (ZMod 2)) :
    realCliffordSpinBlockSum p q (realCliffordSpinMulSign p (a, ε), b) =
      realCliffordSpinMulSign (p + q) (realCliffordSpinBlockSum p q (a, b), ε) := by
  rw [realCliffordSpinMulSign_apply, realCliffordSpinMulSign_apply,
    ← realCliffordSpinBlockSum_inl_one, ← map_mul, Prod.mk_mul_mk, mul_one]

end TauCeti
