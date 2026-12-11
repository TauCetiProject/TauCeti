/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
public import Mathlib.NumberTheory.Padics.RingHoms
public import TauCeti.LinearAlgebra.BilinearForm.Characteristic
import TauCeti.Algebra.BigOperators.Ring.Finset
import TauCeti.LinearAlgebra.BilinearForm.Diagonalization
import TauCeti.LinearAlgebra.BilinearForm.Even.Henselian
import TauCeti.LinearAlgebra.BilinearForm.Isometry
import TauCeti.LinearAlgebra.BilinearForm.Odd.LocalRing
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.Prod
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.PerfectPairing.Basis
import TauCeti.NumberTheory.Padics.BilinearForm.OddUnimodular
import TauCeti.NumberTheory.Padics.DyadicUnits
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.Henselian.Basic

/-!
# Unimodular forms over `ℤ_[2]`

A symmetric bilinear form over `ℤ_[2]` with unit Gram determinant is either *even*, when `2`
divides every self-pairing `B x x` (type II), or *odd*, when some `B x x` is a unit (type I). Its
*oddity* is the self-pairing of a characteristic vector modulo `8`, which is well defined
(`LinearMap.BilinForm.IsCharacteristic.eight_dvd_apply_self_sub_apply_self`) and is `0` for even
forms (`LinearMap.BilinForm.IsCharacteristic.eight_dvd_apply_self_of_forall_two_dvd`).

This file proves that the rank, the type, the determinant square class and the oddity classify
unimodular forms over `ℤ_[2]`. It assembles the even classification
`LinearMap.BilinForm.IsSymm.equivalent_iff_isSquare_det_mul_det_of_even` and the odd one
`LinearMap.BilinForm.IsSymm.equivalent_iff_isSquare_det_mul_det_and_eight_dvd_of_odd`; the type is
an isometry invariant by `LinearMap.BilinForm.Equivalent.forall_two_dvd_apply_self_iff`. The type
is not determined by the other three: the hyperbolic plane `!![0, 1; 1, 0]` and the diagonal form
`⟨1, -1⟩` both have rank two, determinant `-1` and oddity `0`, and only the second represents a
unit.

The determinant square class may be replaced by the sign `χ₈(det)`, the entry of the Conway–Sloane
`2`-adic symbol: modulo `4` the determinant is `1 + t - n` for the oddity `t` and the rank `n`, and
a unit modulo `8` is determined by its residue modulo `4` and its value under `χ₈`.

## Main results

* `LinearMap.BilinForm.IsSymm.equivalent_iff_two_dvd_iff_and_isSquare_det_mul_det_and_eight_dvd`:
  two unimodular forms of the same rank over `ℤ_[2]` are isometric exactly when they have the same
  type, the product of their Gram determinants is a square, and their characteristic vectors have
  the same self-pairing modulo `8`.
* `LinearMap.BilinForm.IsSymm.four_dvd_det_toMatrix_sub_one_sub_apply_self_add_card`: the
  determinant of a unimodular form over `ℤ_[2]` is `1 + t - n` modulo `4`.
* `LinearMap.BilinForm.IsSymm.equivalent_iff_two_dvd_iff_and_χ₈_eq_and_eight_dvd`: unimodular forms
  of the same rank over `ℤ_[2]` are classified by their type, sign and oddity.
* `LinearMap.BilinForm.χ₈_toZModPow_three_det_toMatrix_eq`: the determinant sign `χ₈(det)` is
  invariant under change of finite basis.
* `LinearMap.BilinForm.iIsOrtho.χ₈_det_toMatrix_eq`: the determinant sign `χ₈(det)` in any basis
  equals `χ₈` of the diagonal product of an orthogonal basis.
* `LinearMap.BilinForm.iIsOrtho.toZModPow_three_apply_self_eq_sum`: the oddity modulo `8` of a
  unit-diagonal orthogonal basis equals the sum of its diagonal entries.

## References

* O. T. O'Meara, *Introduction to Quadratic Forms*, §93.
* J. W. S. Cassels, *Rational Quadratic Forms*, Chapter 8, §4.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 15, §7.
-/

public section

open Module ZMod
open LinearMap (BilinForm)

namespace LinearMap.BilinForm

variable {M N : Type*} [AddCommGroup M] [Module ℤ_[2] M] [AddCommGroup N] [Module ℤ_[2] N]
  {B : BilinForm ℤ_[2] M} {C : BilinForm ℤ_[2] N}

/-- **Classification of unimodular forms over `ℤ_[2]`.** Let `B` and `C` be symmetric forms over
`ℤ_[2]` with unit Gram determinants in bases of the same size, and let `w` and `w'` be
characteristic vectors for `B` and `C`. Then `B` and `C` are isometric exactly when

* `B` is even if and only if `C` is even,
* the product of their Gram determinants is a square, and
* `B w w ≡ C w' w'` modulo `8`, that is, their oddities agree. -/
theorem IsSymm.equivalent_iff_two_dvd_iff_and_isSquare_det_mul_det_and_eight_dvd
    (hB : B.IsSymm) (hC : C.IsSymm) {n : ℕ} (b : Basis (Fin n) ℤ_[2] M)
    (c : Basis (Fin n) ℤ_[2] N) (hBdet : IsUnit (B.toMatrix b).det)
    (hCdet : IsUnit (C.toMatrix c).det) {w : M} {w' : N} (hw : B.IsCharacteristic w)
    (hw' : C.IsCharacteristic w') :
    B.Equivalent C ↔ ((∀ x, (2 : ℤ_[2]) ∣ B x x) ↔ ∀ y, (2 : ℤ_[2]) ∣ C y y) ∧
      IsSquare ((B.toMatrix b).det * (C.toMatrix c).det) ∧ (8 : ℤ_[2]) ∣ C w' w' - B w w := by
  have : Free ℤ_[2] N := .of_basis c
  have : C.IsPerfPair := c.isPerfPair_of_isUnit_det c C hCdet
  refine ⟨fun h ↦ ⟨h.forall_two_dvd_apply_self_iff, h.isSquare_det_mul_det b c, ?_⟩,
    fun ⟨hpar, hsq, h8⟩ ↦ ?_⟩
  · -- An isometry carries `w` to a characteristic vector of `C`.
    obtain ⟨f⟩ := h
    have hfw : C.IsCharacteristic (f w) := f.isCharacteristic_apply_iff.mpr hw
    simpa only [IsometryEquiv.map_app] using hfw.eight_dvd_apply_self_sub_apply_self hC hw'
  by_cases hBe : ∀ x, (2 : ℤ_[2]) ∣ B x x
  · exact (hB.equivalent_iff_isSquare_det_mul_det_of_even (PadicInt.card_residueField 2)
      PadicInt.not_isSquare_neg_three hC hBe (hpar.mp hBe) b c hBdet hCdet).mpr hsq
  · exact (hB.equivalent_iff_isSquare_det_mul_det_and_eight_dvd_of_odd hC b c hBdet hCdet
      (exists_isUnit_apply_self_of_not_forall_two_dvd hBe)
      (exists_isUnit_apply_self_of_not_forall_two_dvd (mt hpar.mpr hBe)) hw hw').mpr ⟨hsq, h8⟩

/-! ### The determinant modulo `4`, and the classification by sign and oddity -/

/-- **The determinant of a unimodular form over `ℤ_[2]` modulo `4`.** Let `B` be a symmetric form
over `ℤ_[2]` whose Gram matrix in a basis `b` of size `n` has a unit determinant, and let `w` be a
characteristic vector. Then `det ≡ 1 + B w w - n` modulo `4`: the determinant modulo `4` is
determined by the rank and the oddity. For instance the hyperbolic plane `!![0, 1; 1, 0]`, of
rank `2` and oddity `0`, has determinant `-1 ≡ 1 + 0 - 2`, and `⟨3, 3⟩`, of oddity `6`, has
determinant `9 ≡ 1 + 6 - 2`. -/
theorem IsSymm.four_dvd_det_toMatrix_sub_one_sub_apply_self_add_card (hB : B.IsSymm) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ_[2] M) (hdet : IsUnit (B.toMatrix b).det) {w : M}
    (hw : B.IsCharacteristic w) :
    (4 : ℤ_[2]) ∣ (B.toMatrix b).det - 1 - B w w + Fintype.card ι := by
  -- The orthogonal sum `D = B ⊥ ⟨1⟩` on `M × ℤ_[2]`, with the basis `d` extending `b`.
  set D : BilinForm ℤ_[2] (M × ℤ_[2]) := B.prod (LinearMap.mul ℤ_[2] ℤ_[2])
  set d := b.prod (Basis.singleton Unit ℤ_[2])
  set e := d.reindex (Fintype.equivFin (ι ⊕ Unit))
  have hedet : (D.toMatrix e).det = (B.toMatrix b).det := by
    rw [det_toMatrix_reindex, det_toMatrix_prod_mul]
  obtain ⟨c, hc, hcu⟩ := hB.exists_orthogonal_basis_isUnit_prod_mul b hdet
  have hw' : D.IsCharacteristic (w, 1) := hw.prod (isCharacteristic_mul_one
    PadicInt.two_dvd_sq_sub_self)
  have : Module.Free ℤ_[2] (M × ℤ_[2]) := .of_basis c
  have : D.IsPerfPair := c.isPerfPair_of_isUnit_det c D (hc.isUnit_det_toMatrix hcu)
  obtain ⟨r, hr⟩ := hw'.eight_dvd_apply_self_sub_apply_self hc.isSymm
    (hc.isCharacteristic_sum PadicInt.two_dvd_sq_sub_self)
  have hD1 : D (w, 1) (w, 1) = B w w + 1 := by simp [D, prod_apply]
  rw [D.apply_sum_sum fun i _ j _ hij ↦ iIsOrtho_def.mp hc i j hij, hD1] at hr
  -- The determinants in `e` and in `c` differ by the square of a unit.
  obtain ⟨s, hs⟩ := PadicInt.eight_dvd_sq_sub_one_of_isUnit (c.isUnit_det e)
  rw [Basis.det_apply] at hs
  obtain ⟨f, hf⟩ := Finset.sq_dvd_prod_sub_one_sub_sum_add_card Finset.univ
    (u := fun i ↦ D (c i) (c i)) (r := (2 : ℤ_[2])) fun i _ ↦ by
      have hui : IsUnit (D (c i) (c i)) := hcu i
      simpa only [pow_one, Nat.cast_ofNat, IsUnit.unit_spec] using
        (TauCeti.mem_unitsPrincipal_iff (f := 1) (u := hui.unit)).mp
          (by simp only [TauCeti.unitsPrincipal_two_one, Subgroup.mem_top])
  norm_num1 at hf
  have hdet' := det_toMatrix_eq_det_sq_mul_det c e D
  rw [hedet, hc.det_toMatrix] at hdet'
  simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_unit] at hf
  refine ⟨f + 2 * s * ∏ i, D (c i) (c i) + 2 * r, ?_⟩
  rw [hdet']
  push_cast at hf ⊢
  linear_combination (∏ i, D (c i) (c i)) * hs + hf + hr

/-- **Classification of unimodular forms over `ℤ_[2]` by type, sign and oddity.** Let `B` and `C`
be symmetric forms over `ℤ_[2]` with unit Gram determinants in bases of the same size, and let `w`
and `w'` be characteristic vectors. Then `B` and `C` are isometric exactly when they have the same
type, the same sign `χ₈(det)`, and the same oddity modulo `8`. These are the entries of the
Conway–Sloane `2`-adic symbol of a unimodular constituent; the determinant square class is
recovered from them by
`LinearMap.BilinForm.IsSymm.four_dvd_det_toMatrix_sub_one_sub_apply_self_add_card`. -/
theorem IsSymm.equivalent_iff_two_dvd_iff_and_χ₈_eq_and_eight_dvd (hB : B.IsSymm) (hC : C.IsSymm)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ_[2] M) (c : Basis ι ℤ_[2] N)
    (hBdet : IsUnit (B.toMatrix b).det) (hCdet : IsUnit (C.toMatrix c).det) {w : M} {w' : N}
    (hw : B.IsCharacteristic w) (hw' : C.IsCharacteristic w') :
    B.Equivalent C ↔ ((∀ x, (2 : ℤ_[2]) ∣ B x x) ↔ ∀ y, (2 : ℤ_[2]) ∣ C y y) ∧
      χ₈ (PadicInt.toZModPow 3 (B.toMatrix b).det) = χ₈ (PadicInt.toZModPow 3 (C.toMatrix c).det) ∧
        (8 : ℤ_[2]) ∣ C w' w' - B w w := by
  set b' := b.reindex (Fintype.equivFin ι)
  set c' := c.reindex (Fintype.equivFin ι)
  rw [hB.equivalent_iff_two_dvd_iff_and_isSquare_det_mul_det_and_eight_dvd hC b' c'
    (by rwa [det_toMatrix_reindex]) (by rwa [det_toMatrix_reindex]) hw hw',
    det_toMatrix_reindex, det_toMatrix_reindex,
    PadicInt.isSquare_mul_iff_toZModPow_three_eq hBdet hCdet]
  refine and_congr_right fun _ ↦ ⟨fun ⟨h, h8⟩ ↦ ⟨by rw [h], h8⟩, fun ⟨hχ, h8⟩ ↦ ⟨?_, h8⟩⟩
  -- The determinants agree modulo `4`, and a unit modulo `8` is determined by its residue
  -- modulo `4` and its sign.
  obtain ⟨u, hu⟩ := hB.four_dvd_det_toMatrix_sub_one_sub_apply_self_add_card b hBdet hw
  obtain ⟨v, hv⟩ := hC.four_dvd_det_toMatrix_sub_one_sub_apply_self_add_card c hCdet hw'
  obtain ⟨r, hr⟩ := h8
  have h4 : (B.toMatrix b).det = (C.toMatrix c).det + 4 * (u - v - 2 * r) := by
    linear_combination hu - hv - hr
  have hX := PadicInt.isUnit_iff_toZModPow_three_mul_self.mp hCdet
  rw [h4, map_add, map_mul, map_ofNat] at hχ ⊢
  generalize PadicInt.toZModPow 3 (C.toMatrix c).det = X at hX hχ ⊢
  generalize PadicInt.toZModPow 3 (u - v - 2 * r) = Y at hχ ⊢
  revert X Y
  decide

/-- Changing between two finite bases of `M` leaves `χ₈(det B)` unchanged, since the
basis-change matrix has unit determinant. -/
theorem χ₈_toZModPow_three_det_toMatrix_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : BilinForm ℤ_[2] M) (b b' : Basis ι ℤ_[2] M) :
    χ₈ (PadicInt.toZModPow 3 (B.toMatrix b).det) =
      χ₈ (PadicInt.toZModPow 3 (B.toMatrix b').det) := by
  rw [det_toMatrix_eq_det_sq_mul_det b' b, map_mul, map_pow, map_mul, map_pow,
    (by decide : ∀ x : ZMod (2 ^ 3), x * x = 1 → χ₈ x ^ 2 = 1) _
      (PadicInt.isUnit_iff_toZModPow_three_mul_self.mp
        (Matrix.isUnit_det_of_right_inverse (b'.toMatrix_mul_toMatrix_flip b))),
    one_mul]

/-- The determinant sign `χ₈(det)` in any finite basis `b` equals `χ₈` of the product of the
diagonal entries in any orthogonal basis `c`. -/
theorem iIsOrtho.χ₈_det_toMatrix_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : Basis ι ℤ_[2] M} (hc : B.iIsOrtho c) (b : Basis ι ℤ_[2] M) :
    χ₈ (PadicInt.toZModPow 3 (B.toMatrix b).det) =
      χ₈ (∏ i, PadicInt.toZModPow 3 (B (c i) (c i))) := by
  rw [B.χ₈_toZModPow_three_det_toMatrix_eq b c, hc.det_toMatrix, map_prod]

/-- The oddity modulo `8` of a form with a unit-diagonal orthogonal basis `c` equals the sum of
the diagonal entries `B (c i) (c i)` modulo `8`. -/
theorem iIsOrtho.toZModPow_three_apply_self_eq_sum {ι : Type*} [Fintype ι]
    {c : Basis ι ℤ_[2] M} (hc : B.iIsOrtho c) (hcu : ∀ i, IsUnit (B (c i) (c i)))
    {w : M} (hw : B.IsCharacteristic w) :
    PadicInt.toZModPow 3 (B w w) = ∑ i, PadicInt.toZModPow 3 (B (c i) (c i)) := by
  classical
  have : Free ℤ_[2] M := .of_basis c
  have : B.IsPerfPair := c.isPerfPair_of_isUnit_det c B (hc.isUnit_det_toMatrix hcu)
  have h8 := hw.eight_dvd_apply_self_sub_apply_self hc.isSymm
    (hc.isCharacteristic_sum PadicInt.two_dvd_sq_sub_self)
  rw [B.apply_sum_sum fun i _ j _ hij ↦ iIsOrtho_def.mp hc i j hij] at h8
  simpa [map_sum] using PadicInt.eight_dvd_sub_iff_toZModPow_three_eq.mp h8

end LinearMap.BilinForm
