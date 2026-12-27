/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Fiber
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TwoTorsion
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.KernelCard

/-!
# Kernels of dual isogenies and degree torsion

For an isogeny `φ : W₁ → W₂`, the identity `φ̂ ∘ φ = [deg φ]` gives an exact sequence
`ker φ → W₁[deg φ] → ker φ̂`. The first map is inclusion and the second is induced by `φ`.
Over a separably closed field, if `φ` is separable, the second map is surjective.
If `φ̂` is separable, applying this to the dual lifts every point of `ker φ` through `φ̂`
on degree torsion.

These are the native-point counterparts of `TauCeti.Isogeny.kerCoeffToTorsionCoeff` and
`TauCeti.Isogeny.torsionCoeffToDualKerCoeff` in
`TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Torsion`.
There `TauCeti.Isogeny.torsionShortExact` packages the same sequence over a separable closure
as discrete Galois modules. Here the maps are defined over any field, without coefficient
or cohomology imports; surjectivity only needs separability of the relevant isogeny.

For any multiple `n` of `φ.degree`, `kerToTorsionOfDegreeDvd` embeds `ker φ` in `W₁[n]`
over any field. It preserves the underlying point and agrees with `kerToTorsion` at
`n = φ.degree`. Its image consists exactly of the `n`-torsion points killed by `φ`
(`mem_range_kerToTorsionOfDegreeDvd_iff`).

A point of order dividing `2` killed by `φ` is killed by `deg φ`, so an isogeny of odd degree is
injective on rational two-torsion (`TauCeti.Isogeny.natCard_torsionBy_two_le_of_odd`). Applied to
`φ` and to its dual, isogenous curves then have full rational two-torsion together
(`TauCeti.Isogeny.fullRationalTwo_iff_of_odd`).

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, III.6 and III.8.
-/

public section

noncomputable section

open WeierstrassCurve.Affine

namespace TauCeti.Isogeny

variable {F : Type*} [Field F] [DecidableEq F]
  {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic] [W₂.IsElliptic]
  (φ : Isogeny W₁ W₂)

/-- A point killed by an isogeny is killed by its degree. -/
theorem nsmul_eq_zero_of_mem_ker_pointMapHom {P : W₁.Point}
    (hP : P ∈ (Hom.ofIsogeny φ).pointMapHom.ker) : φ.degree • P = 0 := by
  rw [← φ.pointMap_dual_pointMap, (Hom.mem_ker_pointMapHom_iff _ _).mp hP]
  exact (Hom.ofIsogeny φ.dual).pointMap_zero

/-- The inclusion of the kernel into `n`-torsion when the degree divides `n`. -/
def kerToTorsionOfDegreeDvd {n : ℕ} (hd : φ.degree ∣ n) :
    (Hom.ofIsogeny φ).pointMapHom.ker →+ Submodule.torsionBy ℤ W₁.Point (n : ℤ) :=
  AddSubgroup.inclusion (K := (Submodule.torsionBy ℤ W₁.Point (n : ℤ)).toAddSubgroup)
    fun _ hP ↦ (Submodule.mem_toAddSubgroup _).mpr <|
      Submodule.torsionBy_le_torsionBy_of_dvd _ _ (Int.natCast_dvd_natCast.mpr hd) <| by
        simpa only [Submodule.mem_torsionBy_iff, natCast_zsmul] using
          φ.nsmul_eq_zero_of_mem_ker_pointMapHom hP

/-- The inclusion of an isogeny's kernel in the torsion subgroup at its degree. -/
def kerToTorsion : (Hom.ofIsogeny φ).pointMapHom.ker →+
    Submodule.torsionBy ℤ W₁.Point (φ.degree : ℤ) :=
  φ.kerToTorsionOfDegreeDvd dvd_rfl

-- Simplify the projection before a numeral cast in the torsion index is normalized.
/-- The inclusion at a specified level preserves the underlying point. -/
@[simp↓]
theorem coe_kerToTorsionOfDegreeDvd {n : ℕ} (hd : φ.degree ∣ n)
    (P : (Hom.ofIsogeny φ).pointMapHom.ker) :
    (φ.kerToTorsionOfDegreeDvd hd P : W₁.Point) = P := by
  rw [kerToTorsionOfDegreeDvd, AddSubgroup.coe_inclusion]

/-- Inclusion in degree torsion does not change the underlying point. -/
@[simp]
theorem coe_kerToTorsion (P : (Hom.ofIsogeny φ).pointMapHom.ker) :
    (φ.kerToTorsion P : W₁.Point) = P :=
  φ.coe_kerToTorsionOfDegreeDvd dvd_rfl P

-- Check vanishing before projecting a kernel element such as ⟨P, hP⟩ to P.
/-- The isogeny kills the image of its kernel in torsion at a multiple of the degree. -/
@[simp↓]
theorem pointMap_kerToTorsionOfDegreeDvd {n : ℕ} (hd : φ.degree ∣ n)
    (P : (Hom.ofIsogeny φ).pointMapHom.ker) :
    (Hom.ofIsogeny φ).pointMap (φ.kerToTorsionOfDegreeDvd hd P) = 0 := by
  rw [coe_kerToTorsionOfDegreeDvd, Hom.pointMap_coe_ker]

/-- The isogeny kills every point in the image of its kernel inclusion. -/
@[simp↓]
theorem pointMap_kerToTorsion (P : (Hom.ofIsogeny φ).pointMapHom.ker) :
    (Hom.ofIsogeny φ).pointMap (φ.kerToTorsion P) = 0 :=
  φ.pointMap_kerToTorsionOfDegreeDvd dvd_rfl P

/-- Inclusion into torsion at a multiple of the degree is injective. -/
theorem kerToTorsionOfDegreeDvd_injective {n : ℕ} (hd : φ.degree ∣ n) :
    Function.Injective (φ.kerToTorsionOfDegreeDvd hd) :=
  AddSubgroup.inclusion_injective _

/-- The map from the kernel to degree torsion is injective. -/
theorem kerToTorsion_injective : Function.Injective φ.kerToTorsion :=
  φ.kerToTorsionOfDegreeDvd_injective dvd_rfl

/-- The map from degree torsion to the dual kernel, `R ↦ φ R`. -/
def torsionToDualKer :
    Submodule.torsionBy ℤ W₁.Point (φ.degree : ℤ) →+
      (Hom.ofIsogeny φ.dual).pointMapHom.ker where
  toFun R := ⟨(Hom.ofIsogeny φ).pointMap R, by
    rw [Hom.mem_ker_pointMapHom_iff, φ.pointMap_dual_pointMap]
    simpa only [Submodule.mem_torsionBy_iff, natCast_zsmul] using R.property⟩
  map_zero' := Subtype.ext ((Hom.ofIsogeny φ).pointMap_zero)
  map_add' R S := Subtype.ext ((Hom.ofIsogeny φ).pointMap_add R S)

/-- The map to the dual kernel is the original isogeny on underlying points. -/
@[simp]
theorem coe_torsionToDualKer (R : Submodule.torsionBy ℤ W₁.Point (φ.degree : ℤ)) :
    (φ.torsionToDualKer R : W₂.Point) = (Hom.ofIsogeny φ).pointMap R :=
  (rfl)

/-- The dual sends degree torsion into the original kernel. -/
theorem dual_pointMap_mem_ker_pointMapHom
    (S : Submodule.torsionBy ℤ W₂.Point (φ.degree : ℤ)) :
    (Hom.ofIsogeny φ.dual).pointMap S ∈ (Hom.ofIsogeny φ).pointMapHom.ker := by
  rw [Hom.mem_ker_pointMapHom_iff, φ.pointMap_pointMap_dual]
  simpa only [Submodule.mem_torsionBy_iff, natCast_zsmul] using S.property

/-- The kernel of the map from degree torsion consists exactly of the points killed by `φ`. -/
@[simp]
theorem torsionToDualKer_eq_zero_iff
    (R : Submodule.torsionBy ℤ W₁.Point (φ.degree : ℤ)) :
    φ.torsionToDualKer R = 0 ↔ (Hom.ofIsogeny φ).pointMap R = 0 :=
  Subtype.ext_iff

/-- At any multiple of the degree, the image consists of the torsion points killed by `φ`. -/
@[simp↓]
theorem mem_range_kerToTorsionOfDegreeDvd_iff {n : ℕ} (hd : φ.degree ∣ n)
    (R : Submodule.torsionBy ℤ W₁.Point (n : ℤ)) :
    R ∈ (φ.kerToTorsionOfDegreeDvd hd).range ↔ (Hom.ofIsogeny φ).pointMap R = 0 := by
  rw [kerToTorsionOfDegreeDvd, AddSubgroup.inclusion_range, AddSubgroup.mem_addSubgroupOf,
    Hom.mem_ker_pointMapHom_iff]

/-- The image of the kernel inclusion is exactly the degree-torsion points killed by `φ`.
Together with `torsionToDualKer_eq_zero_iff`, this expresses exactness at degree
torsion. -/
@[simp↓]
theorem mem_range_kerToTorsion_iff
    (R : Submodule.torsionBy ℤ W₁.Point (φ.degree : ℤ)) :
    R ∈ φ.kerToTorsion.range ↔ (Hom.ofIsogeny φ).pointMap R = 0 :=
  φ.mem_range_kerToTorsionOfDegreeDvd_iff dvd_rfl R

/-- **An isogeny of odd degree is injective on two-torsion**: a point `P` of order dividing `2`
killed by `φ` is also killed by the odd number `deg φ`, so `P = 0`. Hence `W₂(F)[2]` has at least
as many points as `W₁(F)[2]`. -/
theorem natCard_torsionBy_two_le_of_odd (hφ : Odd φ.degree) :
    Nat.card (AddSubgroup.torsionBy W₁.Point 2) ≤ Nat.card (AddSubgroup.torsionBy W₂.Point 2) := by
  have : Finite (AddSubgroup.torsionBy W₂.Point 2) :=
    WeierstrassCurve.finite_torsionBy W₂ two_ne_zero
  have hmem {W : WeierstrassCurve.Affine F} [W.IsElliptic] (P : W.Point) :
      P ∈ AddSubgroup.torsionBy W.Point 2 ↔ 2 • P = 0 := by
    rw [← Nat.cast_ofNat, AddSubgroup.torsionBy.nsmul_iff]
  refine Nat.card_le_card_of_injective
    (fun P ↦ ⟨(Hom.ofIsogeny φ).pointMap P, (hmem _).mpr ?_⟩) fun P Q hPQ ↦ Subtype.ext ?_
  · rw [← Hom.pointMap_nsmul, (hmem _).mp P.property, Hom.pointMap_zero]
  -- `P - Q` is killed by `2` and by the odd degree of `φ`
  obtain ⟨k, hk⟩ := hφ
  have h₁ : φ.degree • ((P : W₁.Point) - Q) = 0 := φ.nsmul_eq_zero_of_mem_ker_pointMapHom <| by
    rw [Hom.mem_ker_pointMapHom_iff, Hom.pointMap_sub, sub_eq_zero]
    exact congrArg Subtype.val hPQ
  have h₂ : 2 • ((P : W₁.Point) - Q) = 0 := by
    rw [nsmul_sub, (hmem _).mp P.property, (hmem _).mp Q.property, sub_zero]
  rw [hk, add_nsmul, mul_nsmul, h₂, nsmul_zero, zero_add, one_nsmul,
    sub_eq_zero] at h₁
  exact h₁

/-- **An isogeny of odd degree preserves the number of rational points of order dividing two**,
since both it and its dual are injective on two-torsion. -/
theorem natCard_torsionBy_two_eq_of_odd (hφ : Odd φ.degree) :
    Nat.card (AddSubgroup.torsionBy W₁.Point 2) = Nat.card (AddSubgroup.torsionBy W₂.Point 2) :=
  (φ.natCard_torsionBy_two_le_of_odd hφ).antisymm
    (φ.dual.natCard_torsionBy_two_le_of_odd (by rwa [degree_dual]))

/-- **Isogenous curves have full rational two-torsion together** when the isogeny has odd
degree. -/
theorem fullRationalTwo_iff_of_odd (hφ : Odd φ.degree) :
    WeierstrassCurve.FullRationalTwo W₁ ↔ WeierstrassCurve.FullRationalTwo W₂ := by
  rw [WeierstrassCurve.fullRationalTwo_def, WeierstrassCurve.fullRationalTwo_def]
  exact φ.natCard_torsionBy_two_eq_of_odd hφ ▸ Iff.rfl

variable [IsSepClosed F]

/-- For a separable isogeny, every point of the dual kernel is the image under `φ` of a
degree-torsion point. -/
theorem torsionToDualKer_surjective
    [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField] :
    Function.Surjective φ.torsionToDualKer := by
  intro Q
  obtain ⟨R, hR⟩ := φ.toPointHom_surjective (Q : W₂.Point)
  rw [← Hom.pointMap_ofIsogeny_eq_toPointHom] at hR
  refine ⟨⟨R, ?_⟩, Subtype.ext hR⟩
  rw [Submodule.mem_torsionBy_iff, natCast_zsmul, ← φ.pointMap_dual_pointMap, hR]
  exact Hom.pointMap_coe_ker _ Q

/-- If the dual is separable, every point killed by `φ` lifts through `φ̂` on degree torsion. -/
theorem exists_dual_pointMap_eq_of_mem_ker
    [Algebra.IsSeparable φ.dual.fieldPullback.fieldRange W₂.FunctionField] {P : W₁.Point}
    (hP : P ∈ (Hom.ofIsogeny φ).pointMapHom.ker) :
    ∃ S : Submodule.torsionBy ℤ W₂.Point (φ.degree : ℤ),
      (Hom.ofIsogeny φ.dual).pointMap S = P := by
  obtain ⟨S, hS⟩ := φ.dual.toPointHom_surjective P
  rw [← Hom.pointMap_ofIsogeny_eq_toPointHom] at hS
  refine ⟨⟨S, ?_⟩, hS⟩
  rw [Submodule.mem_torsionBy_iff, natCast_zsmul, ← φ.pointMap_pointMap_dual, hS]
  exact (Hom.mem_ker_pointMapHom_iff _ _).mp hP

end TauCeti.Isogeny
