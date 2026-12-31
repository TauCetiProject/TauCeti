/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Degree
public import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
public import TauCeti.Algebra.Group.Prod
import TauCeti.Algebra.Group.Subgroup.Map
public import TauCeti.AlgebraicGeometry.WeilDivisor.AbelJacobi.DegreeSplitting
public import TauCeti.AlgebraicGeometry.WeilDivisor.PicZeroQuotient
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.FunctionField
public import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula

/-!
# The degree homomorphism on the Picard group, and `Pic⁰` of a curve

Let `X` be a proper integral curve over a field `k`. Tensor product makes the
isomorphism classes of line bundles on `X` into the Picard group `Pic X`, and on it the
Euler-characteristic degree `deg L = χ(L) - χ(𝒪_X)` is additive. This file bundles that degree as
a homomorphism `Pic X →+ ℤ` and defines `Pic⁰ X`, the degree-zero part of the Picard group, as
its kernel.

When the codimension-one local rings are discrete valuation rings, `Pic⁰ X` is compared
with the divisor-side degree-zero class group. Under the isomorphism
`Cl(X) ≅ Pic X` of `TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Picard`, the degree of a line
bundle is the residue-degree-weighted degree `Σ_y D(y) [κ(y) : k]` of any divisor `D` of it, so
the two degree-zero subgroups correspond. Composing with the description of the abstract `Pic⁰`
as degree-zero divisors modulo principal divisors puts `Pic⁰ X` in the concrete form

`Pic⁰ X ≅ {D : deg D = 0} / {div f}`.

At a codimension-one point of residue degree one — for instance the image of a `k`-rational
point — the degree is surjective, so `Pic X ⧸ Pic⁰ X ≅ ℤ`. Choosing this point gives
`lineBundleClassAddEquivPicZeroProdInt` from the weighted divisor-class splitting and
`abelJacobiPicZero`, which subtracts the degree contribution of the base point.

For every nonzero integer `n`, all `n`-torsion classes have degree zero. Thus inclusion
identifies `Pic⁰(X)[n]` with `Pic(X)[n]`, without requiring a rational point or any restriction
on the characteristic. This compares torsion line bundles with torsion in the degree-zero
Picard group.

## Main declarations

* `LineBundleClass.eulerDegreeHom`, the degree `Pic X →+ ℤ`, and `LineBundleClass.picZero`,
  the subgroup `Pic⁰ X` it cuts out;
* `LineBundleClass.picZeroPullbackAddEquiv`: pullback along an isomorphism `X ≅ Y` over `k`
  identifies `Pic⁰ Y` with `Pic⁰ X`;
* `SchemeWeilDivisor.eulerDegree_classGroupToLineBundleClass`: the degree of the line
  bundle of a divisor class is the weighted degree of that class;
* `SchemeWeilDivisor.classGroupPicZeroAddEquivPicZero`, the isomorphism `Cl⁰(X) ≅ Pic⁰(X)`, and
  `SchemeWeilDivisor.weightedDegreeZeroQuotientAddEquivPicZero`, which presents `Pic⁰ X` as the
  degree-zero divisors modulo the principal ones;
* `SchemeWeilDivisor.picZeroAddEquivDegreeZeroClassGroup`: `Pic⁰ X ≅ Cl⁰(k(X))`, the degree-zero
  divisor class group of the function field;
* `SchemeWeilDivisor.eulerDegreeHom_surjective` and
  `SchemeWeilDivisor.picQuotientPicZeroAddEquivInt`: at a point of residue degree one the degree
  is onto `ℤ`, so `Pic X ⧸ Pic⁰ X ≅ ℤ`.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter II, Section 6 and Chapter IV, Section 1.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Chapter 7, Section 3.
-/

public section

open CategoryTheory AlgebraicGeometry Order

namespace TauCeti

namespace AlgebraicGeometry

universe u

noncomputable section

variable (k : Type u) [Field k] {X : Scheme.{u}} [IsIntegral X]
  [hX : Fact (∀ y : X, coheight y ≤ 1)] [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]

namespace LineBundleClass

variable (X) in
/-- The degree homomorphism `deg : Pic X →+ ℤ` of a proper curve over `k`, sending the class of a
line bundle `L` to `χ(L) - χ(𝒪_X)`. The Picard group is written additively, as `Additive` of the
tensor-product monoid of line-bundle classes. -/
def eulerDegreeHom : Additive (LineBundleClass X) →+ ℤ :=
  AddMonoidHom.mk' (fun a ↦ eulerDegree k a.toMul) fun a b ↦
    have := relativeDimensionLE_of_forall_coheight_le_of_field (X ↘ Spec (.of k)) hX.out
    eulerDegree_mul_of_isIntegral k a.toMul b.toMul

/-- The degree homomorphism evaluates to the Euler-characteristic degree. -/
@[simp]
lemma eulerDegreeHom_apply (a : Additive (LineBundleClass X)) :
    eulerDegreeHom k X a = eulerDegree k a.toMul :=
  (rfl)

variable (X) in
/-- **`Pic⁰ X`**, the degree-zero part of the Picard group of a proper curve over `k`: the kernel
of the Euler-characteristic degree. -/
def picZero : AddSubgroup (Additive (LineBundleClass X)) :=
  (eulerDegreeHom k X).ker

variable (X) in
/-- `Pic⁰ X` is the kernel of the degree. -/
lemma picZero_eq_ker : picZero k X = (eulerDegreeHom k X).ker :=
  (rfl)

/-- A line-bundle class lies in `Pic⁰ X` exactly when its degree vanishes. -/
@[simp]
lemma mem_picZero_iff {a : Additive (LineBundleClass X)} :
    a ∈ picZero k X ↔ eulerDegree k a.toMul = 0 := by
  rw [picZero_eq_ker, AddMonoidHom.mem_ker, eulerDegreeHom_apply]

variable {k} in
/-- **Pullback along an isomorphism over `k` identifies the groups `Pic⁰`.** -/
def picZeroPullbackAddEquiv {Y : Scheme.{u}} [IsIntegral Y] [Fact (∀ y : Y, coheight y ≤ 1)]
    [Y.Over (Spec (.of k))] [IsProper (Y ↘ Spec (.of k))] (e : X ≅ Y)
    [e.hom.IsOver (Spec (.of k))] : picZero k Y ≃+ picZero k X :=
  AddSubgroup.congrOfMapEq (pullbackEquiv e).toAdditive <|
    AddSubgroup.map_equiv_eq_of_forall_mem_iff _ fun a ↦ by
      rw [mem_picZero_iff, mem_picZero_iff, MulEquiv.toAdditive_apply_apply, toMul_ofMul,
        pullbackEquiv_apply,
        eulerDegree_pullback_of_isIso e.hom (comp_over e.hom (Spec (.of k)))]

variable {k} in
/-- The underlying line-bundle class of `picZeroPullbackAddEquiv e a` is the pullback of `a`. -/
@[simp]
lemma coe_picZeroPullbackAddEquiv_apply {Y : Scheme.{u}} [IsIntegral Y]
    [Fact (∀ y : Y, coheight y ≤ 1)] [Y.Over (Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]
    (e : X ≅ Y) [e.hom.IsOver (Spec (.of k))] (a : picZero k Y) :
    (picZeroPullbackAddEquiv e a : Additive (LineBundleClass X)) =
      Additive.ofMul (pullback e.hom (a : Additive (LineBundleClass Y)).toMul) := by
  rw [picZeroPullbackAddEquiv, AddSubgroup.coe_congrOfMapEq_apply, MulEquiv.toAdditive_apply_apply,
    pullbackEquiv_apply]

variable {k} in
/-- The underlying line-bundle class of `(picZeroPullbackAddEquiv e).symm a` is the pullback of `a`
along the inverse isomorphism. -/
@[simp]
lemma coe_picZeroPullbackAddEquiv_symm_apply {Y : Scheme.{u}} [IsIntegral Y]
    [Fact (∀ y : Y, coheight y ≤ 1)] [Y.Over (Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]
    (e : X ≅ Y) [e.hom.IsOver (Spec (.of k))] (a : picZero k X) :
    ((picZeroPullbackAddEquiv e).symm a : Additive (LineBundleClass Y)) =
      Additive.ofMul (pullback e.inv (a : Additive (LineBundleClass X)).toMul) := by
  rw [picZeroPullbackAddEquiv, AddSubgroup.coe_congrOfMapEq_symm_apply,
    MulEquiv.toAdditive_apply_symm_apply, pullbackEquiv_symm, pullbackEquiv_apply, Iso.symm_hom]

/-- Every line-bundle class killed by a nonzero integer has degree zero. No rational point or
prime-to-characteristic hypothesis is needed. -/
theorem torsionBy_le_picZero {n : ℤ} (hn : n ≠ 0) :
    AddSubgroup.torsionBy (Additive (LineBundleClass X)) n ≤ picZero k X := by
  intro a ha
  rw [picZero_eq_ker, AddMonoidHom.mem_ker]
  have h := congrArg (eulerDegreeHom k X) ((Submodule.mem_torsionBy_iff n a).mp ha)
  rw [map_zsmul, map_zero, zsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hn

/-- Inclusion of degree-zero classes identifies `Pic⁰(X)[n]` with `Pic(X)[n]` for every
nonzero integer `n`. The equivalence preserves the underlying line-bundle class and does not
require a rational point. -/
def picZeroTorsionAddEquiv {n : ℤ} (hn : n ≠ 0) :
    AddSubgroup.torsionBy (picZero k X) n ≃+
      AddSubgroup.torsionBy (Additive (LineBundleClass X)) n :=
  (AddEquiv.addSubgroupCongr (by
    ext a
    simp only [AddSubgroup.mem_addSubgroupOf]
    exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩)).trans
    (AddSubgroup.addSubgroupOfEquivOfLe (torsionBy_le_picZero k hn))

/-- The torsion comparison forgets only the proof that the class has degree zero. -/
@[simp]
lemma coe_picZeroTorsionAddEquiv_apply {n : ℤ} (hn : n ≠ 0)
    (a : AddSubgroup.torsionBy (picZero k X) n) :
    (picZeroTorsionAddEquiv k hn a : Additive (LineBundleClass X)) = a.val.val :=
  (rfl)

/-- The inverse torsion comparison keeps the underlying line-bundle class. -/
@[simp]
lemma coe_picZeroTorsionAddEquiv_symm_apply {n : ℤ} (hn : n ≠ 0)
    (a : AddSubgroup.torsionBy (Additive (LineBundleClass X)) n) :
    (((picZeroTorsionAddEquiv k hn).symm a : picZero k X) :
      Additive (LineBundleClass X)) = a.val :=
  (rfl)

end LineBundleClass

namespace SchemeWeilDivisor

variable [IsNoetherian X]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]

/-- **The degree on the Picard group computes the weighted degree of a divisor class.** Under
`Cl(X) ≅ Pic X`, the Euler-characteristic degree of the line bundle of a divisor class is the
residue-degree-weighted degree `Σ_y D(y) [κ(y) : k]` of that class. -/
@[simp]
theorem eulerDegree_classGroupToLineBundleClass
    (c : (WeilDivisor.OrderSystem.ofScheme X).ClassGroup) :
    LineBundleClass.eulerDegree k (classGroupToLineBundleClass hX.out c) =
      WeilDivisor.OrderSystem.weightedDegreeClass
        (fun y : CodimensionOnePoint X ↦ ((X ↘ Spec (.of k)).residueDegree y : ℤ))
        (isWeightedDegreeZero_residueDegree k hX.out) c := by
  obtain ⟨D, rfl⟩ := (WeilDivisor.OrderSystem.ofScheme X).divisorClass_surjective c
  have hdegree : relativeDegree (X ↘ Spec (.of k)) D =
      WeilDivisor.weightedDegree
        (fun y : CodimensionOnePoint X ↦ ((X ↘ Spec (.of k)).residueDegree y : ℤ)) D := by
    rw [WeilDivisor.weightedDegree_apply, ← relativeDegree_apply]
  simpa using hdegree

variable (X) in
/-- `Cl(X) ≅ Pic X` carries the degree-zero divisor classes onto `Pic⁰ X`. -/
theorem map_picZero :
    ((WeilDivisor.OrderSystem.ofScheme X).picZero
        (fun y : CodimensionOnePoint X ↦ ((X ↘ Spec (.of k)).residueDegree y : ℤ))
        (isWeightedDegreeZero_residueDegree k hX.out)).map
      (classGroupAddEquivLineBundleClass X).toAddMonoidHom =
      LineBundleClass.picZero k X := by
  ext a
  rw [AddSubgroup.mem_map]
  refine ⟨?_, fun ha ↦ ⟨(classGroupAddEquivLineBundleClass X).symm a, ?_, by simp⟩⟩
  · rintro ⟨c, hc, rfl⟩
    rw [LineBundleClass.mem_picZero_iff, AddEquiv.coe_toAddMonoidHom,
      classGroupAddEquivLineBundleClass_apply, toMul_ofMul]
    rwa [WeilDivisor.OrderSystem.mem_picZero,
      ← eulerDegree_classGroupToLineBundleClass] at hc
  · rw [WeilDivisor.OrderSystem.mem_picZero,
      ← eulerDegree_classGroupToLineBundleClass]
    have happly := congrArg Additive.toMul
      ((classGroupAddEquivLineBundleClass X).apply_symm_apply a)
    rw [classGroupAddEquivLineBundleClass_apply, toMul_ofMul] at happly
    rw [happly]
    exact (LineBundleClass.mem_picZero_iff (k := k)).mp ha

variable (X) in
/-- **`Cl⁰(X) ≅ Pic⁰(X)`.** On a proper integral curve over `k` whose codimension-one local rings
are discrete valuation rings, `D ↦ 𝒪_X(D)` identifies the degree-zero divisor classes with the
degree-zero part of the Picard group. -/
def classGroupPicZeroAddEquivPicZero :
    (WeilDivisor.OrderSystem.ofScheme X).picZero
        (fun y : CodimensionOnePoint X ↦ ((X ↘ Spec (.of k)).residueDegree y : ℤ))
        (isWeightedDegreeZero_residueDegree k hX.out) ≃+ LineBundleClass.picZero k X :=
  ((classGroupAddEquivLineBundleClass X).addSubgroupMap _).trans
    (AddEquiv.addSubgroupCongr (map_picZero k X))

/-- `Cl⁰(X) ≅ Pic⁰(X)` is the restriction of `Cl(X) ≅ Pic X`. -/
@[simp]
lemma coe_classGroupPicZeroAddEquivPicZero_apply
    (c : (WeilDivisor.OrderSystem.ofScheme X).picZero
      (fun y : CodimensionOnePoint X ↦ ((X ↘ Spec (.of k)).residueDegree y : ℤ))
      (isWeightedDegreeZero_residueDegree k hX.out)) :
    (classGroupPicZeroAddEquivPicZero k X c : Additive (LineBundleClass X)) =
      classGroupAddEquivLineBundleClass X (c : (WeilDivisor.OrderSystem.ofScheme X).ClassGroup) :=
  (rfl)

/-- The inverse of `Cl⁰(X) ≅ Pic⁰(X)` is the restriction of the inverse of `Cl(X) ≅ Pic X`. -/
@[simp]
lemma coe_classGroupPicZeroAddEquivPicZero_symm_apply (b : LineBundleClass.picZero k X) :
    ((classGroupPicZeroAddEquivPicZero k X).symm b :
        (WeilDivisor.OrderSystem.ofScheme X).ClassGroup) =
      (classGroupAddEquivLineBundleClass X).symm (b : Additive (LineBundleClass X)) :=
  (rfl)

section

open WeilDivisor

variable {x₀ : CodimensionOnePoint X} (hx₀ : (X ↘ Spec (.of k)).residueDegree x₀ = 1)

/-- A base point of residue degree one splits the Picard group into `Pic⁰(X)` and `ℤ`. -/
def lineBundleClassAddEquivPicZeroProdInt :
    Additive (LineBundleClass X) ≃+ LineBundleClass.picZero k X × ℤ :=
  (classGroupAddEquivLineBundleClass X).symm.trans <|
    ((OrderSystem.ofScheme X).classGroupAddEquivPicZeroProdInt
      (fun x ↦ ((X ↘ Spec (.of k)).residueDegree x : ℤ))
      (isWeightedDegreeZero_residueDegree k hX.out) (x₀ := x₀)
      (by exact_mod_cast hx₀)).trans <|
      (classGroupPicZeroAddEquivPicZero k X).prodCongr (AddEquiv.refl ℤ)

/-- The degree coordinate of the Picard splitting is the Euler degree. -/
@[simp]
lemma snd_lineBundleClassAddEquivPicZeroProdInt_apply (c : LineBundleClass X) :
    (lineBundleClassAddEquivPicZeroProdInt k hx₀ (Additive.ofMul c)).2 =
      LineBundleClass.eulerDegree k c := by
  obtain ⟨d, rfl⟩ := classGroupToLineBundleClass_surjective hX.out c
  rw [← classGroupAddEquivLineBundleClass_apply, lineBundleClassAddEquivPicZeroProdInt]
  simp only [AddEquiv.trans_apply, AddEquiv.symm_apply_apply,
    AddEquiv.prodCongr_apply, AddEquiv.refl_apply,
    OrderSystem.classGroupAddEquivPicZeroProdInt_apply, eulerDegree_classGroupToLineBundleClass]

/-- The first coordinate removes the Euler degree times the line-bundle class of the base point. -/
@[simp]
lemma coe_fst_lineBundleClassAddEquivPicZeroProdInt_apply (c : LineBundleClass X) :
    ((lineBundleClassAddEquivPicZeroProdInt k hx₀ (Additive.ofMul c)).1 :
      Additive (LineBundleClass X)) =
      Additive.ofMul c - LineBundleClass.eulerDegree k c •
        Additive.ofMul (toLineBundleClass hX.out (ofPoint x₀)) := by
  obtain ⟨d, rfl⟩ := classGroupToLineBundleClass_surjective hX.out c
  rw [← classGroupAddEquivLineBundleClass_apply, lineBundleClassAddEquivPicZeroProdInt,
    AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
  simp only [AddEquiv.trans_apply, AddEquiv.prodCongr_apply,
    OrderSystem.classGroupAddEquivPicZeroProdInt_apply, coe_classGroupPicZeroAddEquivPicZero_apply,
    OrderSystem.degreeCorrection_apply, map_sub, map_zsmul,
    classGroupAddEquivLineBundleClass_apply, classGroupToLineBundleClass_divisorClass,
    eulerDegree_classGroupToLineBundleClass]

/-- The inverse Picard splitting adds the specified multiple of the base-point line bundle. -/
@[simp]
lemma lineBundleClassAddEquivPicZeroProdInt_symm_apply
    (b : LineBundleClass.picZero k X) (n : ℤ) :
    (lineBundleClassAddEquivPicZeroProdInt k hx₀).symm (b, n) =
      (b : Additive (LineBundleClass X)) + n • Additive.ofMul
        (toLineBundleClass hX.out (ofPoint x₀)) := by
  rw [lineBundleClassAddEquivPicZeroProdInt]
  simp only [AddEquiv.symm_trans_apply, AddEquiv.symm_symm,
    AddEquiv.prodCongr_symm, AddEquiv.prodCongr_apply, AddEquiv.refl_symm, AddEquiv.refl_apply,
    OrderSystem.classGroupAddEquivPicZeroProdInt_symm_apply, map_add, map_zsmul,
    coe_classGroupPicZeroAddEquivPicZero_symm_apply, AddEquiv.apply_symm_apply,
    classGroupAddEquivLineBundleClass_apply, classGroupToLineBundleClass_divisorClass]

/-- The Abel–Jacobi class in `Pic⁰(X)` subtracts the residue degree times the base point. -/
def abelJacobiPicZero (x : CodimensionOnePoint X) : LineBundleClass.picZero k X :=
  classGroupPicZeroAddEquivPicZero k X
    ((OrderSystem.ofScheme X).weightedAbelJacobiClass _
      (isWeightedDegreeZero_residueDegree k hX.out) (x₀ := x₀) (by exact_mod_cast hx₀) x)

/-- The Abel–Jacobi class is the line bundle of the degree-corrected point divisor. -/
@[simp]
lemma coe_abelJacobiPicZero (x : CodimensionOnePoint X) :
    (abelJacobiPicZero k hx₀ x : Additive (LineBundleClass X)) =
      Additive.ofMul (toLineBundleClass hX.out
        (ofPoint x - ((X ↘ Spec (.of k)).residueDegree x : ℤ) • ofPoint x₀)) := by
  -- Transport the weighted divisor class to its associated line bundle.
  rw [abelJacobiPicZero, coe_classGroupPicZeroAddEquivPicZero_apply,
    OrderSystem.coe_weightedAbelJacobiClass, classGroupAddEquivLineBundleClass_apply,
    classGroupToLineBundleClass_divisorClass, weightedPointBaseDifference_eq_ofPoint_sub_zsmul]

/-- At a point of residue degree one, `abelJacobiPicZero` is the class of `𝒪_X(x - x₀)`. -/
lemma coe_abelJacobiPicZero_of_residueDegree_eq_one
    {x : CodimensionOnePoint X} (hx : (X ↘ Spec (.of k)).residueDegree x = 1) :
    (abelJacobiPicZero k hx₀ x : Additive (LineBundleClass X)) =
      Additive.ofMul (toLineBundleClass hX.out (pointDifference x x₀)) := by
  rw [coe_abelJacobiPicZero, hx]
  simp only [Nat.cast_one, one_zsmul, pointDifference]

/-- The Abel–Jacobi class of the base point is zero. -/
@[simp]
lemma abelJacobiPicZero_base : abelJacobiPicZero k hx₀ x₀ = 0 := by
  rw [abelJacobiPicZero, OrderSystem.weightedAbelJacobiClass_base, map_zero]

/-- The line bundle of a point splits into its Abel–Jacobi class and residue degree. -/
@[simp]
lemma lineBundleClassAddEquivPicZeroProdInt_toLineBundleClass_ofPoint (x : CodimensionOnePoint X) :
    lineBundleClassAddEquivPicZeroProdInt k hx₀ (Additive.ofMul
      (toLineBundleClass hX.out (ofPoint x))) =
      (abelJacobiPicZero k hx₀ x, ((X ↘ Spec (.of k)).residueDegree x : ℤ)) := by
  rw [← classGroupToLineBundleClass_divisorClass, ← classGroupAddEquivLineBundleClass_apply,
    lineBundleClassAddEquivPicZeroProdInt]
  simp only [AddEquiv.trans_apply, AddEquiv.symm_apply_apply,
    OrderSystem.classGroupAddEquivPicZeroProdInt_divisorClass_ofPoint, AddEquiv.prodCongr_apply,
    AddEquiv.refl_apply, abelJacobiPicZero]

end

variable (X) in
/-- **`Pic⁰ X` is the group of degree-zero divisors modulo principal divisors.** -/
def weightedDegreeZeroQuotientAddEquivPicZero :
    WeilDivisor.weightedDegreeZeroSubgroup
        (fun y : CodimensionOnePoint X ↦ ((X ↘ Spec (.of k)).residueDegree y : ℤ)) ⧸
      (WeilDivisor.OrderSystem.ofScheme X).principalSubgroupOfWeightedDegreeZero
        (fun y : CodimensionOnePoint X ↦ ((X ↘ Spec (.of k)).residueDegree y : ℤ)) ≃+
      LineBundleClass.picZero k X :=
  ((WeilDivisor.OrderSystem.ofScheme X).weightedDegreeZeroQuotientEquivPicZero _
    (isWeightedDegreeZero_residueDegree k hX.out)).trans (classGroupPicZeroAddEquivPicZero k X)

/-- `Div⁰(X) / (principal divisors) ≅ Pic⁰ X` sends the class of a degree-zero divisor `D` to the
class of `𝒪_X(D)`. -/
@[simp]
lemma coe_weightedDegreeZeroQuotientAddEquivPicZero_mk
    (D : WeilDivisor.weightedDegreeZeroSubgroup
      (fun y : CodimensionOnePoint X ↦ ((X ↘ Spec (.of k)).residueDegree y : ℤ))) :
    (weightedDegreeZeroQuotientAddEquivPicZero k X (QuotientAddGroup.mk D) :
        Additive (LineBundleClass X)) =
      Additive.ofMul (toLineBundleClass hX.out (D : SchemeWeilDivisor X)) := by
  rw [weightedDegreeZeroQuotientAddEquivPicZero, AddEquiv.trans_apply,
    coe_classGroupPicZeroAddEquivPicZero_apply,
    WeilDivisor.OrderSystem.coe_weightedDegreeZeroQuotientEquivPicZero_mk,
    classGroupAddEquivLineBundleClass_apply, classGroupToLineBundleClass_divisorClass]

section RationalPoint

variable {x₀ : CodimensionOnePoint X} (hx₀ : (X ↘ Spec (.of k)).residueDegree x₀ = 1)

include hx₀

/-- **The degree is onto `ℤ` at a point of residue degree one.** A codimension-one point with
residue field `k` — for instance the image of a `k`-rational point — carries a line bundle of
every degree. -/
theorem eulerDegreeHom_surjective :
    Function.Surjective (LineBundleClass.eulerDegreeHom k X) := fun n ↦ by
  obtain ⟨c, hc⟩ := (WeilDivisor.OrderSystem.ofScheme X).weightedDegreeClass_surjective
    (fun y : CodimensionOnePoint X ↦ ((X ↘ Spec (.of k)).residueDegree y : ℤ))
    (isWeightedDegreeZero_residueDegree k hX.out) (x₀ := x₀) (by simp [hx₀]) n
  exact ⟨classGroupAddEquivLineBundleClass X c, by
    rw [LineBundleClass.eulerDegreeHom_apply, classGroupAddEquivLineBundleClass_apply,
      toMul_ofMul, eulerDegree_classGroupToLineBundleClass, hc]⟩

/-- **`Pic X ⧸ Pic⁰ X ≅ ℤ`** on a proper curve carrying a codimension-one point of residue
degree one, the isomorphism being the Euler-characteristic degree. -/
def picQuotientPicZeroAddEquivInt :
    Additive (LineBundleClass X) ⧸ LineBundleClass.picZero k X ≃+ ℤ :=
  (QuotientAddGroup.quotientAddEquivOfEq (LineBundleClass.picZero_eq_ker k X)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (eulerDegreeHom_surjective k hx₀))

/-- The isomorphism `Pic X ⧸ Pic⁰ X ≅ ℤ` sends the class of a line bundle to its degree. -/
@[simp]
lemma picQuotientPicZeroAddEquivInt_mk (a : Additive (LineBundleClass X)) :
    picQuotientPicZeroAddEquivInt k hx₀ (QuotientAddGroup.mk a) =
      LineBundleClass.eulerDegree k a.toMul := by
  rw [picQuotientPicZeroAddEquivInt, AddEquiv.trans_apply,
    QuotientAddGroup.quotientAddEquivOfEq_mk]
  -- The first-isomorphism equivalence is defined through `kerLift`; naming it exposes the
  -- quotient-map rewrite, there being no simp lemma for the composed equivalence.
  change QuotientAddGroup.kerLift (LineBundleClass.eulerDegreeHom k X)
      (QuotientAddGroup.mk a) = LineBundleClass.eulerDegree k a.toMul
  rw [QuotientAddGroup.kerLift_mk, LineBundleClass.eulerDegreeHom_apply]

end RationalPoint

section FunctionField

variable (hF : IsFunctionField k X.functionField)

/-- **`Pic⁰ X` is the degree-zero divisor class group of the function field.** On a proper integral
curve over `k` whose codimension-one local rings are discrete valuation rings, `Pic⁰ X ≅ Cl⁰(k(X))`:
the line bundle `𝒪_X(D)` of a divisor of degree zero corresponds to the class of the
function-field divisor of `D`. -/
def picZeroAddEquivDegreeZeroClassGroup :
    LineBundleClass.picZero k X ≃+ (Divisor.degreeClass hF).ker :=
  haveI : X.IsSeparated := ⟨by rw [← Limits.terminal.comp_from (X ↘ Spec (.of k))]; infer_instance⟩
  have hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)) :=
    (UniversallyClosed.eq_valuativeCriterion ▸
      (inferInstance : UniversallyClosed (X ↘ Spec (.of k)))).1
  (classGroupPicZeroAddEquivPicZero k X).symm.trans <|
    (WeilDivisor.OrderSystem.picZeroCongr (CodimensionOnePoint.equivPlace hex hX.out)
      (AddEquiv.refl _) (fun g ↦ by
        rw [← equivFunctionFieldDivisor_eq_domCongr, equivFunctionFieldDivisor_principalDivisor,
          AddEquiv.refl_apply]) _ _
      (fun x ↦ by
        rw [CodimensionOnePoint.equivPlace_apply, X.toPlace_degree_eq_residueDegree])).trans
    (AddEquiv.addSubgroupCongr (Divisor.ker_degreeClass_eq_picZero hF).symm)

/-- `picZeroAddEquivDegreeZeroClassGroup` is the restriction of the composite
`Pic X ≅ Cl(X) ≅ Cl(k(X))`. -/
lemma coe_picZeroAddEquivDegreeZeroClassGroup_apply [X.IsSeparated]
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k))) (a : LineBundleClass.picZero k X) :
    (picZeroAddEquivDegreeZeroClassGroup k hF a : (Place.orderSystem hF).ClassGroup) =
      classGroupEquivFunctionField hex hX.out hF
        ((classGroupAddEquivLineBundleClass X).symm (a : Additive (LineBundleClass X))) := by
  rw [picZeroAddEquivDegreeZeroClassGroup, AddEquiv.trans_apply, AddEquiv.trans_apply]
  refine (AddEquiv.addSubgroupCongr_apply _ _).trans
    ((WeilDivisor.OrderSystem.coe_picZeroCongr_apply _ _ _ _ _ _ _).trans ?_)
  rw [coe_classGroupPicZeroAddEquivPicZero_symm_apply k a]
  obtain ⟨D, hD⟩ := (WeilDivisor.OrderSystem.ofScheme X).divisorClass_surjective
    ((classGroupAddEquivLineBundleClass X).symm (a : Additive (LineBundleClass X)))
  rw [← hD, WeilDivisor.OrderSystem.classGroupCongr_divisorClass,
    classGroupEquivFunctionField_divisorClass, equivFunctionFieldDivisor_eq_domCongr]

/-- The inverse of `picZeroAddEquivDegreeZeroClassGroup` sends the class of a function-field
divisor `E` of degree zero to the class of the line bundle `𝒪_X(D)`, where `D` is the divisor on
`X` corresponding to `E`. -/
lemma coe_picZeroAddEquivDegreeZeroClassGroup_symm_apply [X.IsSeparated]
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k))) {c : (Divisor.degreeClass hF).ker}
    {E : Divisor k X.functionField}
    (hc : (c : (Place.orderSystem hF).ClassGroup) = (Place.orderSystem hF).divisorClass E) :
    ((picZeroAddEquivDegreeZeroClassGroup k hF).symm c : Additive (LineBundleClass X)) =
      Additive.ofMul
        (toLineBundleClass hX.out ((equivFunctionFieldDivisor hex hX.out).symm E)) := by
  rw [← classGroupToLineBundleClass_divisorClass, ← classGroupAddEquivLineBundleClass_apply]
  apply (classGroupEquivFunctionField hex hX.out hF).injective.comp
    (classGroupAddEquivLineBundleClass X).symm.injective
  rw [Function.comp_apply, Function.comp_apply, AddEquiv.symm_apply_apply,
    classGroupEquivFunctionField_divisorClass, AddEquiv.apply_symm_apply,
    ← coe_picZeroAddEquivDegreeZeroClassGroup_apply k hF hex, AddEquiv.apply_symm_apply, hc]

end FunctionField

end SchemeWeilDivisor

end

end AlgebraicGeometry

end TauCeti
