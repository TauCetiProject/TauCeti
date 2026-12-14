/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.TensorProduct
import TauCeti.AlgebraicGeometry.LineBundle.Power

/-!
# Globally generated line-bundle classes

Global generation of an invertible sheaf depends only on its isomorphism class
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.isGloballyGenerated_iff_of_iso`), so it descends to
a predicate `LineBundleClass.IsGloballyGenerated` on the Picard group `LineBundleClass X`. For a
line bundle `L` it reads `(LineBundleClass.mk L).IsGloballyGenerated`, which is equivalent to
`L.IsGloballyGenerated` (`LineBundleClass.isGloballyGenerated_mk_iff`).

On classes the closure properties of global generation become statements about the group
structure: the trivial class is globally generated, globally generated classes are closed under
products and natural powers, so that they form a submonoid of the Picard group, and they are
preserved by pullback along every morphism of schemes. On an affine scheme every class is
globally generated. These are the laws through which semiampleness, the existence of a globally
generated positive power, is developed on line-bundle classes.

## Main declarations

* `LineBundleClass.IsGloballyGenerated a`: the class `a` is represented by a globally generated
  line bundle; then every representative is globally generated
  (`LineBundleClass.IsGloballyGenerated.of_mk_eq`).
* `LineBundleClass.isGloballyGenerated_one`, `LineBundleClass.IsGloballyGenerated.mul`,
  `LineBundleClass.IsGloballyGenerated.pow`: closure under the group structure, bundled as the
  submonoid `LineBundleClass.globallyGeneratedClasses X`.
* `LineBundleClass.IsGloballyGenerated.pullback`: preservation under pullback.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter II, Section 7.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

variable {X Y : Scheme.{u}}

/-- A line-bundle class `a` on `X` is **globally generated** if it is the class of a globally
generated line bundle. Global generation is invariant under isomorphism, so then every line bundle
of class `a` is globally generated (`LineBundleClass.IsGloballyGenerated.of_mk_eq`). -/
def IsGloballyGenerated (a : LineBundleClass X) : Prop :=
  ∃ L : InvertibleSheaf X, mk L = a ∧ L.IsGloballyGenerated

/-- Global generation of a class unfolded: it is the class of a globally generated line
bundle. -/
theorem isGloballyGenerated_iff {a : LineBundleClass X} :
    a.IsGloballyGenerated ↔ ∃ L : InvertibleSheaf X, mk L = a ∧ L.IsGloballyGenerated :=
  Iff.rfl

/-- The class of a line bundle is globally generated exactly when the line bundle is. -/
@[simp]
theorem isGloballyGenerated_mk_iff {L : InvertibleSheaf X} :
    (mk L).IsGloballyGenerated ↔ L.IsGloballyGenerated := by
  refine ⟨fun ⟨K, hK, hgen⟩ ↦ ?_, fun h ↦ ⟨L, rfl, h⟩⟩
  obtain ⟨e⟩ := mk_eq_mk_iff.mp hK
  exact (InvertibleSheaf.isGloballyGenerated_iff_of_iso e).mp hgen

/-- Every line bundle representing a globally generated class is globally generated. -/
theorem IsGloballyGenerated.of_mk_eq {a : LineBundleClass X} (h : a.IsGloballyGenerated)
    {L : InvertibleSheaf X} (hL : mk L = a) : L.IsGloballyGenerated :=
  isGloballyGenerated_mk_iff.mp (hL ▸ h)

/-- The trivial class is globally generated, by the unit section. -/
@[simp]
theorem isGloballyGenerated_one : (1 : LineBundleClass X).IsGloballyGenerated :=
  ⟨InvertibleSheaf.trivial X, mk_trivial, InvertibleSheaf.isGloballyGenerated_trivial X⟩

/-- The product of two globally generated classes is globally generated. -/
theorem IsGloballyGenerated.mul {a b : LineBundleClass X} (ha : a.IsGloballyGenerated)
    (hb : b.IsGloballyGenerated) : (a * b).IsGloballyGenerated := by
  obtain ⟨L, rfl, hL⟩ := ha
  obtain ⟨K, rfl, hK⟩ := hb
  rw [← mk_tensorProduct, isGloballyGenerated_mk_iff]
  exact hL.tensorProduct hK

/-- Every natural power of a globally generated class is globally generated. -/
theorem IsGloballyGenerated.pow {a : LineBundleClass X} (ha : a.IsGloballyGenerated) (n : ℕ) :
    (a ^ n).IsGloballyGenerated := by
  obtain ⟨L, rfl, hL⟩ := ha
  rw [← mk_tensorPow, isGloballyGenerated_mk_iff]
  exact hL.tensorPow n

/-- The pullback of a globally generated class along any morphism of schemes is globally
generated. -/
theorem IsGloballyGenerated.pullback {a : LineBundleClass Y} (ha : a.IsGloballyGenerated)
    (f : X ⟶ Y) : (LineBundleClass.pullback f a).IsGloballyGenerated := by
  obtain ⟨L, rfl, hL⟩ := ha
  rw [pullback_mk, isGloballyGenerated_mk_iff]
  exact hL.pullback f

/-- Along an isomorphism of schemes, the pullback of a class is globally generated exactly when
the class is. -/
@[simp]
theorem isGloballyGenerated_pullback_iff_of_isIso (f : X ⟶ Y) [IsIso f] {a : LineBundleClass Y} :
    (LineBundleClass.pullback f a).IsGloballyGenerated ↔ a.IsGloballyGenerated := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.pullback f⟩
  simpa only [pullback_comp, IsIso.inv_hom_id, pullback_id] using h.pullback (inv f)

/-- On an affine scheme every line-bundle class is globally generated. -/
theorem isGloballyGenerated_of_isAffine [IsAffine X] (a : LineBundleClass X) :
    a.IsGloballyGenerated := by
  obtain ⟨L, rfl⟩ := mk_surjective a
  exact isGloballyGenerated_mk_iff.mpr (InvertibleSheaf.isGloballyGenerated_of_isAffine L)

variable (X) in
/-- The **globally generated classes** of `X`, a submonoid of the Picard group. -/
def globallyGeneratedClasses : Submonoid (LineBundleClass X) where
  carrier := {a | a.IsGloballyGenerated}
  one_mem' := isGloballyGenerated_one
  mul_mem' ha hb := IsGloballyGenerated.mul ha hb

/-- Membership in the submonoid of globally generated classes is global generation. -/
@[simp]
theorem mem_globallyGeneratedClasses {a : LineBundleClass X} :
    a ∈ globallyGeneratedClasses X ↔ a.IsGloballyGenerated :=
  Iff.rfl

end TauCeti.AlgebraicGeometry.LineBundleClass
