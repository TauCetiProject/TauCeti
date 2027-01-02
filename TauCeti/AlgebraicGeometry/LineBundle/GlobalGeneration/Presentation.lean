/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Class
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Semiample.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample

/-!
# Line bundles as differences of globally generated ones

On a scheme with an ample line bundle class `A`, every line bundle class is a quotient of two
globally generated classes
(`TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.exists_isGloballyGenerated_eq_div`): for large
`n`, both `L ⊗ A ^ n` and `A ^ n` are globally generated. In other words, the group of line bundle
classes is the localization of the submonoid of globally generated ones at all its elements
(`TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.isLocalizationMap_globallyGeneratedClasses`),
and homomorphisms on this submonoid extend by the universal property of Mathlib's
`Submonoid.LocalizationMap.lift`. So a homomorphism from the group of line bundle classes is
determined by its values on globally generated ones
(`TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.addMonoidHom_ext_of_isGloballyGenerated`).

A scheme projective over a commutative ring has an ample line bundle, so these statements hold for
it (`TauCeti.AlgebraicGeometry.LineBundleClass.exists_isGloballyGenerated_eq_div`,
`TauCeti.AlgebraicGeometry.LineBundleClass.isLocalizationMap_globallyGeneratedClasses`,
`TauCeti.AlgebraicGeometry.LineBundleClass.addMonoidHom_ext_of_isGloballyGenerated`).

## References

* A. J. de Jong, *Notes on Heights*, §14,
  <https://www.math.columbia.edu/~dejong/courses/heights.pdf>.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

namespace LineBundleClass

/-- **Generated difference presentations.** On a scheme with an ample line bundle class, every line
bundle class is a quotient `b / c` of two globally generated classes. -/
theorem IsAmple.exists_isGloballyGenerated_eq_div {X : Scheme.{u}} {A : LineBundleClass X}
    (hA : A.IsAmple) (a : LineBundleClass X) :
    ∃ b c : LineBundleClass X, b.IsGloballyGenerated ∧ c.IsGloballyGenerated ∧ a = b / c := by
  obtain ⟨n, h₁, h₂⟩ := ((hA.eventually_isGloballyGenerated_mul_pow a).and
    (hA.eventually_isGloballyGenerated_mul_pow 1)).exists
  exact ⟨_, _, h₁, h₂, by rw [one_mul, mul_div_cancel_right]⟩

/-- On a scheme with an ample line bundle class, the group of line bundle classes is the
localization of the submonoid of globally generated classes at all its elements. -/
theorem IsAmple.isLocalizationMap_globallyGeneratedClasses {X : Scheme.{u}} {A : LineBundleClass X}
    (hA : A.IsAmple) :
    (⊤ : Submonoid (globallyGeneratedClasses X)).IsLocalizationMap
      ((↑) : globallyGeneratedClasses X → LineBundleClass X) :=
  Submonoid.isLocalizationMap_of_group Subtype.val_injective fun a ↦ by
    obtain ⟨b, c, hb, hc, h⟩ := hA.exists_isGloballyGenerated_eq_div a
    exact ⟨⟨b, mem_globallyGeneratedClasses.mpr hb⟩, ⟨c, mem_globallyGeneratedClasses.mpr hc⟩,
      Submonoid.mem_top _, h⟩

/-- Two homomorphisms from the group of line bundle classes on a scheme with an ample class that
agree on globally generated classes are equal. -/
theorem IsAmple.addMonoidHom_ext_of_isGloballyGenerated {X : Scheme.{u}} {A : LineBundleClass X}
    (hA : A.IsAmple) {G : Type*} [AddCommGroup G] {φ ψ : Additive (LineBundleClass X) →+ G}
    (h : ∀ a : LineBundleClass X, a.IsGloballyGenerated →
      φ (Additive.ofMul a) = ψ (Additive.ofMul a)) : φ = ψ := by
  refine AddMonoidHom.ext fun a ↦ ?_
  obtain ⟨b, c, hb, hc, h'⟩ := hA.exists_isGloballyGenerated_eq_div a.toMul
  rw [← ofMul_toMul a, h', ofMul_div, map_sub, map_sub, h b hb, h c hc]

/-- On a scheme projective over a commutative ring, every line bundle class is a quotient `b / c` of
two globally generated classes. -/
theorem exists_isGloballyGenerated_eq_div (R : Type u) [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] [X.IsProjectiveOver R] (a : LineBundleClass X) :
    ∃ b c : LineBundleClass X, b.IsGloballyGenerated ∧ c.IsGloballyGenerated ∧ a = b / c :=
  (Scheme.IsProjectiveOver.exists_isAmple R X).choose_spec.exists_isGloballyGenerated_eq_div a

/-- On a scheme projective over a commutative ring, the group of line bundle classes is the
localization of the submonoid of globally generated classes at all its elements. -/
theorem isLocalizationMap_globallyGeneratedClasses (R : Type u) [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] [X.IsProjectiveOver R] :
    (⊤ : Submonoid (globallyGeneratedClasses X)).IsLocalizationMap
      ((↑) : globallyGeneratedClasses X → LineBundleClass X) :=
  have ⟨_, hA⟩ := Scheme.IsProjectiveOver.exists_isAmple R X
  hA.isLocalizationMap_globallyGeneratedClasses

/-- Two homomorphisms from the group of line bundle classes on a projective scheme that agree on
globally generated classes are equal. -/
theorem addMonoidHom_ext_of_isGloballyGenerated (R : Type u) [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] [X.IsProjectiveOver R] {G : Type*} [AddCommGroup G]
    {φ ψ : Additive (LineBundleClass X) →+ G}
    (h : ∀ a : LineBundleClass X, a.IsGloballyGenerated →
      φ (Additive.ofMul a) = ψ (Additive.ofMul a)) : φ = ψ :=
  (Scheme.IsProjectiveOver.exists_isAmple R X).choose_spec.addMonoidHom_ext_of_isGloballyGenerated h

end LineBundleClass

end TauCeti.AlgebraicGeometry
