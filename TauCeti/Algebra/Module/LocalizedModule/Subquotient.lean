/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.LocalizedModule.Submodule
public import TauCeti.LinearAlgebra.Quotient.Subquotient
import TauCeti.RingTheory.Localization.Annihilator
import Mathlib.RingTheory.Localization.Ideal

/-!
# Localizing a pair of submodules

The subquotient of two submodules `P` and `Q` is `P / (P ⊓ Q)`, with no containment
hypothesis. Localizing this subquotient gives the subquotient of the localizations.
In particular its vanishing after localization detects the local inclusion of `P` in `Q`.
The same comparison works for scalar spans inside a larger module, for instance a generic
fiber containing the localized module. It suffices that localization kills the kernel.
-/

public section

open scoped Pointwise

namespace Submodule

section Comap

variable {R : Type*} (A : Type*) [CommSemiring R] [CommSemiring A] [Algebra R A]
  {M M' N N' : Type*} [AddCommMonoid M] [AddCommMonoid M'] [AddCommMonoid N]
  [AddCommMonoid N'] [Module R M] [Module R M'] [Module R N] [Module R N']
  [Module A M'] [Module A N'] [IsScalarTower R A M'] [IsScalarTower R A N']
  (S : Submonoid R) [IsLocalization S A]
  (f : M →ₗ[R] M') [IsLocalizedModule S f] (g : N →ₗ[R] N') [IsLocalizedModule S g]

/-- Pulling a submodule back along a linear map commutes with localization, for any
commuting square whose vertical arrows are localization maps. -/
theorem localized'_comap_of_commutes (u : M →ₗ[R] N) (v : M' →ₗ[A] N')
    (h : ∀ x, v (f x) = g (u x)) (Q : Submodule R N) :
    (Q.comap u).localized' A S f = (Q.localized' A S g).comap v := by
  ext x
  obtain ⟨⟨m, s⟩, rfl⟩ := IsLocalizedModule.mk'_surjective S f x
  have he : IsLocalizedModule.mk' g (u m) s = v (IsLocalizedModule.mk' f m s) := by
    rw [IsLocalizedModule.mk'_eq_iff, ← h, Submonoid.smul_def, ← LinearMap.map_smul_of_tower,
      ← Submonoid.smul_def, IsLocalizedModule.mk'_cancel']
  rw [Function.uncurry_apply_pair, mem_comap, ← he, mk'_mem_localized'_iff, mk'_mem_localized'_iff]
  simp only [mem_comap, map_smul]

end Comap

variable {R : Type*} (A : Type*) [CommRing R] [CommRing A] [Algebra R A]
  {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
  [Module A N] [IsScalarTower R A N] (S : Submonoid R) [IsLocalization S A]
  (f : M →ₗ[R] N) [IsLocalizedModule S f] (P Q : Submodule R M)

/-- Localization of the intersection, regarded as a submodule of the first factor. -/
theorem localized'_comap_subtype :
    (Q.comap P.subtype).localized' A S (P.toLocalized' A S f) =
      (Q.localized' A S f).comap (P.localized' A S f).subtype :=
  localized'_comap_of_commutes A S _ f _ _ (fun _ ↦ rfl) Q

/-- Send a class in the subquotient to its class in the subquotient of localizations. -/
noncomputable def toLocalizedSubquotient :
    P.Subquotient Q →ₗ[R] (P.localized' A S f).Subquotient (Q.localized' A S f) :=
  ((Submodule.quotEquivOfEq _ _ (localized'_comap_subtype A S f P Q)).restrictScalars R).toLinearMap
    ∘ₗ (Q.comap P.subtype).toLocalizedQuotient' A S (P.toLocalized' A S f)

@[simp]
theorem toLocalizedSubquotient_mk (x : P) :
    toLocalizedSubquotient A S f P Q (Quotient.mk x) =
      Quotient.mk (P.toLocalized' A S f x) := by
  simp [toLocalizedSubquotient]

instance isLocalizedModule_toLocalizedSubquotient :
    IsLocalizedModule S (toLocalizedSubquotient A S f P Q) := by
  unfold toLocalizedSubquotient
  exact (IsLocalizedModule.comp_iff_of_bijective_left S _ (LinearEquiv.bijective _)).mpr
    inferInstance

/-- Local containment can be tested by localizing the original subquotient. -/
theorem localized'_le_iff_subsingleton_localizedModule_subquotient :
    P.localized' A S f ≤ Q.localized' A S f ↔
      Subsingleton (LocalizedModule S (P.Subquotient Q)) := by
  rw [(IsLocalizedModule.iso S (toLocalizedSubquotient A S f P Q)).toEquiv.subsingleton_congr,
    Submodule.Quotient.subsingleton_iff, comap_subtype_eq_top]

/-- Equality of localizations is detected by the two subquotients, one in each direction. -/
theorem localized'_eq_iff_subsingleton_localizedModule_subquotient :
    P.localized' A S f = Q.localized' A S f ↔
      Subsingleton (LocalizedModule S (P.Subquotient Q)) ∧
        Subsingleton (LocalizedModule S (Q.Subquotient P)) := by
  rw [le_antisymm_iff, localized'_le_iff_subsingleton_localizedModule_subquotient,
    localized'_le_iff_subsingleton_localizedModule_subquotient]

/-- Localization commutes with the colon ideal if the subquotient is finite. Neither
submodule need be finitely generated. -/
theorem map_colon_localized'_of_finite_subquotient [Module.Finite R (P.Subquotient Q)] :
    (Q.colon (P : Set M)).map (algebraMap R A) =
      (Q.localized' A S f).colon (P.localized' A S f : Set N) := by
  have he := IsLocalizedModule.annihilator_eq_map S A (toLocalizedSubquotient A S f P Q)
  rw [annihilator_subquotient, annihilator_subquotient] at he
  exact he.symm

/-- A scalar carries the first localized submodule into the second exactly when a single
denominator clears that inclusion on the original pair. -/
theorem smul_localized'_le_iff_exists_smul_le [Module.Finite R (P.Subquotient Q)] (r : R) :
    algebraMap R A r • P.localized' A S f ≤ Q.localized' A S f ↔
      ∃ s ∈ S, (s * r) • P ≤ Q := by
  simp only [← mem_colon_iff_le, ← map_colon_localized'_of_finite_subquotient,
    IsLocalization.algebraMap_mem_map_algebraMap_iff S]

/-- When the subquotient is finite, a single denominator witnesses local containment. -/
theorem localized'_le_iff_exists_smul_le [Module.Finite R (P.Subquotient Q)] :
    P.localized' A S f ≤ Q.localized' A S f ↔ ∃ s ∈ S, s • P ≤ Q := by
  simpa only [map_one, one_smul, mul_one] using
    smul_localized'_le_iff_exists_smul_le A S f P Q 1

section Span

variable {R : Type*} (A : Type*) [CommRing R] [CommRing A] [Algebra R A]
  {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
  [Module A N] [IsScalarTower R A N] (f : M →ₗ[R] N) (P Q : Submodule R M)

/-- Send the class of `x` to that of `f x` in the subquotient of the two scalar spans.
The ambient module can be larger than the span of the image of `f`. -/
noncomputable def toSpanSubquotient :
    P.Subquotient Q →ₗ[R] (span A (f '' P)).Subquotient (span A (f '' Q)) :=
  let g := (f.comp P.subtype).codRestrict ((span A (f '' P)).restrictScalars R)
    (fun x ↦ subset_span ⟨x, x.property, rfl⟩)
  (Q.comap P.subtype).liftQ
    ((((span A (f '' Q)).comap (span A (f '' P)).subtype).mkQ.restrictScalars R).comp g)
    (fun x hx ↦ (Subquotient.mk_eq_zero_iff _).mpr (subset_span ⟨x, hx, rfl⟩))

@[simp]
theorem toSpanSubquotient_mk (x : P) :
    toSpanSubquotient A f P Q (Quotient.mk x) =
      Quotient.mk (⟨f x, subset_span ⟨x, x.property, rfl⟩⟩ : span A (f '' P)) := (rfl)

variable (S : Submonoid R) [IsLocalization S A]

private theorem exists_smul_eq_of_mem_span_image {y : N} (hy : y ∈ span A (f '' P)) :
    ∃ (s : S) (x : P), s • y = f x := by
  obtain ⟨s, hs⟩ := multiple_mem_span_of_mem_localization_span S A _ _ hy
  rw [← Submodule.map_span, span_eq] at hs
  obtain ⟨x, hx, he⟩ := hs
  exact ⟨s, ⟨x, hx⟩, he.symm⟩

/-- Comparing scalar spans computes the localized subquotient if the kernel of `f` becomes
zero after localization. The image of `f` need not span the ambient module. -/
theorem isLocalizedModule_toSpanSubquotient
    (hf : ∀ x, f x = 0 → ∃ s : S, s • x = 0) :
    IsLocalizedModule S (toSpanSubquotient A f P Q) where
  map_units := (isLocalizedModule_id S _ A).map_units
  surj y := by
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective _ y
    obtain ⟨s, x, he⟩ := exists_smul_eq_of_mem_span_image A f P S z.property
    refine ⟨(Quotient.mk x, s), ?_⟩
    rw [toSpanSubquotient_mk, Submonoid.smul_def, ← Quotient.mk_smul]
    exact congrArg Quotient.mk (Subtype.ext he)
  exists_of_eq {x y} h := by
    obtain ⟨u, rfl⟩ := Quotient.mk_surjective _ x
    obtain ⟨v, rfl⟩ := Quotient.mk_surjective _ y
    rw [toSpanSubquotient_mk, toSpanSubquotient_mk, Subquotient.mk_eq_mk_iff] at h
    obtain ⟨s, w, he⟩ := exists_smul_eq_of_mem_span_image A f Q S h
    have hw : f ((s : R) • ((u : M) - v) - w) = 0 := by
      rw [map_sub, map_smul, map_sub, sub_eq_zero]
      exact he
    obtain ⟨t, ht⟩ := hf _ hw
    rw [smul_sub, sub_eq_zero, smul_sub, smul_sub] at ht
    refine ⟨t * s, ?_⟩
    rw [Submonoid.smul_def, Submonoid.smul_def, ← Quotient.mk_smul, ← Quotient.mk_smul,
      Subquotient.mk_eq_mk_iff, Submodule.coe_smul, Submodule.coe_smul, Submonoid.coe_mul,
      mul_smul, mul_smul]
    exact ht.symm ▸ Q.smul_mem (t : R) w.property

/-- An embedding into any module over the localized ring suffices for the comparison. -/
theorem isLocalizedModule_toSpanSubquotient_of_injective (hf : Function.Injective f) :
    IsLocalizedModule S (toSpanSubquotient A f P Q) :=
  isLocalizedModule_toSpanSubquotient A f P Q S fun x hx ↦
    ⟨1, by rw [hf (hx.trans (map_zero f).symm), smul_zero]⟩

end Span

end Submodule
