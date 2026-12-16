/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Cotrace.Coreflection
public import TauCeti.CategoryTheory.Abelian.SerreClass.Injective

/-!
# The largest submodule left orthogonal to an injective family

For an injective family the cotrace contains exactly the submodules left orthogonal
to that family. More generally, a morphism factors through the cotrace inclusion
exactly when its image lies in this Serre class.
-/

public section

open CategoryTheory

namespace TauCeti.Module

universe u v w

variable {R : Type u} [Ring R] {J : Type w} (E : J → ModuleCat.{v} R)
  {M N : ModuleCat.{v} R}

/-- A family of modules detects labels by the nonzero maps it receives.
There is no length or injectivity assumption in this reformulation. -/
theorem leftOrthogonal_ofObj_compl_iff_exists_linearMap (s : Set J) (M : ModuleCat.{v} R) :
    (ObjectProperty.ofObj fun j : {j // j ∉ s} ↦ E j).leftOrthogonal M ↔
      ∀ j, (∃ f : M →ₗ[R] E j, f ≠ 0) → j ∈ s := by
  rw [leftOrthogonal_ofObj_compl_iff]
  exact forall_congr' fun _ ↦ imp_congr
    (ModuleCat.homAddEquiv.toEquiv.exists_congr fun _ ↦
      ModuleCat.homAddEquiv.map_ne_zero_iff.symm) Iff.rfl

/-- Factoring through the cotrace inclusion is equivalent to containment of the image. -/
theorem range_le_cotraceFamily_iff_existsUnique (g : N ⟶ M) :
    LinearMap.range g.hom ≤ cotraceFamily R (fun j ↦ ↥(E j)) M ↔
      ∃! f : N ⟶ cotraceSubmodule E M, f ≫ cotraceι E M = g := by
  constructor
  · intro h
    exact ⟨cotraceLift E M N g h, cotraceLift_ι E M N g h, fun f hf ↦
      (cancel_mono (cotraceι E M)).1 (hf.trans (cotraceLift_ι E M N g h).symm)⟩
  · rintro ⟨f, rfl, -⟩
    rw [ModuleCat.hom_comp, ← range_cotraceι E M]
    exact LinearMap.range_comp_le_range _ _

variable [∀ j, Injective (E j)]

/-- A monomorphism takes values in the cotrace of an injective family if and only if
its source lies in the left orthogonal. -/
theorem range_le_cotraceFamily_iff_leftOrthogonal (g : N ⟶ M) [Mono g] :
    LinearMap.range g.hom ≤ cotraceFamily R (fun j ↦ ↥(E j)) M ↔
      (ObjectProperty.ofObj E).leftOrthogonal N := by
  rw [range_le_cotraceFamily_iff_comp_eq_zero, leftOrthogonal_ofObj_iff]
  refine ⟨fun h j f ↦ ?_, fun h j f ↦ h j (g ≫ f)⟩
  obtain ⟨a, ha⟩ := Injective.factors f g
  exact ha.symm.trans (h j a)

/-- The cotrace is the greatest submodule left orthogonal to the injective family. -/
theorem le_cotraceFamily_iff_leftOrthogonal (M : ModuleCat.{v} R) (p : Submodule R M) :
    p ≤ cotraceFamily R (fun j ↦ ↥(E j)) M ↔
      (ObjectProperty.ofObj E).leftOrthogonal (ModuleCat.of R p) := by
  have : Mono (ModuleCat.ofHom p.subtype) :=
    (ModuleCat.mono_iff_injective _).2 p.subtype_injective
  simpa only [ModuleCat.hom_ofHom, Submodule.range_subtype] using
    range_le_cotraceFamily_iff_leftOrthogonal E (ModuleCat.ofHom p.subtype)

/-- Factorization through the inclusion is tested on the image, even for a morphism whose
source does not lie in the left orthogonal. -/
theorem existsUnique_comp_cotraceι_iff_leftOrthogonal_range (g : N ⟶ M) :
    (∃! f : N ⟶ cotraceSubmodule E M, f ≫ cotraceι E M = g) ↔
      (ObjectProperty.ofObj E).leftOrthogonal (ModuleCat.of R (LinearMap.range g.hom)) := by
  rw [← range_le_cotraceFamily_iff_existsUnique, le_cotraceFamily_iff_leftOrthogonal]

end TauCeti.Module
