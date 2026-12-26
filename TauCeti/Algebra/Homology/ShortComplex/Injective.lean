/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Extending a morphism to a morphism of short complexes with injective middle term

In a balanced preadditive category, let `S` be a short exact sequence and `T` a short complex
whose middle object is injective. A
morphism `f : S.X₁ ⟶ T.X₁` extends to a morphism of short complexes `S ⟶ T`
(`CategoryTheory.ShortComplex.ShortExact.homOfInjective`): its middle component extends
`f ≫ T.f` along the monomorphism `S.f`, and its last component is induced on the cokernel `S.X₃`
of `S.f`. The extension is a choice, not unique. In particular, if `S.X₂` is injective, then every
endomorphism of `S.X₁` extends to an endomorphism of `S`
(`CategoryTheory.ShortComplex.ShortExact.π₁_mapEnd_surjective`).
-/

public section

namespace CategoryTheory.ShortComplex.ShortExact

open Limits

variable {C : Type*} [Category* C] [Preadditive C] [Balanced C] {S T : ShortComplex C}

/-- In a balanced preadditive category, a morphism `f : S.X₁ ⟶ T.X₁` from the first object of a
short exact sequence `S` to the first object of a short complex `T` with injective middle object
extends to a morphism `S ⟶ T`. Its
middle component extends `f ≫ T.f` along the monomorphism `S.f`; its last component is the
induced map on the cokernel `S.X₃` of `S.f`. The extension is a choice, not unique. -/
noncomputable def homOfInjective (hS : S.ShortExact) [Injective T.X₂] (f : S.X₁ ⟶ T.X₁) :
    S ⟶ T :=
  have := hS.mono_f
  have := hS.epi_g
  have hg : S.f ≫ Injective.factorThru (f ≫ T.f) S.f ≫ T.g = 0 := by
    simp
  { τ₁ := f
    τ₂ := Injective.factorThru (f ≫ T.f) S.f
    τ₃ := hS.exact.desc (Injective.factorThru (f ≫ T.f) S.f ≫ T.g) hg
    comm₁₂ := (Injective.comp_factorThru _ _).symm
    comm₂₃ := (hS.exact.g_desc _ hg).symm }

/-- The first component of `homOfInjective hS f` is `f`. -/
@[simp]
lemma homOfInjective_τ₁ (hS : S.ShortExact) [Injective T.X₂] (f : S.X₁ ⟶ T.X₁) :
    (hS.homOfInjective f).τ₁ = f :=
  (rfl)

/-- The middle component of `homOfInjective hS f` extends `f ≫ T.f` along `S.f`. -/
@[reassoc (attr := simp)]
lemma f_homOfInjective_τ₂ (hS : S.ShortExact) [Injective T.X₂] (f : S.X₁ ⟶ T.X₁) :
    S.f ≫ (hS.homOfInjective f).τ₂ = f ≫ T.f :=
  by simpa only [homOfInjective_τ₁] using (hS.homOfInjective f).comm₁₂.symm

/-- The last component of `homOfInjective hS f` is induced by its middle component on the
cokernel `S.X₃` of `S.f`. -/
@[reassoc (attr := simp)]
lemma g_homOfInjective_τ₃ (hS : S.ShortExact) [Injective T.X₂] (f : S.X₁ ⟶ T.X₁) :
    S.g ≫ (hS.homOfInjective f).τ₃ = (hS.homOfInjective f).τ₂ ≫ T.g :=
  (hS.homOfInjective f).comm₂₃.symm

/-- If the middle object of a short exact sequence `S` is injective, then every endomorphism of
`S.X₁` is the first component of an endomorphism of `S`. -/
lemma π₁_mapEnd_surjective (hS : S.ShortExact) [Injective S.X₂] :
    Function.Surjective (π₁.mapEnd S) :=
  fun f ↦ ⟨End.of (hS.homOfInjective (End.asHom f)), End.ext (hS.homOfInjective_τ₁ _)⟩

end CategoryTheory.ShortComplex.ShortExact
