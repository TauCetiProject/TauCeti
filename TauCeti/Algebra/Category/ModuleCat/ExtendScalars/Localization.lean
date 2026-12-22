/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.RingTheory.Localization.Defs
import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Extension of scalars of a localization of the base ring

Let `f : A → B` be a homomorphism of commutative rings, `S` a multiplicative subset of `A` and `T`
its image in `B`. Extension of scalars along `f` sends the `A`-module `S⁻¹A` to the `B`-module
`T⁻¹B` (`ModuleCat.extendScalarsLocalizationMapIso`), by `b ⊗ a / s ↦ f a * b / f s`.
-/

public section

noncomputable section

open CategoryTheory
open scoped TensorProduct ChangeOfRings

universe u v

namespace ModuleCat

variable {A : Type u} {B : Type (max u v)} [CommRing A] [CommRing B] (f : A →+* B) {S : Submonoid A}
  {T : Submonoid B} (h : S.map f = T)

/-- Extension of scalars along `f : A → B` sends `S⁻¹A` to `T⁻¹B`, where `T` is the image of
`S`. -/
def extendScalarsLocalizationMapIso :
    (extendScalars f).obj (.of A (Localization S)) ≅ .of B (Localization T) :=
  letI := f.toAlgebra
  haveI : IsLocalization T (B ⊗[A] Localization S) :=
    h ▸ IsLocalization.tensor (Localization S) S
  extendScalarsAlgebraMapIso (R := A) (S := B) (.of A (Localization S)) ≪≫
    (IsLocalization.algEquiv T (B ⊗[A] Localization S) (Localization T)).toLinearEquiv.toModuleIso

/-- `extendScalarsLocalizationMapIso` sends `b ⊗ a / s` to `f a * b / f s`. -/
@[simp]
theorem extendScalarsLocalizationMapIso_hom_tmul_mk' (b : B) (a : A) (s : S) :
    (extendScalarsLocalizationMapIso f h).hom
        (b ⊗ₜ[A, f] (IsLocalization.mk' (Localization S) a s : of A (Localization S))) =
      IsLocalization.mk' (Localization T) (f a * b)
        ⟨f s, h ▸ Submonoid.mem_map_of_mem f s.property⟩ := by
  subst h
  let := f.toAlgebra
  have : IsLocalization (S.map f) (B ⊗[A] Localization S) :=
    IsLocalization.tensor (Localization S) S
  unfold extendScalarsLocalizationMapIso
  exact (comp_apply _ _ _).trans <|
    (congrArg (IsLocalization.algEquiv (S.map f) (B ⊗[A] Localization S)
      (Localization (S.map f))) ((extendScalarsAlgebraMapIso_hom_tmul _ b _).trans
        (IsLocalization.tmul_mk' (Localization S) S b a s))).trans (IsLocalization.algEquiv_mk' _ _)

end ModuleCat
