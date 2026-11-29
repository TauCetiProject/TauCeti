/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Factorization
public import TauCeti.CategoryTheory.Projective.Cover

import TauCeti.CategoryTheory.Preadditive.ModCat.Projective

/-!
# Projective covers of flat modules

A projective cover of a flat module over an essentially small preadditive category is an
isomorphism. A map from a representable into the kernel lies in a finite part of the projective
source. Flatness produces an endomorphism of the source fixing this map and killed by the cover.
Subtracting the endomorphism from the identity gives an automorphism by rigidity of the cover.

See D. Simson, *On pure global dimension of locally finitely presented Grothendieck categories*,
Fund. Math. 96 (1977), Theorem 5.4, implication (9′) ⇒ (1′), applied to the opposite category,
and R. Wisbauer, *Foundations of Module and Ring Theory*, §§36.3–36.4.
-/

public section

open CategoryTheory Limits Preadditive

universe v u

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{v} C]

/-- Every projective cover of a flat module is an isomorphism. -/
theorem Flat.isIso_of_isEssentialEpi {P F : ModCat.{v} C} [Projective P] [F.Flat]
    {q : P ⟶ F} (hq : IsEssentialEpi q) : IsIso q := by
  have := hq.epi
  have : Mono q := by
    apply (isSeparating_yoneda.mono_iff q).2
    rintro _ ⟨Y⟩ f g hfg
    let d := f - g
    have hd : d ≫ q = 0 := by simp [d, sub_comp, hfg]
    obtain ⟨V, hV, s, r, hr⟩ := exists_finiteFree_factors_of_projective d
    have hrel : (d ≫ s) ≫ r ≫ q = 0 := by rw [← Category.assoc, Category.assoc d s, hr, hd]
    obtain ⟨W, hW, a, b, hab, ha⟩ := Flat.exists_factorization_of_comp_eq_zero
      (isFiniteFree_yoneda_obj Y) hV (d ≫ s) (r ≫ q) hrel
    have := projective_of_isFiniteFree hW
    let l := Projective.factorThru b q
    have hl : l ≫ q = b := Projective.factorThru_comp _ _
    let θ := s ≫ (r - a ≫ l)
    have hdiff : (r - a ≫ l) ≫ q = 0 := by rw [sub_comp, Category.assoc, hl, hab, sub_self]
    have hθ : θ ≫ q = 0 := by simp only [θ, Category.assoc, hdiff, comp_zero]
    have hdθ : d ≫ θ = d := by
      dsimp only [θ]
      rw [← Category.assoc, comp_sub, ← Category.assoc (d ≫ s) a l, ha, zero_comp, sub_zero]
      rwa [Category.assoc]
    let e : P ⟶ P := 𝟙 P - θ
    have he : e ≫ q = q := by simp [e, sub_comp, hθ]
    have : IsIso e := hq.isIso_of_comp_eq hq he
    have dz : d = 0 := (cancel_mono e).1 (by simp [e, comp_sub, hdθ])
    exact sub_eq_zero.mp dz
  exact isIso_of_mono_of_epi q

/-- A flat module admitting a projective cover is projective. -/
theorem Flat.projective_of_isEssentialEpi {P F : ModCat.{v} C} [Projective P] [F.Flat]
    {q : P ⟶ F} (hq : IsEssentialEpi q) : Projective F := by
  have := Flat.isIso_of_isEssentialEpi hq
  exact Projective.of_iso (asIso q) inferInstance

end TauCeti.ModCat
