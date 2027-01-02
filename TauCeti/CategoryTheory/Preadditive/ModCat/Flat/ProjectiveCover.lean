/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.Projective.Cover.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Pure

import TauCeti.CategoryTheory.Preadditive.ModCat.Projective.Basic

/-!
# Pure projective covers and projective covers of flat modules

Over an essentially small preadditive category, a projective cover which is a pure epimorphism
is an isomorphism (`TauCeti.ModCat.IsPureEpi.isIso_of_isEssentialEpi`). Equivalently, a
superfluous subobject of a projective module with pure quotient map is zero
(`TauCeti.ModCat.eq_bot_of_isSuperfluous_of_isPureEpi`). Since every
epimorphism onto a flat module is pure (`TauCeti.ModCat.Flat.isPureEpi`), a projective cover of
a flat module is an isomorphism, so the cover identifies the flat module with its projective
source.

## References

* R. Wisbauer, *Foundations of Module and Ring Theory*, Gordon and Breach (1991), 36.3 and
  36.4 (1), p. 306, for pure superfluous submodules of projective modules.
* D. Simson, *On pure global dimension of locally finitely presented Grothendieck categories*,
  Fund. Math. 96 (1977), Theorem 5.4, implication (9′) ⇒ (1′), applied to the opposite category.
-/

public section

open CategoryTheory Limits Preadditive

universe v u

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{v} C]

/-- Over an essentially small preadditive category, an essential epimorphism from a projective
module which is a pure epimorphism is an isomorphism. Equivalently, a superfluous subobject of a
projective module with pure quotient map vanishes. -/
theorem IsPureEpi.isIso_of_isEssentialEpi {P M : ModCat.{v} C} [Projective P] {q : P ⟶ M}
    (hp : IsPureEpi q) (hq : IsEssentialEpi q) : IsIso q := by
  have := hq.epi
  have : Mono q := by
    apply (isSeparating_yoneda.mono_iff q).2
    rintro _ ⟨Y⟩ f g hfg
    let d := f - g
    have hd : d ≫ q = 0 := by simp [d, sub_comp, hfg]
    have hY := isFinitelyGeneratedFunctor_preadditiveYoneda_obj Y
    obtain ⟨V, hV, s, r, hr⟩ := exists_finiteFree_factorization_fixing_map_of_projective hY d
    -- `r ≫ q` vanishes on `d ≫ s`, so purity lifts it to a map that still vanishes there.
    obtain ⟨l, hl, hsl⟩ := hp.exists_lift_of_comp_eq_zero hY
      (isFinitelyPresentedFunctor_of_isFiniteFree hV) (d ≫ s) (r ≫ q)
      (by simp only [Category.assoc, reassoc_of% hr, hd])
    let θ := s ≫ (r - l)
    have hθ : θ ≫ q = 0 := by simp only [θ, Category.assoc, sub_comp, hl, sub_self, comp_zero]
    have hdθ : d ≫ θ = d := by
      simp only [θ, comp_sub, hr, sub_eq_self]
      simpa only [Category.assoc] using hsl
    let e : P ⟶ P := 𝟙 P - θ
    have he : e ≫ q = q := by simp [e, sub_comp, hθ]
    have : IsIso e := hq.isIso_of_comp_eq hq he
    have dz : d = 0 := (cancel_mono e).1 (by simp [e, comp_sub, hdθ])
    exact sub_eq_zero.mp dz
  exact isIso_of_mono_of_epi q

/-- Over an essentially small preadditive category, a superfluous subobject `K` of a projective
module `P` whose quotient map `P ⟶ P ⧸ K` is a pure epimorphism is zero. -/
theorem eq_bot_of_isSuperfluous_of_isPureEpi {P : ModCat.{v} C} [Projective P]
    {K : Subobject P} (hK : IsSuperfluous K) (hpure : IsPureEpi (cokernel.π K.arrow)) :
    K = ⊥ := by
  have hq : IsEssentialEpi (cokernel.π K.arrow) := by
    rwa [isEssentialEpi_cokernel_π_iff, Subobject.mk_arrow]
  have := hpure.isIso_of_isEssentialEpi hq
  rw [← Subobject.mk_arrow K, Subobject.mk_eq_bot_iff_zero, ← cancel_mono (cokernel.π K.arrow)]
  simp

/-- Every projective cover of a flat module over an essentially small preadditive category
is an isomorphism. -/
theorem Flat.isIso_of_isEssentialEpi {P F : ModCat.{v} C} [Projective P] [F.Flat]
    {q : P ⟶ F} (hq : IsEssentialEpi q) : IsIso q :=
  have := hq.epi
  (Flat.isPureEpi q).isIso_of_isEssentialEpi hq

/-- A flat module admitting a projective cover over an essentially small preadditive category
is projective. -/
theorem Flat.projective_of_isEssentialEpi {P F : ModCat.{v} C} [Projective P] [F.Flat]
    {q : P ⟶ F} (hq : IsEssentialEpi q) : Projective F := by
  have := Flat.isIso_of_isEssentialEpi hq
  exact Projective.of_iso (asIso q) inferInstance

end TauCeti.ModCat
