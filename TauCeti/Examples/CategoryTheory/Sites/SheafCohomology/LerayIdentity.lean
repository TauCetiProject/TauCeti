/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.RightDerived.Basic
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Leray.SpectralSequence

/-!
# The Leray spectral sequence of the identity

For the identity functor `𝟭` of the category of abelian sheaves on a site, the Leray spectral
sequence `E₂^{p,q} = Hᵖ(Rᵠ𝟭 F) ⇒ Hⁿ(F)` is concentrated on the row `q = 0`, so it degenerates
at `E₂`: its page-two terms vanish off that row
(`TauCeti.LerayIdentityExample.isZero_secondPage_of_pos`), as the identity is exact and has no
positive right derived functors. The row `q = 0` and the abutment in degree `n` are each
identified with `Hⁿ(F)`, by separate isomorphisms
(`TauCeti.LerayIdentityExample.secondPageXIso` and, through the identity adjunction,
`TauCeti.LerayIdentityExample.abutmentIso`); this file does not relate them through the
convergence of the spectral sequence.
-/

public section

noncomputable section

open CategoryTheory Limits Functor

universe v w

namespace TauCeti.LerayIdentityExample

variable {C : Type*} [Category* C] (J : GrothendieckTopology C)
  [HasSheafify J AddCommGrpCat.{v}] [HasDerivedCategory.{w} (Sheaf J AddCommGrpCat.{v})]
  [HasInjectiveResolutions (Sheaf J AddCommGrpCat.{v})]
  [TauCeti.HasKInjectiveResolutions (Sheaf J AddCommGrpCat.{v})]
  [HasExt.{w} (Sheaf J AddCommGrpCat.{v})]

/-- **The Leray spectral sequence of the identity is concentrated on the row `q = 0`.** For
`q > 0` the page-two term `Hᵖ(Rᵠ𝟭 F)` vanishes. -/
theorem isZero_secondPage_of_pos (F : Sheaf J AddCommGrpCat.{v}) (p q : ℕ) (hq : 0 < q) :
    IsZero (((leraySpectralSequence (𝟭 (Sheaf J AddCommGrpCat.{v})) F).page 2).X (p, q)) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_lt hq
  exact ((Sheaf.functorH J p).map_isZero ((𝟭 _).isZero_rightDerived_succ F (0 + q))).of_iso
    (leraySpectralSequenceSecondPageXIso _ F p _)

/-- **The row `q = 0` of the Leray spectral sequence of the identity is the cohomology of `F`.**
-/
def secondPageXIso (F : Sheaf J AddCommGrpCat.{v}) (p : ℕ) :
    ((leraySpectralSequence (𝟭 (Sheaf J AddCommGrpCat.{v})) F).page 2).X (p, 0) ≅
      (Sheaf.functorH J p).obj F :=
  leraySpectralSequenceSecondPageXIso _ F p 0 ≪≫
    (Sheaf.functorH J p).mapIso ((𝟭 _).rightDerivedZeroIsoSelf.app F)

/-- **The abutment of the Leray spectral sequence of the identity is the cohomology of `F`.** -/
def abutmentIso (F : Sheaf J AddCommGrpCat.{v}) (n : ℕ) :
    (leraySpectralObject (𝟭 (Sheaf J AddCommGrpCat.{v})) F).abutment n ≅
      (Sheaf.functorH J n).obj F :=
  leraySpectralObjectCohomologyAbutmentIso (𝟭 _) Adjunction.id (Iso.refl _) F n

end TauCeti.LerayIdentityExample
