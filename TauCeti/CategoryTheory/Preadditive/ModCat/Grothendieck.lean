/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import TauCeti.CategoryTheory.Functor.LocallySmall
public import TauCeti.CategoryTheory.Preadditive.ModCat.Basic

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.CategoryTheory.ObjectProperty.Equivalence
import TauCeti.CategoryTheory.Preadditive.ModCat.Restriction

/-!
# Grothendieck structure on modules over a preadditive category

The additive Yoneda lemma shows that the representable modules separate morphisms. On a small
preadditive category their coproduct is a projective separator, and every module is a quotient of
a coproduct of copies of this separator.

The results here are about `ModCat.{w} C`, the modules with values in `AddCommGrpCat.{w}`, and
they assume that `C` is essentially small in the same universe `w` (`EssentiallySmall.{w} C`).
The value universe cannot be chosen independently of the size of `C`: the separator and the
projective presentations are built from a `w`-small model of `C`.

Filtered colimits of additive functors are exact because they are computed pointwise in abelian
groups. Together with the separator this makes `ModCat.{w} C` Grothendieck abelian in the
universe `w`, so Mathlib's Grothendieck category API supplies `Ext` groups that live in `w`.

Since every module is a cokernel of a morphism between projectives, and every projective is a
retract of a coproduct of representables, a natural transformation between colimit-preserving
functors out of `ModCat.{v} C` is an isomorphism once it is one at the representable modules
(`TauCeti.ModCat.isIso_of_isIso_app_yoneda`).

## References

* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), 1–161, §3, and §6, Theorem 6.1
  (pp. 24–25) for the extension of colimit-preserving functors from the representables.
-/

public section

universe w v u

open CategoryTheory Limits Opposite

namespace TauCeti.ModCat

open scoped SmallModel

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- If `C` is essentially small in the universe `w`, then the category `ModCat.{w} C` of modules
with values in `AddCommGrpCat.{w}` has a projective separator, obtained from the coproduct of the
representables of a `w`-small model of `C`. -/
theorem exists_projective_separator [EssentiallySmall.{w} C] :
    ∃ G : ModCat.{w} C, Projective G ∧ IsSeparator G := by
  let M := (restrictSmallModel.{w, v, u, w} C).symm
  let G := ∐ (yoneda (SmallModel.{w} C)).obj
  have hsep : IsSeparator G := isSeparating_yoneda.isSeparator_coproduct
  exact ⟨M.functor.obj G, (M.map_projective_iff G).2 inferInstance, hsep.of_equivalence M⟩

/-- If `C` is essentially small in the universe `w`, then `ModCat.{w} C` is Grothendieck abelian
in the universe `w`. Hence Mathlib's `HasExt.{w}` instance for Grothendieck abelian categories
applies, and the `Ext` groups of `ModCat.{w} C` live in `w`. -/
noncomputable instance [EssentiallySmall.{w} C] : IsGrothendieckAbelian.{w} (ModCat.{w} C) where
  hasSeparator := by
    obtain ⟨G, _, hG⟩ := exists_projective_separator (C := C)
    exact ⟨G, hG⟩

/-- If `C` is essentially small in the universe `w`, then `ModCat.{w} C` has enough projectives:
every module is a quotient of a coproduct of copies of the projective separator. -/
instance [EssentiallySmall.{w} C] : EnoughProjectives (ModCat.{w} C) where
  presentation F := by
    obtain ⟨G, hG, hsep⟩ := exists_projective_separator (C := C)
    have (M : ModCat.{w} C) := hasCoproductsOfShape_of_small.{w} (ModCat.{w} C) (G ⟶ M)
    have := (isSeparator_iff_epi G).1 hsep F
    exact ⟨{ p := ∐ fun _ : G ⟶ F ↦ G, f := Sigma.desc fun f : G ⟶ F ↦ f }⟩

open Functor in
/-- A natural transformation between colimit-preserving functors out of `ModCat.{v} C` is an
isomorphism as soon as its components at the representable modules are. -/
theorem isIso_of_isIso_app_yoneda [EssentiallySmall.{v} C] {𝒜 : Type*} [Category* 𝒜]
    {F G : ModCat.{v} C ⥤ 𝒜} [PreservesColimitsOfSize.{v, v} F]
    [PreservesColimitsOfSize.{v, v} G] (α : F ⟶ G)
    [hα : ∀ X : C, IsIso (α.app ((yoneda C).obj X))] : IsIso α := by
  have : HasCoproducts.{v} (ModCat.{v} C) := ⟨fun _ ↦ inferInstance⟩
  -- The component at a coproduct of representables is the induced map of coproducts.
  have hsum (ι : Type v) (X : ι → C) : IsIso (α.app (∐ fun i ↦ (yoneda C).obj (X i))) := by
    have (j : Discrete ι) :
        IsIso ((whiskerLeft (Discrete.functor fun i ↦ (yoneda C).obj (X i)) α).app j) :=
      hα (X j.as)
    have : IsIso (whiskerLeft (Discrete.functor fun i ↦ (yoneda C).obj (X i)) α) :=
      NatIso.isIso_of_isIso_app _
    exact isIso_app_coconePt_of_preservesColimit _ α _ (coproductIsCoproduct _)
  -- A projective module is a retract of such a coproduct.
  have hproj (P : ModCat.{v} C) [Projective P] : IsIso (α.app P) := by
    obtain ⟨ι, X, ⟨r⟩⟩ := exists_retract_coproduct_yoneda P
    exact (MorphismProperty.isomorphisms 𝒜).of_retract (α.retractArrowApp r) (hsum ι X)
  have := preservesSmallestColimits_of_preservesColimits F
  have := preservesSmallestColimits_of_preservesColimits G
  -- Every module is the cokernel of a morphism between projectives.
  have (M : ModCat.{v} C) : IsIso (α.app M) := by
    let f : Projective.over (kernel (Projective.π M)) ⟶ Projective.over M :=
      Projective.π _ ≫ kernel.ι (Projective.π M)
    let S := ShortComplex.mk f (Projective.π M) (by simp [f])
    have hS : S.Exact := by
      rw [ShortComplex.exact_iff_epi_kernel_lift]
      have : kernel.lift S.g S.f S.zero = Projective.π _ :=
        (cancel_mono (kernel.ι S.g)).1 (by simp [S, f])
      rw [this]
      infer_instance
    have : Epi S.g := inferInstanceAs (Epi (Projective.π M))
    have (j : WalkingParallelPair) : IsIso ((whiskerLeft (parallelPair f 0) α).app j) := by
      cases j
      · exact hproj (Projective.over (kernel (Projective.π M)))
      · exact hproj (Projective.over M)
    have : IsIso (whiskerLeft (parallelPair f 0) α) := NatIso.isIso_of_isIso_app _
    exact isIso_app_coconePt_of_preservesColimit _ α _ hS.gIsCokernel
  exact NatIso.isIso_of_isIso_app α

end TauCeti.ModCat
