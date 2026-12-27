/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Sites.Subcanonical
import Mathlib.CategoryTheory.Functor.RegularEpi
import Mathlib.CategoryTheory.Sites.EqualizerSheafCondition
import Mathlib.CategoryTheory.Sites.Subsheaf

/-!
# Kernel pairs and coequalizers of sheaves

`CategoryTheory.IsKernelPair.comp_sheafificationIso_hom` transports a kernel pair of
sheafified projections back to the original sheaves by naturality of sheafification.

Let `J` be a subcanonical Grothendieck topology on a category `C`, and let `q : X ⟶ Y` be a
morphism which generates a covering sieve of `Y`, with kernel pair `p₁ p₂ : R ⟶ X`. A `J`-sheaf of
types `P` satisfies the sheaf condition for the single morphism `q`, so `P(Y) ⟶ P(X) ⇉ P(R)` is an
equalizer. By the Yoneda lemma for sheaves, this says that the image of `R ⇉ X ⟶ Y` under the
Yoneda embedding `J.yoneda` into `J`-sheaves is a coequalizer
(`IsKernelPair.isColimitYonedaCofork`).

In other words, `Y` represents the quotient sheaf of `X` by the equivalence relation `R`. For
schemes and the fppf topology, this says that the base of an fppf covering morphism represents the
fppf quotient sheaf of its source by its kernel pair. This is how quotients of schemes by finite
group actions and by finite locally free equivalence relations are shown to represent fppf
quotient sheaves.

There is a version for presheaves of types: if `π : F ⟶ G` is locally surjective with kernel pair
`p₁ p₂ : R ⟶ F`, the maps from `G` to a sheaf `H` are the maps `F ⟶ H` which equalize `p₁` and `p₂`
(`CategoryTheory.Presieve.IsSheaf.existsUnique_comp_eq_of_isKernelPair`). The topology need not be
subcanonical, and no presheaf has to be sheafified. If `G` is a sheaf, this describes it as the
quotient sheaf of `F` by the equivalence relation `R`.

## Main definitions

* `CategoryTheory.IsKernelPair.isColimitYonedaCofork`: the Yoneda image of the cofork
  `R ⇉ X ⟶ Y` is a colimit in `J`-sheaves.
* `CategoryTheory.Presieve.IsSheaf.existsUnique_restriction_of_covering_singleton`:
  descent of sections along a covering singleton via its self-pullback.
* `CategoryTheory.Presieve.IsSheaf.existsUnique_comp_eq_of_isKernelPair`: descent of morphisms to a
  sheaf along a locally surjective morphism of presheaves via its kernel pair.

## References

* M. Demazure and A. Grothendieck, *Schémas en groupes (SGA 3)*, Exposé IV, §3, and Exposé V,
  §4.
-/

public section

universe v u

open Opposite CategoryTheory Limits

namespace CategoryTheory.IsKernelPair

/-- If the sheafifications of the underlying maps of `p` and `q` form the kernel pair of `b`,
then `p` and `q` form the kernel pair of `b` precomposed with the sheafification isomorphism. -/
theorem comp_sheafificationIso_hom {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {D : Type*} [Category* D] [HasWeakSheafify J D] {R U G : Sheaf J D} {p q : R ⟶ U}
    {b : (presheafToSheaf J D).obj U.obj ⟶ G}
    (h : IsKernelPair b ((presheafToSheaf J D).map p.hom) ((presheafToSheaf J D).map q.hom)) :
    IsKernelPair ((sheafificationIso U).hom ≫ b) p q := by
  refine h.of_iso' (sheafificationIso R) (sheafificationIso U) (sheafificationIso U)
    (Iso.refl G) ?_ ?_ ?_ ?_
  -- `sheafificationNatIso` is built by `NatIso.ofComponents` from `sheafificationIso`;
  -- `sheafToPresheaf.map` takes a sheaf morphism to its underlying map.
  · exact ((sheafificationNatIso J D).hom.naturality p).symm
  · exact ((sheafificationNatIso J D).hom.naturality q).symm
  · rw [Iso.refl_hom, Category.comp_id]
  · rw [Iso.refl_hom, Category.comp_id]

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) [J.Subcanonical]
  {R X Y : C} {p₁ p₂ : R ⟶ X} {q : X ⟶ Y}

/-- If `q : X ⟶ Y` generates a covering sieve of `Y` and `p₁ p₂ : R ⟶ X` is its kernel pair, the
Yoneda embedding into `J`-sheaves sends `R ⇉ X ⟶ Y` to a coequalizer. Thus `Y` represents the
quotient sheaf of `X` by the equivalence relation `R`. -/
noncomputable def isColimitYonedaCofork (h : IsKernelPair q p₁ p₂)
    (hq : Sieve.generate (Presieve.singleton q) ∈ J Y) :
    IsColimit (Cofork.ofπ (J.yoneda.map q) (by simp only [← Functor.map_comp, h.w]) :
      Cofork (J.yoneda.map p₁) (J.yoneda.map p₂)) :=
  Cofork.IsColimit.mk' _ fun s ↦ by
    let P := s.pt.obj
    have hsheaf : Presieve.IsSheafFor P (Presieve.singleton q) :=
      ((isSheaf_iff_isSheaf_of_type J P).mp s.pt.property).isSheafFor _ hq
    -- the element of `P(X)` corresponding to `s.π`; it is invariant under the kernel pair
    have hx : P.map p₁.op (J.yonedaEquiv s.π) = P.map p₂.op (J.yonedaEquiv s.π) := by
      rw [GrothendieckTopology.yonedaEquiv_naturality,
        GrothendieckTopology.yonedaEquiv_naturality, s.condition]
    have hy := Presieve.isSheafFor_singleton.mp hsheaf (J.yonedaEquiv s.π) fun a b hab ↦ by
      obtain ⟨l, rfl, rfl⟩ : ∃ l, l ≫ p₁ = a ∧ l ≫ p₂ = b :=
        ⟨h.lift a b hab, h.lift_fst a b hab, h.lift_snd a b hab⟩
      simp only [op_comp, Functor.map_comp, types_comp_apply, hx]
    refine ⟨J.yonedaEquiv.symm hy.choose, ?_, fun {m} hm ↦ ?_⟩
    · rw [Cofork.π_ofπ, GrothendieckTopology.yonedaEquiv_symm_naturality_left, hy.choose_spec.1,
        Equiv.symm_apply_apply]
    · rw [Cofork.π_ofπ] at hm
      rw [Equiv.eq_symm_apply]
      refine hy.unique ?_ hy.choose_spec.1
      rw [GrothendieckTopology.yonedaEquiv_naturality, hm]

end CategoryTheory.IsKernelPair

namespace CategoryTheory.Presieve.IsSheaf
universe w

/-- A section of a sheaf descends uniquely along a covering singleton if its two
restrictions to the self-pullback agree. -/
theorem existsUnique_restriction_of_covering_singleton
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {P : Cᵒᵖ ⥤ Type w}
    (hP : Presieve.IsSheaf J P) {U V W : C} (d : U ⟶ V)
    (hcover : Sieve.generate (Presieve.singleton d) ∈ J V)
    {p₁ p₂ : W ⟶ U} (H : IsPullback p₁ p₂ d d)
    (s : P.obj (op U)) (hs : P.map p₁.op s = P.map p₂.op s) :
    ∃! t : P.obj (op V), P.map d.op t = s := by
  have hsingleton := hP.isSheafFor (Presieve.singleton d) hcover
  have hlimit := (Equalizer.Presieve.isSheafFor_singleton_iff H.cone H.isLimit).mp hsingleton
  rw [Types.type_equalizer_iff_unique] at hlimit
  exact hlimit s hs

/-- Let `π : F ⟶ G` be a locally surjective morphism of presheaves of types with kernel pair
`p₁ p₂ : R ⟶ F`. A morphism from `F` to a sheaf `H` which equalizes `p₁` and `p₂` factors uniquely
through `π`. -/
theorem existsUnique_comp_eq_of_isKernelPair {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} {R F G H : Cᵒᵖ ⥤ Type w} (hH : Presieve.IsSheaf J H)
    {π : F ⟶ G} [Presheaf.IsLocallySurjective J π] {p₁ p₂ : R ⟶ F} (hR : IsKernelPair π p₁ p₂)
    (φ : F ⟶ H) (hφ : p₁ ≫ φ = p₂ ≫ φ) : ∃! ψ : G ⟶ H, π ≫ ψ = φ := by
  -- `φ` descends to the image of `π`, because `F` maps onto it with the same kernel pair.
  have hR' : IsKernelPair (Subfunctor.toRange π) p₁ p₂ :=
    IsKernelPair.cancel_right_of_mono (f₂ := (Subfunctor.range π).ι) (by rwa [Subfunctor.toRange_ι])
  have := IsRegularEpiCategory.regularEpiOfEpi (Subfunctor.toRange π)
  obtain ⟨χ, hχ⟩ := IsRegularEpi.exists_of_isKernelPair _ hR' φ hφ
  -- Maps from the image to `H` extend uniquely to its sheafification in `G`, which is all of `G`.
  let S := (Subfunctor.range π).sheafify J
  have : IsIso S.ι := (Subfunctor.eq_top_iff_isIso _).mp <|
    (Presheaf.isLocallySurjective_iff_range_sheafify_eq_top' J π).mp inferInstance
  have hπ (ψ : G ⟶ H) : π ≫ ψ =
      Subfunctor.toRange π ≫ Subfunctor.homOfLe (Subfunctor.le_sheafify J _) ≫ S.ι ≫ ψ := by
    rw [Subfunctor.homOfLe_ι_assoc, Subfunctor.toRange_ι_assoc]
  refine ⟨inv S.ι ≫ Subfunctor.sheafifyLift _ χ hH, ?_, fun ψ hψ ↦ ?_⟩
  · dsimp only
    rw [hπ, IsIso.hom_inv_id_assoc, Subfunctor.to_sheafifyLift, hχ]
  · rw [IsIso.eq_inv_comp]
    refine Subfunctor.to_sheafify_lift_unique _ hH _ _ ?_
    rw [Subfunctor.to_sheafifyLift, ← cancel_epi (Subfunctor.toRange π), hχ, ← hψ, hπ]

end CategoryTheory.Presieve.IsSheaf
