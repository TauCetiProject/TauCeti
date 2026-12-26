/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.Subcanonical
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Sites.EqualizerSheafCondition

/-!
# Kernel pairs of covering morphisms become coequalizers of sheaves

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
  have hφ' (U : Cᵒᵖ) (x y : F.obj U) (hxy : π.app U x = π.app U y) : φ.app U x = φ.app U y := by
    obtain ⟨r, rfl, rfl⟩ := Types.exists_of_isPullback (hR.map ((evaluation _ _).obj U)) x y hxy
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hφ U) r
  -- The values of `φ` on local preimages of a section `g` of `G` glue to a section of `H`.
  have key {U : C} (g : G.obj (op U)) :
      ∃! h : H.obj (op U), ∀ ⦃V : C⦄ (i : V ⟶ U) (x : F.obj (op V)),
        π.app (op V) x = G.map i.op g → H.map i.op h = φ.app (op V) x := by
    let s : FamilyOfElements H (Presheaf.imageSieve π g).arrows :=
      fun V i hi ↦ φ.app (op V) hi.choose
    have hc : s.Compatible := by
      intro V₁ V₂ W g₁ g₂ i₁ i₂ h₁ h₂ e
      simp only [s, ← NatTrans.naturality_apply]
      refine hφ' _ _ _ ?_
      have e₁ : π.app (op V₁) h₁.choose = G.map i₁.op g := h₁.choose_spec
      have e₂ : π.app (op V₂) h₂.choose = G.map i₂.op g := h₂.choose_spec
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, e₁, e₂, ← Functor.map_comp_apply,
        ← Functor.map_comp_apply, ← op_comp, ← op_comp, e]
    obtain ⟨h, hh, hu⟩ := hH (Presheaf.imageSieve π g) (Presheaf.imageSieve_mem J π g) s hc
    refine ⟨h, fun V i x hx ↦ (hh i ⟨x, hx⟩).trans (hφ' _ _ _ ?_), fun h' hh' ↦ hu _ ?_⟩
    · exact (Exists.choose_spec (⟨x, hx⟩ : Presheaf.imageSieve π g i)).trans hx.symm
    · exact fun V i hi ↦ hh' i _ hi.choose_spec
  choose ψ hψ hu using fun U (g : G.obj (op U)) ↦ key g
  refine ⟨{ app U := ↾(ψ U.unop), naturality := fun U V f ↦ ?_ }, ?_, fun ψ' hψ' ↦ ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun g ↦ (hu _ _ _ fun W i x hx ↦ ?_).symm
    simpa using hψ _ g (i ≫ f.unop) x (hx.trans (G.map_comp_apply f i.op g).symm)
  · ext U : 2
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    simpa using hψ _ (π.app U x) (𝟙 _) x (by simp)
  · ext U : 2
    refine ConcreteCategory.hom_ext _ _ fun g ↦ hu _ _ _ fun V i x hx ↦ ?_
    rw [← NatTrans.naturality_apply, ← hx, ← hψ', NatTrans.comp_app, ConcreteCategory.comp_apply]

end CategoryTheory.Presieve.IsSheaf
