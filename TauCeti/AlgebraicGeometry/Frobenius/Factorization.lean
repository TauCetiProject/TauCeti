/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.FieldTheory.IsPerfectClosure
public import Mathlib.RingTheory.FinitePresentation
public import TauCeti.AlgebraicGeometry.Frobenius.Iterate
public import TauCeti.AlgebraicGeometry.Morphisms.UniversalHomeomorphism

import TauCeti.RingTheory.Frobenius.QuasiInverse

/-!
# Factoring Frobenius through finitely presented universal homeomorphisms

Let `f : X ⟶ Y` be a universal homeomorphism, locally of finite presentation, of schemes on which
`p` vanishes, with `Y` quasi-compact. Such an `f` is integral, hence finite. Then some iterate
`F^N` of the absolute Frobenius factors through `f` on both sides: there is `g : Y ⟶ X` with
`f ≫ g = F^N` on `X` and `g ≫ f = F^N` on `Y`. Consequently every functor on schemes that inverts
the absolute Frobenius inverts `f`; this is how Frobenius-inverted Witt vector cohomology is seen
to be invariant under finite universal homeomorphisms.

In the affine case, for a finitely presented `p`-radical ring map `f : A →+* B`, `g` is `Spec` of
the ring-level Frobenius quasi-inverse
`RingHom.exists_comp_eq_iterateFrobenius_of_finitePresentation`. In general, cover `Y` by finitely
many affine opens `U` and take a common exponent `N` for the affine factorizations
`g_U : U ⟶ f⁻¹(U)`. Two of them need not agree on an overlap, but they do after one more `F^N`:
both are lifts over `U` of the same map, and `f ≫ g_U = F^N`. The maps `g_U ≫ F^N` therefore glue
to a global `g`, with exponent `2 * N`.

## Main results

* `AlgebraicGeometry.Scheme.exists_SpecMap_comp_eq_iterateFrobenius`: Frobenius factors through
  `Spec f` on both sides for a finitely presented `p`-radical ring map `f`.
* `AlgebraicGeometry.Scheme.Hom.exists_comp_eq_iterateFrobenius`: Frobenius factors on both sides
  through a universal homeomorphism locally of finite presentation over a quasi-compact base.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*,
  Invent. Math. 209 (2017), proof of Proposition 11.41.
* [Stacks Project, Tag 0CNF](https://stacks.math.columbia.edu/tag/0CNF), Lemma 29.47.9.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme

variable {p : ℕ} [Fact p.Prime]

/-- **Frobenius factors through finitely presented `p`-radical morphisms of affine schemes.** If
`f : A →+* B` is a finitely presented `p`-radical map of rings of characteristic `p`, there are
`N` and `g : Spec A ⟶ Spec B` such that `Spec f ≫ g` and `g ≫ Spec f` are the `N`-fold absolute
Frobenius of `Spec B` and of `Spec A`. -/
theorem exists_SpecMap_comp_eq_iterateFrobenius {A B : Type u} [CommRing A] [CommRing B]
    [CharP A p] [CharP B p] (f : A →+* B) [IsPRadical f p] (hf : f.FinitePresentation) :
    ∃ (N : ℕ) (g : Spec (.of A) ⟶ Spec (.of B)),
      Spec.map (CommRingCat.ofHom f) ≫ g =
          (Spec (.of B)).iterateFrobenius p (natCast_spec_eq_zero _) N ∧
        g ≫ Spec.map (CommRingCat.ofHom f) =
          (Spec (.of A)).iterateFrobenius p (natCast_spec_eq_zero _) N := by
  obtain ⟨N, g, hgf, hfg⟩ := f.exists_comp_eq_iterateFrobenius_of_finitePresentation p hf
  refine ⟨N, Spec.map (CommRingCat.ofHom g), ?_, ?_⟩
  · rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hfg, Spec_map_iterateFrobenius]
  · rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hgf, Spec_map_iterateFrobenius]

open TauCeti.AlgebraicGeometry

/-- The case of `AlgebraicGeometry.Scheme.Hom.exists_comp_eq_iterateFrobenius` with `Y` affine,
so that `X` is affine too. It is
`AlgebraicGeometry.Scheme.exists_SpecMap_comp_eq_iterateFrobenius` transported along
`X ≅ Spec Γ(X)` and `Y ≅ Spec Γ(Y)`. -/
private theorem exists_comp_eq_iterateFrobenius_of_isAffine {X Y : Scheme.{u}} [IsAffine Y]
    (f : X ⟶ Y) [IsUniversalHomeomorphism f] [LocallyOfFinitePresentation f]
    (hY : (p : Γ(Y, ⊤)) = 0) :
    ∃ (N : ℕ) (g : Y ⟶ X), f ≫ g = X.iterateFrobenius p (natCast_eq_zero_of_hom f hY) N ∧
      g ≫ f = Y.iterateFrobenius p hY N := by
  have hX := natCast_eq_zero_of_hom f hY
  have : IsAffine X := isAffine_of_isAffineHom f
  cases isEmpty_or_nonempty Y with
  | inl _ =>
    have : IsEmpty X := ⟨fun x ↦ isEmptyElim (f x)⟩
    exact ⟨0, isInitialOfIsEmpty.to X, isInitialOfIsEmpty.hom_ext _ _,
      isInitialOfIsEmpty.hom_ext _ _⟩
  | inr hne =>
    obtain ⟨y⟩ := hne
    obtain ⟨x, -⟩ := f.surjective y
    have : Nonempty (⊤ : Y.Opens) := ⟨⟨y, trivial⟩⟩
    have : Nonempty (⊤ : X.Opens) := ⟨⟨x, trivial⟩⟩
    have : CharP Γ(Y, ⊤) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hY
    have : CharP Γ(X, ⊤) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hX
    have : IsUniversalHomeomorphism (Spec.map f.appTop) := by
      rw [← MorphismProperty.cancel_left_of_respectsIso @IsUniversalHomeomorphism
        X.isoSpec.hom, isoSpec_hom_naturality]
      infer_instance
    have := IsUniversalHomeomorphism.isPRadical p f.appTop hY
    obtain ⟨N, g, hfg, hgf⟩ := exists_SpecMap_comp_eq_iterateFrobenius f.appTop.hom
      (HasRingHomProperty.iff_of_isAffine.mp ‹LocallyOfFinitePresentation f›)
    rw [CommRingCat.ofHom_hom] at hfg hgf
    refine ⟨N, Y.isoSpec.hom ≫ g ≫ X.isoSpec.inv, ?_, ?_⟩
    · rw [← isoSpec_hom_naturality_assoc, reassoc_of% hfg, iterateFrobenius_naturality,
        Iso.hom_inv_id_assoc]
    · rw [Category.assoc, Category.assoc, ← isoSpec_inv_naturality, reassoc_of% hgf,
        iterateFrobenius_naturality, Iso.hom_inv_id_assoc]

/-- Two local Frobenius quasi-inverses of `f`, over `iU : U ⟶ Y` and `iV : V ⟶ Y`, agree on the
overlap `U ×_Y V` after composing with `F^N`. This is the compatibility needed to glue them. -/
private theorem pullback_fst_comp_eq_pullback_snd_comp {X Y U V : Scheme.{u}} (f : X ⟶ Y)
    {iU : U ⟶ Y} {iV : V ⟶ Y} (hY : (p : Γ(Y, ⊤)) = 0) {N : ℕ}
    {gU : U ⟶ pullback f iU} {gV : V ⟶ pullback f iV}
    (hgfU : gU ≫ pullback.snd f iU = U.iterateFrobenius p (natCast_eq_zero_of_hom iU hY) N)
    (hfgU : pullback.snd f iU ≫ gU = (pullback f iU).iterateFrobenius p
      (natCast_eq_zero_of_hom (pullback.snd f iU ≫ iU) hY) N)
    (hgfV : gV ≫ pullback.snd f iV = V.iterateFrobenius p (natCast_eq_zero_of_hom iV hY) N) :
    pullback.fst iU iV ≫ gU ≫ pullback.fst f iU ≫
        X.iterateFrobenius p (natCast_eq_zero_of_hom f hY) N =
      pullback.snd iU iV ≫ gV ≫ pullback.fst f iV ≫
        X.iterateFrobenius p (natCast_eq_zero_of_hom f hY) N := by
  have hW := natCast_eq_zero_of_hom (pullback.fst iU iV ≫ iU) hY
  -- a second lift of `pullback.snd iU iV ≫ gV ≫ pullback.fst f iV` to `pullback f iU`
  have w : (pullback.snd iU iV ≫ gV ≫ pullback.fst f iV) ≫ f =
      (pullback.fst iU iV ≫ U.iterateFrobenius p (natCast_eq_zero_of_hom iU hY) N) ≫ iU := by
    rw [Category.assoc, Category.assoc, Category.assoc, pullback.condition, reassoc_of% hgfV,
      ← iterateFrobenius_naturality_assoc hW, ← pullback.condition,
      iterateFrobenius_naturality_assoc]
  -- both lifts agree over `U`, hence after `F^N`, since `pullback.snd f iU ≫ gU = F^N`
  have h₁ : (pullback.fst iU iV ≫ gU) ≫ pullback.snd f iU =
      pullback.lift _ _ w ≫ pullback.snd f iU := by
    rw [pullback.lift_snd, Category.assoc, hgfU]
  have h₂ := congr($h₁ ≫ gU ≫ pullback.fst f iU)
  simp only [Category.assoc, reassoc_of% hfgU] at h₂
  rwa [iterateFrobenius_naturality _ (natCast_eq_zero_of_hom f hY),
    pullback.lift_fst_assoc] at h₂

/-- **Frobenius factors through finitely presented universal homeomorphisms.** Let `f : X ⟶ Y`
be a universal homeomorphism locally of finite presentation, with `Y` quasi-compact and `p = 0`
on `Y`. Then there are `N` and `g : Y ⟶ X` such that `f ≫ g` and `g ≫ f` are the `N`-fold
absolute Frobenius of `X` and of `Y`.

Such an `f` is integral, hence finite and of finite presentation, so this is the statement for
finite, finitely presented universal homeomorphisms. -/
theorem Hom.exists_comp_eq_iterateFrobenius {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsUniversalHomeomorphism f] [LocallyOfFinitePresentation f] [CompactSpace Y]
    (hY : (p : Γ(Y, ⊤)) = 0) :
    ∃ (N : ℕ) (g : Y ⟶ X), f ≫ g = X.iterateFrobenius p (natCast_eq_zero_of_hom f hY) N ∧
      g ≫ f = Y.iterateFrobenius p hY N := by
  have hX := natCast_eq_zero_of_hom f hY
  let 𝒰 := Y.affineCover.finiteSubcover
  -- over the affine `𝒰.X i`, the restriction of `f` is `pullback.snd f (𝒰.f i)`
  have hU (i : 𝒰.I₀) : (p : Γ(𝒰.X i, ⊤)) = 0 := natCast_eq_zero_of_hom (𝒰.f i) hY
  have hX' (i : 𝒰.I₀) : (p : Γ(pullback f (𝒰.f i), ⊤)) = 0 :=
    natCast_eq_zero_of_hom (pullback.snd f (𝒰.f i)) (hU i)
  -- local factorizations with a common exponent `N`
  choose N₀ g₀ hfg₀ hgf₀ using fun i ↦
    exists_comp_eq_iterateFrobenius_of_isAffine (pullback.snd f (𝒰.f i)) (hU i)
  obtain ⟨N, hN⟩ : ∃ N, ∀ i, N₀ i ≤ N := ⟨_, fun i ↦ Finset.le_sup (Finset.mem_univ i)⟩
  obtain ⟨g, hfg, hgf⟩ : ∃ g : ∀ i, 𝒰.X i ⟶ pullback f (𝒰.f i),
      (∀ i, pullback.snd f (𝒰.f i) ≫ g i = (pullback f (𝒰.f i)).iterateFrobenius p (hX' i) N) ∧
      ∀ i, g i ≫ pullback.snd f (𝒰.f i) = (𝒰.X i).iterateFrobenius p (hU i) N :=
    ⟨fun i ↦ g₀ i ≫ (pullback f (𝒰.f i)).iterateFrobenius p (hX' i) (N - N₀ i),
      fun i ↦ by rw [reassoc_of% hfg₀ i, ← iterateFrobenius_add, Nat.add_sub_cancel' (hN i)],
      fun i ↦ by rw [Category.assoc, iterateFrobenius_naturality (hX' i) (hU i),
        reassoc_of% hgf₀ i, ← iterateFrobenius_add, Nat.add_sub_cancel' (hN i)]⟩
  -- the local maps `𝒰.X i ⟶ X`, corrected by `F^N`, agree on overlaps
  have hk (i j : 𝒰.I₀) := pullback_fst_comp_eq_pullback_snd_comp f hY (hgf i) (hfg i) (hgf j)
  refine ⟨N + N, 𝒰.glueMorphisms (fun i ↦ g i ≫ pullback.fst f (𝒰.f i) ≫
    X.iterateFrobenius p hX N) hk, ?_, ?_⟩
  · refine Cover.hom_ext (𝒰.pullback₁ f) _ _ fun (i : 𝒰.I₀) ↦ ?_
    -- the maps of the cover `𝒰.pullback₁ f` of `X` are `pullback.fst f (𝒰.f i)` by definition;
    -- `rw` with the `pullback₁` projection lemmas fails, since the index type depends on the cover
    change pullback.fst f (𝒰.f i) ≫ _ = pullback.fst f (𝒰.f i) ≫ _
    rw [pullback.condition_assoc, Cover.ι_glueMorphisms 𝒰 _ hk i, reassoc_of% hfg,
      iterateFrobenius_naturality_assoc, iterateFrobenius_add]
  · refine Cover.hom_ext 𝒰 _ _ fun i ↦ ?_
    rw [Cover.ι_glueMorphisms_assoc, Category.assoc, Category.assoc,
      iterateFrobenius_naturality hX hY, pullback.condition_assoc, reassoc_of% hgf,
      iterateFrobenius_naturality_assoc, iterateFrobenius_add]

end AlgebraicGeometry.Scheme
