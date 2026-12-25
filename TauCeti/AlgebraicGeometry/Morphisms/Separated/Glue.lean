/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Morphisms.OpenImmersion

/-!
# Gluing morphisms that agree on a dense family of points

Let `X` be a reduced scheme and `Y` a scheme separated over `Z`. Two morphisms to `Y`, defined
on open subschemes `U` and `V` of `X` and agreeing over `Z` on `U ⊓ V`, agree on `U ⊓ V` as soon
as they agree on a family of points `x j : T j ⟶ X` that lie in `U ⊓ V` and are dense in it. So
morphisms `ψ a : U a ⟶ Y` over `Z` on the members of an open cover of `X`, any two of which agree
on one family of points that lie in every member and are dense in `X`, glue to a morphism
`X ⟶ Y` over `Z`.

This is how a morphism `ψ` known on an open subscheme `U` of a group scheme is extended to all
of it: on the translate `U - q` of `U` by a point `q` there is the conjugate `p ↦ ψ (p + q) - q′`
of `ψ`, for a point `q′` of the target. If the translates cover the group scheme and
`ψ (p + q) = ψ p + q′` for a dense family of points `p` that lie in every translate, the
conjugates agree on these points and glue.

## Main results

* `AlgebraicGeometry.homOfLE_comp_eq_of_dense_iUnion_range_of_isSeparated`: two morphisms on
  opens `U` and `V` of a reduced scheme, to a scheme separated over `Z` by `s`, whose composites
  with `s` agree on `U ⊓ V` and which agree on a family of points of `U ⊓ V` that is dense in
  `U ⊓ V`, agree on `U ⊓ V`.
* `AlgebraicGeometry.exists_hom_of_dense_iUnion_range_of_isSeparated`: morphisms over `Z` to a
  scheme separated over `Z`, on the members of an open cover of a reduced scheme, that pairwise
  agree on a dense family of points lying in every member, glue to a morphism over `Z`.
* `AlgebraicGeometry.Scheme.Hom.exists_ι_comp_eq_of_iSup_preimage_eq_top`: a morphism `ψ` from
  an open `U` of a reduced scheme `X` to a separated scheme `Y` extends to `X` if it maps a dense
  family of points `x j` to `y j`, and endomorphisms `g i` of `X`, whose preimages of `U` cover
  `X`, and `g' i` of `Y` move the `x j` and the `y j` compatibly.
* `AlgebraicGeometry.Scheme.Hom.exists_ι_comp_eq_of_forall_preimage_le`: the same when only every
  open that contains `U` and its own preimages under the `g i` is all of `X`.

## References

* R. Hartshorne, *Algebraic Geometry*, Exercise II.4.2, for the equality of two morphisms from a
  reduced scheme to a separated scheme that agree on a dense open subset.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

variable {X Y Z : Scheme.{u}} [IsReduced X] (s : Y ⟶ Z) [IsSeparated s] (t : X ⟶ Z)
  {J : Type*} {T : J → Scheme.{u}} (x : ∀ j, T j ⟶ X)

/-- **Morphisms on two opens that agree on a dense family of points agree on the intersection.**
Let `X` be reduced, `s : Y ⟶ Z` separated, and `f : U ⟶ Y`, `g : V ⟶ Y` morphisms on opens `U`,
`V` of `X` whose composites with `s` agree on `U ⊓ V`. If `f` and `g` agree on a family of points
`x j : T j ⟶ X` that lie in `U ⊓ V` and whose images together are dense in `U ⊓ V`, then `f` and
`g` agree on `U ⊓ V`. -/
theorem homOfLE_comp_eq_of_dense_iUnion_range_of_isSeparated {U V : X.Opens}
    {f : U.toScheme ⟶ Y} {g : V.toScheme ⟶ Y}
    (h : X.homOfLE (inf_le_left : U ⊓ V ≤ U) ≫ f ≫ s =
      X.homOfLE (inf_le_right : U ⊓ V ≤ V) ≫ g ≫ s)
    (hd : (↑(U ⊓ V) : Set X) ⊆ closure (⋃ j, Set.range (x j)))
    (hxU : ∀ j, Set.range (x j) ⊆ U) (hxV : ∀ j, Set.range (x j) ⊆ V)
    (hfg : ∀ j, IsOpenImmersion.lift U.ι (x j) (by simpa using hxU j) ≫ f =
      IsOpenImmersion.lift V.ι (x j) (by simpa using hxV j) ≫ g) :
    X.homOfLE (inf_le_left : U ⊓ V ≤ U) ≫ f = X.homOfLE (inf_le_right : U ⊓ V ≤ V) ≫ g := by
  have hxW (j : J) : Set.range (x j) ⊆ Set.range (U ⊓ V).ι := by
    simpa using Set.subset_inter (hxU j) (hxV j)
  refine ext_of_dense_iUnion_range_of_isSeparated s ?_
    (fun j ↦ IsOpenImmersion.lift (U ⊓ V).ι (x j) (hxW j)) ?_ fun j ↦ ?_
  · simpa only [Category.assoc] using h
  · exact (U ⊓ V).ι.dense_iUnion_range_lift hxW (by rwa [Scheme.Opens.range_ι])
  · have h1 : IsOpenImmersion.lift (U ⊓ V).ι (x j) (hxW j) ≫ X.homOfLE inf_le_left =
        IsOpenImmersion.lift U.ι (x j) (by simpa using hxU j) := by
      simp [← cancel_mono U.ι]
    have h2 : IsOpenImmersion.lift (U ⊓ V).ι (x j) (hxW j) ≫ X.homOfLE inf_le_right =
        IsOpenImmersion.lift V.ι (x j) (by simpa using hxV j) := by
      simp [← cancel_mono V.ι]
    rw [reassoc_of% h1, reassoc_of% h2, hfg]

/-- **Gluing morphisms that agree on a dense family of points.** Let `X` be reduced, `s : Y ⟶ Z`
separated, and `ψ a : U a ⟶ Y` morphisms over `Z` on the members of an open cover of `X`. If
there is a family of points `x j : T j ⟶ X` that lie in every `U a`, whose images together are
dense in `X`, and on which any two of the `ψ a` agree, then the `ψ a` are the restrictions of one
morphism `φ : X ⟶ Y` over `Z`. -/
theorem exists_hom_of_dense_iUnion_range_of_isSeparated {ι : Type*} (U : ι → X.Opens)
    (hU : ⨆ a, U a = ⊤) (ψ : ∀ a, (U a).toScheme ⟶ Y) (hψ : ∀ a, ψ a ≫ s = (U a).ι ≫ t)
    (hd : Dense (⋃ j, Set.range (x j))) (hxU : ∀ a j, Set.range (x j) ⊆ U a)
    (hψx : ∀ a b j, IsOpenImmersion.lift (U a).ι (x j) (by simpa using hxU a j) ≫ ψ a =
      IsOpenImmersion.lift (U b).ι (x j) (by simpa using hxU b j) ≫ ψ b) :
    ∃ φ : X ⟶ Y, (∀ a, (U a).ι ≫ φ = ψ a) ∧ φ ≫ s = t := by
  let 𝒰 := X.openCoverOfIsOpenCover U hU
  have compat (a b : ι) :
      pullback.fst (U a).ι (U b).ι ≫ ψ a = pullback.snd (U a).ι (U b).ι ≫ ψ b := by
    have hp := isPullback_opens_inf (U a) (U b)
    rw [← cancel_epi hp.isoPullback.hom, hp.isoPullback_hom_fst_assoc,
      hp.isoPullback_hom_snd_assoc]
    refine homOfLE_comp_eq_of_dense_iUnion_range_of_isSeparated s x ?_ (fun z _ ↦ hd z)
      (hxU a) (hxU b) (hψx a b)
    rw [hψ a, hψ b, Scheme.homOfLE_ι_assoc, Scheme.homOfLE_ι_assoc]
  refine ⟨𝒰.glueMorphisms ψ compat, 𝒰.ι_glueMorphisms ψ compat, 𝒰.hom_ext _ _ fun a ↦ ?_⟩
  rw [← Category.assoc, 𝒰.ι_glueMorphisms ψ compat a]
  exact hψ a

/-- **Extending a morphism from an open subscheme by its conjugates.** Let `X` be reduced, `Y`
separated, and `ψ : U ⟶ Y` a morphism on an open `U` of `X`. Let `g i` be endomorphisms of `X`
whose preimages `g i ⁻¹ U` of `U` cover `X`, and `g' i` endomorphisms of `Y`. Let `x j : P ⟶ X`
and `y j : P ⟶ Y` be points such that the `x j` are dense in `X`, each `x j` comes from a point of
`U` that `ψ` maps to `y j`, and each `g i` moves `x j` to some `x j'` with `y j'` moved back to
`y j` by `g' i`. Then `ψ` extends to `X`: there is `φ : X ⟶ Y` with `U.ι ≫ φ = ψ`. -/
theorem Scheme.Hom.exists_ι_comp_eq_of_iSup_preimage_eq_top [Y.IsSeparated] {ι : Type*}
    {U : X.Opens} (ψ : U.toScheme ⟶ Y) {g : ι → (X ⟶ X)} {g' : ι → (Y ⟶ Y)}
    (hU : ⨆ i, g i ⁻¹ᵁ U = ⊤)
    {P : Scheme.{u}} {x : J → (P ⟶ X)} {y : J → (P ⟶ Y)} (hd : Dense (⋃ j, Set.range (x j)))
    (hxy : ∀ j, ∃ p : P ⟶ U, p ≫ U.ι = x j ∧ p ≫ ψ = y j)
    (hg : ∀ i j, ∃ j', x j ≫ g i = x j' ∧ y j' ≫ g' i = y j) :
    ∃ φ : X ⟶ Y, U.ι ≫ φ = ψ := by
  -- each `x j` is moved by `g i` to some `x j'`, which lies in `U`, so `x j` lies in `g i ⁻¹ U`
  have hxU (i : ι) (j : J) : Set.range (x j) ⊆ g i ⁻¹ᵁ U := by
    obtain ⟨j', hj', -⟩ := hg i j
    obtain ⟨p, hp, -⟩ := hxy j'
    rintro _ ⟨q, rfl⟩
    rw [SetLike.mem_coe, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, hj', ← hp,
      Scheme.Hom.comp_apply]
    exact (p q).property
  -- the conjugate of `ψ` on `g i ⁻¹ U` maps each `x j` to `y j`
  let ψ' (i : ι) : (g i ⁻¹ᵁ U).toScheme ⟶ Y := (g i).resLE U _ le_rfl ≫ ψ ≫ g' i
  have key (i : ι) (j : J) :
      IsOpenImmersion.lift (g i ⁻¹ᵁ U).ι (x j) (by simpa using hxU i j) ≫ ψ' i = y j := by
    obtain ⟨j', hj', hy'⟩ := hg i j
    obtain ⟨p, hp, hpy⟩ := hxy j'
    have hlift : IsOpenImmersion.lift (g i ⁻¹ᵁ U).ι (x j) (by simpa using hxU i j) ≫
        (g i).resLE U _ le_rfl = p := by
      simp [← cancel_mono U.ι, hj', hp]
    rw [reassoc_of% hlift, reassoc_of% hpy, hy']
  obtain ⟨φ, hφ, -⟩ := exists_hom_of_dense_iUnion_range_of_isSeparated (terminal.from Y)
    (terminal.from X) x (fun i ↦ g i ⁻¹ᵁ U) hU ψ' (fun _ ↦ terminal.hom_ext _ _) hd hxU
    fun a b j ↦ (key a j).trans (key b j).symm
  refine ⟨φ, ?_⟩
  rcases isEmpty_or_nonempty X with _ | ⟨⟨q⟩⟩
  · have : IsEmpty U.toScheme := ⟨fun p ↦ isEmptyElim (U.ι p)⟩
    exact isInitialOfIsEmpty.hom_ext _ _
  -- a point of `X` lies in some `g i₀ ⁻¹ U`, through which `φ` maps each `x j` to `y j`
  obtain ⟨i₀, -⟩ := TopologicalSpace.Opens.mem_iSup.1 (hU.ge (Set.mem_univ q))
  have hφx (j : J) : x j ≫ φ = y j := by
    rw [← IsOpenImmersion.lift_fac (g i₀ ⁻¹ᵁ U).ι (x j) (by simpa using hxU i₀ j),
      Category.assoc, hφ i₀, key i₀ j]
  -- so `U.ι ≫ φ` and `ψ` agree on the points of `U` that give the `x j`, which are dense in `U`
  have hxU' (j : J) : Set.range (x j) ⊆ Set.range U.ι := by
    obtain ⟨p, hp, -⟩ := hxy j
    exact hp ▸ Scheme.Hom.range_comp_subset_range p U.ι
  refine ext_of_dense_iUnion_range_of_isSeparated (terminal.from Y) (terminal.hom_ext _ _)
    (fun j ↦ IsOpenImmersion.lift U.ι (x j) (hxU' j))
    (U.ι.dense_iUnion_range_lift hxU' fun z _ ↦ hd z)
    fun j ↦ ?_
  obtain ⟨p, hp, hpy⟩ := hxy j
  rw [IsOpenImmersion.lift_fac_assoc, hφx, ← hpy,
    ← IsOpenImmersion.lift_uniq U.ι (x j) (hxU' j) p hp]

/-- **Extending a morphism from an open subscheme by conjugates under composites.** Let `X`, `Y`,
`ψ : U ⟶ Y`, the `g i`, `g' i`, `x j` and `y j` be as in
`Scheme.Hom.exists_ι_comp_eq_of_iSup_preimage_eq_top`, except that the preimages of `U` under the
`g i` need not cover `X`: it suffices that every open of `X` that contains `U` and its own
preimages under the `g i` is all of `X`. Then `ψ` extends to `X`: there is `φ : X ⟶ Y` with
`U.ι ≫ φ = ψ`. -/
theorem Scheme.Hom.exists_ι_comp_eq_of_forall_preimage_le [Y.IsSeparated] {ι : Type*}
    {U : X.Opens} (ψ : U.toScheme ⟶ Y) {g : ι → (X ⟶ X)} {g' : ι → (Y ⟶ Y)}
    (hU : ∀ W : X.Opens, U ≤ W → (∀ i, g i ⁻¹ᵁ W ≤ W) → W = ⊤)
    {P : Scheme.{u}} {x : J → (P ⟶ X)} {y : J → (P ⟶ Y)} (hd : Dense (⋃ j, Set.range (x j)))
    (hxy : ∀ j, ∃ p : P ⟶ U, p ≫ U.ι = x j ∧ p ≫ ψ = y j)
    (hg : ∀ i j, ∃ j', x j ≫ g i = x j' ∧ y j' ≫ g' i = y j) :
    ∃ φ : X ⟶ Y, U.ι ≫ φ = ψ := by
  -- the composites of the `g i` along a word, and of the `g' i` in the reverse order: the
  -- preimages of `U` under the former cover `X`, and the latter move the `y j` back
  let G (w : List ι) : X ⟶ X := w.foldr (fun i f ↦ g i ≫ f) (𝟙 X)
  let G' (w : List ι) : Y ⟶ Y := w.foldr (fun i f ↦ f ≫ g' i) (𝟙 Y)
  refine ψ.exists_ι_comp_eq_of_iSup_preimage_eq_top (g := G) (g' := G')
    (hU _ (le_iSup_of_le [] (by simp [G])) fun i ↦ ?_) hd hxy fun w ↦ ?_
  · rw [Scheme.Hom.preimage_iSup]
    exact iSup_le fun w ↦ le_iSup_of_le (i :: w) (by simp [G])
  induction w with
  | nil => exact fun j ↦ ⟨j, Category.comp_id _, Category.comp_id _⟩
  | cons i w ih =>
    intro j
    obtain ⟨j₁, hj₁, hy₁⟩ := hg i j
    obtain ⟨j₂, hj₂, hy₂⟩ := ih j₁
    refine ⟨j₂, ?_, ?_⟩
    · simp only [G, List.foldr_cons] at hj₂ ⊢
      rw [reassoc_of% hj₁, hj₂]
    · simp only [G', List.foldr_cons] at hy₂ ⊢
      rw [reassoc_of% hy₂, hy₁]

end AlgebraicGeometry
