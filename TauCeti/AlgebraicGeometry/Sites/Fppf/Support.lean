/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Fppf.Cohomology
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Relative.Sections
public import TauCeti.CategoryTheory.Sites.SheafCohomology.ULift.Relative

import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.Sites.Zariski.Pair
import TauCeti.CategoryTheory.Sites.Sieves.Basic

/-!
# Fppf cohomology with supports

Let `S` be a scheme, `T` an `S`-scheme and `Z ⊆ T` a closed subset with open complement
`U = T ∖ Z`. For an abelian sheaf `F` on the big fppf site of `S`, this file defines the fppf
cohomology of `T` with supports in `Z`,

`Hⁿ_Z(T, F) = Extⁿ(ℤ_T / ℤ_U, F)`,

the relative cohomology `CategoryTheory.Sheaf.uliftRelativeH'` of the inclusion `U ⟶ T`, where
`ℤ_T` is the free abelian fppf sheaf on `T`. The groups fit into the long exact sequence of
supports

`⋯ ⟶ Hⁿ_Z(T, F) ⟶ Hⁿ_fppf(T, F) ⟶ Hⁿ_fppf(U, F) ⟶ Hⁿ⁺¹_Z(T, F) ⟶ ⋯`.

In degree zero `H⁰_Z(T, F)` is the group of sections of `F` over `T` whose restriction to `U`
vanishes. The groups are functorial in the coefficients and, for a morphism `f : T' ⟶ T` of
`S`-schemes and a closed `Z' ⊆ T'` containing `f⁻¹ Z`, contravariant in the pair, compatibly with
the long exact sequence. They vanish for `Z = ∅`, are the absolute groups `Hⁿ_fppf(T, F)` for
`Z = T`, satisfy excision for opens `V ⊇ Z`, and closed subsets `Z' ⊆ Z` give the long exact
sequence of the triple

`⋯ ⟶ Hⁿ_{Z'}(T, F) ⟶ Hⁿ_Z(T, F) ⟶ Hⁿ_{Z ∩ (T ∖ Z')}(T ∖ Z', F) ⟶ Hⁿ⁺¹_{Z'}(T, F) ⟶ ⋯`.

## Main declarations

* `AlgebraicGeometry.Scheme.overOpens T W`: an open subscheme `W` of the `S`-scheme `T`, as an
  `S`-scheme, with its inclusion `AlgebraicGeometry.Scheme.overOpensι T W`;
* `AlgebraicGeometry.Scheme.overComplMap`: the restriction `T' ∖ Z' ⟶ T ∖ Z` of a morphism
  `f : T' ⟶ T` with `f⁻¹ Z ⊆ Z'`;
* `AlgebraicGeometry.Scheme.existsUnique_map_eq_of_sup_eq_top`: sections of an abelian fppf sheaf
  glue along a cover of an `S`-scheme by two opens;
* `AlgebraicGeometry.Scheme.fppfCohomologyWithSupport F T Z n`: the group `Hⁿ_Z(T, F)`;
* `AlgebraicGeometry.Scheme.fppfCohomologyWithSupport.zeroEquiv`: `H⁰_Z(T, F)` is the kernel of
  `F(T) ⟶ F(T ∖ Z)`;
* `fppfCohomologyWithSupport.toFppfCohomology` and `fppfCohomologyWithSupport.δ`: the maps of the
  long exact sequence of supports, whose exactness is
  `fppfCohomologyWithSupport.exact_toFppfCohomology_restrict`,
  `fppfCohomologyWithSupport.exact_restrict_δ` and
  `fppfCohomologyWithSupport.exact_δ_toFppfCohomology`;
* `fppfCohomologyWithSupport.map`: the map induced by a morphism of coefficient sheaves;
* `fppfCohomologyWithSupport.restrict`: the map `Hⁿ_Z(T, F) ⟶ Hⁿ_{Z'}(T', F)` along a morphism
  `f : T' ⟶ T` with `f⁻¹ Z ⊆ Z'`, compatible with the long exact sequences of supports;
* `fppfCohomologyWithSupport.subsingleton_bot` and `fppfCohomologyWithSupport.topAddEquiv`: the
  empty and the whole support;
* `fppfCohomologyWithSupport.excisionAddEquiv`: excision `Hⁿ_Z(T, F) ≃ Hⁿ_{Z ∩ V}(V, F)` for an
  open `V ⊇ Z`;
* `fppfCohomologyWithSupport.tripleδ`: the connecting map of the long exact sequence of a triple
  `Z' ⊆ Z ⊆ T`, whose exactness is `fppfCohomologyWithSupport.exact_restrict_restrict`,
  `fppfCohomologyWithSupport.exact_restrict_tripleδ` and
  `fppfCohomologyWithSupport.exact_tripleδ_restrict`.

## References

* A. Grothendieck, *Local cohomology*, Lecture Notes in Mathematics 41, §1.
* [Stacks Project, Tag 0G6Y](https://stacks.math.columbia.edu/tag/0G6Y)
-/

public section

universe u

open CategoryTheory Limits Opposite Abelian TopologicalSpace TauCeti TauCeti.CategoryTheory

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}}

/-- An open subscheme `W` of an `S`-scheme `T`, as an `S`-scheme through `W ⟶ T ⟶ S`. -/
abbrev overOpens (T : Over S) (W : T.left.Opens) : Over S :=
  Over.mk (W.ι ≫ T.hom)

/-- The inclusion of an open subscheme of an `S`-scheme, as a morphism of `S`-schemes. -/
abbrev overOpensι (T : Over S) (W : T.left.Opens) : overOpens T W ⟶ T :=
  Over.homMk W.ι

/-- If a morphism of schemes `f` maps the complement of a closed subset `Z'` of its source into the
complement of a closed subset `Z` of its target, that is if `f⁻¹ Z ⊆ Z'`, then the complement of
`Z'` lies in the preimage of the complement of `Z`. -/
lemma compl_le_preimage_compl {X Y : Scheme.{u}} (f : X ⟶ Y) {Z' : Closeds X} {Z : Closeds Y}
    (h : f ⁻¹' Z ⊆ Z') : Z'.compl ≤ f ⁻¹ᵁ Z.compl := by
  intro x hx hfx
  exact hx (h hfx)

section complMap

variable {T' T : Over S} (f : T' ⟶ T) {Z' : Closeds T'.left} {Z : Closeds T.left}
  (h : f.left ⁻¹' Z ⊆ Z')

/-- For a morphism `f : T' ⟶ T` of `S`-schemes and closed subsets `Z ⊆ T` and `Z' ⊆ T'` with
`f⁻¹ Z ⊆ Z'`, the restriction `T' ∖ Z' ⟶ T ∖ Z` of `f`. -/
noncomputable def overComplMap : overOpens T' Z'.compl ⟶ overOpens T Z.compl :=
  Over.homMk (f.left.resLE Z.compl Z'.compl (compl_le_preimage_compl f.left h)) (by
    dsimp only [overOpens, Over.mk_hom]
    rw [Hom.resLE_comp_ι_assoc, Over.w])

@[reassoc (attr := simp)]
lemma overComplMap_comp_overOpensι :
    overComplMap f h ≫ overOpensι T Z.compl = overOpensι T' Z'.compl ≫ f := by
  ext1
  simp only [Over.comp_left, overComplMap, overOpensι, Over.homMk_left]
  rw [Hom.resLE_comp_ι]

@[simp]
lemma overComplMap_id (h : Over.Hom.left (𝟙 T) ⁻¹' Z ⊆ Z) : overComplMap (𝟙 T) h = 𝟙 _ := by
  rw [← cancel_mono (overOpensι T Z.compl), overComplMap_comp_overOpensι, Category.id_comp,
    Category.comp_id]

lemma overComplMap_comp {T'' : Over S} (g : T'' ⟶ T') {Z'' : Closeds T''.left}
    (h' : g.left ⁻¹' Z' ⊆ Z'') :
    overComplMap g h' ≫ overComplMap f h =
      overComplMap (g ≫ f) (by intro x hx; exact h' (h (by simpa using hx))) := by
  rw [← cancel_mono (overOpensι T Z.compl), Category.assoc, overComplMap_comp_overOpensι,
    overComplMap_comp_overOpensι_assoc, overComplMap_comp_overOpensι]

end complMap

/-- The inclusion of an open `V` of an `S`-scheme `T` pulls a closed subset `Z ⊆ T` back to its
trace `Z ∩ V` on `V`, the closed subset `Z.preimage V.ι.continuous` of `V`. -/
lemma preimage_overOpensι_subset {T : Over S} (Z : Closeds T.left) (V : T.left.Opens) :
    (overOpensι T V).left ⁻¹' Z ⊆ (Z.preimage V.ι.continuous : Set V) := by
  simp

/-- For closed subsets `Z' ⊆ Z` of an `S`-scheme `T`, the identity of `T` pulls `Z'` back into `Z`.
-/
lemma preimage_id_subset {T : Over S} {Z' Z : Closeds T.left} (hZ : (Z' : Set T.left) ⊆ Z) :
    Over.Hom.left (𝟙 T) ⁻¹' Z' ⊆ Z := by
  intro x hx
  exact hZ (by simpa using hx)

section Gluing

variable {T : Over S}

/-- **Gluing along two opens.** Let `W₁` and `W₂` be opens covering an `S`-scheme `T`. Sections of
an abelian sheaf on the big fppf site over `W₁` and over `W₂` that agree on every `S`-scheme mapping
compatibly to both are the restrictions of a unique section over `T`. -/
theorem existsUnique_map_eq_of_sup_eq_top (G : Sheaf (fppfTopology.over S) AddCommGrpCat.{u + 1})
    {W₁ W₂ : T.left.Opens} (hW : W₁ ⊔ W₂ = ⊤) (s₁ : G.obj.obj (op (overOpens T W₁)))
    (s₂ : G.obj.obj (op (overOpens T W₂)))
    (h : ∀ ⦃Y : Over S⦄ (g₁ : Y ⟶ overOpens T W₁) (g₂ : Y ⟶ overOpens T W₂),
      g₁ ≫ overOpensι T W₁ = g₂ ≫ overOpensι T W₂ → G.obj.map g₁.op s₁ = G.obj.map g₂.op s₂) :
    ∃! t : G.obj.obj (op T),
      G.obj.map (overOpensι T W₁).op t = s₁ ∧ G.obj.map (overOpensι T W₂).op t = s₂ := by
  have hcov : Sieve.ofTwoArrows (overOpensι T W₁) (overOpensι T W₂) ∈ fppfTopology.over S T := by
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    refine GrothendieckTopology.superset_covering _ (Sieve.ofArrows_le_iff.mpr fun k ↦ ?_)
      (zariskiTopology_le_fppfTopology _ (ofTwoArrows_mem_zariskiTopology hW))
    cases k
    · exact Sieve.ofArrows_mk _ _ WalkingPair.left
    · exact Sieve.ofArrows_mk _ _ WalkingPair.right
  have hG := (isSheaf_iff_isSheaf_of_type _ _).1
    ((Presheaf.isSheaf_iff_isSheaf_forget _ G.obj
      (CategoryTheory.forget AddCommGrpCat.{u + 1})).1 G.property)
  have hsheaf := (Presieve.isSheafFor_arrows_iff _ _).1 ((Presieve.isSheafFor_iff_generate
    (Presieve.ofArrows (pairFunction (overOpens T W₁) (overOpens T W₂))
      fun k ↦ WalkingPair.casesOn k (overOpensι T W₁) (overOpensι T W₂))).2 (hG _ hcov))
  obtain ⟨t, ht, huniq⟩ := hsheaf (fun k ↦ WalkingPair.casesOn k s₁ s₂) (by
    rintro (_ | _) (_ | _) Y g₁ g₂ hg
    · exact congrArg (fun g ↦ G.obj.map (Quiver.Hom.op g) s₁)
        ((cancel_mono (overOpensι T W₁)).1 hg)
    · exact h g₁ g₂ hg
    · exact (h g₂ g₁ hg.symm).symm
    · exact congrArg (fun g ↦ G.obj.map (Quiver.Hom.op g) s₂)
        ((cancel_mono (overOpensι T W₂)).1 hg))
  exact ⟨t, ⟨ht .left, ht .right⟩, fun t' ht' ↦ huniq t' (by rintro (_ | _); exacts [ht'.1, ht'.2])⟩

end Gluing

/-- **Fppf cohomology with supports** `Hⁿ_Z(T, F)` of an `S`-scheme `T` with supports in a closed
subset `Z` and coefficients in an abelian sheaf `F` on the big fppf site of `S`: the relative
cohomology `Extⁿ(ℤ_T / ℤ_{T ∖ Z}, F)` of the inclusion of the complement of `Z`. -/
abbrev fppfCohomologyWithSupport (F : Sheaf (fppfTopology.over S) AddCommGrpCat.{u + 1})
    (T : Over S) (Z : Closeds T.left) (n : ℕ) : Type (u + 1) :=
  F.uliftRelativeH'.{u + 1, u + 1} (overOpensι T Z.compl) n

namespace fppfCohomologyWithSupport

noncomputable section

variable (F : Sheaf (fppfTopology.over S) AddCommGrpCat.{u + 1}) (T : Over S)
  (Z : Closeds T.left)

/-! ### Degree zero -/

/-- **Degree-zero cohomology with supports** is the group of sections over `T` whose restriction
to the complement of `Z` vanishes: `H⁰_Z(T, F) = ker(F(T) ⟶ F(T ∖ Z))`. -/
def zeroEquiv :
    fppfCohomologyWithSupport F T Z 0 ≃+ (F.obj.map (overOpensι T Z.compl).op).hom.ker :=
  (uliftFreeYonedaSheafSections.{u + 1} (fppfTopology.over S)).relativeExtZeroEquiv F _

/-! ### The long exact sequence of supports -/

/-- The map `Hⁿ_Z(T, F) ⟶ Hⁿ_fppf(T, F)` of the long exact sequence of supports, forgetting the
supports. -/
def toFppfCohomology (n : ℕ) : fppfCohomologyWithSupport F T Z n →+ fppfCohomology F T n :=
  RelativeExt.toExt _ F (overOpensι T Z.compl) n

variable {F T Z} in
lemma toFppfCohomology_apply {n : ℕ} (x : fppfCohomologyWithSupport F T Z n) :
    toFppfCohomology F T Z n x =
      (Ext.mk₀ (cokernel.π ((uliftFreeYonedaSheafFunctor.{u + 1} (fppfTopology.over S)).map
        (overOpensι T Z.compl)))).comp x (zero_add n) :=
  RelativeExt.toExt_apply _ _ _ x

/-- Under the identifications of degree-zero cohomology with sections, forgetting the supports is
the inclusion of the sections vanishing off `Z`. -/
@[simp]
lemma fppfCohomology_zeroEquiv_toFppfCohomology (x : fppfCohomologyWithSupport F T Z 0) :
    fppfCohomology.zeroEquiv F T (toFppfCohomology F T Z 0 x) = zeroEquiv F T Z x := by
  rw [fppfCohomology.zeroEquiv_apply, extZeroUliftFreeYonedaSheafEquiv_apply,
    ← uliftFreeYonedaSheafSections_equiv]
  exact (uliftFreeYonedaSheafSections.{u + 1} (fppfTopology.over S)).equiv_addEquiv₀_toExt F _ x

/-- Forgetting the supports is injective in degree zero. -/
theorem toFppfCohomology_zero_injective : Function.Injective (toFppfCohomology F T Z 0) := by
  intro x y h
  apply (zeroEquiv F T Z).injective
  apply Subtype.ext
  rw [← fppfCohomology_zeroEquiv_toFppfCohomology, ← fppfCohomology_zeroEquiv_toFppfCohomology, h]

variable {F} in
/-- Restriction in fppf cohomology is precomposition with the map of free sheaves, the form in
which the long exact sequences of `TauCeti.RelativeExt` are stated. -/
private lemma restrict_eq_precomp {T T' : Over S} (f : T ⟶ T') (n : ℕ) :
    fppfCohomology.restrict F f n =
      (Ext.mk₀ ((uliftFreeYonedaSheafFunctor.{u + 1} (fppfTopology.over S)).map f)).precomp F
        (zero_add n) := by
  ext x
  exact fppfCohomology.restrict_apply f x

/-- The connecting map `Hⁿ_fppf(T ∖ Z, F) ⟶ Hⁿ⁺¹_Z(T, F)` of the long exact sequence of supports. -/
def δ {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁) :
    fppfCohomology F (overOpens T Z.compl) n₀ →+ fppfCohomologyWithSupport F T Z n₁ :=
  RelativeExt.δ _ F (overOpensι T Z.compl) h

/-- The long exact sequence of supports is exact at `Hⁿ_fppf(T, F)`. -/
theorem exact_toFppfCohomology_restrict (n : ℕ) :
    Function.Exact (toFppfCohomology F T Z n)
      (fppfCohomology.restrict F (overOpensι T Z.compl) n) := by
  rw [toFppfCohomology, restrict_eq_precomp]
  exact RelativeExt.exact_toExt_precomp _ F _ n

/-- The long exact sequence of supports is exact at `Hⁿ_fppf(T ∖ Z, F)`. -/
theorem exact_restrict_δ {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁) :
    Function.Exact (fppfCohomology.restrict F (overOpensι T Z.compl) n₀) (δ F T Z h) := by
  rw [δ, restrict_eq_precomp]
  exact RelativeExt.exact_precomp_δ _ F _ h

/-- The long exact sequence of supports is exact at `Hⁿ⁺¹_Z(T, F)`. -/
theorem exact_δ_toFppfCohomology {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁) :
    Function.Exact (δ F T Z h) (toFppfCohomology F T Z n₁) :=
  RelativeExt.exact_δ_toExt _ F _ h

/-! ### Change of coefficients -/

variable {F} {G : Sheaf (fppfTopology.over S) AddCommGrpCat.{u + 1}}

/-- The map `Hⁿ_Z(T, F) ⟶ Hⁿ_Z(T, G)` induced by a morphism `φ : F ⟶ G` of coefficient sheaves. -/
def map (φ : F ⟶ G) (n : ℕ) :
    fppfCohomologyWithSupport F T Z n →+ fppfCohomologyWithSupport G T Z n :=
  (Ext.mk₀ φ).postcomp _ (add_zero n)

variable {T Z}

lemma map_apply (φ : F ⟶ G) {n : ℕ} (x : fppfCohomologyWithSupport F T Z n) :
    map T Z φ n x = x.comp (Ext.mk₀ φ) (add_zero n) :=
  (rfl)

@[simp]
lemma map_id {n : ℕ} (x : fppfCohomologyWithSupport F T Z n) : map T Z (𝟙 F) n x = x := by
  rw [map_apply, Ext.comp_mk₀_id]

@[simp]
lemma map_comp {H : Sheaf (fppfTopology.over S) AddCommGrpCat.{u + 1}} (φ : F ⟶ G) (ψ : G ⟶ H)
    {n : ℕ} (x : fppfCohomologyWithSupport F T Z n) :
    map T Z (φ ≫ ψ) n x = map T Z ψ n (map T Z φ n x) := by
  simp [map_apply]

/-- Under `H⁰_Z(T, F) = ker(F(T) ⟶ F(T ∖ Z))`, the map induced by `φ : F ⟶ G` is `φ` on sections
over `T`. -/
@[simp]
lemma coe_zeroEquiv_map (φ : F ⟶ G) (x : fppfCohomologyWithSupport F T Z 0) :
    (zeroEquiv G T Z (map T Z φ 0 x) : G.obj.obj (op T)) =
      φ.hom.app (op T) (zeroEquiv F T Z x) :=
  (uliftFreeYonedaSheafSections.{u + 1}
    (fppfTopology.over S)).coe_relativeExtZeroEquiv_naturality_right _ φ x

/-- Forgetting the supports commutes with change of coefficients. -/
lemma toFppfCohomology_map (φ : F ⟶ G) {n : ℕ} (x : fppfCohomologyWithSupport F T Z n) :
    toFppfCohomology G T Z n (map T Z φ n x) =
      fppfCohomology.map φ T n (toFppfCohomology F T Z n x) := by
  rw [map_apply, fppfCohomology.map_apply, toFppfCohomology, toFppfCohomology,
    RelativeExt.toExt_comp]

/-- The connecting maps of the long exact sequence of supports commute with change of
coefficients. -/
lemma map_δ (φ : F ⟶ G) {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁)
    (x : fppfCohomology F (overOpens T Z.compl) n₀) :
    map T Z φ n₁ (δ F T Z h x) = δ G T Z h (fppfCohomology.map φ _ n₀ x) := by
  rw [map_apply, fppfCohomology.map_apply, δ, δ,
    RelativeExt.δ_comp _ _ _ _ _ _ (add_zero n₀) (add_zero n₁)]

/-! ### Restriction along morphisms of pairs -/

variable (F) {T' : Over S} (f : T' ⟶ T) {Z' : Closeds T'.left} (h : f.left ⁻¹' Z ⊆ Z')

/-- The restriction map `Hⁿ_Z(T, F) ⟶ Hⁿ_{Z'}(T', F)` along a morphism `f : T' ⟶ T` of
`S`-schemes with `f⁻¹ Z ⊆ Z'`. -/
def restrict (n : ℕ) : fppfCohomologyWithSupport F T Z n →+ fppfCohomologyWithSupport F T' Z' n :=
  RelativeExt.map _ F (overOpensι T Z.compl) (overOpensι T' Z'.compl) (overComplMap f h) f
    (overComplMap_comp_overOpensι f h).symm n

variable {F}

/-- Under `H⁰_Z(T, F) = ker(F(T) ⟶ F(T ∖ Z))`, restriction of classes is restriction of sections
along `f`. -/
@[simp]
lemma coe_zeroEquiv_restrict (x : fppfCohomologyWithSupport F T Z 0) :
    (zeroEquiv F T' Z' (restrict F f h 0 x) : F.obj.obj (op T')) =
      F.obj.map f.op (zeroEquiv F T Z x) :=
  (uliftFreeYonedaSheafSections.{u + 1} (fppfTopology.over S)).coe_relativeExtZeroEquiv_map _ _ _ _
    _ _ x

/-- Forgetting the supports commutes with restriction. -/
lemma toFppfCohomology_restrict {n : ℕ} (x : fppfCohomologyWithSupport F T Z n) :
    toFppfCohomology F T' Z' n (restrict F f h n x) =
      fppfCohomology.restrict F f n (toFppfCohomology F T Z n x) := by
  rw [restrict, toFppfCohomology, toFppfCohomology, RelativeExt.toExt_map,
    fppfCohomology.restrict_apply]

/-- The connecting maps of the long exact sequences of supports commute with restriction. -/
lemma restrict_δ {n₀ n₁ : ℕ} (hn : 1 + n₀ = n₁) (x : fppfCohomology F (overOpens T Z.compl) n₀) :
    restrict F f h n₁ (δ F T Z hn x) =
      δ F T' Z' hn (fppfCohomology.restrict F (overComplMap f h) n₀ x) := by
  rw [restrict, δ, δ, RelativeExt.map_δ, fppfCohomology.restrict_apply]

/-- Restriction commutes with change of coefficients. -/
lemma restrict_map (φ : F ⟶ G) {n : ℕ} (x : fppfCohomologyWithSupport F T Z n) :
    restrict G f h n (map T Z φ n x) = map T' Z' φ n (restrict F f h n x) := by
  rw [restrict, restrict, map_apply, map_apply, RelativeExt.map_comp]

@[simp]
lemma restrict_id (h : Over.Hom.left (𝟙 T) ⁻¹' Z ⊆ Z) {n : ℕ}
    (x : fppfCohomologyWithSupport F T Z n) :
    restrict F (𝟙 T) h n x = x := by
  rw [restrict]
  simp only [overComplMap_id]
  exact RelativeExt.map_id _ F _ x

lemma restrict_restrict {T'' : Over S} (g : T'' ⟶ T') {Z'' : Closeds T''.left}
    (h' : g.left ⁻¹' Z' ⊆ Z'') {n : ℕ} (x : fppfCohomologyWithSupport F T Z n) :
    restrict F g h' n (restrict F f h n x) =
      restrict F (g ≫ f) (by intro x hx; exact h' (h (by simpa using hx))) n x := by
  simp only [restrict, RelativeExt.map_map, overComplMap_comp]

/-! ### The empty and the whole support -/

variable (F T) in
/-- With empty support the cohomology vanishes, since the complement of `∅` is all of `T`. -/
instance subsingleton_bot (n : ℕ) : Subsingleton (fppfCohomologyWithSupport F T ⊥ n) := by
  have hι : IsIso (overOpensι T (⊥ : Closeds T.left).compl) := by
    have : IsIso (Scheme.Opens.ι (⊥ : Closeds T.left).compl) := by
      rw [show (⊥ : Closeds T.left).compl = ⊤ by ext; simp, ← Scheme.topIso_hom]
      infer_instance
    have : IsIso ((Over.forget S).map (overOpensι T (⊥ : Closeds T.left).compl)) := by
      exact this
    exact isIso_of_reflects_iso _ (Over.forget S)
  exact RelativeExt.subsingleton_of_epi _ F _ n

variable (F T) in
/-- The free sheaf on the complement of the whole support vanishes, since the empty family covers
the empty scheme. -/
private lemma isZero_uliftFreeYonedaSheaf_compl_top :
    IsZero ((uliftFreeYonedaSheafFunctor.{u + 1} (fppfTopology.over S)).obj
      (overOpens T (⊤ : Closeds T.left).compl)) := by
  have : IsEmpty (overOpens T (⊤ : Closeds T.left).compl).left :=
    ⟨fun x ↦ x.property (by simp)⟩
  refine isZero_uliftFreeYonedaSheaf_of_bot_mem _ ?_
  rw [GrothendieckTopology.mem_over_iff, map_bot]
  exact bot_mem_grothendieckTopology _

variable (F T) in
/-- With support all of `T`, cohomology with supports is fppf cohomology, through forgetting the
supports. -/
def topAddEquiv (n : ℕ) : fppfCohomologyWithSupport F T ⊤ n ≃+ fppfCohomology F T n :=
  RelativeExt.toExtAddEquiv _ F (overOpensι T (⊤ : Closeds T.left).compl)
    (isZero_uliftFreeYonedaSheaf_compl_top T) n

@[simp]
lemma topAddEquiv_apply {n : ℕ} (x : fppfCohomologyWithSupport F T ⊤ n) :
    topAddEquiv F T n x = toFppfCohomology F T ⊤ n x :=
  RelativeExt.toExtAddEquiv_apply _ _ _ _ x

/-! ### Excision -/

section Excision

variable (V : T.left.Opens)

/-- A morphism to an open `V ⊆ T` whose composite with `V ⟶ T` factors through `T ∖ Z` factors
through `V ∖ Z`. -/
private lemma exists_comp_overOpensι_eq {Y : Over S} (g₁ : Y ⟶ overOpens T Z.compl)
    (g₂ : Y ⟶ overOpens T V) (hg : g₁ ≫ overOpensι T Z.compl = g₂ ≫ overOpensι T V) :
    ∃ c : Y ⟶ overOpens (overOpens T V) (Z.preimage V.ι.continuous).compl,
      c ≫ overOpensι _ _ = g₂ := by
  have hg' : g₁.left ≫ Scheme.Opens.ι Z.compl = g₂.left ≫ V.ι := by
    simpa using congrArg CommaMorphism.left hg
  have hr : Set.range g₂.left ⊆ Set.range (Scheme.Opens.ι (Z.preimage V.ι.continuous).compl) := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩ hy
    have e : V.ι (g₂.left y) ∉ Z := by
      rw [← Scheme.Hom.comp_apply, ← hg', Scheme.Hom.comp_apply]
      exact (g₁.left y).property
    exact e (by simpa using hy)
  refine ⟨Over.homMk (IsOpenImmersion.lift _ g₂.left hr) ?_, ?_⟩
  · dsimp only [overOpens, Over.mk_hom]
    rw [IsOpenImmersion.lift_fac_assoc]
    exact Over.w g₂
  · ext1
    simp

variable (F) in
/-- **Excision** for an open `V ⊆ T` containing `Z`: restriction `Hⁿ_Z(T, F) ⟶ Hⁿ_{Z ∩ V}(V, F)` is
bijective. -/
theorem restrict_overOpensι_bijective (hV : (Z : Set T.left) ⊆ V) (n : ℕ) :
    Function.Bijective (restrict F (overOpensι T V) (Z := Z) (Z' := Z.preimage V.ι.continuous)
      (preimage_overOpensι_subset Z V) n) := by
  have : IsIso (relativeCokernelMap (uliftFreeYonedaSheafFunctor.{u + 1} (fppfTopology.over S))
      (overOpensι (overOpens T V) (Z.preimage V.ι.continuous).compl) (overOpensι T Z.compl)
      (overComplMap (overOpensι T V) (preimage_overOpensι_subset Z V)) (overOpensι T V)
      (overComplMap_comp_overOpensι (overOpensι T V) (preimage_overOpensι_subset Z V)).symm) := by
    refine ((uliftFreeYonedaSheafSections.{u + 1}
      (fppfTopology.over S)).isIso_relativeCokernelMap_iff _ _ _ _ _).2 fun G s hs ↦ ?_
    have hW : Z.compl ⊔ V = ⊤ := by
      refine eq_top_iff.2 fun x _ ↦ Opens.mem_sup.2 ?_
      by_cases hx : x ∈ Z
      · exact Or.inr (hV hx)
      · exact Or.inl hx
    obtain ⟨t, ht, huniq⟩ := existsUnique_map_eq_of_sup_eq_top G hW 0 s fun Y g₁ g₂ hg ↦ by
      obtain ⟨c, rfl⟩ := exists_comp_overOpensι_eq V g₁ g₂ hg
      rw [map_zero, op_comp, Functor.map_comp, ConcreteCategory.comp_apply,
        (AddMonoidHom.mem_ker).1 hs, map_zero]
    exact ⟨t, ⟨(AddMonoidHom.mem_ker).2 ht.1, ht.2⟩,
      fun t' ht' ↦ huniq t' ⟨(AddMonoidHom.mem_ker).1 ht'.1, ht'.2⟩⟩
  have hbij := (RelativeExt.mapAddEquiv (uliftFreeYonedaSheafFunctor.{u + 1} (fppfTopology.over S))
    F _ _ _ _
    (overComplMap_comp_overOpensι (overOpensι T V) (Z := Z) (Z' := Z.preimage V.ι.continuous)
      (preimage_overOpensι_subset Z V)).symm n).bijective
  rwa [show ⇑(RelativeExt.mapAddEquiv (uliftFreeYonedaSheafFunctor.{u + 1} (fppfTopology.over S))
    F _ _ _ _
    (overComplMap_comp_overOpensι (overOpensι T V) (Z := Z) (Z' := Z.preimage V.ι.continuous)
      (preimage_overOpensι_subset Z V)).symm n) =
      ⇑(restrict F (overOpensι T V) (Z := Z) (Z' := Z.preimage V.ι.continuous)
      (preimage_overOpensι_subset Z V) n) from
    funext fun x ↦ RelativeExt.mapAddEquiv_apply _ _ _ _ _ _ _ x] at hbij

variable (F) in
/-- **Excision** for an open `V ⊆ T` containing `Z`: `Hⁿ_Z(T, F) ≃ Hⁿ_{Z ∩ V}(V, F)` through
restriction. -/
noncomputable def excisionAddEquiv (hV : (Z : Set T.left) ⊆ V) (n : ℕ) :
    fppfCohomologyWithSupport F T Z n ≃+
      fppfCohomologyWithSupport F (overOpens T V) (Z.preimage V.ι.continuous) n :=
  AddEquiv.ofBijective _ (restrict_overOpensι_bijective F V hV n)

@[simp]
lemma excisionAddEquiv_apply (hV : (Z : Set T.left) ⊆ V) {n : ℕ}
    (x : fppfCohomologyWithSupport F T Z n) :
    excisionAddEquiv F V hV n x =
      restrict F (overOpensι T V) (Z := Z) (Z' := Z.preimage V.ι.continuous)
      (preimage_overOpensι_subset Z V) n x :=
  (rfl)

end Excision

/-! ### The long exact sequence of a triple -/

section Triple

variable {Z' : Closeds T.left} (hZ : (Z' : Set T.left) ⊆ Z)

include hZ in
/-- For closed `Z' ⊆ Z ⊆ T`, the complement of the trace of `Z` on `T ∖ Z'` is `T ∖ Z`: the
restriction `(T ∖ Z') ∖ Z ⟶ T ∖ Z` of the inclusion of `T ∖ Z'` is an isomorphism. -/
private lemma isIso_overComplMap_overOpensι :
    IsIso (overComplMap (overOpensι T Z'.compl) (preimage_overOpensι_subset Z Z'.compl)) := by
  let e := overComplMap (overOpensι T Z'.compl) (preimage_overOpensι_subset Z Z'.compl)
  have he : e.left ≫ Scheme.Opens.ι Z.compl =
      Scheme.Opens.ι (Z.preimage (Scheme.Opens.ι Z'.compl).continuous).compl ≫
        Scheme.Opens.ι Z'.compl := by
    have := congrArg CommaMorphism.left
      (overComplMap_comp_overOpensι (overOpensι T Z'.compl) (preimage_overOpensι_subset Z Z'.compl))
    simpa only [Over.comp_left, overOpensι, Over.homMk_left] using this
  have hr : Set.range (Scheme.Opens.ι Z.compl) ⊆ Set.range
      (Scheme.Opens.ι (Z.preimage (Scheme.Opens.ι Z'.compl).continuous).compl ≫
        Scheme.Opens.ι Z'.compl) := by
    rw [Scheme.Opens.range_ι]
    intro x hx
    have hx' : x ∉ Z := hx
    exact ⟨⟨⟨x, fun h ↦ hx' (hZ h)⟩, hx'⟩, rfl⟩
  let g := IsOpenImmersion.lift _ _ hr
  have hg : g ≫ e.left = 𝟙 _ := by
    rw [← cancel_mono (Scheme.Opens.ι Z.compl), Category.assoc, he, IsOpenImmersion.lift_fac,
      Category.id_comp]
  have hg' : e.left ≫ g = 𝟙 _ := by
    rw [← cancel_mono (Scheme.Opens.ι (Z.preimage (Scheme.Opens.ι Z'.compl).continuous).compl ≫
      Scheme.Opens.ι Z'.compl), Category.assoc, IsOpenImmersion.lift_fac, he, Category.id_comp]
  have : IsIso ((Over.forget S).map e) := ⟨g, hg', hg⟩
  exact isIso_of_reflects_iso e (Over.forget S)

variable (F) in
/-- The connecting map `Hⁿ_{Z ∩ (T ∖ Z')}(T ∖ Z', F) ⟶ Hⁿ⁺¹_{Z'}(T, F)` of the long exact sequence
of the triple `Z' ⊆ Z ⊆ T`. -/
def tripleδ {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁) :
    fppfCohomologyWithSupport F (overOpens T Z'.compl)
        (Z.preimage (Scheme.Opens.ι Z'.compl).continuous) n₀ →+
      fppfCohomologyWithSupport F T Z' n₁ :=
  RelativeExt.tripleδ _ F _ (overOpensι T Z'.compl) h

/-- The connecting map of the triple `Z' ⊆ Z ⊆ T` is the connecting map of the pair `(T, Z')` on the
class with supports forgotten. -/
lemma tripleδ_eq_δ_toFppfCohomology {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁)
    (x : fppfCohomologyWithSupport F (overOpens T Z'.compl)
      (Z.preimage (Scheme.Opens.ι Z'.compl).continuous) n₀) :
    tripleδ F h x = δ F T Z' h (toFppfCohomology F _ _ n₀ x) :=
  RelativeExt.tripleδ_eq_δ_toExt _ _ _ _ _ x

include hZ in
/-- The two restriction maps of the triple `Z' ⊆ Z ⊆ T` are the maps of `TauCeti.RelativeExt` for
the factorisation `(T ∖ Z') ∖ Z ⟶ T ∖ Z' ⟶ T`, after the identification of `(T ∖ Z') ∖ Z` with
`T ∖ Z`. -/
private lemma restrict_triple (n : ℕ) :
    ∃ φ : fppfCohomologyWithSupport F T Z n ≃+
        RelativeExt (uliftFreeYonedaSheafFunctor.{u + 1} (fppfTopology.over S))
          (overOpensι (overOpens T Z'.compl) (Z.preimage (Scheme.Opens.ι Z'.compl).continuous).compl
            ≫ overOpensι T Z'.compl) F n,
      (∀ x, φ (restrict F (𝟙 T) (Z := Z') (Z' := Z) (preimage_id_subset hZ) n x) =
        RelativeExt.map _ F (overOpensι T Z'.compl) _
          (overOpensι (overOpens T Z'.compl)
            (Z.preimage (Scheme.Opens.ι Z'.compl).continuous).compl)
          (𝟙 T) (by simp) n x) ∧
      ∀ x, RelativeExt.map _ F _
          (overOpensι (overOpens T Z'.compl)
            (Z.preimage (Scheme.Opens.ι Z'.compl).continuous).compl)
          (𝟙 _) (overOpensι T Z'.compl) (by simp) n (φ x) =
        restrict F (overOpensι T Z'.compl) (preimage_overOpensι_subset Z Z'.compl) n x := by
  have := isIso_overComplMap_overOpensι hZ
  refine ⟨RelativeExt.mapAddEquiv _ F (overOpensι T Z.compl) _
    (overComplMap (overOpensι T Z'.compl) (preimage_overOpensι_subset Z Z'.compl)) (𝟙 T)
    (by simp) n, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hea : overComplMap (overOpensι T Z'.compl) (preimage_overOpensι_subset Z Z'.compl) ≫
        overComplMap (𝟙 T) (Z := Z') (Z' := Z) (preimage_id_subset hZ) =
        overOpensι (overOpens T Z'.compl)
          (Z.preimage (Scheme.Opens.ι Z'.compl).continuous).compl := by
      rw [← cancel_mono (overOpensι T Z'.compl), Category.assoc, overComplMap_comp_overOpensι,
        overComplMap_comp_overOpensι_assoc, Category.comp_id]
    rw [RelativeExt.mapAddEquiv_apply, restrict, RelativeExt.map_map]
    simp only [hea, Category.comp_id]
  · rw [RelativeExt.mapAddEquiv_apply, restrict, RelativeExt.map_map]
    simp only [Category.id_comp, Category.comp_id]

include hZ

/-- The long exact sequence of the triple `Z' ⊆ Z ⊆ T` is exact at `Hⁿ_Z(T, F)`. -/
theorem exact_restrict_restrict (n : ℕ) :
    Function.Exact (restrict F (𝟙 T) (Z := Z') (Z' := Z) (preimage_id_subset hZ) n)
      (restrict F (overOpensι T Z'.compl) (preimage_overOpensι_subset Z Z'.compl) n) := by
  obtain ⟨φ, h₁, h₂⟩ := restrict_triple (F := F) hZ n
  refine Function.Exact.of_ladder_addEquiv_of_exact' (AddEquiv.refl _) φ (AddEquiv.refl _)
    (g₁₂ := RelativeExt.map _ F (overOpensι T Z'.compl) _
      (overOpensι (overOpens T Z'.compl) (Z.preimage (Scheme.Opens.ι Z'.compl).continuous).compl)
      (𝟙 T) (by simp) n)
    (g₂₃ := RelativeExt.map _ F _
      (overOpensι (overOpens T Z'.compl) (Z.preimage (Scheme.Opens.ι Z'.compl).continuous).compl)
      (𝟙 _) (overOpensι T Z'.compl) (by simp) n)
    (AddMonoidHom.ext fun x ↦ (h₁ x).symm) (AddMonoidHom.ext h₂)
    (RelativeExt.exact_map_map _ F _ _ n)

/-- The long exact sequence of the triple `Z' ⊆ Z ⊆ T` is exact at
`Hⁿ_{Z ∩ (T ∖ Z')}(T ∖ Z', F)`. -/
theorem exact_restrict_tripleδ {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁) :
    Function.Exact (restrict F (overOpensι T Z'.compl) (preimage_overOpensι_subset Z Z'.compl) n₀)
      (tripleδ F h) := by
  obtain ⟨φ, -, h₂⟩ := restrict_triple (F := F) hZ n₀
  refine Function.Exact.of_ladder_addEquiv_of_exact' φ (AddEquiv.refl _) (AddEquiv.refl _)
    (g₁₂ := RelativeExt.map _ F _
      (overOpensι (overOpens T Z'.compl) (Z.preimage (Scheme.Opens.ι Z'.compl).continuous).compl)
      (𝟙 _) (overOpensι T Z'.compl) (by simp) n₀)
    (g₂₃ := tripleδ F h) (AddMonoidHom.ext h₂) (AddMonoidHom.ext fun _ ↦ rfl)
    (RelativeExt.exact_map_tripleδ _ F _ _ h)

/-- The long exact sequence of the triple `Z' ⊆ Z ⊆ T` is exact at `Hⁿ⁺¹_{Z'}(T, F)`. -/
theorem exact_tripleδ_restrict {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁) :
    Function.Exact (tripleδ F (Z := Z) h)
      (restrict F (𝟙 T) (Z := Z') (Z' := Z) (preimage_id_subset hZ) n₁) := by
  obtain ⟨φ, h₁, -⟩ := restrict_triple (F := F) hZ n₁
  refine Function.Exact.of_ladder_addEquiv_of_exact' (AddEquiv.refl _) (AddEquiv.refl _) φ
    (g₁₂ := tripleδ F h)
    (g₂₃ := RelativeExt.map _ F (overOpensι T Z'.compl) _
      (overOpensι (overOpens T Z'.compl) (Z.preimage (Scheme.Opens.ι Z'.compl).continuous).compl)
      (𝟙 T) (by simp) n₁)
    (AddMonoidHom.ext fun _ ↦ rfl) (AddMonoidHom.ext fun x ↦ (h₁ x).symm)
    (RelativeExt.exact_tripleδ_map _ F _ _ h)

end Triple

end

end fppfCohomologyWithSupport

end AlgebraicGeometry.Scheme
