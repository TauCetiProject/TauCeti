/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import TauCeti.Algebra.Homology.DerivedCategory.RingAction
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.Embedding.StupidTrunc
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Stupid

/-!
# The filtration of derived morphism groups by brutal truncations

Let `K` be a cochain complex in an abelian category `C` and `Z` an object of its derived category.
The brutal (stupid) truncation `σ^{≥ p} K` keeps the terms of `K` in degrees `≥ p` and replaces the
others by `0`; it is the piece of index `-p` of the increasing filtration
`CochainComplex.stupidFiltration K`. The *filtration by brutal truncations* of the group
`Hom(Z, K[n])` of morphisms in the derived category is

`F^p Hom(Z, K[n]) = image (Hom(Z, (σ^{≥ p} K)[n]) ⟶ Hom(Z, K[n]))`

(`DerivedCategory.homStupidFiltration`). When `C` is `R`-linear these are `R`-submodules
(`DerivedCategory.homStupidFiltrationSubmodule`). For `Z` the constant sheaf placed in degree `0`
and `K` a complex of sheaves, `Hom(Z, K[n])` is the hypercohomology `ℍ^n(K)`; for the de Rham
complex `Ω^•` of a smooth variety or of a complex manifold, `F^p` is the Hodge filtration of de Rham
cohomology, the image of the hypercohomology of `Ω^{≥ p}`.

## Main results

* `DerivedCategory.antitone_homStupidFiltration`: the filtration is decreasing in `p`.
* `DerivedCategory.homStupidFiltration_eq_top`: if `K` vanishes in degrees `< q`, then
  `F^p Hom(Z, K[n])` is everything for `p ≤ q`.
* `DerivedCategory.homStupidFiltration_eq_bot`: if `Z` lies in degrees `≤ m` for the canonical
  t-structure, then `F^p Hom(Z, K[n]) = 0` for `m + n < p`, since `(σ^{≥ p} K)[n]` lies in degrees
  `≥ p - n > m`. For `Z` an object of `C` placed in degree `0`, this is `F^p = 0` for `n < p`
  (`DerivedCategory.homStupidFiltration_singleFunctor_eq_bot`).
* `DerivedCategory.comp_shift_map_mem_homStupidFiltration` and
  `DerivedCategory.comp_mem_homStupidFiltration`: the filtration is functorial in `K` and in `Z`.
* `DerivedCategory.map_homStupidFiltration_eq_of_epi`: an epic localized truncation maps
  the filtration step onto the corresponding target step.
* `DerivedCategory.comp_shift_map_mem_homStupidFiltration_iff_of_epi_of_mono`: if the localized
  map is also monic, membership is reflected. Both results apply to the corresponding
  quasi-isomorphisms by instance inference.

## References

* Stacks Project, Tag 0118, for brutal truncations.

Adapted from the Hodge filtration of holomorphic de Rham hypercohomology on the complex points of
a smooth complex variety (`hodgeFilteredDeRhamComplex`, `hodgeFiltration`,
`hodgeFiltrationComplexSubmodule`) in
[HodgeConjecture, Filtration.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicGeometry/Hodge/Filtration.lean),
here for any source object in the derived category of any abelian category.
-/

public section

open CategoryTheory Limits

universe w

namespace DerivedCategory

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The **filtration by brutal truncations** of `Hom(Z, K[n])` in the derived category:
`F^p Hom(Z, K[n])` is the image of the map `Hom(Z, (σ^{≥ p} K)[n]) ⟶ Hom(Z, K[n])` induced by the
inclusion of the brutal truncation `σ^{≥ p} K`, which keeps the terms of `K` in degrees `≥ p` and
replaces the others by `0`. The complex `σ^{≥ p} K` is the piece of index `-p` of
`CochainComplex.stupidFiltration K`. -/
noncomputable def homStupidFiltration (Z : DerivedCategory C) (K : CochainComplex C ℤ)
    (p n : ℤ) : AddSubgroup (Z ⟶ (Q.obj K)⟦n⟧) :=
  (Preadditive.rightComp Z
    ((Q.map (K.ιStupidTrunc (ComplexShape.embeddingUpIntGE p)))⟦n⟧')).range

section

variable {Z : DerivedCategory C} {K : CochainComplex C ℤ} {p n : ℤ}

/-- A morphism `Z ⟶ K[n]` lies in `F^p` exactly when it factors through `(σ^{≥ p} K)[n]`. -/
lemma mem_homStupidFiltration {x : Z ⟶ (Q.obj K)⟦n⟧} :
    x ∈ homStupidFiltration Z K p n ↔
      ∃ y : Z ⟶ (Q.obj (K.stupidTrunc (ComplexShape.embeddingUpIntGE p)))⟦n⟧,
        y ≫ (Q.map (K.ιStupidTrunc (ComplexShape.embeddingUpIntGE p)))⟦n⟧' = x := by
  simp [homStupidFiltration, Preadditive.rightComp]

variable (Z K n) in
/-- **The filtration by brutal truncations is decreasing**: `F^{p'} ⊆ F^p` for `p ≤ p'`, since
`σ^{≥ p'} K` is a subcomplex of `σ^{≥ p} K`. -/
theorem antitone_homStupidFiltration : Antitone fun p ↦ homStupidFiltration Z K p n := by
  intro p p' hpp' x hx
  -- the piece `σ^{≥ -q} K` is the piece of index `q` of the increasing brutal filtration
  obtain ⟨q, rfl⟩ : ∃ q, p = -q := ⟨-p, (neg_neg p).symm⟩
  obtain ⟨q', rfl⟩ : ∃ q', p' = -q' := ⟨-p', (neg_neg p').symm⟩
  have h := K.monotone_stupidFiltration (neg_le_neg_iff.1 hpp')
  rw [CochainComplex.stupidFiltration_eq, CochainComplex.stupidFiltration_eq] at h
  obtain ⟨y, rfl⟩ := mem_homStupidFiltration.1 hx
  refine mem_homStupidFiltration.2 ⟨y ≫ (Q.map (Subobject.ofMkLEMk _ _ h))⟦n⟧', ?_⟩
  rw [Category.assoc, ← Functor.map_comp, ← Functor.map_comp, Subobject.ofMkLEMk_comp]

variable (Z K n) in
/-- **The filtration by brutal truncations is everything at the bottom.** If `K` vanishes in
degrees `< q`, then `F^p Hom(Z, K[n])` is all of `Hom(Z, K[n])` for every `p ≤ q`: the inclusion
`σ^{≥ p} K ⟶ K` is then an isomorphism. -/
theorem homStupidFiltration_eq_top {q : ℤ} (hpq : p ≤ q) [K.IsStrictlyGE q] :
    homStupidFiltration Z K p n = ⊤ := by
  have := K.isStrictlyGE_of_ge p q hpq
  exact eq_top_iff.2 fun x _ ↦ mem_homStupidFiltration.2
    ⟨x ≫ inv ((Q.map (K.ιStupidTrunc (ComplexShape.embeddingUpIntGE p)))⟦n⟧'), by simp⟩

variable (Z K) in
/-- **The filtration by brutal truncations vanishes above the degree.** If `Z` lies in degrees
`≤ m` for the canonical t-structure, then `F^p Hom(Z, K[n]) = 0` for `m + n < p`: the complex
`(σ^{≥ p} K)[n]` lies in degrees `≥ p - n > m`, so every morphism from `Z` to it vanishes. -/
theorem homStupidFiltration_eq_bot (m : ℤ) [Z.IsLE m] (h : m + n < p) :
    homStupidFiltration Z K p n = ⊥ := by
  have : TStructure.t.IsGE
      ((Q.obj (K.stupidTrunc (ComplexShape.embeddingUpIntGE p)))⟦n⟧) (p - n) :=
    TStructure.t.isGE_shift _ p n (p - n)
  refine eq_bot_iff.2 fun x hx ↦ ?_
  obtain ⟨y, rfl⟩ := mem_homStupidFiltration.1 hx
  rw [TStructure.t.zero y m (p - n), zero_comp]
  exact zero_mem _

variable (K) in
/-- For an object `X` of `C` placed in degree `0`, `F^p Hom(X[0], K[n]) = 0` for `n < p`, with no
condition on `K`. This covers hypercohomology, the case of the constant sheaf `ℤ`. -/
theorem homStupidFiltration_singleFunctor_eq_bot (X : C) (h : n < p) :
    homStupidFiltration ((singleFunctor C 0).obj X) K p n = ⊥ :=
  homStupidFiltration_eq_bot _ K 0 (by lia)

/-- **Functoriality in the complex**: a morphism of complexes `f : K ⟶ L` maps `F^p Hom(Z, K[n])`
into `F^p Hom(Z, L[n])`, since it maps `σ^{≥ p} K` into `σ^{≥ p} L`. -/
theorem comp_shift_map_mem_homStupidFiltration {L : CochainComplex C ℤ} (f : K ⟶ L)
    {x : Z ⟶ (Q.obj K)⟦n⟧} (hx : x ∈ homStupidFiltration Z K p n) :
    x ≫ (Q.map f)⟦n⟧' ∈ homStupidFiltration Z L p n := by
  obtain ⟨y, rfl⟩ := mem_homStupidFiltration.1 hx
  refine mem_homStupidFiltration.2
    ⟨y ≫ (Q.map (HomologicalComplex.stupidTruncMap f (ComplexShape.embeddingUpIntGE p)))⟦n⟧', ?_⟩
  simp only [Category.assoc, ← Functor.map_comp, HomologicalComplex.ιStupidTrunc_naturality]

/-- **Functoriality in the source**: precomposition with `g : Z' ⟶ Z` maps `F^p Hom(Z, K[n])`
into `F^p Hom(Z', K[n])`. -/
theorem comp_mem_homStupidFiltration {Z' : DerivedCategory C} (g : Z' ⟶ Z)
    {x : Z ⟶ (Q.obj K)⟦n⟧} (hx : x ∈ homStupidFiltration Z K p n) :
    g ≫ x ∈ homStupidFiltration Z' K p n := by
  obtain ⟨y, rfl⟩ := mem_homStupidFiltration.1 hx
  exact mem_homStupidFiltration.2 ⟨g ≫ y, Category.assoc _ _ _⟩

/-- A split surjection on the localized brutal truncation maps the filtration step onto the
corresponding step in the target. An epimorphism in the derived category splits. -/
@[simp] theorem map_homStupidFiltration_eq_of_epi {p n : ℤ} (f : K ⟶ L)
    [Epi (Q.map (HomologicalComplex.stupidTruncMap f (ComplexShape.embeddingUpIntGE p)))] :
    (homStupidFiltration Z K p n).map (Preadditive.rightComp Z ((Q.map f)⟦n⟧')) =
      homStupidFiltration Z L p n := by
  have : IsSplitEpi
      (Q.map (HomologicalComplex.stupidTruncMap f (ComplexShape.embeddingUpIntGE p))) :=
    isSplitEpi_of_epi _
  have : IsSplitEpi
      ((Q.map (HomologicalComplex.stupidTruncMap f (ComplexShape.embeddingUpIntGE p)))⟦n⟧') :=
    inferInstance
  have hs : Function.Surjective (Preadditive.rightComp Z
      ((Q.map (HomologicalComplex.stupidTruncMap f (ComplexShape.embeddingUpIntGE p)))⟦n⟧')) := by
    intro y
    refine ⟨y ≫ section_ ((Q.map (HomologicalComplex.stupidTruncMap f
      (ComplexShape.embeddingUpIntGE p)))⟦n⟧'), ?_⟩
    simp [Preadditive.rightComp, Category.assoc]
  have hsq :
      (Q.map (K.ιStupidTrunc (ComplexShape.embeddingUpIntGE p)))⟦n⟧' ≫ (Q.map f)⟦n⟧' =
        (Q.map (HomologicalComplex.stupidTruncMap f (ComplexShape.embeddingUpIntGE p)))⟦n⟧' ≫
          (Q.map (L.ιStupidTrunc (ComplexShape.embeddingUpIntGE p)))⟦n⟧' := by
    simp only [← Functor.map_comp, HomologicalComplex.ιStupidTrunc_naturality]
  have he :
      (Preadditive.rightComp Z ((Q.map f)⟦n⟧')).comp
          (Preadditive.rightComp Z ((Q.map (K.ιStupidTrunc
            (ComplexShape.embeddingUpIntGE p)))⟦n⟧')) =
        (Preadditive.rightComp Z ((Q.map (L.ιStupidTrunc
          (ComplexShape.embeddingUpIntGE p)))⟦n⟧')).comp
          (Preadditive.rightComp Z
            ((Q.map (HomologicalComplex.stupidTruncMap f
              (ComplexShape.embeddingUpIntGE p)))⟦n⟧')) := by
    apply AddMonoidHom.ext
    intro y
    simp only [AddMonoidHom.comp_apply, Preadditive.rightComp, AddMonoidHom.mk'_apply,
      Category.assoc, hsq]
  unfold homStupidFiltration
  rw [AddMonoidHom.map_range, he, AddMonoidHom.range_comp_of_surjective _ _ hs]

/-- If the localized truncation is epic and the localized map is monic, composition with the
shifted map reflects membership in the filtration step. -/
@[simp] theorem comp_shift_map_mem_homStupidFiltration_iff_of_epi_of_mono {p n : ℤ} (f : K ⟶ L)
    [Epi (Q.map (HomologicalComplex.stupidTruncMap f (ComplexShape.embeddingUpIntGE p)))]
    [Mono (Q.map f)] (x : Z ⟶ (Q.obj K)⟦n⟧) :
    x ≫ (Q.map f)⟦n⟧' ∈ homStupidFiltration Z L p n ↔ x ∈ homStupidFiltration Z K p n := by
  rw [← map_homStupidFiltration_eq_of_epi (Z := Z) (n := n) f]
  exact AddSubgroup.mem_map_iff_mem
    (f := Preadditive.rightComp Z ((Q.map f)⟦n⟧'))
    (fun _ _ h ↦ (cancel_mono ((Q.map f)⟦n⟧')).1 h)


end

section Linear

variable (R : Type*) [Ring R] [Linear R C] (Z : DerivedCategory C) (K : CochainComplex C ℤ)
  (p n : ℤ)

/-- For an `R`-linear abelian category `C`, the filtration by brutal truncations of
`Hom(Z, K[n])` as `R`-submodules: the image of the `R`-linear map
`Hom(Z, (σ^{≥ p} K)[n]) ⟶ Hom(Z, K[n])`. Its underlying additive subgroup is
`DerivedCategory.homStupidFiltration Z K p n`
(`DerivedCategory.homStupidFiltrationSubmodule_toAddSubgroup`). -/
noncomputable def homStupidFiltrationSubmodule : Submodule R (Z ⟶ (Q.obj K)⟦n⟧) :=
  LinearMap.range (Linear.rightComp R Z
    ((Q.map (K.ιStupidTrunc (ComplexShape.embeddingUpIntGE p)))⟦n⟧'))

/-- The `R`-submodule `homStupidFiltrationSubmodule R Z K p n` has the same elements as the
additive subgroup `homStupidFiltration Z K p n`. -/
@[simp]
lemma homStupidFiltrationSubmodule_toAddSubgroup :
    (homStupidFiltrationSubmodule R Z K p n).toAddSubgroup = homStupidFiltration Z K p n :=
  LinearMap.range_toAddSubgroup (Linear.rightComp R Z
    ((Q.map (K.ιStupidTrunc (ComplexShape.embeddingUpIntGE p)))⟦n⟧'))

end Linear

end DerivedCategory

namespace RingHom

open CategoryTheory DerivedCategory

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory.{w} A]
  {R : Type*} [Semiring R] {K L : CochainComplex A ℤ}
  (ρ : R →+* End K) (Z : DerivedCategory A) (n : ℤ)

/-- The brutal-truncation filtration on shifted derived morphisms is stable under an action
on the target complex. -/
noncomputable def derivedHomFiltration (p : ℤ) :
    letI := ρ.derivedHomModule Z n
    Submodule R (Z ⟶ (Q.obj K)⟦n⟧) :=
  letI := ρ.derivedHomModule Z n
  { homStupidFiltration Z K p n with
    smul_mem' := by
      intro r x hx
      rw [derivedHom_smul]
      exact comp_shift_map_mem_homStupidFiltration (ρ r).asHom hx }

/-- The additive subgroup underlying the stable filtration is the usual truncation image. -/
@[simp]
theorem derivedHomFiltration_toAddSubmonoid (p : ℤ) :
    letI := ρ.derivedHomModule Z n
    (ρ.derivedHomFiltration Z n p).toAddSubmonoid =
      (homStupidFiltration Z K p n).toAddSubmonoid := by
  unfold derivedHomFiltration
  rfl

/-- The filtration on shifted derived morphisms is decreasing. -/
theorem antitone_derivedHomFiltration :
    letI := ρ.derivedHomModule Z n
    Antitone (ρ.derivedHomFiltration Z n) :=
  fun _ _ h ↦ antitone_homStupidFiltration Z K n h

/-- An equivariant map of complexes preserves the brutal-truncation filtration. -/
theorem derivedHomLinearMap_mem (σ : R →+* End L) (f : K ⟶ L)
    (hf : f ∈ ρ.equivariantHom σ) {p : ℤ} {x : Z ⟶ (Q.obj K)⟦n⟧}
    (hx : letI := ρ.derivedHomModule Z n; x ∈ ρ.derivedHomFiltration Z n p) :
    letI := σ.derivedHomModule Z n
    ρ.derivedHomLinearMap Z n σ f hf x ∈ σ.derivedHomFiltration Z n p := by
  rw [derivedHomLinearMap_apply]
  unfold derivedHomFiltration at hx ⊢
  exact comp_shift_map_mem_homStupidFiltration f hx

end RingHom
