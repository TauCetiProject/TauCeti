/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Homology.Embedding.StupidTrunc
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.Embedding.StupidTrunc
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

The complementary projection to the terms below p detects membership in the p-th step.
An exact functor sends each filtration step into the corresponding step of the image complex.
If its derived functor is faithful, it also reflects membership.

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

end

section Projection

open Pretriangulated

variable {Z : DerivedCategory C} {K : CochainComplex C ℤ} {p n : ℤ}

/-- The complementary projection to the terms below `p` detects the `p`-th filtration step.
This uses the distinguished triangle of the degreewise split sequence of brutal truncations. -/
theorem mem_homStupidFiltration_iff_comp_projection_eq_zero
    {x : Z ⟶ (Q.obj K)⟦n⟧} :
    x ∈ homStupidFiltration Z K p n ↔
      x ≫ (Q.map (K.πStupidTrunc (ComplexShape.embeddingUpIntLE (p - 1))))⟦n⟧' = 0 := by
  obtain ⟨q, rfl⟩ : ∃ q : ℤ, p = q + 1 := ⟨p - 1, by omega⟩
  rw [add_sub_cancel_right]
  have hS : (K.stupidTruncShortComplex q).ShortExact :=
    HomologicalComplex.shortExact_of_degreewise_shortExact _
      (fun i ↦ (K.stupidTruncShortComplexSplitting q i).shortExact)
  let T := triangleOfSES hS
  have ht := Triangle.shift_distinguished T (triangleOfSES_distinguished hS) n
  rw [mem_homStupidFiltration]
  constructor
  · rintro ⟨y, rfl⟩
    rw [Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
      CochainComplex.ιStupidTruncGE_comp_πStupidTruncLE, Functor.map_zero,
      Functor.map_zero, comp_zero]
  · intro hx
    have hz : x ≫ (T⟦n⟧).mor₂ = 0 := by
      change x ≫ (n.negOnePow • (Q.map (K.πStupidTrunc _))⟦n⟧') = 0
      rw [Linear.comp_units_smul, hx, smul_zero]
    obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₂ _ ht x hz
    refine ⟨n.negOnePow • y, ?_⟩
    change x = y ≫ (n.negOnePow • (Q.map (K.ιStupidTrunc _))⟦n⟧') at hy
    rw [Linear.comp_units_smul, ← Linear.units_smul_comp] at hy
    exact hy.symm

/-- The filtration step is the kernel of the map on derived morphisms induced by the lower
brutal truncation. -/
theorem homStupidFiltration_eq_ker (Z : DerivedCategory C) (K : CochainComplex C ℤ)
    (p n : ℤ) :
    homStupidFiltration Z K p n =
      (Preadditive.rightComp Z
        ((Q.map (K.πStupidTrunc (ComplexShape.embeddingUpIntLE (p - 1))))⟦n⟧')).ker := by
  ext x
  exact mem_homStupidFiltration_iff_comp_projection_eq_zero

/-- The complementary projection detects equality modulo the filtration step. -/
theorem sub_mem_homStupidFiltration_iff
    {x y : Z ⟶ (Q.obj K)⟦n⟧} :
    x - y ∈ homStupidFiltration Z K p n ↔
      x ≫ (Q.map (K.πStupidTrunc (ComplexShape.embeddingUpIntLE (p - 1))))⟦n⟧' =
        y ≫ (Q.map (K.πStupidTrunc (ComplexShape.embeddingUpIntLE (p - 1))))⟦n⟧' := by
  rw [mem_homStupidFiltration_iff_comp_projection_eq_zero, Preadditive.sub_comp, sub_eq_zero]

end Projection

section ChangeOfCoefficients

variable {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The map of derived morphisms induced by an exact functor, with its canonical shift and
localization identifications. -/
noncomputable def mapDerivedHom (Z : DerivedCategory C)
    (K : CochainComplex C ℤ) (n : ℤ) :
    (Z ⟶ (Q.obj K)⟦n⟧) →+
      (F.mapDerivedCategory.obj Z ⟶ (Q.obj ((F.mapHomologicalComplex _).obj K))⟦n⟧) where
  toFun x := F.mapDerivedCategory.map x ≫
    (F.mapDerivedCategory.commShiftIso n).hom.app (Q.obj K) ≫
    (F.mapDerivedCategoryFactors.hom.app K)⟦n⟧'
  map_zero' := by simp
  map_add' x y := by simp [Preadditive.add_comp]

omit [HasDerivedCategory C] [HasDerivedCategory D] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] in
/-- Applying an exact functor sends the upper truncation into the kernel of the complementary
projection of the image complex. -/
private lemma map_ι_comp_π_eq_zero (K : CochainComplex C ℤ) (q : ℤ) :
    (F.mapHomologicalComplex _).map (K.ιStupidTrunc (ComplexShape.embeddingUpIntGE (q + 1))) ≫
      ((F.mapHomologicalComplex _).obj K).πStupidTrunc (ComplexShape.embeddingUpIntLE q) = 0 := by
  ext i
  by_cases hi : i ≤ q
  · exact (F.map_isZero (K.isZero_stupidTrunc_embeddingUpIntGE_X (q + 1)
      (by omega : i < q + 1))).eq_of_src _ _
  · exact (CochainComplex.isZero_stupidTrunc_embeddingUpIntLE_X
      ((F.mapHomologicalComplex _).obj K) q (by omega : q < i)).eq_of_tgt _ _

/-- The canonical map on derived morphisms preserves every step of the filtration. -/
theorem mapDerivedHom_mem_homStupidFiltration {Z : DerivedCategory C} {K : CochainComplex C ℤ}
    {p n : ℤ} {x : Z ⟶ (Q.obj K)⟦n⟧} (hx : x ∈ homStupidFiltration Z K p n) :
    mapDerivedHom F Z K n x ∈
      homStupidFiltration (F.mapDerivedCategory.obj Z) ((F.mapHomologicalComplex _).obj K) p n := by
  obtain ⟨q, rfl⟩ : ∃ q : ℤ, p = q + 1 := ⟨p - 1, by omega⟩
  obtain ⟨y, rfl⟩ := mem_homStupidFiltration.1 hx
  rw [mem_homStupidFiltration_iff_comp_projection_eq_zero, add_sub_cancel_right]
  change (F.mapDerivedCategory.map _ ≫ _ ≫ _) ≫ _ = 0
  simp only [Functor.map_comp, Category.assoc, Functor.commShiftIso_hom_naturality_assoc]
  rw [← Functor.map_comp_assoc, F.mapDerivedCategoryFactors_hom_naturality]
  simp only [Functor.map_comp, Category.assoc]
  simp only [← Functor.map_comp, map_ι_comp_π_eq_zero, Functor.map_zero, comp_zero]

omit [HasDerivedCategory C] [HasDerivedCategory D] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] in
/-- The projection of the image complex factors the image of the projection. This
uses the cokernel property of the complementary truncations. -/
private lemma exists_projection_factor (K : CochainComplex C ℤ) (q : ℤ) :
    ∃ g, ((F.mapHomologicalComplex _).obj K).πStupidTrunc (ComplexShape.embeddingUpIntLE q) ≫ g =
      (F.mapHomologicalComplex _).map (K.πStupidTrunc (ComplexShape.embeddingUpIntLE q)) := by
  let L : CochainComplex D ℤ := (F.mapHomologicalComplex _).obj K
  have hS : (L.stupidTruncShortComplex q).ShortExact :=
    HomologicalComplex.shortExact_of_degreewise_shortExact _
      (fun i ↦ (L.stupidTruncShortComplexSplitting q i).shortExact)
  have := hS.epi_g
  refine hS.exact.desc' _ ?_
  ext i
  by_cases hi : i ≤ q
  · exact (CochainComplex.isZero_stupidTrunc_embeddingUpIntGE_X L (q + 1)
      (by omega : i < q + 1)).eq_of_src _ _
  · exact (F.map_isZero (K.isZero_stupidTrunc_embeddingUpIntLE_X q
      (by omega : q < i))).eq_of_tgt _ _

/-- A functor faithful on the derived category also reflects membership of a filtration step. -/
theorem mapDerivedHom_mem_homStupidFiltration_iff [F.mapDerivedCategory.Faithful]
    {Z : DerivedCategory C} {K : CochainComplex C ℤ} {p n : ℤ}
    {x : Z ⟶ (Q.obj K)⟦n⟧} :
    mapDerivedHom F Z K n x ∈
        homStupidFiltration (F.mapDerivedCategory.obj Z) ((F.mapHomologicalComplex _).obj K) p n ↔
      x ∈ homStupidFiltration Z K p n := by
  refine ⟨fun hx ↦ ?_, mapDerivedHom_mem_homStupidFiltration F⟩
  rw [mem_homStupidFiltration_iff_comp_projection_eq_zero] at hx ⊢
  obtain ⟨g, hg⟩ := exists_projection_factor F K (p - 1)
  apply F.mapDerivedCategory.map_injective
  rw [Functor.map_zero, Functor.map_comp]
  apply (cancel_mono ((F.mapDerivedCategory.commShiftIso n).hom.app
      (Q.obj (K.stupidTrunc (ComplexShape.embeddingUpIntLE (p - 1)))) ≫
    (F.mapDerivedCategoryFactors.hom.app
      (K.stupidTrunc (ComplexShape.embeddingUpIntLE (p - 1))))⟦n⟧')).1
  simp only [Category.assoc, zero_comp, Functor.commShiftIso_hom_naturality_assoc]
  rw [← Functor.map_comp, F.mapDerivedCategoryFactors_hom_naturality, ← hg]
  simp only [Functor.map_comp]
  change ((F.mapDerivedCategory.map x ≫ _ ≫ _) ≫ _) = 0 at hx
  simpa only [Category.assoc, zero_comp] using
    congrArg (· ≫ (Q.map g)⟦n⟧') hx

end ChangeOfCoefficients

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
