/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Homology.EpiIsoAbove
public import TauCeti.AlgebraicGeometry.Modules.Perfect.Basic
public import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.Complex
public import TauCeti.CategoryTheory.Triangulated.ExtensionClosed

/-!
# `m`-pseudo-coherent objects on a scheme

Let `X` be a scheme and `m` an integer. An object `E` of the derived category `D(𝒪_X)` is
**`m`-pseudo-coherent** (`AlgebraicGeometry.Scheme.Modules.isPseudoCoherentGE X m`) if every point
of `X` has an open neighbourhood `U` carrying a strictly perfect complex `P`
(`AlgebraicGeometry.Scheme.Modules.isStrictlyPerfect`) and a morphism `f : P ⟶ E|_U` in `D(𝒪_U)`
which induces isomorphisms `Hⁱ(P) ≅ Hⁱ(E|_U)` for `i > m` and an epimorphism in degree `m`
(Stacks, Definition 20.47.1, Tag 08CB), that is, which lies in
`DerivedCategory.homologyEpiIsoAbove`. The cohomological requirements on the approximating
morphism only involve degrees `≥ m`, and the condition becomes weaker as `m` grows. It is the
finite-level refinement of pseudo-coherence: a pseudo-coherent object
(`TauCeti.AlgebraicGeometry.PseudoCoherence.IsPseudoCoherentComplex`), locally represented by a
bounded above complex of finite free modules, is `m`-pseudo-coherent for every `m`, by the brutal
truncation of that complex in degrees `≥ m`.

Stacks phrases the definition with chain maps out of `P`; by the local lifting lemma for strictly
perfect complexes (Stacks, Tag 08C9) a morphism of `D(𝒪_U)` out of `P` is represented by a chain
map near each point, so using morphisms of the derived category gives the same notion. As for
perfect objects, the local derived categories `D(𝒪_U)` are Mathlib's standard model
`HasDerivedCategory.standard`, and `D(𝒪_X)` is any model. The proofs that the condition may be
tested on open immersions, is preserved by restriction and is local, and the common-neighbourhood
step of the triangle rule, are adapted from those for perfect objects in
`TauCeti.AlgebraicGeometry.Modules.Perfect.Basic`.

## Main results

* `isPseudoCoherentGE_iff_exists_isOpenImmersion`: the condition may be tested on open immersions
  into `X`.
* `isPseudoCoherentGE_iff_exists_isStrictlyGE`: the local strictly perfect complexes may be taken
  to be concentrated in degrees `≥ m`, by `exists_isStrictlyGE_of_homologyEpiIsoAbove`.
* `exists_isLE_derivedRestrict_of_isPseudoCoherentGE`: an `m`-pseudo-coherent object is locally
  bounded above in cohomology.
* `isPseudoCoherentGE_derivedRestrict`, `isPseudoCoherentGE_iff_of_isOpenCover`:
  `m`-pseudo-coherence is preserved by restriction to opens and is local on `X`.
* `isPseudoCoherentGE_mono`: an `m`-pseudo-coherent object is `n`-pseudo-coherent for `m ≤ n`.
* `isPseudoCoherentGE_shift_iff`: `E[k]` is `n`-pseudo-coherent exactly when `E` is
  `(n + k)`-pseudo-coherent.
* `isPseudoCoherentGE_of_isZero_homology`: an object whose cohomology sheaves vanish in all
  degrees `≥ m` is `m`-pseudo-coherent; in particular zero objects are.
* `isPseudoCoherentGE_obj₃`, `isPseudoCoherentGE_obj₂`, `isPseudoCoherentGE_obj₁`: in a
  distinguished triangle `K ⟶ L ⟶ M ⟶ K[1]`, if `K` is `(m + 1)`-pseudo-coherent and `L` is
  `m`-pseudo-coherent then `M` is `m`-pseudo-coherent, and the two rotated statements.
* `isPerfect_le_isPseudoCoherentGE`: perfect objects are `m`-pseudo-coherent for every `m`.
* `TauCeti.AlgebraicGeometry.PseudoCoherence.IsPseudoCoherentComplex.isPseudoCoherentGE`:
  pseudo-coherent objects are `m`-pseudo-coherent for every `m`.

## References

* [The Stacks Project, Tag 08CB](https://stacks.math.columbia.edu/tag/08CB), the definition, and
  the lemmas following it in Section 20.47 on shifts and distinguished triangles.
* R. W. Thomason and T. Trobaugh, *Higher algebraic K-theory of schemes and of derived categories*,
  Definition 2.2.8.
-/

public section

open CategoryTheory Limits DerivedCategory ZeroObject

namespace AlgebraicGeometry.Scheme.Modules

universe w w' w'' u

variable {X Y : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]

/-- An object `E` of `D(𝒪_X)` is **`m`-pseudo-coherent** if every point of `X` has an open
neighbourhood `U` with a strictly perfect complex `P` on `U` and a morphism `f : P ⟶ E|_U` in
`D(𝒪_U)` inducing isomorphisms `Hⁱ(P) ≅ Hⁱ(E|_U)` for `i > m` and an epimorphism
`Hᵐ(P) ⟶ Hᵐ(E|_U)`, that is, lying in `DerivedCategory.homologyEpiIsoAbove` (Stacks,
Definition 20.47.1, Tag 08CB; TT90, Definition 2.2.8). Here `D(𝒪_U)` is Mathlib's standard model
`HasDerivedCategory.standard`. -/
def isPseudoCoherentGE (X : Scheme.{u}) [HasDerivedCategory.{w} X.Modules] (m : ℤ) :
    ObjectProperty (DerivedCategory X.Modules) :=
  fun E ↦ ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ P : CochainComplex U.toScheme.Modules ℤ,
    isStrictlyPerfect U P ∧
      letI := HasDerivedCategory.standard U.toScheme.Modules
      ∃ f : Q.obj P ⟶ U.ι.derivedRestrict.obj E, homologyEpiIsoAbove _ m f

/-- Unfolding of `isPseudoCoherentGE`. -/
theorem isPseudoCoherentGE_iff (m : ℤ) (E : DerivedCategory X.Modules) :
    isPseudoCoherentGE X m E ↔ ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      ∃ P : CochainComplex U.toScheme.Modules ℤ, isStrictlyPerfect U P ∧
        letI := HasDerivedCategory.standard U.toScheme.Modules
        ∃ f : Q.obj P ⟶ U.ι.derivedRestrict.obj E, homologyEpiIsoAbove _ m f :=
  Iff.rfl

/-- A strictly perfect complex `P` on `V` with a morphism to the restriction of `E` along an open
immersion `g : V ⟶ X` lying in `DerivedCategory.homologyEpiIsoAbove _ m` restricts, along an open
immersion `φ : W ⟶ V`, to such data on `W` for the restriction of `E` along `φ ≫ g`. -/
private theorem exists_restrict_restrict {V W : Scheme.{u}} [HasDerivedCategory.{w'} V.Modules]
    [HasDerivedCategory.{w''} W.Modules] (g : V ⟶ X) [IsOpenImmersion g] (φ : W ⟶ V)
    [IsOpenImmersion φ] (k : W ⟶ X) [IsOpenImmersion k] (hk : φ ≫ g = k)
    {E : DerivedCategory X.Modules} {m : ℤ} {P : CochainComplex V.Modules ℤ}
    (hP : isStrictlyPerfect V P) (f : Q.obj P ⟶ g.derivedRestrict.obj E)
    (hf : homologyEpiIsoAbove _ m f) :
    ∃ P' : CochainComplex W.Modules ℤ, isStrictlyPerfect W P' ∧
      ∃ f' : Q.obj P' ⟶ k.derivedRestrict.obj E, homologyEpiIsoAbove _ m f' :=
  ⟨_, isStrictlyPerfect_restrict φ hP, _, MorphismProperty.RespectsIso.precomp _
    ((restrictFunctor φ).mapDerivedCategoryFactors.app P).inv _
    (MorphismProperty.RespectsIso.postcomp _ ((Scheme.Hom.derivedRestrictComp φ g k hk).hom.app E)
      _ (Functor.homologyEpiIsoAbove_map_of_rightTExact (restrictFunctor φ).mapDerivedCategory
        hf))⟩

/-- The `m`-pseudo-coherence of an object of `D(𝒪_X)` may be tested on open immersions into
`X`. -/
theorem isPseudoCoherentGE_iff_exists_isOpenImmersion (m : ℤ) (E : DerivedCategory X.Modules) :
    isPseudoCoherentGE X m E ↔ ∀ x : X, ∃ (V : Scheme.{u}) (j : V ⟶ X) (_ : IsOpenImmersion j),
      x ∈ j.opensRange ∧ ∃ P : CochainComplex V.Modules ℤ, isStrictlyPerfect V P ∧
        letI := HasDerivedCategory.standard V.Modules
        ∃ f : Q.obj P ⟶ j.derivedRestrict.obj E, homologyEpiIsoAbove _ m f := by
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨U, hx, P, hP, hf⟩ := h x
    exact ⟨U, U.ι, inferInstance, by rwa [Scheme.Opens.opensRange_ι], P, hP, hf⟩
  · obtain ⟨V, j, _, hx, P, hP, f, hf⟩ := h x
    let := HasDerivedCategory.standard V.Modules
    let := HasDerivedCategory.standard j.opensRange.toScheme.Modules
    exact ⟨j.opensRange, hx, exists_restrict_restrict j j.isoOpensRange.inv _
      j.isoOpensRange_inv_comp hP f hf⟩

/-- `m`-pseudo-coherence is invariant under isomorphism in `D(𝒪_X)`. -/
instance (X : Scheme.{u}) [HasDerivedCategory.{w} X.Modules] (m : ℤ) :
    (isPseudoCoherentGE X m).IsClosedUnderIsomorphisms where
  of_iso e h x := by
    obtain ⟨U, hx, P, hP, f, hf⟩ := h x
    let := HasDerivedCategory.standard U.toScheme.Modules
    exact ⟨U, hx, P, hP, _,
      MorphismProperty.RespectsIso.postcomp _ (U.ι.derivedRestrict.map e.hom) f hf⟩

/-- `m`-pseudo-coherence is preserved by derived restriction along an open immersion. -/
theorem isPseudoCoherentGE_derivedRestrict [HasDerivedCategory.{w'} Y.Modules] (f : Y ⟶ X)
    [IsOpenImmersion f] {m : ℤ} {E : DerivedCategory X.Modules} (hE : isPseudoCoherentGE X m E) :
    isPseudoCoherentGE Y m (f.derivedRestrict.obj E) := by
  intro y
  obtain ⟨U, hy, P, hP, g, hg⟩ := hE (f y)
  let := HasDerivedCategory.standard U.toScheme.Modules
  let := HasDerivedCategory.standard (f ⁻¹ᵁ U).toScheme.Modules
  -- Both restrictions of `E` to `f ⁻¹ᵁ U` factor through `U`, along `f ∣_ U`.
  obtain ⟨P', hP', g', hg'⟩ := exists_restrict_restrict U.ι (f ∣_ U) _ (morphismRestrict_ι f U)
    hP g hg
  exact ⟨f ⁻¹ᵁ U, hy, P', hP', _, MorphismProperty.RespectsIso.postcomp _
    ((Scheme.Hom.derivedRestrictComp (f ⁻¹ᵁ U).ι f _ rfl).inv.app E) g' hg'⟩

/-- `m`-pseudo-coherence is local: for an open cover `U` of `X`, an object of `D(𝒪_X)` is
`m`-pseudo-coherent exactly when its derived restriction to every `U i` is. -/
theorem isPseudoCoherentGE_iff_of_isOpenCover {ι : Type*} {U : ι → X.Opens}
    (hU : TopologicalSpace.IsOpenCover U) [∀ i, HasDerivedCategory.{w'} (U i).toScheme.Modules]
    (m : ℤ) (E : DerivedCategory X.Modules) :
    isPseudoCoherentGE X m E ↔
      ∀ i, isPseudoCoherentGE (U i) m ((U i).ι.derivedRestrict.obj E) := by
  refine ⟨fun h i ↦ isPseudoCoherentGE_derivedRestrict _ h,
    fun h ↦ (isPseudoCoherentGE_iff_exists_isOpenImmersion m E).2 fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ := hU.exists_mem x
  obtain ⟨V, hV, P, hP, f, hf⟩ := h i ⟨x, hi⟩
  let := HasDerivedCategory.standard V.toScheme.Modules
  exact ⟨V, V.ι ≫ (U i).ι, inferInstance, ⟨⟨⟨x, hi⟩, hV⟩, rfl⟩, P, hP, _,
    MorphismProperty.RespectsIso.postcomp _
      ((Scheme.Hom.derivedRestrictComp V.ι (U i).ι _ rfl).hom.app E) f hf⟩

/-- An `m`-pseudo-coherent object is `n`-pseudo-coherent for every `n ≥ m`. -/
theorem isPseudoCoherentGE_mono {m n : ℤ} (h : m ≤ n) :
    isPseudoCoherentGE X m ≤ isPseudoCoherentGE X n := by
  intro E hE x
  obtain ⟨U, hx, P, hP, f, hf⟩ := hE x
  let := HasDerivedCategory.standard U.toScheme.Modules
  exact ⟨U, hx, P, hP, f, homologyEpiIsoAbove_monotone h _ hf⟩

/-- If `E` is `m`-pseudo-coherent, then its shift `E[k]` is `n`-pseudo-coherent for
`n + k = m`. -/
theorem isPseudoCoherentGE_shift {m : ℤ} {E : DerivedCategory X.Modules}
    (hE : isPseudoCoherentGE X m E) (k n : ℤ) (h : n + k = m) :
    isPseudoCoherentGE X n (E⟦k⟧) := by
  intro x
  obtain ⟨U, hx, P, hP, f, hf⟩ := hE x
  let := HasDerivedCategory.standard U.toScheme.Modules
  exact ⟨U, hx, P⟦k⟧, (isStrictlyPerfect U).le_shift k P hP, _,
    MorphismProperty.RespectsIso.precomp _ ((Q.commShiftIso k).app P).hom _
      (MorphismProperty.RespectsIso.postcomp _ ((U.ι.derivedRestrict.commShiftIso k).app E).inv
        (f⟦k⟧') ((homologyEpiIsoAbove_shift_iff f k n m h).2 hf))⟩

/-- **Shifts of `m`-pseudo-coherent objects** (Stacks, Section 20.47): `E[k]` is
`n`-pseudo-coherent exactly when `E` is `m`-pseudo-coherent, for `n + k = m`. -/
theorem isPseudoCoherentGE_shift_iff (E : DerivedCategory X.Modules) (k m n : ℤ)
    (h : n + k = m) : isPseudoCoherentGE X n (E⟦k⟧) ↔ isPseudoCoherentGE X m E := by
  refine ⟨fun hE ↦ ?_, fun hE ↦ isPseudoCoherentGE_shift hE k n h⟩
  exact (isPseudoCoherentGE X m).prop_of_iso ((shiftFunctorCompIsoId _ k (-k) (by omega)).app E)
    (isPseudoCoherentGE_shift hE (-k) m (by omega))

/-- An object of `D(𝒪_X)` whose cohomology sheaves vanish in all degrees `≥ m` is
`m`-pseudo-coherent. -/
theorem isPseudoCoherentGE_of_isZero_homology {m : ℤ} {E : DerivedCategory X.Modules}
    (hE : ∀ i, m ≤ i → IsZero ((homologyFunctor _ i).obj E)) : isPseudoCoherentGE X m E := by
  intro x
  let := HasDerivedCategory.standard (⊤ : X.Opens).toScheme.Modules
  have hz (i : ℤ) (hi : m ≤ i) :
      IsZero ((homologyFunctor _ i).obj ((⊤ : X.Opens).ι.derivedRestrict.obj E)) :=
    (restrictFunctor (⊤ : X.Opens).ι).isZero_homologyFunctor_obj_mapDerivedCategory_obj (hE i hi)
  have h0 (i : ℤ) : IsZero ((homologyFunctor _ i).obj
      (Q.obj (0 : CochainComplex (⊤ : X.Opens).toScheme.Modules ℤ))) :=
    Functor.map_isZero _ (Q.map_isZero (isZero_zero _))
  have hiso (i : ℤ) (hi : m ≤ i)
      (f : Q.obj (0 : CochainComplex (⊤ : X.Opens).toScheme.Modules ℤ) ⟶
        (⊤ : X.Opens).ι.derivedRestrict.obj E) : IsIso ((homologyFunctor _ i).map f) :=
    isIso_of_source_target_iso_zero _ (h0 i).isoZero (hz i hi).isoZero
  have := hiso m le_rfl 0
  exact ⟨⊤, trivial, 0, isStrictlyPerfect_zero _, 0,
    (homologyEpiIsoAbove_iff _).2 ⟨inferInstance, fun i hi ↦ hiso i hi.le 0⟩⟩

/-- The `m`-pseudo-coherent objects of `D(𝒪_X)` contain the zero object. -/
instance (X : Scheme.{u}) [HasDerivedCategory.{w} X.Modules] (m : ℤ) :
    (isPseudoCoherentGE X m).ContainsZero where
  exists_zero := ⟨_, Q.map_isZero (isZero_zero _), isPseudoCoherentGE_of_isZero_homology
    fun _ _ ↦ Functor.map_isZero _ (Q.map_isZero (isZero_zero _))⟩

/-- A perfect object of `D(𝒪_X)` is `m`-pseudo-coherent for every `m`. -/
theorem isPerfect_le_isPseudoCoherentGE (m : ℤ) : isPerfect X ≤ isPseudoCoherentGE X m := by
  intro E hE x
  obtain ⟨U, hx, P, hP, ⟨e⟩⟩ := (isPerfect_iff E).1 hE x
  let := HasDerivedCategory.standard U.toScheme.Modules
  exact ⟨U, hx, P, hP, e.hom, MorphismProperty.of_isIso _ e.hom⟩

/-- A strictly perfect complex `P` with a morphism `f : P ⟶ E` lying in
`DerivedCategory.homologyEpiIsoAbove _ m` may be replaced by one concentrated in degrees `≥ a`, for
any `a ≤ m`: precompose `f` with the inclusion of the brutal truncation of `P` in degrees `≥ a`. -/
theorem exists_isStrictlyGE_of_homologyEpiIsoAbove {U : Scheme.{u}}
    [HasDerivedCategory.{w'} U.Modules] {P : CochainComplex U.Modules ℤ}
    (hP : isStrictlyPerfect U P) {E : DerivedCategory U.Modules} (f : Q.obj P ⟶ E) {m : ℤ}
    (hf : homologyEpiIsoAbove _ m f) (a : ℤ) (ha : a ≤ m) :
    ∃ P' : CochainComplex U.Modules ℤ, isStrictlyPerfect U P' ∧ P'.IsStrictlyGE a ∧
      ∃ f' : Q.obj P' ⟶ E, homologyEpiIsoAbove _ m f' := by
  obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
  obtain ⟨hb, hfl⟩ := (isStrictlyPerfect_iff P).1 hP
  obtain ⟨_, b, _, _⟩ := (CochainComplex.bounded_iff _ P).1 hb
  exact ⟨_, isStrictlyPerfect_stupidTrunc_embeddingUpIntGE b (n + 1) fun i _ ↦ hfl i,
    inferInstance, _, (homologyEpiIsoAbove _ m).comp_mem _ f
      (homologyEpiIsoAbove_monotone ha _ (homologyEpiIsoAbove_Q_map_ιStupidTrunc P (n + 1))) hf⟩

/-- The strictly perfect complexes witnessing `m`-pseudo-coherence may be taken to be concentrated
in degrees `≥ m`. -/
theorem isPseudoCoherentGE_iff_exists_isStrictlyGE (m : ℤ) (E : DerivedCategory X.Modules) :
    isPseudoCoherentGE X m E ↔ ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      ∃ P : CochainComplex U.toScheme.Modules ℤ, isStrictlyPerfect U P ∧ P.IsStrictlyGE m ∧
        letI := HasDerivedCategory.standard U.toScheme.Modules
        ∃ f : Q.obj P ⟶ U.ι.derivedRestrict.obj E, homologyEpiIsoAbove _ m f := by
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨U, hx, P, hP, f, hf⟩ := h x
    let := HasDerivedCategory.standard U.toScheme.Modules
    obtain ⟨P', hP', hP'm, f', hf'⟩ :=
      exists_isStrictlyGE_of_homologyEpiIsoAbove hP f hf m le_rfl
    exact ⟨U, hx, P', hP', hP'm, f', hf'⟩
  · obtain ⟨U, hx, P, hP, -, hf⟩ := h x
    exact ⟨U, hx, P, hP, hf⟩

/-- An `m`-pseudo-coherent object is locally bounded above in cohomology. -/
theorem exists_isLE_derivedRestrict_of_isPseudoCoherentGE {m : ℤ} {F : DerivedCategory X.Modules}
    (hF : isPseudoCoherentGE X m F) (x : X) : ∃ U : X.Opens, x ∈ U ∧
      letI := HasDerivedCategory.standard U.toScheme.Modules
      ∃ b : ℤ, (U.ι.derivedRestrict.obj F).IsLE b := by
  obtain ⟨U, hx, P, hP, f, hf⟩ := (isPseudoCoherentGE_iff m F).1 hF x
  let := HasDerivedCategory.standard U.toScheme.Modules
  obtain ⟨_, b, _, _⟩ := (CochainComplex.bounded_iff _ P).1 ((isStrictlyPerfect_iff P).1 hP).1
  refine ⟨U, hx, max m b, (isLE_iff _ _).2 fun i hi ↦ ?_⟩
  obtain ⟨hm, hb⟩ := max_lt_iff.mp hi
  have := ((homologyEpiIsoAbove_iff f).1 hf).2 i hm
  exact IsZero.of_epi ((homologyFunctor _ i).map f) ((Q.obj P).isZero_of_isLE b i hb)

section Triangle

open Pretriangulated

/-- An `(m + 1)`-pseudo-coherent `K` and an `m`-pseudo-coherent `L` have data on a common open
neighbourhood `U` of each point, the strictly perfect complex for `K` concentrated in degrees
`≥ m`. -/
private theorem exists_common {K L : DerivedCategory X.Modules} {m : ℤ}
    (h₁ : isPseudoCoherentGE X (m + 1) K) (h₂ : isPseudoCoherentGE X m L) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ ∃ P₁ P₂ : CochainComplex U.toScheme.Modules ℤ,
      isStrictlyPerfect U P₁ ∧ P₁.IsStrictlyGE m ∧ isStrictlyPerfect U P₂ ∧
        letI := HasDerivedCategory.standard U.toScheme.Modules
        ∃ f₁ : Q.obj P₁ ⟶ U.ι.derivedRestrict.obj K, homologyEpiIsoAbove _ (m + 1) f₁ ∧
          ∃ f₂ : Q.obj P₂ ⟶ U.ι.derivedRestrict.obj L, homologyEpiIsoAbove _ m f₂ := by
  obtain ⟨U₁, hx₁, P₁, hP₁, f₁, hf₁⟩ := h₁ x
  obtain ⟨U₂, hx₂, P₂, hP₂, f₂, hf₂⟩ := h₂ x
  let U := U₁ ⊓ U₂
  let := HasDerivedCategory.standard U₁.toScheme.Modules
  let := HasDerivedCategory.standard U₂.toScheme.Modules
  let := HasDerivedCategory.standard U.toScheme.Modules
  obtain ⟨Q₁, hQ₁, g₁, hg₁⟩ := exists_restrict_restrict U₁.ι
    (X.homOfLE (inf_le_left : U ≤ U₁)) U.ι (X.homOfLE_ι _) hP₁ f₁ hf₁
  obtain ⟨Q₂, hQ₂, g₂, hg₂⟩ := exists_restrict_restrict U₂.ι
    (X.homOfLE (inf_le_right : U ≤ U₂)) U.ι (X.homOfLE_ι _) hP₂ f₂ hf₂
  obtain ⟨R, hR, hRm, k, hk⟩ :=
    exists_isStrictlyGE_of_homologyEpiIsoAbove hQ₁ g₁ hg₁ m (by omega)
  exact ⟨U, ⟨hx₁, hx₂⟩, R, Q₂, hR, hRm, hQ₂, k, hk, g₂, hg₂⟩

/-- **Triangles of `m`-pseudo-coherent objects** (Stacks, Section 20.47). In a
distinguished triangle `K ⟶ L ⟶ M ⟶ K[1]` of `D(𝒪_X)`, if `K` is `(m + 1)`-pseudo-coherent and
`L` is `m`-pseudo-coherent, then `M` is `m`-pseudo-coherent. -/
theorem isPseudoCoherentGE_obj₃ {T : Triangle (DerivedCategory X.Modules)}
    (hT : T ∈ distTriang _) {m : ℤ} (h₁ : isPseudoCoherentGE X (m + 1) T.obj₁)
    (h₂ : isPseudoCoherentGE X m T.obj₂) : isPseudoCoherentGE X m T.obj₃ := by
  refine (isPseudoCoherentGE_iff_exists_isOpenImmersion m _).2 fun x ↦ ?_
  obtain ⟨U, hx, R, Q₂, hR, _, hQ₂, k, hk, g₂, hg₂⟩ := exists_common h₁ h₂ x
  let := HasDerivedCategory.standard U.toScheme.Modules
  obtain ⟨hRb, hRfl⟩ := (isStrictlyPerfect_iff R).1 hR
  -- Lift `R ⟶ K|_U ⟶ L|_U` through `Q₂ ⟶ L|_U` near `x`.
  obtain ⟨V, j, _, hxV, hlift⟩ := exists_restrict_derivedRestrict_lift hRb hRfl m g₂ hg₂
    (k ≫ U.ι.derivedRestrict.map T.mor₁) (⟨x, hx⟩ : U)
  obtain ⟨y, hy⟩ := Scheme.Hom.mem_opensRange.mp hxV
  let := HasDerivedCategory.standard V.Modules
  obtain ⟨h, hh⟩ := @hlift _
  let F₁ := (restrictFunctor j).mapDerivedCategoryFactors
  obtain ⟨hRb', hRfl'⟩ := (isStrictlyPerfect_iff _).1 (isStrictlyPerfect_restrict j hR)
  -- Represent the lift by a chain map near `x`.
  obtain ⟨W, j', _, hyW, c, hc⟩ := exists_restrict_mapDerivedCategory_eq hRb' hRfl'
    (F₁.inv.app R ≫ h ≫ F₁.hom.app Q₂) y
  obtain ⟨w, hw⟩ := Scheme.Hom.mem_opensRange.mp hyW
  let := HasDerivedCategory.standard W.Modules
  have hc := @hc _
  let F₂ := (restrictFunctor j').mapDerivedCategoryFactors
  let G := U.ι.derivedRestrict ⋙ j.derivedRestrict ⋙ j'.derivedRestrict
  let u₁ := (F₂.inv.app _ ≫ j'.derivedRestrict.map (F₁.inv.app R)) ≫
    j'.derivedRestrict.map (j.derivedRestrict.map k)
  let u₂ := (F₂.inv.app _ ≫ j'.derivedRestrict.map (F₁.inv.app Q₂)) ≫
    j'.derivedRestrict.map (j.derivedRestrict.map g₂)
  have hu : Q.map c ≫ u₂ = u₁ ≫ (G.mapTriangle.obj T).mor₁ := by
    have hQc : Q.map c = F₂.inv.app _ ≫
        j'.derivedRestrict.map (F₁.inv.app R ≫ h ≫ F₁.hom.app Q₂) ≫ F₂.hom.app _ := by
      rw [hc, Iso.inv_hom_id_app_assoc]
    simp only [hQc, u₁, u₂, G, Functor.mapTriangle_obj, Triangle.mk_mor₁, Functor.comp_map,
      Category.assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp, hh]
  obtain ⟨f₃, hf₃⟩ := exists_homologyEpiIsoAbove_mappingCone _ (G.map_distinguished T hT) u₁
    (MorphismProperty.RespectsIso.precomp _ _ _
      (Functor.homologyEpiIsoAbove_map_of_rightTExact (restrictFunctor j').mapDerivedCategory
        (Functor.homologyEpiIsoAbove_map_of_rightTExact (restrictFunctor j).mapDerivedCategory
          hk)))
    u₂ (MorphismProperty.RespectsIso.precomp _ _ _
      (Functor.homologyEpiIsoAbove_map_of_rightTExact (restrictFunctor j').mapDerivedCategory
        (Functor.homologyEpiIsoAbove_map_of_rightTExact (restrictFunctor j).mapDerivedCategory
          hg₂)))
    c hu
  refine ⟨W, j' ≫ j ≫ U.ι, inferInstance, Scheme.Hom.mem_opensRange.mpr ⟨w, by simp [hw, hy]⟩,
    _, (isStrictlyPerfect _).prop_mappingCone c
      (isStrictlyPerfect_restrict j' (isStrictlyPerfect_restrict j hR))
      (isStrictlyPerfect_restrict j' (isStrictlyPerfect_restrict j hQ₂)), _,
    MorphismProperty.RespectsIso.postcomp _ (j'.derivedRestrict.map
      ((Scheme.Hom.derivedRestrictComp j U.ι _ rfl).hom.app T.obj₃) ≫
        (Scheme.Hom.derivedRestrictComp j' (j ≫ U.ι) _ rfl).hom.app T.obj₃) f₃ hf₃⟩

/-- **Triangles of `m`-pseudo-coherent objects** (Stacks, Section 20.47). In a
distinguished triangle `K ⟶ L ⟶ M ⟶ K[1]` of `D(𝒪_X)`, if `K` and `M` are `m`-pseudo-coherent,
then so is `L`. -/
theorem isPseudoCoherentGE_obj₂ {T : Triangle (DerivedCategory X.Modules)}
    (hT : T ∈ distTriang _) {m : ℤ} (h₁ : isPseudoCoherentGE X m T.obj₁)
    (h₃ : isPseudoCoherentGE X m T.obj₃) : isPseudoCoherentGE X m T.obj₂ :=
  isPseudoCoherentGE_obj₃ (inv_rot_of_distTriang _ hT)
    ((isPseudoCoherentGE_shift_iff T.obj₃ (-1) m (m + 1) (by omega)).2 h₃) h₁

/-- At each fixed level, pseudo-coherence is closed under extensions, hence finite sums. -/
instance {m : ℤ} : (isPseudoCoherentGE X m).IsTriangulatedClosed₂ :=
  .mk' fun _ hT h₁ h₃ ↦ isPseudoCoherentGE_obj₂ hT h₁ h₃

/-- **Triangles of `m`-pseudo-coherent objects** (Stacks, Section 20.47). In a
distinguished triangle `K ⟶ L ⟶ M ⟶ K[1]` of `D(𝒪_X)`, if `L` is `(m + 1)`-pseudo-coherent and
`M` is `m`-pseudo-coherent, then `K` is `(m + 1)`-pseudo-coherent. -/
theorem isPseudoCoherentGE_obj₁ {T : Triangle (DerivedCategory X.Modules)}
    (hT : T ∈ distTriang _) {m : ℤ} (h₂ : isPseudoCoherentGE X (m + 1) T.obj₂)
    (h₃ : isPseudoCoherentGE X m T.obj₃) : isPseudoCoherentGE X (m + 1) T.obj₁ :=
  (isPseudoCoherentGE_shift_iff T.obj₁ 1 (m + 1) m rfl).1
    (isPseudoCoherentGE_obj₃ (rot_of_distTriang _ hT) h₂ h₃)

end Triangle

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.PseudoCoherence

open _root_.AlgebraicGeometry Scheme.Modules

universe w u

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]

/-- A pseudo-coherent object of `D(𝒪_X)` is `m`-pseudo-coherent for every `m`. -/
theorem IsPseudoCoherentComplex.isPseudoCoherentGE {E : DerivedCategory X.Modules}
    (h : IsPseudoCoherentComplex E) (m : ℤ) : isPseudoCoherentGE X m E := by
  intro x
  obtain ⟨U, hx, P, ⟨b, hb⟩, hfree, ⟨e⟩⟩ := isPseudoCoherentComplex_iff.1 h x
  let := HasDerivedCategory.standard U.toScheme.Modules
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  refine ⟨U, hx, _, isStrictlyPerfect_stupidTrunc_embeddingUpIntGE b (n + 1) (fun i _ ↦ ?_), _,
    MorphismProperty.RespectsIso.postcomp _ e.inv _
      (homologyEpiIsoAbove_Q_map_ιStupidTrunc P (n + 1))⟩
  obtain ⟨I, _, ⟨e'⟩⟩ := hfree i
  exact (isFiniteLocallyFree U).prop_of_iso e'.symm (isFiniteLocallyFree_free U I)

end TauCeti.AlgebraicGeometry.PseudoCoherence
