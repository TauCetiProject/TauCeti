/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified.Basic
public import TauCeti.AlgebraicGeometry.Scheme.OverPoints
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Equalizer

/-!
# Rigidity of morphisms into an unramified scheme

Let `s : Y ⟶ Z` be separated, unramified and locally of finite type, for instance finite étale.
Two morphisms `f, g : X ⟶ Y` over `Z` agree on an open and closed subscheme of `X`, their
equalizer (`TauCeti.AlgebraicGeometry.exists_isClopen_forall_comp_eq_iff_range_subset`). If `X` is
connected, `f` and `g` are therefore equal as soon as they agree on one nonempty test scheme
`W ⟶ X`, for instance at one residue field point of `X`
(`TauCeti.AlgebraicGeometry.ext_of_preconnectedSpace_of_formallyUnramified`). In particular a
connected separated unramified scheme with a section is the base
(`AlgebraicGeometry.Scheme.Hom.isIso_of_preconnectedSpace_of_comp_eq_id`). Also, lifts of a point
with values in a separably closed field `Ω` along an unramified morphism, separated or not, do not
change when they are pulled back to a connected scheme over `Ω`
(`AlgebraicGeometry.Scheme.Hom.bijective_comp_of_connectedSpace_of_formallyUnramified`). Hence the
points of an unramified scheme with values in `Ω` do not change when `Ω` is replaced by an
`Ω`-algebra with connected spectrum
(`CategoryTheory.Over.specOverMap_comp_bijective_of_isSepClosed`).

More generally, uniqueness holds for morphisms invariant under an endomorphism `φ` of `X` if `X` has
no nontrivial open and closed subset stable under `φ`
(`TauCeti.AlgebraicGeometry.ext_of_comp_eq_self_of_formallyUnramified`), since the subset where `f`
and `g` agree is stable. Under a cancellation hypothesis, this subset is also stable for morphisms
commuting with `φ` and an endomorphism of `Y`
(`TauCeti.AlgebraicGeometry.preimage_eq_self_of_forall_comp_eq_iff_range_subset`).

## References

* The Stacks Project, [Tag 024T](https://stacks.math.columbia.edu/tag/024T).
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

variable {W X Y Z : Scheme.{u}}

/-- **Two morphisms into a separated unramified scheme agree on an open and closed subset.** If
`f, g : X ⟶ Y` lie over the same morphism to `Z`, there is an open and closed subset `E` of `X` such
that a morphism `q : W ⟶ X` satisfies `q ≫ f = q ≫ g` if and only if its image lies in `E`. -/
theorem exists_isClopen_forall_comp_eq_iff_range_subset {f g : X ⟶ Y} (s : Y ⟶ Z) [IsSeparated s]
    [FormallyUnramified s] [LocallyOfFiniteType s] (h : f ≫ s = g ≫ s) :
    ∃ E : Set X, IsClopen E ∧ ∀ {W : Scheme.{u}} (q : W ⟶ X), q ≫ f = q ≫ g ↔ Set.range q ⊆ E := by
  -- the equalizer is an open and closed subscheme of `X`
  have := isClosedImmersion_equalizer_ι s h
  have : IsOpenImmersion (equalizer.ι f g) :=
    MorphismProperty.of_isPullback (isPullback_equalizer_diagonal s h).flip inferInstance
  refine ⟨Set.range (equalizer.ι f g), ⟨(equalizer.ι f g).isClosedEmbedding.isClosed_range,
    (equalizer.ι f g).isOpenEmbedding.isOpen_range⟩, fun {W} q ↦ ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩⟩
  · rintro _ ⟨w, rfl⟩
    exact ⟨equalizer.lift q hq w, by rw [← Scheme.Hom.comp_apply, equalizer.lift_ι]⟩
  · rw [← IsOpenImmersion.lift_fac (equalizer.ι f g) q hq, Category.assoc, Category.assoc,
      equalizer.condition]

/-- **The subset where two equivariant morphisms agree is stable.** Let `f, g : X ⟶ Y` commute with
endomorphisms `φ` of `X` and `ψ` of `Y`, and let `E` be the subset of `X` where they agree, as in
`exists_isClopen_forall_comp_eq_iff_range_subset`. If `ψ` can be cancelled from equalities between
restrictions of `f ≫ ψ` and `g ≫ ψ`, then `E` is stable under `φ`. -/
theorem preimage_eq_self_of_forall_comp_eq_iff_range_subset {φ : X ⟶ X} {ψ : Y ⟶ Y} {f g : X ⟶ Y}
    {E : Set X} (hE : ∀ {W : Scheme.{u}} (q : W ⟶ X), q ≫ f = q ≫ g ↔ Set.range q ⊆ E)
    (hf : φ ≫ f = f ≫ ψ) (hg : φ ≫ g = g ≫ ψ)
    (hψ : ∀ {W : Scheme.{u}} (q : W ⟶ X), q ≫ f ≫ ψ = q ≫ g ≫ ψ → q ≫ f = q ≫ g) :
    φ ⁻¹' E = E := by
  have hmem (x : X) {T : Scheme.{u}} (t : T ⟶ X) (ht : Set.range t = {x}) :
      x ∈ E ↔ t ≫ f = t ≫ g := by rw [hE, ht, Set.singleton_subset_iff]
  ext x
  let t := X.fromSpecResidueField x
  have ht : Set.range (t ≫ φ) = {φ x} := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, X.range_fromSpecResidueField,
      Set.image_singleton]
  rw [Set.mem_preimage, hmem _ (t ≫ φ) ht, hmem x t (X.range_fromSpecResidueField x),
    Category.assoc, Category.assoc, hf, hg]
  exact ⟨hψ t, fun H ↦ by rw [reassoc_of% H]⟩

/-- **Rigidity of invariant morphisms.** Let `φ` be an endomorphism of `X` such that the only open
and closed subsets of `X` stable under `φ` are `∅` and `X`, and let `Y ⟶ Z` be separated, unramified
and locally of finite type. Two morphisms `X ⟶ Y` over the same morphism to `Z` which are invariant
under `φ` are equal if they agree on some nonempty test scheme. -/
theorem ext_of_comp_eq_self_of_formallyUnramified [Nonempty W] {φ : X ⟶ X}
    (hφ : ∀ E : Set X, IsClopen E → φ ⁻¹' E = E → E = ∅ ∨ E = Set.univ) {f g : X ⟶ Y} (s : Y ⟶ Z)
    [IsSeparated s] [FormallyUnramified s] [LocallyOfFiniteType s] (h : f ≫ s = g ≫ s)
    (hf : φ ≫ f = f) (hg : φ ≫ g = g) (q : W ⟶ X) (hq : q ≫ f = q ≫ g) : f = g := by
  -- The two morphisms agree on an open and closed subset stable under `φ`.
  obtain ⟨E, hE, hEq⟩ := exists_isClopen_forall_comp_eq_iff_range_subset s h
  have hstable : φ ⁻¹' E = E := preimage_eq_self_of_forall_comp_eq_iff_range_subset (ψ := 𝟙 Y) hEq
    (by simpa using hf) (by simpa using hg) (by simp)
  obtain rfl | rfl := hφ E hE hstable
  · exact absurd ((hEq q).mp hq (Set.mem_range_self (Classical.arbitrary W))) (Set.notMem_empty _)
  · simpa using (hEq (𝟙 X)).mpr (Set.subset_univ _)

/-- **Morphisms from a connected scheme into a separated unramified scheme are determined on any
nonempty test scheme.** Let `X` be connected and `Y ⟶ Z` separated, unramified and locally of finite
type. Two morphisms `X ⟶ Y` over the same morphism to `Z` are equal if they agree on some nonempty
test scheme. Neither a reduced source nor a dominant test morphism is needed. -/
theorem ext_of_preconnectedSpace_of_formallyUnramified [PreconnectedSpace X] [Nonempty W]
    {f g : X ⟶ Y} (s : Y ⟶ Z) [IsSeparated s] [FormallyUnramified s] [LocallyOfFiniteType s]
    (h : f ≫ s = g ≫ s) (q : W ⟶ X) (hq : q ≫ f = q ≫ g) : f = g :=
  ext_of_comp_eq_self_of_formallyUnramified (φ := 𝟙 X) (fun _ hE _ ↦ isClopen_iff.mp hE) s h
    (Category.id_comp f) (Category.id_comp g) q hq

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- **A connected separated unramified scheme with a section is the base.** If `X` is connected and
`f : X ⟶ Y` is separated, unramified and locally of finite type, then `f` is an isomorphism as soon
as it has a section. Neither scheme needs to be reduced. -/
theorem isIso_of_preconnectedSpace_of_comp_eq_id [PreconnectedSpace X] (f : X ⟶ Y) [IsSeparated f]
    [FormallyUnramified f] [LocallyOfFiniteType f] (σ : Y ⟶ X) (hσ : σ ≫ f = 𝟙 Y) : IsIso f := by
  cases isEmpty_or_nonempty Y
  · infer_instance
  · exact ⟨σ, ext_of_preconnectedSpace_of_formallyUnramified f (by simp [hσ]) σ
      (by simp [reassoc_of% hσ]), hσ⟩

/-- **Lifts of a separably closed point along an unramified morphism do not change when they are
pulled back to a connected scheme.** Let `f : X ⟶ Y` be formally unramified and locally of finite
type (for instance étale), `s : Spec Ω ⟶ Y` with `Ω` separably closed and `φ : T ⟶ Spec Ω` with `T`
connected. Then `u ↦ φ ≫ u` is a bijection from the lifts of `s` to `X` onto the lifts of `φ ≫ s`.
Here `T` need not be reduced and `f` need not be separated. For `T` the spectrum of a field this is
`AlgebraicGeometry.Scheme.Hom.bijective_comp_of_formallyUnramified`. -/
theorem bijective_comp_of_connectedSpace_of_formallyUnramified (f : X ⟶ Y) [FormallyUnramified f]
    [LocallyOfFiniteType f] {Ω : Type u} [Field Ω] [IsSepClosed Ω] {T : Scheme.{u}}
    [ConnectedSpace T] (φ : T ⟶ Spec (.of Ω)) (s : Spec (.of Ω) ⟶ Y) :
    Function.Bijective fun u : {u : Spec (.of Ω) ⟶ X // u ≫ f = s} ↦
      (⟨φ ≫ u.val, by simp [u.property]⟩ : {v : T ⟶ X // v ≫ f = φ ≫ s}) := by
  -- restrict to the residue field at a point of `T`
  let i : Spec (.of (T.residueField (Classical.arbitrary T))) ⟶ T := T.fromSpecResidueField _
  have hb := f.bijective_comp_of_formallyUnramified (i ≫ φ) s
  refine ⟨fun u v h ↦ hb.injective (Subtype.ext ?_), fun ⟨v, hv⟩ ↦ ?_⟩
  · simpa only [Category.assoc] using congr(i ≫ ($h).val)
  obtain ⟨⟨u, hu⟩, hu'⟩ := hb.surjective ⟨i ≫ v, by rw [Category.assoc, Category.assoc, hv]⟩
  have hiu : i ≫ φ ≫ u = i ≫ v := by simpa only [Category.assoc] using congrArg Subtype.val hu'
  -- `φ ≫ u` and `v` are morphisms into the fibre of `f` over `s`, which is separated over `Spec Ω`
  have : FormallyUnramified (pullback.snd f s) :=
    MorphismProperty.of_isPullback (P := @FormallyUnramified.{u}) (.of_hasPullback f s) ‹_›
  have : IsSeparated (pullback.snd f s) := .of_locallyQuasiFinite_of_discreteTopology _
  have h : pullback.lift (φ ≫ u) φ (by rw [Category.assoc, hu]) = pullback.lift v φ hv :=
    ext_of_preconnectedSpace_of_formallyUnramified (pullback.snd f s) (by simp) i
      (by ext1 <;> simp [hiu])
  exact ⟨⟨u, hu⟩, Subtype.ext (by simpa using congr($h ≫ pullback.fst f s))⟩

end AlgebraicGeometry.Scheme.Hom

namespace CategoryTheory.Over

open TauCeti.AlgebraicGeometry

/-- **The points of an unramified `K`-scheme do not change beyond a separably closed field.** Let
`X` be unramified and locally of finite type over `Spec K`, for example étale, and let `τ : Ω → M`
be a homomorphism of `K`-algebras from a separably closed field `Ω` to a ring `M` with connected
spectrum, for example a domain. Then the map `X(Ω) → X(M)` is bijective. This is
`AlgebraicGeometry.Scheme.Hom.bijective_comp_of_connectedSpace_of_formallyUnramified` for the
structure morphism of `X`, stated for schemes over `Spec K`. For a field `M` it is
`AlgebraicGeometry.bijective_homMk_comp_of_formallyUnramified`. -/
theorem specOverMap_comp_bijective_of_isSepClosed {K Ω M : Type u}
    [CommRing K] [Field Ω] [Algebra K Ω] [IsSepClosed Ω] [CommRing M] [Algebra K M]
    [ConnectedSpace (Spec (.of M))] (X : Over (Spec (.of K))) [FormallyUnramified X.hom]
    [LocallyOfFiniteType X.hom] (τ : Ω →ₐ[K] M) :
    Function.Bijective fun P : X.AlgPoints Ω ↦ (specOverMap τ ≫ P : X.AlgPoints M) := by
  have hb := X.hom.bijective_comp_of_connectedSpace_of_formallyUnramified (T := Spec (.of M))
    (specOverMap τ).left (Spec.algebraMap K Ω)
  refine ⟨fun P Q h ↦ Over.OverMorphism.ext ?_, fun Q ↦ ?_⟩
  · exact congrArg Subtype.val <| hb.injective (a₁ := ⟨P.left, by simp⟩) (a₂ := ⟨Q.left, by simp⟩)
      (Subtype.ext <| by simpa using congrArg CommaMorphism.left h)
  · obtain ⟨⟨l, hl⟩, h⟩ :=
      hb.surjective ⟨Q.left, by simpa using (Over.w (specOverMap τ)).symm⟩
    exact ⟨Over.homMk l (by simpa using hl), Over.OverMorphism.ext <| by
      simpa using congrArg Subtype.val h⟩

end CategoryTheory.Over
