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
(`AlgebraicGeometry.Scheme.Hom.isIso_of_preconnectedSpace_of_comp_eq_id`). More generally,
uniqueness holds for morphisms invariant under an endomorphism `φ` of `X` if `X` has no nontrivial
open and closed subset stable under `φ`
(`TauCeti.AlgebraicGeometry.ext_of_comp_eq_self_of_formallyUnramified`), since the subset where `f`
and `g` agree is stable. Under a cancellation hypothesis, this subset is also stable for morphisms
commuting with `φ` and an endomorphism of `Y`
(`TauCeti.AlgebraicGeometry.preimage_eq_self_of_forall_comp_eq_iff_range_subset`).

If `s` is not separated, the equalizer is still open
(`TauCeti.AlgebraicGeometry.exists_isOpen_forall_comp_eq_iff_range_subset`). Therefore the points of
an unramified scheme, separated or not, with values in a separably closed field `Ω` do not change
when `Ω` is replaced by an `Ω`-algebra with connected spectrum
(`CategoryTheory.Over.specOverMap_comp_bijective_of_isSepClosed`).

## References

* The Stacks Project, [Tag 024T](https://stacks.math.columbia.edu/tag/024T).
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

variable {W X Y Z : Scheme.{u}}

/-- **Two morphisms into an unramified scheme agree on an open subset.** If `f, g : X ⟶ Y` lie over
the same morphism to `Z`, there is an open subset `E` of `X` such that a morphism `q : W ⟶ X`
satisfies `q ≫ f = q ≫ g` if and only if its image lies in `E`. -/
theorem exists_isOpen_forall_comp_eq_iff_range_subset {f g : X ⟶ Y} (s : Y ⟶ Z)
    [FormallyUnramified s] [LocallyOfFiniteType s] (h : f ≫ s = g ≫ s) :
    ∃ E : Set X, IsOpen E ∧ ∀ {W : Scheme.{u}} (q : W ⟶ X), q ≫ f = q ≫ g ↔ Set.range q ⊆ E := by
  -- the equalizer is an open subscheme of `X`
  have : IsOpenImmersion (equalizer.ι f g) :=
    MorphismProperty.of_isPullback (isPullback_equalizer_diagonal s h).flip inferInstance
  refine ⟨Set.range (equalizer.ι f g), (equalizer.ι f g).isOpenEmbedding.isOpen_range,
    fun {W} q ↦ ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩⟩
  · rintro _ ⟨w, rfl⟩
    exact ⟨equalizer.lift q hq w, by rw [← Scheme.Hom.comp_apply, equalizer.lift_ι]⟩
  · rw [← IsOpenImmersion.lift_fac (equalizer.ι f g) q hq, Category.assoc, Category.assoc,
      equalizer.condition]

/-- **Two morphisms into a separated unramified scheme agree on an open and closed subset.** If
`f, g : X ⟶ Y` lie over the same morphism to `Z`, there is an open and closed subset `E` of `X` such
that a morphism `q : W ⟶ X` satisfies `q ≫ f = q ≫ g` if and only if its image lies in `E`. -/
theorem exists_isClopen_forall_comp_eq_iff_range_subset {f g : X ⟶ Y} (s : Y ⟶ Z) [IsSeparated s]
    [FormallyUnramified s] [LocallyOfFiniteType s] (h : f ≫ s = g ≫ s) :
    ∃ E : Set X, IsClopen E ∧ ∀ {W : Scheme.{u}} (q : W ⟶ X), q ≫ f = q ≫ g ↔ Set.range q ⊆ E := by
  obtain ⟨E, hE, hEq⟩ := exists_isOpen_forall_comp_eq_iff_range_subset s h
  -- `E` is the image of the equalizer, which is a closed subscheme of `X`
  have := isClosedImmersion_equalizer_ι s h
  have hrange : E = Set.range (equalizer.ι f g) := by
    let U : X.Opens := ⟨E, hE⟩
    refine ((Scheme.Opens.range_ι U).symm.subset.trans ?_).antisymm
      ((hEq _).1 (equalizer.condition f g))
    rintro _ ⟨y, rfl⟩
    exact ⟨equalizer.lift U.ι ((hEq U.ι).2 (Scheme.Opens.range_ι U).subset) y, by
      rw [← Scheme.Hom.comp_apply, equalizer.lift_ι]⟩
  exact ⟨E, ⟨hrange ▸ (equalizer.ι f g).isClosedEmbedding.isClosed_range, hE⟩, hEq⟩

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

/-- **The points of an unramified `K`-scheme do not change beyond a separably closed field.** Let `X`
be unramified and locally of finite type over `Spec K`, for example étale, and let `τ : Ω → M` be a
homomorphism of `K`-algebras from a separably closed field `Ω` to a ring `M` with connected spectrum,
for example a domain. Then the map `X(Ω) → X(M)` is bijective. For a field `M` this is
`AlgebraicGeometry.bijective_homMk_comp_of_formallyUnramified`. -/
theorem _root_.CategoryTheory.Over.specOverMap_comp_bijective_of_isSepClosed {K Ω M : Type u}
    [CommRing K] [Field Ω] [Algebra K Ω] [IsSepClosed Ω] [CommRing M] [Algebra K M]
    [ConnectedSpace (Spec (.of M))] (X : Over (Spec (.of K))) [FormallyUnramified X.hom]
    [LocallyOfFiniteType X.hom] (τ : Ω →ₐ[K] M) :
    Function.Bijective fun P : X.AlgPoints Ω ↦ (specOverMap τ ≫ P : X.AlgPoints M) := by
  let j (p : PrimeSpectrum M) : M →ₐ[K] p.asIdeal.ResidueField := IsScalarTower.toAlgHom K M _
  have h (p : PrimeSpectrum M) : Function.Bijective fun P : X.AlgPoints Ω ↦
      (specOverMap (j p) ≫ specOverMap τ ≫ P : X.AlgPoints p.asIdeal.ResidueField) := by
    simpa only [Over.homMk_eta, specOverMap_comp, Category.assoc] using
      bijective_homMk_comp_of_formallyUnramified X (specOverMap ((j p).comp τ)).left
        (Spec.algebraMap K Ω) (Over.w (specOverMap ((j p).comp τ)))
  let p₀ : PrimeSpectrum M := Classical.arbitrary (Spec (.of M))
  refine ⟨fun P Q hPQ ↦ (h p₀).injective congr(specOverMap (j p₀) ≫ $hPQ), fun Q ↦ ?_⟩
  -- `P p` is the point in `Ω` that agrees with `Q` at `p`.
  choose P hP using fun p ↦ (h p).surjective (specOverMap (j p) ≫ Q)
  -- A point `R` in `Ω` agrees with `Q` on an open subset `E R`, on which `P` has the value `R`.
  choose E hE hEq using fun R : X.AlgPoints Ω ↦ exists_isOpen_forall_comp_eq_iff_range_subset
    X.hom ((Over.w (specOverMap τ ≫ R)).trans (Over.w Q).symm)
  have hPE (R : X.AlgPoints Ω) : P ⁻¹' {R} = E R := by
    ext p
    have hp : Set.range (specOverMap (j p)).left ⊆ E R ↔ p ∈ E R := by
      rw [specOverMap_left]
      exact (congrArg (· ⊆ E R) (PrimeSpectrum.residueField_comap p)).to_iff.trans
        Set.singleton_subset_iff
    refine Iff.trans ⟨?_, fun hR ↦ (h p).injective ((hP p).trans (Over.OverMorphism.ext hR.symm))⟩
      ((hEq R _).trans hp)
    rintro rfl
    exact congr(($(hP p)).left)
  have : PreconnectedSpace (PrimeSpectrum M) :=
    inferInstanceAs (PreconnectedSpace (Spec (.of M)))
  have hconst : IsLocallyConstant P := IsLocallyConstant.iff_isOpen_fiber.2 fun R ↦ hPE R ▸ hE R
  have huniv : E (P p₀) = Set.univ := by
    rw [← hPE]
    exact Set.eq_univ_of_forall fun p ↦ hconst.apply_eq_of_preconnectedSpace p p₀
  refine ⟨P p₀, Over.OverMorphism.ext ?_⟩
  simpa using (hEq (P p₀) (𝟙 _)).2 (huniv ▸ Set.subset_univ _)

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

end AlgebraicGeometry.Scheme.Hom
