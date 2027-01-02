/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import TauCeti.RingTheory.RingHom.VCover

import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.PullbackCarrier
import TauCeti.AlgebraicGeometry.ValuativeCriterion.Specializes

/-!
# v-surjective families of schemes

A family of morphisms of schemes `f i : X i ⟶ Y` is *v-surjective* when every morphism
`Spec V ⟶ Y` from the spectrum of a valuation domain lifts to some `X i` after an injective local
homomorphism `V →+* W` to another valuation domain. The rank of the test rings is unrestricted, and
they live in the universe of the schemes. For a morphism of quasi-compact quasi-separated schemes
this is the definition of a v-cover of Bhatt–Scholze; by Rydh, Corollary 2.9, these are his
universally subtrusive morphisms. The coverings of the v-topology on such schemes are the finite
v-surjective families.

The predicate asks for no finiteness and no quasi-compactness, and is therefore not called a cover:
the family of all `Spec 𝒪_{Y, y} ⟶ Y` is v-surjective, but it is in general not a covering for the
fpqc topology or the v-topology. For a single morphism `Spec B ⟶ Spec A` the condition is
`RingHom.IsVCover` for `A →+* B`, see `AlgebraicGeometry.isVSurjective_specMap_iff`. It differs from
`CategoryTheory.Functor.vPrecoverage`, the v-covers of Scholze for categories such as that of
perfectoid spaces: those are defined without valuation rings, by the condition that each
quasi-compact open of the target is a finite union of images of quasi-compact opens of the sources.

A family with target `Spec V`, for a valuation domain `V`, is v-surjective exactly when the
specialization from the generic to the closed point of `Spec V` lifts to some member
(`AlgebraicGeometry.isVSurjective_iff_exists_specializes_of_valuationRing`), and a general family is
v-surjective exactly when its base changes to all such spectra are. Flat morphisms lift
generizations and universally closed morphisms lift specializations, so jointly surjective families
of either kind are v-surjective. A family mixing the two kinds need not be: for a prime `p` of `V`
which is neither zero nor maximal, `Spec V_p ⟶ Spec V` and `Spec (V ⧸ p) ⟶ Spec V` are jointly
surjective and not v-surjective, see the end of this file.

## Main definitions

* `AlgebraicGeometry.IsVSurjective`: the valuative lifting property of a family of morphisms
  with a common target.

## Main results

* `AlgebraicGeometry.IsVSurjective.of_comp_eq_id`, `AlgebraicGeometry.IsVSurjective.of_isIso`: a
  family with a member that has a section, in particular an isomorphism, is v-surjective.
* `AlgebraicGeometry.IsVSurjective.of_refinement`: a family refined by a v-surjective family is
  v-surjective. `AlgebraicGeometry.IsVSurjective.of_comp` is the case of right cancellation, and
  `AlgebraicGeometry.isVSurjective_reindex_iff` that of reindexing.
* `AlgebraicGeometry.IsVSurjective.comp`: v-surjective families compose, and
  `AlgebraicGeometry.IsVSurjective.comp_const`: v-surjective morphisms compose.
* `AlgebraicGeometry.IsVSurjective.of_isPullback`, `AlgebraicGeometry.IsVSurjective.pullback_fst`,
  `AlgebraicGeometry.IsVSurjective.pullback_snd`: v-surjective families are stable under base
  change.
* `AlgebraicGeometry.IsVSurjective.exists_mem_range`: a v-surjective family is jointly
  surjective.
* `AlgebraicGeometry.isVSurjective_specMap_iff`: `Spec.map φ` is v-surjective if and only if
  `φ` is a v-cover of rings, and `AlgebraicGeometry.isVSurjective_iff_isVCover_appTop` is the
  same statement for a morphism of affine schemes and its homomorphism on global sections.
* `AlgebraicGeometry.isVSurjective_iff_exists_specializes_of_valuationRing`,
  `AlgebraicGeometry.isVSurjective_iff_exists_specializes`: the criteria by specializations.
* `AlgebraicGeometry.IsVSurjective.of_flat`: jointly surjective families of flat morphisms are
  v-surjective; in particular so are Zariski, étale and fpqc coverings.
* `AlgebraicGeometry.IsVSurjective.of_universallyClosed`: jointly surjective families of
  universally closed morphisms are v-surjective; in particular so are proper surjections and
  jointly surjective families of closed immersions.
* `AlgebraicGeometry.isVSurjective_sigmaDesc_iff`: a family is v-surjective if and only if the
  morphism from the disjoint union of its members is.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Definition 2.1, Remark 2.2 and Example 2.3.
* D. Rydh, *Submersions and effective descent of étale morphisms*, Bull. Soc. Math. France 138
  (2010), Definition 2.2, Remark 2.5 and Corollary 2.9.
-/

public section

universe u

open CategoryTheory Limits IsLocalRing

namespace AlgebraicGeometry

variable {ι : Type*} {Y : Scheme.{u}} {X : ι → Scheme.{u}} {f : ∀ i, X i ⟶ Y}

/-- A family of morphisms of schemes `f i : X i ⟶ Y` is *v-surjective* if every morphism
`g : Spec V ⟶ Y` from the spectrum of a valuation domain `V` lifts to some `X i` after an
injective local homomorphism `e : V →+* W` to a valuation domain `W`: there is
`h : Spec W ⟶ X i` with `h ≫ f i = Spec.map e ≫ g`. The test rings live in the universe of the
schemes. -/
def IsVSurjective (f : ∀ i, X i ⟶ Y) : Prop :=
  ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] (g : Spec (.of V) ⟶ Y),
    ∃ (i : ι) (W : Type u) (_ : CommRing W) (_ : IsDomain W) (_ : ValuationRing W) (e : V →+* W)
      (h : Spec (.of W) ⟶ X i), Function.Injective e ∧ IsLocalHom e ∧
        h ≫ f i = Spec.map (CommRingCat.ofHom e) ≫ g

/-- Unfolding `AlgebraicGeometry.IsVSurjective`. -/
theorem isVSurjective_iff (f : ∀ i, X i ⟶ Y) :
    IsVSurjective f ↔
      ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] (g : Spec (.of V) ⟶ Y),
        ∃ (i : ι) (W : Type u) (_ : CommRing W) (_ : IsDomain W) (_ : ValuationRing W)
          (e : V →+* W) (h : Spec (.of W) ⟶ X i), Function.Injective e ∧ IsLocalHom e ∧
            h ≫ f i = Spec.map (CommRingCat.ofHom e) ≫ g :=
  Iff.rfl

namespace IsVSurjective

/-- If every morphism from the spectrum of a valuation domain lifts to a member of the family
without enlarging the valuation ring, then the family is v-surjective. -/
theorem of_forall_exists_comp_eq
    (h : ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] (g : Spec (.of V) ⟶ Y),
      ∃ (i : ι) (l : Spec (.of V) ⟶ X i), l ≫ f i = g) :
    IsVSurjective f := by
  intro V _ _ _ g
  obtain ⟨i, l, hl⟩ := h V g
  refine ⟨i, V, ‹_›, ‹_›, ‹_›, RingHom.id V, l, Function.injective_id, inferInstance, ?_⟩
  rw [hl, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]

/-- A family with a member that has a section is v-surjective. -/
theorem of_comp_eq_id (i : ι) (s : Y ⟶ X i) (hs : s ≫ f i = 𝟙 Y) : IsVSurjective f :=
  of_forall_exists_comp_eq fun _ _ _ _ g => ⟨i, g ≫ s, by rw [Category.assoc, hs, Category.comp_id]⟩

/-- A family with a member that is an isomorphism is v-surjective. -/
theorem of_isIso (i : ι) [IsIso (f i)] : IsVSurjective f :=
  of_comp_eq_id i (inv (f i)) (IsIso.inv_hom_id (f i))

/-- A family refined by a v-surjective family is v-surjective: if every member of a v-surjective
family `g` factors through a member of `f`, then `f` is v-surjective. -/
theorem of_refinement {κ : Type*} {Z : κ → Scheme.{u}} {g : ∀ j, Z j ⟶ Y} (hg : IsVSurjective g)
    (H : ∀ j, ∃ (i : ι) (a : Z j ⟶ X i), a ≫ f i = g j) : IsVSurjective f := by
  intro V _ _ _ p
  obtain ⟨j, W, i₁, i₂, i₃, e, h, he, he', hh⟩ := hg V p
  obtain ⟨i, a, ha⟩ := H j
  exact ⟨i, W, i₁, i₂, i₃, e, h ≫ a, he, he', by rw [Category.assoc, ha, hh]⟩

/-- Right cancellation: if the family of composites `g i ≫ f i : Z i ⟶ Y` is v-surjective, then so
is the family `f i : X i ⟶ Y`. -/
theorem of_comp {Z : ι → Scheme.{u}} (g : ∀ i, Z i ⟶ X i)
    (h : IsVSurjective fun i => g i ≫ f i) : IsVSurjective f :=
  h.of_refinement fun i => ⟨i, g i, rfl⟩

/-- v-surjective families compose: if `f i : X i ⟶ Y` is v-surjective and so is
`g i j : Z i j ⟶ X i` for every `i`, then the family of composites `Z i j ⟶ Y` is
v-surjective. -/
protected theorem comp {κ : ι → Type*} {Z : ∀ i, κ i → Scheme.{u}} {g : ∀ i j, Z i j ⟶ X i}
    (hf : IsVSurjective f) (hg : ∀ i, IsVSurjective (g i)) :
    IsVSurjective fun p : Σ i, κ i => g p.1 p.2 ≫ f p.1 := by
  intro V _ _ _ p
  obtain ⟨i, W₁, _, _, _, e₁, h₁, he₁, _, hh₁⟩ := hf V p
  obtain ⟨j, W₂, i₁, i₂, i₃, e₂, h₂, he₂, _, hh₂⟩ := hg i W₁ h₁
  refine ⟨⟨i, j⟩, W₂, i₁, i₂, i₃, e₂.comp e₁, h₂, he₂.comp he₁, inferInstance, ?_⟩
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, ← hh₁, reassoc_of% hh₂]

/-- v-surjective morphisms compose: if `f : X ⟶ Y` and `g : Z ⟶ X` are v-surjective, regarded as
constant families, then so is `g ≫ f`. -/
theorem comp_const {κ : Type*} {X Z : Scheme.{u}} {f : X ⟶ Y} {g : Z ⟶ X}
    (hf : IsVSurjective fun _ : ι => f) (hg : IsVSurjective fun _ : κ => g) :
    IsVSurjective fun _ : ι => g ≫ f :=
  (hf.comp fun _ => hg).of_refinement fun p => ⟨p.1, 𝟙 _, Category.id_comp _⟩

/-- v-surjective families are stable under base change: if every `f' i : X' i ⟶ Y'` is a base
change of `f i : X i ⟶ Y` along `p : Y' ⟶ Y` and `f` is v-surjective, then so is `f'`. -/
theorem of_isPullback {Y' : Scheme.{u}} {p : Y' ⟶ Y} {X' : ι → Scheme.{u}}
    {f' : ∀ i, X' i ⟶ Y'} {q : ∀ i, X' i ⟶ X i} (H : ∀ i, IsPullback (q i) (f' i) (f i) p)
    (hf : IsVSurjective f) : IsVSurjective f' := by
  intro V _ _ _ g
  obtain ⟨i, W, i₁, i₂, i₃, e, h, he, he', hh⟩ := hf V (g ≫ p)
  exact ⟨i, W, i₁, i₂, i₃, e, (H i).lift h (Spec.map (CommRingCat.ofHom e) ≫ g)
    (by rw [hh, Category.assoc]), he, he', (H i).lift_snd _ _ _⟩

/-- The base change of a v-surjective family along `p : Y' ⟶ Y`, in the form
`X i ×[Y] Y' ⟶ Y'`, is v-surjective. -/
theorem pullback_snd (hf : IsVSurjective f) {Y' : Scheme.{u}} (p : Y' ⟶ Y) :
    IsVSurjective fun i => pullback.snd (f i) p :=
  hf.of_isPullback fun i => IsPullback.of_hasPullback (f i) p

/-- The base change of a v-surjective family along `p : Y' ⟶ Y`, in the form
`Y' ×[Y] X i ⟶ Y'`, is v-surjective. -/
theorem pullback_fst (hf : IsVSurjective f) {Y' : Scheme.{u}} (p : Y' ⟶ Y) :
    IsVSurjective fun i => pullback.fst p (f i) :=
  hf.of_isPullback fun i => (IsPullback.of_hasPullback p (f i)).flip

/-- A v-surjective family is jointly surjective. -/
theorem exists_mem_range (hf : IsVSurjective f) (y : Y) : ∃ i, y ∈ Set.range (f i) := by
  -- lift the morphism from the spectrum of the residue field at `y`
  obtain ⟨i, W, _, _, _, e, h, -, -, hh⟩ :=
    hf (IsLocalRing.ResidueField (Y.presheaf.stalk y)) (Y.fromSpecResidueField y)
  let w : Spec (.of W) := closedPoint W
  exact ⟨i, h w, (Scheme.Hom.comp_apply _ _ _).symm.trans <| congr($hh w).trans <|
    (Scheme.Hom.comp_apply _ _ _).trans (Scheme.fromSpecResidueField_apply _ _)⟩

end IsVSurjective

/-- Reindexing a family along a surjection does not affect v-surjectivity. -/
theorem isVSurjective_reindex_iff {κ : Type*} {e : κ → ι} (he : Function.Surjective e) :
    IsVSurjective (fun k => f (e k)) ↔ IsVSurjective f := by
  refine ⟨fun h => h.of_refinement fun k => ⟨e k, 𝟙 _, Category.id_comp _⟩,
    fun h => h.of_refinement fun i => ?_⟩
  obtain ⟨k, rfl⟩ := he i
  exact ⟨k, 𝟙 _, Category.id_comp _⟩

/-- A morphism of affine schemes `Spec.map φ` is v-surjective if and only if `φ` is a v-cover of
rings. The family is constant over a nonempty index type. -/
@[simp]
theorem isVSurjective_specMap_iff [Nonempty ι] {A B : CommRingCat.{u}} (φ : A ⟶ B) :
    IsVSurjective (fun _ : ι => Spec.map φ) ↔ φ.hom.IsVCover := by
  rw [RingHom.isVCover_iff]
  constructor
  · intro H V _ _ _ ψ
    obtain ⟨_, W, i₁, i₂, i₃, e, h, he, he', hh⟩ := H V (Spec.map (CommRingCat.ofHom ψ))
    refine ⟨W, i₁, i₂, i₃, e, (Spec.preimage h).hom, he, he', ?_⟩
    have : φ ≫ Spec.preimage h = CommRingCat.ofHom ψ ≫ CommRingCat.ofHom e :=
      Spec.map_injective <| by rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, hh]
    exact congrArg CommRingCat.Hom.hom this
  · intro H V _ _ _ g
    obtain ⟨W, i₁, i₂, i₃, e, ψ, he, he', hψ⟩ := H V (Spec.preimage g).hom
    refine ⟨Classical.arbitrary ι, W, i₁, i₂, i₃, e, Spec.map (CommRingCat.ofHom ψ), he, he', ?_⟩
    have : φ ≫ CommRingCat.ofHom ψ = Spec.preimage g ≫ CommRingCat.ofHom e :=
      CommRingCat.hom_ext hψ
    rw [← Spec.map_comp, this, Spec.map_comp, Spec.map_preimage]

/-- A morphism of affine schemes is v-surjective if and only if the induced homomorphism on
global sections is a v-cover of rings. The family is constant over a nonempty index type. -/
theorem isVSurjective_iff_isVCover_appTop [Nonempty ι] {X Y : Scheme.{u}}
    [IsAffine X] [IsAffine Y] (f : X ⟶ Y) :
    IsVSurjective (fun _ : ι => f) ↔ f.appTop.hom.IsVCover := by
  rw [← isVSurjective_specMap_iff (ι := ι)]
  exact ⟨.of_isPullback fun _ => .of_horiz_isIso ⟨(Scheme.isoSpec_inv_naturality f).symm⟩,
    .of_isPullback fun _ => .of_horiz_isIso ⟨Scheme.isoSpec_hom_naturality f⟩⟩

/-- A family with target the spectrum of a valuation domain `V` is v-surjective if and only if the
specialization from the generic to the closed point of `Spec V` lifts to some member of the
family. -/
theorem isVSurjective_iff_exists_specializes_of_valuationRing {V : Type u} [CommRing V] [IsDomain V]
    [ValuationRing V] {f : ∀ i, X i ⟶ Spec (.of V)} :
    IsVSurjective f ↔ ∃ (i : ι) (t t' : X i), t ⤳ t' ∧ f i t = (⊥ : PrimeSpectrum V) ∧
      f i t' = closedPoint V := by
  constructor
  · -- lift the identity to `h : Spec W ⟶ X i`; take the images of the generic and the closed point
    intro H
    obtain ⟨i, W, _, _, _, e, h, he, _, hh⟩ := H V (𝟙 _)
    rw [Category.comp_id] at hh
    have hh' (w : Spec (.of W)) : f i (h w) = Spec.map (CommRingCat.ofHom e) w := by
      rw [← Scheme.Hom.comp_apply, hh]
    exact ⟨i, h (⊥ : PrimeSpectrum W), h (closedPoint W),
      (specializes_closedPoint _).map h.continuous,
      (hh' _).trans (PrimeSpectrum.ext (Ideal.comap_bot_of_injective e he)),
      (hh' _).trans (comap_closedPoint e)⟩
  · -- a valuation ring `A` over the specialization gives an extension `V →+* A`, which refines `f`
    rintro ⟨i, t, t', h, ht, ht'⟩
    obtain ⟨A, g, -, hg, hg'⟩ := Scheme.exists_valuationSubring_of_specializes h
    let e : V →+* A := (Spec.preimage (g ≫ f i)).hom
    have he : g ≫ f i = Spec.map (CommRingCat.ofHom e) := (Spec.map_preimage _).symm
    have he' (a : Spec (.of A)) : Spec.map (CommRingCat.ofHom e) a = f i (g a) := by
      rw [← he, Scheme.Hom.comp_apply]
    have hbot : PrimeSpectrum.comap e ⊥ = ⊥ := (he' (⊥ : PrimeSpectrum A)).trans (hg.symm ▸ ht)
    have hinj : Function.Injective e := (RingHom.injective_iff_ker_eq_bot e).mpr <|
      (RingHom.ker_eq_comap_bot e).trans (congrArg PrimeSpectrum.asIdeal hbot)
    have : IsLocalHom e :=
      (isLocalHom_iff_comap_closedPoint e).mpr ((he' (closedPoint A)).trans (hg'.symm ▸ ht'))
    exact ((isVSurjective_specMap_iff (ι := Unit) _).mpr
      (.of_injective_of_isLocalHom hinj)).of_refinement fun _ => ⟨i, g, he⟩

/-- A family `f i : X i ⟶ Y` is v-surjective if and only if, for every morphism
`g : Spec V ⟶ Y` from the spectrum of a valuation domain, the specialization from the generic
to the closed point of `Spec V` lifts to the base change `X i ×[Y] Spec V` of some member of
the family. -/
theorem isVSurjective_iff_exists_specializes :
    IsVSurjective f ↔
      ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] (g : Spec (.of V) ⟶ Y),
        ∃ (i : ι) (t t' : ↥(pullback (f i) g)), t ⤳ t' ∧
          pullback.snd (f i) g t = (⊥ : PrimeSpectrum V) ∧
          pullback.snd (f i) g t' = closedPoint V := by
  refine ⟨fun H V _ _ _ g =>
    isVSurjective_iff_exists_specializes_of_valuationRing.mp (H.pullback_snd g), ?_⟩
  -- a lift of the identity of `Spec V` to the base change is a lift of `g`
  intro H V _ _ _ g
  obtain ⟨i, W, i₁, i₂, i₃, e, h, he, he', hh⟩ :=
    isVSurjective_iff_exists_specializes_of_valuationRing.mpr (H V g) V (𝟙 _)
  refine ⟨i, W, i₁, i₂, i₃, e, h ≫ pullback.fst (f i) g, he, he', ?_⟩
  rw [Category.assoc, pullback.condition, reassoc_of% hh]

namespace IsVSurjective

/-- A jointly surjective family of morphisms all of whose base changes lift generizations is
v-surjective. This applies to flat morphisms, see `AlgebraicGeometry.IsVSurjective.of_flat`. -/
theorem of_universally_generalizingMap
    (hf : ∀ i, (topologically @GeneralizingMap).universally (f i))
    (hs : ∀ y : Y, ∃ i, y ∈ Set.range (f i)) : IsVSurjective f := by
  -- lift the closed point, then the generic point
  rw [isVSurjective_iff_exists_specializes]
  intro V _ _ _ g
  obtain ⟨i, x, hx⟩ := hs (g (closedPoint V))
  obtain ⟨t', -, ht'⟩ :=
    Scheme.Pullback.exists_preimage_pullback (f := f i) (g := g) x (closedPoint V) hx
  obtain ⟨t, ht, ht₀⟩ := hf i _ _ _ (IsPullback.of_hasPullback (f i) g).flip
    (a := t') (b := (⊥ : PrimeSpectrum V)) (ht' ▸ specializes_closedPoint _)
  exact ⟨i, t, t', ht, ht₀, ht'⟩

/-- A jointly surjective family of morphisms all of whose base changes lift specializations is
v-surjective. This applies to universally closed morphisms, see
`AlgebraicGeometry.IsVSurjective.of_universallyClosed`. -/
theorem of_universally_specializingMap
    (hf : ∀ i, (topologically @SpecializingMap).universally (f i))
    (hs : ∀ y : Y, ∃ i, y ∈ Set.range (f i)) : IsVSurjective f := by
  -- lift the generic point, then the closed point
  rw [isVSurjective_iff_exists_specializes]
  intro V _ _ _ g
  obtain ⟨i, x, hx⟩ := hs (g (⊥ : PrimeSpectrum V))
  obtain ⟨t, -, ht⟩ :=
    Scheme.Pullback.exists_preimage_pullback (f := f i) (g := g) x (⊥ : PrimeSpectrum V) hx
  obtain ⟨t', ht', ht'₀⟩ := hf i _ _ _ (IsPullback.of_hasPullback (f i) g).flip
    (a := t) (b := closedPoint V) (ht ▸ specializes_closedPoint _)
  exact ⟨i, t, t', ht', ht, ht'₀⟩

/-- A jointly surjective family of flat morphisms is v-surjective. In particular Zariski, étale
and fpqc coverings are v-surjective. -/
theorem of_flat [∀ i, Flat (f i)] (hs : ∀ y : Y, ∃ i, y ∈ Set.range (f i)) : IsVSurjective f :=
  of_universally_generalizingMap (fun i _ _ _ _ f' h =>
    have : Flat f' := MorphismProperty.of_isPullback h.flip (inferInstance : Flat (f i))
    Flat.generalizingMap f') hs

/-- A jointly surjective family of universally closed morphisms is v-surjective. In particular
proper surjections are v-surjective. The family need not be finite. -/
theorem of_universallyClosed [∀ i, UniversallyClosed (f i)]
    (hs : ∀ y : Y, ∃ i, y ∈ Set.range (f i)) : IsVSurjective f :=
  of_universally_specializingMap (fun _ _ _ _ _ _ h =>
    (UniversallyClosed.universally_isClosedMap _ _ _ h).specializingMap) hs

end IsVSurjective

/-- A family `f i : X i ⟶ Y` is v-surjective if and only if the morphism `∐ X ⟶ Y` from the disjoint
union of its members is, regarded as a constant family over a nonempty index type. -/
@[simp]
theorem isVSurjective_sigmaDesc_iff {κ : Type*} [Nonempty κ] [Small.{u} ι] :
    IsVSurjective (fun _ : κ => Sigma.desc f) ↔ IsVSurjective f := by
  constructor
  · -- compose with the open cover of the disjoint union by its members
    intro H
    have hι : IsVSurjective (Sigma.ι X) :=
      .of_flat fun x => ⟨_, (sigmaOpenCover X).covers x⟩
    exact (H.comp fun _ => hι).of_refinement fun p => ⟨p.2, 𝟙 _, by simp⟩
  · exact fun H => H.of_refinement fun i => ⟨Classical.arbitrary κ, Sigma.ι X i, by simp⟩

/-! ### Examples -/

/-- The identity is v-surjective. -/
example : IsVSurjective fun _ : Unit => 𝟙 Y := .of_isIso ()

/-- Every open cover is v-surjective. -/
example (𝒰 : Y.OpenCover) : IsVSurjective 𝒰.f := .of_flat fun y => ⟨_, 𝒰.covers y⟩

/-- Proper surjections are v-surjective. -/
example {X : Scheme.{u}} (f : X ⟶ Y) [IsProper f] [Surjective f] :
    IsVSurjective fun _ : Unit => f := .of_universallyClosed fun y => ⟨(), f.surjective y⟩

/-- For a prime `p` of a valuation domain `V` which is neither zero nor maximal, for instance the
middle prime of a valuation domain of rank two, the family of `Spec (V ⧸ p) ⟶ Spec V` and
`Spec V_p ⟶ Spec V` is not v-surjective: the zero ideal of `V` is not in the image of the first
morphism, and the maximal ideal is not in the image of the second. The corresponding statement on
rings is `TauCeti.ValuationRing.not_isVCover_quotientMk_prod_algebraMap`. -/
example {V : Type u} [CommRing V] [IsDomain V] [ValuationRing V] (p : Ideal V) [p.IsPrime]
    (hp : p ≠ ⊥) (hp' : p ≠ maximalIdeal V) :
    ¬ IsVSurjective (fun
      | true => Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk p))
      | false => Spec.map (CommRingCat.ofHom (algebraMap V (Localization.AtPrime p))) :
      ∀ b, Spec (bif b then .of (V ⧸ p) else .of (Localization.AtPrime p)) ⟶ Spec (.of V)) := by
  rw [isVSurjective_iff_exists_specializes_of_valuationRing]
  rintro ⟨_ | _, t, t', -, ht, ht'⟩
  · have h : (closedPoint V) ∈ Set.range
        (PrimeSpectrum.comap (algebraMap V (Localization.AtPrime p))) := ⟨t', ht'⟩
    rw [PrimeSpectrum.localization_comap_range _ p.primeCompl] at h
    exact hp' ((le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)).antisymm
      (Set.disjoint_compl_left_iff_subset.mp h))
  · have h : t.asIdeal.comap (Ideal.Quotient.mk p) = ⊥ := congrArg PrimeSpectrum.asIdeal ht
    exact hp (le_bot_iff.mp (h ▸ (Ideal.mk_ker (I := p)).symm.trans_le (Ideal.ker_le_comap _)))

end AlgebraicGeometry
