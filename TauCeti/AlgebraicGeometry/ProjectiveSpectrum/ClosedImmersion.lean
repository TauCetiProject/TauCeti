/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import TauCeti.LinearAlgebra.SymmetricAlgebra.GradedMap
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Maps
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic

/-!
# Surjective graded ring homomorphisms induce closed immersions of `Proj`

A surjective homomorphism `f : A →+* B` of `ℕ`-graded rings preserving degrees induces a closed
immersion `Proj B ⟶ Proj A`: the projective spectrum of a graded quotient is a closed subscheme.
On the standard chart `D₊(s)` of `Proj A`, for `s` homogeneous of positive degree, the morphism
`Proj.map f` restricts to `Spec B_{(f s)} ⟶ Spec A_{(s)}`, which is `Spec` of the induced map of
homogeneous localizations, and that map is surjective
(`HomogeneousLocalization.Away.map_surjective_of_grade_subset_range`). Being a closed immersion is
local on the target. Since `Proj` only sees positive degrees, it suffices that every homogeneous
element of `B` of positive degree lies in the image of `f`; the degree-zero part of `B` may be
larger than the image of that of `A`.

In particular, if the degree-one part of a graded `R`-algebra `A` generates every homogeneous
element of positive degree, then the symmetric algebra `Sym_R M` of any module `M` mapping onto a
generating set of degree-one elements maps onto `A` in positive degrees
(`SymmetricAlgebra.gradedLift`), so `Proj A` is a closed subscheme of the projective space
`Proj (Sym_R M)`. When `M` is a finite `R`-module, `Proj (Sym_R M)` is proper over `Spec R`
(`TauCeti.SymmetricAlgebra.projToSpec`). This is how the projective spectrum of a graded algebra
generated in degree one, for instance a section ring of a divisor on a curve after passing to a
Veronese subring, becomes a closed subscheme of a projective space. Generation is only needed in
positive degrees: the degree-zero part of the section ring `⨁ₙ L(nD)` over `R = k` is the field of
constants, which is larger than `k` when `k` is not algebraically closed in the function field.

For a surjection of graded algebras the image is the projective zero locus of
the kernel. On points, `AlgebraicGeometry.Proj.map_asHomogeneousIdeal` identifies
the homogeneous ideal of the image point with the inverse image of the prime.

## Main results

* `AlgebraicGeometry.Proj.range_map_of_surjective` identifies the image of the
  projective map of a graded surjection with the zero locus of its kernel.
* `AlgebraicGeometry.Proj.isClosedImmersion_map_of_grade_subset_range`: `Proj.map f` is a closed
  immersion for every graded ring homomorphism `f` whose image contains every homogeneous element
  of positive degree.
* `AlgebraicGeometry.Proj.isClosedImmersion_map`: `Proj.map f` is a closed immersion for every
  surjective graded ring homomorphism `f`.
* `AlgebraicGeometry.Proj.isClosedImmersion_map_gradedLift`: if degree-one elements `f m`,
  `m ∈ M`, generate every homogeneous element of positive degree of a graded `R`-algebra `A`, then
  `Proj A` is a closed subscheme of `Proj (Sym_R M)`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Exercise II.3.12(a).
-/

public section

open CategoryTheory HomogeneousLocalization

namespace AlgebraicGeometry.Proj

universe u

variable {A B σ τ : Type u} [CommRing A] [CommRing B] [SetLike σ A] [SetLike τ B]
  [AddSubgroupClass σ A] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

/-- **A graded ring homomorphism surjective in positive degrees induces a closed immersion of
projective spectra**: if the image of `f : 𝒜 →+*ᵍ ℬ` contains every homogeneous element of `ℬ` of
positive degree, then `Proj.map f : Proj ℬ ⟶ Proj 𝒜` is a closed immersion. The containment
`ℬ₊ ≤ 𝒜₊.map f` needed to form `Proj.map f` always holds for such an `f`
(`HomogeneousIdeal.irrelevant_le_map_of_grade_subset_range`). -/
theorem isClosedImmersion_map_of_grade_subset_range (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (hsurj : ∀ i, 0 < i → (ℬ i : Set B) ⊆ Set.range f) : IsClosedImmersion (map f hf) := by
  -- the standard charts `D₊(s)`, for `s` homogeneous of positive degree, cover `Proj 𝒜`
  have hU : ⨆ s : Σ i : ℕ+, 𝒜 i, basicOpen 𝒜 (s.2 : A) = ⊤ :=
    (iSup_congr fun s ↦ (opensRange_awayι 𝒜 _ s.2.property s.1.pos).symm).trans
      (affineOpenCover 𝒜).openCover.iSup_opensRange
  refine IsZariskiLocalAtTarget.of_iSup_eq_top _ hU fun ⟨i, s, hs⟩ ↦ ?_
  -- over `D₊(s)`, the morphism is the restriction `D₊(f s) ⟶ D₊(s)`
  rw [← Scheme.Hom.resLE_eq_morphismRestrict,
    Scheme.Hom.resLE_congr (e₁ := rfl) (e₂ := map_preimage_basicOpen f hf s)
      (P := @IsClosedImmersion)]
  -- in the charts `D₊(f s) ≅ Spec B_{(f s)}` and `D₊(s) ≅ Spec A_{(s)}`, it is `Spec` of the
  -- induced map of homogeneous localizations
  have key : (basicOpenIsoSpec ℬ (f s) (Graded.map_mem f hs) i.pos).inv ≫
      (map f hf).resLE (basicOpen 𝒜 s) (basicOpen ℬ (f s)) (map_preimage_basicOpen f hf s).ge ≫
        (basicOpenIsoSpec 𝒜 s hs i.pos).hom = Spec.map (CommRingCat.ofHom (Away.map f s)) := by
    rw [← cancel_mono (awayι 𝒜 s hs i.pos), ← awayι_comp_map f hf i.pos s hs,
      ← basicOpenIsoSpec_inv_ι, ← basicOpenIsoSpec_inv_ι, Category.assoc, Category.assoc,
      Iso.hom_inv_id_assoc, Scheme.Hom.resLE_comp_ι, Category.assoc]
  have := IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (Away.map f s))
    (Away.map_surjective_of_grade_subset_range hsurj hs i.pos)
  rw [← key, MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion),
    MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion)] at this
  exact this

/-- **A surjective graded ring homomorphism induces a closed immersion of projective spectra**:
if `f : 𝒜 →+*ᵍ ℬ` is surjective, then `Proj.map f : Proj ℬ ⟶ Proj 𝒜` is a closed immersion. The
containment `ℬ₊ ≤ 𝒜₊.map f` needed to form `Proj.map f` always holds for a surjective `f`
(`HomogeneousIdeal.irrelevant_le_map_of_surjective`). -/
theorem isClosedImmersion_map (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (hsurj : Function.Surjective f) : IsClosedImmersion (map f hf) :=
  isClosedImmersion_map_of_grade_subset_range f hf fun _ _ ↦ hsurj.range_eq ▸ Set.subset_univ _

/-- **A graded algebra generated in degree one is a closed subscheme of a projective space**: if
`f : M →ₗ[R] 𝒜 1` is a linear map whose values generate every homogeneous element of positive
degree of the graded `R`-algebra `A` as an `R`-algebra, then the projective spectrum of `A` is a
closed subscheme of `Proj (Sym_R M)`, via the morphism induced by the graded lift `Sym_R M → A`
of `f`. -/
theorem isClosedImmersion_map_gradedLift {R M : Type u} [CommRing R] [AddCommMonoid M]
    [Module R M] [Algebra R A] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] {f : M →ₗ[R] 𝒜 1}
    (hf : ∀ i, 0 < i → (𝒜 i : Set A) ⊆ Algebra.adjoin R (Set.range fun m ↦ (f m : A))) :
    IsClosedImmersion (map (SymmetricAlgebra.gradedLift R 𝒜 f)
      (HomogeneousIdeal.irrelevant_le_map_of_grade_subset_range _ fun i hi ↦
        (hf i hi).trans (SymmetricAlgebra.adjoin_range_subset_range_gradedLift R 𝒜 f))) :=
  isClosedImmersion_map_of_grade_subset_range _ _ fun i hi ↦
    (hf i hi).trans (SymmetricAlgebra.adjoin_range_subset_range_gradedLift R 𝒜 f)

end AlgebraicGeometry.Proj

namespace AlgebraicGeometry.Proj

open _root_.ProjectiveSpectrum HomogeneousIdeal

variable {A B σ τ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

/-- The point map on projective spectra pulls homogeneous primes back along the graded map. -/
@[simp]
theorem map_asHomogeneousIdeal (f : 𝒜 →+*ᵍ ℬ)
    (hf : irrelevant ℬ ≤ (irrelevant 𝒜).map f) (y : ProjectiveSpectrum ℬ) :
    (Proj.map f hf y : ProjectiveSpectrum 𝒜).asHomogeneousIdeal =
      y.asHomogeneousIdeal.comap f := by
  exact ProjectiveSpectrum.comapFun_asHomogeneousIdeal f hf y

/-- The inverse image of a projective zero locus is cut out by the images of its equations. -/
theorem preimage_map_zeroLocus (f : 𝒜 →+*ᵍ ℬ)
    (hf : irrelevant ℬ ≤ (irrelevant 𝒜).map f) (I : Ideal A) :
    Proj.map f hf ⁻¹' (zeroLocus 𝒜 I) = zeroLocus ℬ (I.map f.toRingHom) := by
  refine Set.ext fun (y : ProjectiveSpectrum ℬ) ↦ ?_
  refine (mem_zeroLocus 𝒜 (Proj.map f hf y) I).trans ?_
  rw [map_asHomogeneousIdeal f hf y]
  refine Iff.trans ?_ (mem_zeroLocus ℬ y _).symm
  exact (Ideal.map_le_iff_le_comap (f := f.toRingHom) (I := I)
    (K := y.asHomogeneousIdeal.toIdeal)).symm

/-- The projective image of a graded surjection is cut out by its kernel. -/
theorem range_map_of_surjective (f : 𝒜 →+*ᵍ ℬ) (hs : Function.Surjective f) :
    Set.range (Proj.map f (irrelevant_le_map_of_surjective f hs)) =
      zeroLocus 𝒜 (RingHom.ker f.toRingHom) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    let y' : ProjectiveSpectrum ℬ := y
    have hy : y' ∈ zeroLocus ℬ ((RingHom.ker f.toRingHom).map f.toRingHom) := by
      rw [RingHom.map_ker]
      exact (mem_zeroLocus ℬ y' (⊥ : Ideal B)).mpr
        (bot_le : (⊥ : Ideal B) ≤ y'.asHomogeneousIdeal.toIdeal)
    exact (Set.ext_iff.mp (preimage_map_zeroLocus f _ _) y).mpr hy
  · intro hx
    -- The carrier of Proj is the projective spectrum. Give the point its
    -- spectrum type to use the prime and relevance projections.
    let x' : ProjectiveSpectrum 𝒜 := x
    have hle : RingHom.ker f.toRingHom ≤ x'.asHomogeneousIdeal.toIdeal :=
      (mem_zeroLocus _ x' _).mp hx
    have he := (Ideal.comap_map_of_surjective f.toRingHom hs x'.asHomogeneousIdeal.toIdeal).trans
      (sup_eq_left.mpr hle)
    have := x'.isPrime
    have hprime := Ideal.map_isPrime_of_surjective hs hle
    have hn : ¬ irrelevant ℬ ≤ x'.asHomogeneousIdeal.map f := by
      intro h
      obtain ⟨i, hi, s, hsi, hsx⟩ := x'.exists_le_mem_notMem 1
      refine hsx ?_
      have hm := h (mem_irrelevant_of_mem ℬ (by omega : 0 < i) (Graded.map_mem f hsi))
      rw [← HomogeneousIdeal.mem_iff, HomogeneousIdeal.toIdeal_map] at hm
      rw [← HomogeneousIdeal.mem_iff, ← he, Ideal.mem_comap]
      exact hm
    refine ⟨⟨x'.asHomogeneousIdeal.map f, hprime, hn⟩, ?_⟩
    apply ProjectiveSpectrum.ext
    rw [map_asHomogeneousIdeal f]
    apply HomogeneousIdeal.ext
    rw [HomogeneousIdeal.toIdeal_comap, HomogeneousIdeal.toIdeal_map]
    exact he

end AlgebraicGeometry.Proj
