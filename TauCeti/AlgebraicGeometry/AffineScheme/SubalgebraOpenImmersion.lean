/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.RingTheory.Localization.Away.FiniteType

/-!
# Quasi-compact opens of finite type remain open in spectra of subalgebras

Let `R` be a `k`-algebra and `W ⊆ Spec R` a quasi-compact open which is locally of finite type
over `k`. Then there is a finite set `s ⊆ R` such that for every `k`-subalgebra `A` of `R`
containing `s`, the composite `W → Spec R → Spec A` is an open immersion whose image has inverse
image exactly `W` in `Spec R`. Since `R` is the directed union of its finitely generated
`k`-subalgebras containing `s`, `W` is thereby an open subscheme of `Spec A` for a cofinal family
of finite-type `k`-subalgebras `A ⊆ R`.

Over `k = ℤ`, this is the step of absolute Noetherian approximation in which an affine chart
`Spec R` is replaced by the spectrum of a finitely generated ring while keeping a given
quasi-affine open of finite type over `ℤ` open.

## Main results

* `AlgebraicGeometry.Scheme.Opens.exists_finset_isOpenImmersion_ι_comp_SpecMap_val`: the open
  immersion and the inverse image of its range, for all `k`-subalgebras containing a finite set.

## References

* The Stacks Project, Lemma 32.5.1 (Tag 01Z7).
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

namespace Scheme.Opens

/-- If an open `W` of `Spec R` is locally of finite type over `k`, then the localization of `R`
at every `f` with `D(f) ⊆ W` is of finite type over `k`. -/
lemma finiteType_localizationAway_of_basicOpen_le (W : (Spec (.of R)).Opens)
    [LocallyOfFiniteType (W.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap k R)))] {f : R}
    (hf : PrimeSpectrum.basicOpen f ≤ W) : Algebra.FiniteType k (Localization.Away f) := by
  let φ := CommRingCat.ofHom (algebraMap R (Localization.Away f))
  have hrange : Set.range (Spec.map φ) ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨q, rfl⟩
    exact hf ((PrimeSpectrum.localization_away_comap_range (Localization.Away f) f).le ⟨q, rfl⟩)
  have hfac := IsOpenImmersion.lift_fac W.ι (Spec.map φ) hrange
  have : LocallyOfFiniteType (IsOpenImmersion.lift W.ι (Spec.map φ) hrange) := by
    have : LocallyOfFiniteType (IsOpenImmersion.lift W.ι (Spec.map φ) hrange ≫ W.ι) := by
      rw [hfac]
      infer_instance
    exact locallyOfFiniteType_of_comp _ W.ι
  have : LocallyOfFiniteType
      (Spec.map (CommRingCat.ofHom (algebraMap k (Localization.Away f)))) := by
    rw [IsScalarTower.algebraMap_eq k R (Localization.Away f), CommRingCat.ofHom_comp,
      Spec.map_comp, ← hfac, Category.assoc]
    infer_instance
  exact RingHom.finiteType_algebraMap.mp (HasRingHomProperty.Spec_iff.mp this)

/-- Let `W ⊆ Spec R` be a quasi-compact open which is locally of finite type over `k`. Then there
is a finite set `s ⊆ R` such that for every `k`-subalgebra `A` of `R` containing `s`, the
composite `W → Spec R → Spec A` is an open immersion, and the inverse image in `Spec R` of its
image is `W`. Stacks, Lemma 32.5.1 (01Z7). -/
@[stacks 01Z7]
theorem exists_finset_isOpenImmersion_ι_comp_SpecMap_val (W : (Spec (.of R)).Opens)
    (hW : IsCompact (W : Set (Spec (.of R))))
    [LocallyOfFiniteType (W.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap k R)))] :
    ∃ s : Finset R, ∀ A : Subalgebra k R, (s : Set R) ⊆ A →
      IsOpenImmersion (W.ι ≫ Spec.map (CommRingCat.ofHom (A.val : A →+* R))) ∧
        Spec.map (CommRingCat.ofHom (A.val : A →+* R)) ⁻¹'
          Set.range (W.ι ≫ Spec.map (CommRingCat.ofHom (A.val : A →+* R))) = W := by
  classical
  -- Write `W` as a finite union of basic opens `D(f)`, `f ∈ t`.
  obtain ⟨t, ht⟩ := PrimeSpectrum.isCompact_isOpen_iff.mp ⟨hW, W.isOpen⟩
  have hmem (x : Spec (.of R)) : x ∈ W ↔ ∃ f ∈ t, x ∈ PrimeSpectrum.basicOpen f := by
    rw [← SetLike.mem_coe, ← ht]
    -- `x ∈ D(f)` unfolds to `f ∉ x.asIdeal` on the points of `Spec R`.
    exact not_congr (PrimeSpectrum.mem_zeroLocus (x := x) _) |>.trans <| by
      simp only [Set.not_subset, Finset.mem_coe]
      rfl
  have hle (f : t) : PrimeSpectrum.basicOpen (f : R) ≤ W := fun x hx ↦
    (hmem x).mpr ⟨f, f.property, hx⟩
  have := fun f : t ↦ finiteType_localizationAway_of_basicOpen_le (k := k) W (hle f)
  choose s hs using fun f : t ↦ Localization.exists_finset_bijective_awayMap_val_of_finiteType
    (k := k) (f : R)
  refine ⟨t ∪ Finset.univ.biUnion s, fun A hA ↦ ?_⟩
  let j := CommRingCat.ofHom (A.val : A →+* R)
  have htA (f : t) : (f : R) ∈ A := hA (Finset.mem_union_left _ f.property)
  -- The image of `x ∈ Spec R` lies in `D(f) ⊆ Spec A` iff `x ∈ D(f) ⊆ Spec R`.
  have hj (f : t) (x : Spec (.of R)) :
      Spec.map j x ∈ PrimeSpectrum.basicOpen (⟨f, htA f⟩ : A) ↔
        x ∈ PrimeSpectrum.basicOpen (f : R) :=
    Iff.rfl
  have hrange : Set.range (W.ι ≫ Spec.map j) ⊆
      (⨆ f : t, PrimeSpectrum.basicOpen (⟨f, htA f⟩ : A) : (Spec (.of A)).Opens) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨f, hf, hx⟩ := (hmem x.val).mp x.property
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨f, hf⟩, (hj ⟨f, hf⟩ x.val).mpr hx⟩
  have hopen : IsOpenImmersion (W.ι ≫ Spec.map j) := by
    refine IsZariskiLocalAtTarget.of_range_subset_iSup (P := @IsOpenImmersion) _ hrange
      fun f ↦ ?_
    have hsA : (s f : Set R) ⊆ A := fun a ha ↦
      hA (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ _, ha⟩))
    have := (isIso_SpecMap_morphismRestrict_basicOpen_iff j ⟨f, htA f⟩).mpr
      (hs f A (htA f) hsA)
    have : IsOpenImmersion ((W.ι ∣_ (Spec.map j ⁻¹ᵁ _)) ≫
        (Spec.map j ∣_ PrimeSpectrum.basicOpen (⟨f, htA f⟩ : A))) := inferInstance
    exact morphismRestrict_comp W.ι (Spec.map j) _ ▸ this
  refine ⟨hopen, Set.Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  -- If `x` has the same image as `y ∈ D(f) ⊆ W`, then `x ∈ D(f)` as well.
  obtain ⟨y, hy⟩ := hx
  obtain ⟨f, hf, hyf⟩ := (hmem y.val).mp y.property
  have hxf : Spec.map j x ∈ PrimeSpectrum.basicOpen (⟨f, htA ⟨f, hf⟩⟩ : A) := by
    rw [← hy]
    exact (hj ⟨f, hf⟩ y.val).mpr hyf
  exact (hmem x).mpr ⟨f, hf, (hj ⟨f, hf⟩ x).mp hxf⟩

end Scheme.Opens

end AlgebraicGeometry
