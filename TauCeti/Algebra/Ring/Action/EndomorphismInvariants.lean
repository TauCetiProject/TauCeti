/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Action.Subobjects
public import Mathlib.Algebra.Ring.Subring.Basic
public import TauCeti.Algebra.Ring.Action.Invariant

/-!
# Endomorphism-fixed and group-invariant subrings under a range-factoring endomorphism

Let `ι : R →+* S` be an injective ring homomorphism intertwined with ring endomorphisms
`φR : R →+* R` and `φS : S →+* S` (`φS.comp ι = ι.comp φR`) such that `Set.range φS ⊆ Set.range ι`
(for example, the inclusion `ι : B_cris →+* B_max` of Fontaine's and Colmez's `p`-adic period rings
intertwined with Frobenius, where `φ(B_max) ⊆ ι(B_cris)`).

We prove three structural comparison results at full ring-theoretic generality:

1. **Endomorphism-fixed subrings (`B_max^{φ=1} = ι(B_cris^{φ=1})`):**
   `map_eqLocus_id_eq_of_range_subset` identifies the fixed subring `RingHom.eqLocus φS (.id S)`
   with `(RingHom.eqLocus φR (.id R)).map ι`, yielding the canonical ring isomorphism
   `eqLocusIdEquivOfRangeSubset : RingHom.eqLocus φR (.id R) ≃+* RingHom.eqLocus φS (.id S)`.
2. **Group-invariant subrings (`B_max^{G_K} = ι(B_cris^{G_K})`):**
   when a monoid `G` acts on `R` and `S` by ring endomorphisms commuting with `ι` and `φS`, `φS`
   is injective, and `φR` maps `FixedPoints.subring R G` surjectively onto itself (for instance,
   the Witt-vector Frobenius automorphism on `K_0 = B_cris^{G_K}`),
   `map_fixedPoints_subring_eq_of_range_subset` identifies `FixedPoints.subring S G` with
   `(FixedPoints.subring R G).map ι`, yielding `fixedPointsSubringEquivOfRangeSubset`.
3. **Transfer of fundamental exact sequences:**
   for any map `j : S → D` and subset `D₀ : Set D` (such as `B_max → B_dR` and `B_dR⁺`), the
   surjectivity of `RingHom.eqLocus φS (.id S)` onto `D` modulo `D₀` and the identification of
   elements landing in `D₀` with the image of a base map `f : F → R` (such as `ℚ_p → B_cris`) are
   each equivalent to the corresponding property for `RingHom.eqLocus φR (.id R)`.

## Main definitions

* `TauCeti.eqLocusIdEquivOfRangeSubset`: the canonical ring isomorphism
  `RingHom.eqLocus φR (.id R) ≃+* RingHom.eqLocus φS (.id S)`.
* `TauCeti.fixedPointsSubringEquivOfRangeSubset`: the canonical ring isomorphism
  `FixedPoints.subring R G ≃+* FixedPoints.subring S G`.

## Main results

* `TauCeti.map_eqLocus_id_eq_of_range_subset`:
  `(RingHom.eqLocus φR (.id R)).map ι = RingHom.eqLocus φS (.id S)`.
* `TauCeti.map_fixedPoints_subring_eq_of_range_subset`:
  `(FixedPoints.subring R G).map ι = FixedPoints.subring S G`.
* `TauCeti.exists_eqLocus_sub_mem_iff_of_range_subset`,
  `TauCeti.forall_exists_eqLocus_sub_mem_iff_of_range_subset`: equivalence of surjectivity onto
  `D ⧸ D₀` from `RingHom.eqLocus φR (.id R)` and from `RingHom.eqLocus φS (.id S)`.
* `TauCeti.forall_mem_range_of_eqLocus_mem_iff_of_range_subset`: equivalence of the kernel
  identification `eqLocus ∩ j⁻¹(D₀) ⊆ range f` between `R` and `S`.

## References

* J.-M. Fontaine, *Le corps des périodes `p`-adiques*, Astérisque 223 (1994).
* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  148 (1998), §III.
* X. Caruso, *An introduction to `p`-adic period rings*, arXiv:1908.08424 (2019).
-/

public section

namespace TauCeti

section EndomorphismFixed

variable {R S : Type*} [Ring R] [Ring S]

/-- If `ι : R →+* S` is injective, intertwines `φR : R →+* R` with `φS : S →+* S`, and satisfies
`Set.range φS ⊆ Set.range ι`, then the `φS`-fixed subring of `S` equals the image under `ι` of the
`φR`-fixed subring of `R`. -/
theorem map_eqLocus_id_eq_of_range_subset (ι : R →+* S) (hι : Function.Injective ι)
    {φR : R →+* R} {φS : S →+* S} (hcomm : φS.comp ι = ι.comp φR)
    (hrange : Set.range φS ⊆ Set.range ι) :
    (RingHom.eqLocus φR (.id R)).map ι = RingHom.eqLocus φS (.id S) := by
  ext s
  simp only [Subring.mem_map, RingHom.mem_eqLocus, RingHom.id_apply]
  constructor
  · rintro ⟨r, hr, rfl⟩
    simpa [hr] using RingHom.congr_fun hcomm r
  · intro hs
    obtain ⟨r, hr⟩ := hrange ⟨s, hs⟩
    refine ⟨r, hι ?_, hr⟩
    simpa [hr, hs] using (RingHom.congr_fun hcomm r).symm

/-- The canonical ring isomorphism `RingHom.eqLocus φR (.id R) ≃+* RingHom.eqLocus φS (.id S)`
induced by an injective `ι : R →+* S` intertwining `φR` and `φS` with
`Set.range φS ⊆ Set.range ι`. -/
noncomputable def eqLocusIdEquivOfRangeSubset (ι : R →+* S) (hι : Function.Injective ι)
    {φR : R →+* R} {φS : S →+* S} (hcomm : φS.comp ι = ι.comp φR)
    (hrange : Set.range φS ⊆ Set.range ι) :
    RingHom.eqLocus φR (.id R) ≃+* RingHom.eqLocus φS (.id S) :=
  (Subring.equivMapOfInjective (RingHom.eqLocus φR (.id R)) ι hι).trans
    (RingEquiv.subringCongr (map_eqLocus_id_eq_of_range_subset ι hι hcomm hrange))

/-- Coercing `eqLocusIdEquivOfRangeSubset ι hι hcomm hrange x` to `S` gives `ι x`. -/
@[simp]
theorem coe_eqLocusIdEquivOfRangeSubset_apply (ι : R →+* S) (hι : Function.Injective ι)
    {φR : R →+* R} {φS : S →+* S} (hcomm : φS.comp ι = ι.comp φR)
    (hrange : Set.range φS ⊆ Set.range ι) (x : RingHom.eqLocus φR (.id R)) :
    (eqLocusIdEquivOfRangeSubset ι hι hcomm hrange x : S) = ι x := by
  rfl

/-- Applying `ι` to the inverse of `eqLocusIdEquivOfRangeSubset` recovers the element of `S`. -/
@[simp]
theorem map_eqLocusIdEquivOfRangeSubset_symm_apply (ι : R →+* S) (hι : Function.Injective ι)
    {φR : R →+* R} {φS : S →+* S} (hcomm : φS.comp ι = ι.comp φR)
    (hrange : Set.range φS ⊆ Set.range ι) (y : RingHom.eqLocus φS (.id S)) :
    ι ((eqLocusIdEquivOfRangeSubset ι hι hcomm hrange).symm y) = y := by
  rw [← coe_eqLocusIdEquivOfRangeSubset_apply ι hι hcomm hrange, RingEquiv.apply_symm_apply]

end EndomorphismFixed

section GroupInvariants

variable {G R S : Type*} [Monoid G] [Ring R] [Ring S] [MulSemiringAction G R]
  [MulSemiringAction G S]

/-- If `ι : R →+* S` is injective and `G`-equivariant, `φS : S →+* S` is injective, `G`-equivariant,
intertwines `φR` via `φS.comp ι = ι.comp φR` with `Set.range φS ⊆ Set.range ι`, and `φR` maps
`FixedPoints.subring R G` surjectively onto itself, then `FixedPoints.subring S G` equals the image
of `FixedPoints.subring R G` under `ι`. -/
theorem map_fixedPoints_subring_eq_of_range_subset (ι : R →+* S) (hι : Function.Injective ι)
    (hι_smul : ∀ (g : G) (r : R), ι (g • r) = g • ι r)
    {φR : R →+* R} {φS : S →+* S} (hcomm : φS.comp ι = ι.comp φR)
    (hφS_inj : Function.Injective φS) (hφS_smul : ∀ (g : G) (s : S), φS (g • s) = g • φS s)
    (hrange : Set.range φS ⊆ Set.range ι)
    (hsurj : Set.SurjOn φR (FixedPoints.subring R G) (FixedPoints.subring R G)) :
    (FixedPoints.subring R G).map ι = FixedPoints.subring S G := by
  ext s
  simp only [Subring.mem_map, FixedPoints.mem_subring]
  constructor
  · rintro ⟨r, hr, rfl⟩ g
    rw [← hι_smul, hr g]
  · intro hs
    obtain ⟨r, hr⟩ := hrange ⟨s, rfl⟩
    have hrG : r ∈ FixedPoints.subring R G := fun g ↦
      hι (by rw [hι_smul, hr, ← hφS_smul, hs g])
    obtain ⟨y, hyG, hy⟩ := hsurj hrG
    refine ⟨y, hyG, hφS_inj ?_⟩
    simpa [hy, hr] using RingHom.congr_fun hcomm y

/-- The canonical ring isomorphism `FixedPoints.subring R G ≃+* FixedPoints.subring S G` induced by
`ι` when a `G`-equivariant injective endomorphism `φS` factors through `ι` and `φR` is surjective
on `FixedPoints.subring R G`. -/
noncomputable def fixedPointsSubringEquivOfRangeSubset (ι : R →+* S) (hι : Function.Injective ι)
    (hι_smul : ∀ (g : G) (r : R), ι (g • r) = g • ι r)
    {φR : R →+* R} {φS : S →+* S} (hcomm : φS.comp ι = ι.comp φR)
    (hφS_inj : Function.Injective φS) (hφS_smul : ∀ (g : G) (s : S), φS (g • s) = g • φS s)
    (hrange : Set.range φS ⊆ Set.range ι)
    (hsurj : Set.SurjOn φR (FixedPoints.subring R G) (FixedPoints.subring R G)) :
    FixedPoints.subring R G ≃+* FixedPoints.subring S G :=
  (Subring.equivMapOfInjective (FixedPoints.subring R G) ι hι).trans
    (RingEquiv.subringCongr
      (map_fixedPoints_subring_eq_of_range_subset ι hι hι_smul hcomm hφS_inj hφS_smul hrange hsurj))

/-- Coercing `fixedPointsSubringEquivOfRangeSubset ... x` to `S` gives `ι x`. -/
@[simp]
theorem coe_fixedPointsSubringEquivOfRangeSubset_apply (ι : R →+* S) (hι : Function.Injective ι)
    (hι_smul : ∀ (g : G) (r : R), ι (g • r) = g • ι r)
    {φR : R →+* R} {φS : S →+* S} (hcomm : φS.comp ι = ι.comp φR)
    (hφS_inj : Function.Injective φS) (hφS_smul : ∀ (g : G) (s : S), φS (g • s) = g • φS s)
    (hrange : Set.range φS ⊆ Set.range ι)
    (hsurj : Set.SurjOn φR (FixedPoints.subring R G) (FixedPoints.subring R G))
    (x : FixedPoints.subring R G) :
    (fixedPointsSubringEquivOfRangeSubset ι hι hι_smul hcomm hφS_inj hφS_smul hrange hsurj x :
      S) = ι x := by
  rfl

/-- Applying `ι` to the inverse of `fixedPointsSubringEquivOfRangeSubset` recovers the element of
`S`. -/
@[simp]
theorem map_fixedPointsSubringEquivOfRangeSubset_symm_apply (ι : R →+* S)
    (hι : Function.Injective ι) (hι_smul : ∀ (g : G) (r : R), ι (g • r) = g • ι r)
    {φR : R →+* R} {φS : S →+* S} (hcomm : φS.comp ι = ι.comp φR)
    (hφS_inj : Function.Injective φS) (hφS_smul : ∀ (g : G) (s : S), φS (g • s) = g • φS s)
    (hrange : Set.range φS ⊆ Set.range ι)
    (hsurj : Set.SurjOn φR (FixedPoints.subring R G) (FixedPoints.subring R G))
    (y : FixedPoints.subring S G) :
    ι ((fixedPointsSubringEquivOfRangeSubset ι hι hι_smul hcomm hφS_inj hφS_smul hrange
      hsurj).symm y) = y := by
  rw [← coe_fixedPointsSubringEquivOfRangeSubset_apply ι hι hι_smul hcomm hφS_inj hφS_smul
      hrange hsurj, RingEquiv.apply_symm_apply]

end GroupInvariants

section ExactSequenceTransfer

variable {R S D : Type*} [Ring R] [Ring S]

/-- Under `map_eqLocus_id_eq_of_range_subset`, a class `β : D` modulo a subset `D₀ : Set D` (such as
a subring or filtration piece) is represented by an element of `RingHom.eqLocus φR (.id R)` if and
only if it is represented by an element of `RingHom.eqLocus φS (.id S)`. -/
theorem exists_eqLocus_sub_mem_iff_of_range_subset [Sub D] (ι : R →+* S) (hι : Function.Injective ι)
    {φR : R →+* R} {φS : S →+* S} (hcomm : φS.comp ι = ι.comp φR)
    (hrange : Set.range φS ⊆ Set.range ι) (j : S → D) (D₀ : Set D) (β : D) :
    (∃ x ∈ RingHom.eqLocus φR (.id R), j (ι x) - β ∈ D₀) ↔
      ∃ y ∈ RingHom.eqLocus φS (.id S), j y - β ∈ D₀ := by
  rw [← map_eqLocus_id_eq_of_range_subset ι hι hcomm hrange]
  simp only [Subring.mem_map]
  exact ⟨fun ⟨x, hx, hβ⟩ ↦ ⟨ι x, ⟨x, hx, rfl⟩, hβ⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, hβ⟩ ↦ ⟨x, hx, hβ⟩⟩

/-- Surjectivity onto `D` modulo `D₀` from `RingHom.eqLocus φR (.id R)` (via `j ∘ ι`) is
equivalent to surjectivity from `RingHom.eqLocus φS (.id S)` (via `j`). -/
theorem forall_exists_eqLocus_sub_mem_iff_of_range_subset [Sub D] (ι : R →+* S)
    (hι : Function.Injective ι) {φR : R →+* R} {φS : S →+* S} (hcomm : φS.comp ι = ι.comp φR)
    (hrange : Set.range φS ⊆ Set.range ι) (j : S → D) (D₀ : Set D) :
    (∀ β : D, ∃ x ∈ RingHom.eqLocus φR (.id R), j (ι x) - β ∈ D₀) ↔
      ∀ β : D, ∃ y ∈ RingHom.eqLocus φS (.id S), j y - β ∈ D₀ :=
  forall_congr' fun β ↦ exists_eqLocus_sub_mem_iff_of_range_subset ι hι hcomm hrange j D₀ β

/-- Under `map_eqLocus_id_eq_of_range_subset`, every `φR`-fixed element of `R` landing in `D₀`
lies in `Set.range f` if and only if every `φS`-fixed element of `S` landing in `D₀` lies in
`Set.range (ι ∘ f)`. -/
theorem forall_mem_range_of_eqLocus_mem_iff_of_range_subset {F : Type*} (f : F → R)
    (ι : R →+* S) (hι : Function.Injective ι)
    {φR : R →+* R} {φS : S →+* S} (hcomm : φS.comp ι = ι.comp φR)
    (hrange : Set.range φS ⊆ Set.range ι) (j : S → D) (D₀ : Set D) :
    (∀ x ∈ RingHom.eqLocus φR (.id R), j (ι x) ∈ D₀ → x ∈ Set.range f) ↔
      ∀ y ∈ RingHom.eqLocus φS (.id S), j y ∈ D₀ → y ∈ Set.range (ι ∘ f) := by
  rw [← map_eqLocus_id_eq_of_range_subset ι hι hcomm hrange]
  constructor
  · rintro h _ ⟨x, hx, rfl⟩ hj
    obtain ⟨a, rfl⟩ := h x hx hj
    exact ⟨a, rfl⟩
  · intro h x hx hj
    obtain ⟨a, ha⟩ := h (ι x) ⟨x, hx, rfl⟩ hj
    exact ⟨a, hι ha⟩

end ExactSequenceTransfer

end TauCeti
