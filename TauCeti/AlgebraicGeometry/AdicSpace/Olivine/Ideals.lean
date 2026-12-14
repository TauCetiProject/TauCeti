/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Olivine.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Specialization

import TauCeti.RingTheory.Huber.OpenIdeal

/-!
# The deformation ideal of the olivine spectrum

A point `x = (|·|ʰ, |·|ᵃ)` of Gleason's olivine spectrum `Spo(A, A⁺)` carries two prime ideals
(Gleason, Definition 2.4):

* the *specialization ideal* `sp(x) = {b ∈ A⁺ : |b|ʰ < 1}`. It depends only on the image `h(x)`
  in `Spa(A, A⁺)`, and is `TauCeti.ValuationSpectrum.specialization x.toSpa`, a point of the
  reduction spectrum `V(A°° ∩ A⁺) ⊆ Spec A⁺`;
* for `x` in the bounded locus `Spo(A, A⁺)†`, where `|A|ᵃ ≤ 1`, the *deformation ideal*
  `def(x) = {b ∈ A : |b|ᵃ < 1}`, the centre of the rank-at-most-one component on `A`. This file
  constructs it.

A bounded point is discrete or formal (`TauCeti.OlivineSpectrum.IsFormal`, that is, d-analytic).
The deformation ideal tells the two kinds apart: it is the support of `x` exactly when `x` is
discrete.
It always contains the topologically nilpotent elements, so over a Huber ring it is an open prime
of `A`. Its trace on `A⁺` lies in `sp(x)`, because a strict inequality at the vertical generization
`|·|ᵃ` persists at `|·|ʰ`. The locus where `b ∈ def(x)` is the trace on the bounded locus of the
analytic localization `N(b ≪ 1)`, so it is open. The deformation ideal is natural in the pair
`(A, A⁺)`.

## Main definitions

* `TauCeti.OlivineSpectrum.deformation`: the deformation ideal `def : Spo(A, A⁺)† → Spec A`.

## Main results

* `TauCeti.OlivineSpectrum.deformation_asIdeal_eq_supp_iff`: `def(x)` is the support of `x`
  exactly when `x` is discrete.
* `TauCeti.OlivineSpectrum.isFormal_iff_deformation_asIdeal_ne_supp`: a bounded point is formal
  exactly when `def(x)` is strictly larger than its support.
* `TauCeti.OlivineSpectrum.isOpen_deformation_asIdeal`: over a Huber ring `def(x)` is open.
* `TauCeti.OlivineSpectrum.deformation_asIdeal_comap_le_specialization`: `def(x) ∩ A⁺ ⊆ sp(x)`.
* `TauCeti.OlivineSpectrum.deformation_preimage_zeroLocus_singleton`: the locus `b ∈ def(x)` is
  the trace of `N(b ≪ 1)` on the bounded locus.
* `TauCeti.OlivineSpectrum.deformation_comap`: naturality of `def`.

## References

* I. Gleason, *Specialization maps for Scholze's category of diamonds*, arXiv:2012.05483,
  §2.1, Definition 2.4.
-/

public section

namespace TauCeti

open ValuationSpectrum Topology Huber

namespace OlivineSpectrum

variable {A : Type*} [CommRing A] [TopologicalSpace A] {Aplus : Subring A}

/-! ### The deformation ideal -/

/-- The **deformation ideal** `def(x) = {b ∈ A : |b|ᵃ < 1}` of a bounded point `x` of the olivine
spectrum (Gleason, Definition 2.4): the centre on `A` of its rank-at-most-one component, a prime of
`A` because `|A|ᵃ ≤ 1`. -/
noncomputable def deformation (x : boundedLocus Aplus) : PrimeSpectrum A :=
  ⟨Valuation.centerIdeal A (x : OlivineSpectrum Aplus).generization.valuation
      (mem_boundedLocus_iff.mp x.property),
    Valuation.isPrime_centerIdeal _⟩

/-- `b ∈ def(x)` exactly when `|b|ᵃ < 1`. -/
@[simp]
theorem mem_deformation_asIdeal_iff (x : boundedLocus Aplus) (b : A) :
    b ∈ (deformation x).asIdeal ↔ (x : OlivineSpectrum Aplus).generization.valuation b < 1 :=
  Valuation.mem_centerIdeal

/-- Off the deformation ideal, the rank-at-most-one component of a bounded point takes the
value `1`. -/
theorem notMem_deformation_asIdeal_iff (x : boundedLocus Aplus) (b : A) :
    b ∉ (deformation x).asIdeal ↔ (x : OlivineSpectrum Aplus).generization.valuation b = 1 :=
  Valuation.notMem_centerIdeal_iff

/-- The support of a bounded point is contained in its deformation ideal. -/
theorem supp_le_deformation_asIdeal (x : boundedLocus Aplus) :
    (x : OlivineSpectrum Aplus).point.supp ≤ (deformation x).asIdeal := fun b hb ↦ by
  rw [← (x : OlivineSpectrum Aplus).supp_generization, mem_supp_iff_valuation_eq_zero] at hb
  rw [mem_deformation_asIdeal_iff, hb]
  exact zero_lt_one

/-- **The deformation ideal detects discreteness.** It is the support of a bounded point exactly
when the point is discrete; at a formal point it is strictly larger. -/
theorem deformation_asIdeal_eq_supp_iff (x : boundedLocus Aplus) :
    (deformation x).asIdeal = (x : OlivineSpectrum Aplus).point.supp ↔
      (x : OlivineSpectrum Aplus).IsDiscrete := by
  set y : OlivineSpectrum Aplus := ↑x
  rw [isDiscrete_iff_generization_valuation_eq_zero_or_eq_one]
  refine ⟨fun h b ↦ ?_, fun h ↦ le_antisymm (fun b hb ↦ ?_) (supp_le_deformation_asIdeal x)⟩
  · -- `b` lies in `def(x) = supp(x)` or has value `1`
    rw [← mem_supp_iff_valuation_eq_zero, y.supp_generization, ← h,
      ← notMem_deformation_asIdeal_iff]
    exact em _
  · -- a value below `1` of a trivial valuation is `0`
    rw [← y.supp_generization, mem_supp_iff_valuation_eq_zero]
    exact (h b).resolve_right ((mem_deformation_asIdeal_iff x b).mp hb).ne

/-- The deformation ideal of a bounded point contains every topologically nilpotent element of
`A`, since the rank-at-most-one component is continuous. -/
theorem mem_deformation_asIdeal_of_isTopologicallyNilpotent (x : boundedLocus Aplus) {b : A}
    (hb : IsTopologicallyNilpotent b) : b ∈ (deformation x).asIdeal :=
  (mem_deformation_asIdeal_iff x b).mpr <|
    (x : OlivineSpectrum Aplus).generization_valuation_lt_one_of_isTopologicallyNilpotent hb

/-- **Over a Huber ring the deformation ideal is open**: it is a prime containing every
topologically nilpotent element. -/
theorem isOpen_deformation_asIdeal [IsTopologicalRing A] [IsHuberRing A] (x : boundedLocus Aplus) :
    IsOpen ((deformation x).asIdeal : Set A) :=
  (isOpen_iff_setOf_isTopologicallyNilpotent_subset_of_isRadical
    (deformation x).isPrime.isRadical).mpr fun _ hb ↦
      mem_deformation_asIdeal_of_isTopologicallyNilpotent x hb

/-- **The deformation ideal lies under the specialization ideal**: `def(x) ∩ A⁺ ⊆ sp(x)`. A strict
inequality `|b|ᵃ < 1` at the vertical generization persists at `|·|ʰ`. -/
theorem deformation_asIdeal_comap_le_specialization (x : boundedLocus Aplus) :
    (deformation x).asIdeal.comap Aplus.subtype ≤
      (specialization (x : OlivineSpectrum Aplus).toSpa : PrimeSpectrum Aplus).asIdeal := by
  intro b hb
  set y : OlivineSpectrum Aplus := ↑x
  rw [Ideal.mem_comap, Subring.coe_subtype, mem_deformation_asIdeal_iff] at hb
  rw [mem_specialization_asIdeal_iff, coe_toSpa]
  by_contra! hle
  have := valuation_le_of_specializes_of_supp_eq y.generization_specializes y.supp_generization
    (f := 1) (g := (b : A)) (by rwa [map_one])
  rw [map_one] at this
  exact this.not_gt hb

/-- **The locus `b ∈ def(x)` is the analytic localization `N(b ≪ 1)`**, traced on the bounded
locus. In particular it is open. -/
theorem deformation_preimage_zeroLocus_singleton (b : A) :
    deformation ⁻¹' PrimeSpectrum.zeroLocus {b} =
      (Subtype.val ⁻¹' analyticLocalization Aplus b 1 : Set (boundedLocus Aplus)) := by
  ext x
  rw [Set.mem_preimage, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff, SetLike.mem_coe,
    mem_deformation_asIdeal_iff, Set.mem_preimage, mem_analyticLocalization_iff, map_one]

/-- The points of the bounded locus whose deformation ideal contains `b` form an open set. -/
theorem isOpen_deformation_preimage_zeroLocus_singleton (b : A) :
    IsOpen (deformation ⁻¹' PrimeSpectrum.zeroLocus {b} : Set (boundedLocus Aplus)) := by
  rw [deformation_preimage_zeroLocus_singleton]
  exact (isOpen_analyticLocalization b 1).preimage continuous_subtypeVal

/-- A bounded point is formal exactly when its deformation ideal is strictly larger than its
support. -/
theorem isFormal_iff_deformation_asIdeal_ne_supp (x : boundedLocus Aplus) :
    (x : OlivineSpectrum Aplus).IsFormal ↔
      (deformation x).asIdeal ≠ (x : OlivineSpectrum Aplus).point.supp := by
  rw [isFormal_iff, Ne, deformation_asIdeal_eq_supp_iff, and_iff_right x.property]

/-! ### Naturality -/

section Functoriality

variable {B : Type*} [CommRing B] [TopologicalSpace B] {Bplus : Subring B}

/-- **Naturality of the deformation ideal**: `def(Spo(φ)(y))` is the pullback of `def(y)` along
`φ`. -/
theorem deformation_comap (φ : A →+* B) (hφ : Continuous φ) (hplus : ∀ a ∈ Aplus, φ a ∈ Bplus)
    (y : boundedLocus Bplus) :
    deformation ⟨comap φ hφ hplus y, comap_mem_boundedLocus φ hφ hplus y.property⟩ =
      PrimeSpectrum.comap φ (deformation y) := by
  ext a
  rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, mem_deformation_asIdeal_iff,
    mem_deformation_asIdeal_iff, comap_generization]
  exact (valuation_map_lt_one_iff rfl a).symm

end Functoriality

end OlivineSpectrum

end TauCeti
