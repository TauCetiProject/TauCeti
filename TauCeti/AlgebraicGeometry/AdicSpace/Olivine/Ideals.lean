/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Olivine.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Specialization

import TauCeti.RingTheory.Huber.OpenIdeal
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent

/-!
# Formal points and the deformation ideal of the olivine spectrum

A point `x = (|·|ʰ, |·|ᵃ)` of Gleason's olivine spectrum `Spo(A, A⁺)` carries two prime ideals
(Gleason, Definition 2.4):

* the *specialization ideal* `sp(x) = {b ∈ A⁺ : |b|ʰ < 1}`. It depends only on the image `h(x)`
  in `Spa(A, A⁺)`, and is `TauCeti.ValuationSpectrum.specialization x.toSpa`, a point of the
  reduction spectrum `V(A°° ∩ A⁺) ⊆ Spec A⁺`;
* for `x` in the bounded locus `Spo(A, A⁺)†`, where `|A|ᵃ ≤ 1`, the *deformation ideal*
  `def(x) = {b ∈ A : |b|ᵃ < 1}`, the centre of the rank-at-most-one component on `A`. This file
  constructs it.

A bounded point is *formal* when it is d-analytic, that is, not discrete. The deformation ideal
tells the two kinds of bounded points apart: it is the support of `x` exactly when `x` is discrete.
It always contains the topologically nilpotent elements, so over a Huber ring it is an open prime
of `A`. Its trace on `A⁺` lies in `sp(x)`, because a strict inequality at the vertical generization
`|·|ᵃ` persists at `|·|ʰ`. The locus where `b ∈ def(x)` is the trace on the bounded locus of the
analytic localization `N(b ≪ 1)`, so it is open. The deformation ideal is natural in the pair
`(A, A⁺)`.

Whether formal points exist depends on the pair. When every element of `A` is integral, as for
the formal Huber pairs `(A, A)`, the whole olivine spectrum is bounded, so over a Huber ring every
analytic point of `Spa(A, A)` carries a formal point. In the presence of a pseudouniformizer `ϖ`
the bounded locus is empty, since `|ϖ⁻¹|ᵃ > 1`; in particular a Tate pair has no formal points.

## Main definitions

* `TauCeti.OlivineSpectrum.deformation`: the deformation ideal `def : Spo(A, A⁺)† → Spec A`.
* `TauCeti.OlivineSpectrum.IsFormal`: a bounded point that is not discrete.

## Main results

* `TauCeti.OlivineSpectrum.deformation_asIdeal_eq_supp_iff`: `def(x)` is the support of `x`
  exactly when `x` is discrete.
* `TauCeti.OlivineSpectrum.isOpen_deformation_asIdeal`: over a Huber ring `def(x)` is open.
* `TauCeti.OlivineSpectrum.deformation_asIdeal_comap_le_specialization`: `def(x) ∩ A⁺ ⊆ sp(x)`.
* `TauCeti.OlivineSpectrum.deformation_preimage_zeroLocus_singleton`: the locus `b ∈ def(x)` is
  the trace of `N(b ≪ 1)` on the bounded locus.
* `TauCeti.OlivineSpectrum.deformation_comap`: naturality of `def`.
* `TauCeti.OlivineSpectrum.mem_boundedLocus_iff_isDiscrete_or_isFormal`: the bounded locus
  consists of the discrete and the formal points.
* `TauCeti.OlivineSpectrum.exists_isFormal_of_isAnalyticPoint`: if `A⁺ = A`, every analytic point
  of the adic spectrum of a Huber ring carries a formal point.
* `TauCeti.OlivineSpectrum.boundedLocus_eq_empty`: with a pseudouniformizer the bounded locus is
  empty.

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
  rw [isDiscrete_iff, mem_range_trivialSection_iff]
  refine ⟨fun h b ↦ ?_, fun h ↦ le_antisymm (fun b hb ↦ ?_) (supp_le_deformation_asIdeal x)⟩
  · -- every value of `|·|ᵃ` is `0` or `1`
    rw [← valuation_le_iff, ← valuation_le_iff, ← valuation_le_iff, map_zero, map_one,
      nonpos_iff_eq_zero, ← mem_supp_iff_valuation_eq_zero, y.supp_generization, ← h]
    by_cases hb : b ∈ (deformation x).asIdeal
    · exact .inl hb
    · exact .inr ⟨((notMem_deformation_asIdeal_iff x b).mp hb).ge,
        mem_boundedLocus_iff.mp x.property b⟩
  · -- a value below `1` of a trivial valuation is `0`
    rw [mem_deformation_asIdeal_iff] at hb
    rw [← y.supp_generization, mem_supp_iff_valuation_eq_zero]
    rcases h b with h0 | h1
    · rwa [← valuation_le_iff, map_zero, nonpos_iff_eq_zero] at h0
    · rw [← valuation_le_iff, map_one] at h1
      exact absurd h1.1 hb.not_ge

/-- The deformation ideal of a bounded point contains every topologically nilpotent element of
`A`, since the rank-at-most-one component is continuous. -/
theorem mem_deformation_asIdeal_of_isTopologicallyNilpotent (x : boundedLocus Aplus) {b : A}
    (hb : IsTopologicallyNilpotent b) : b ∈ (deformation x).asIdeal :=
  (mem_deformation_asIdeal_iff x b).mpr <|
    ((isContinuous_def _).mp ((mem_spa_iff Aplus _).mp
      (x : OlivineSpectrum Aplus).generization_mem_spa).1).lt_one_of_isTopologicallyNilpotent hb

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

/-! ### Formal points -/

/-- A point of the olivine spectrum is **formal** when it is bounded, `|A|ᵃ ≤ 1`, and d-analytic,
that is, not discrete (Gleason, Definition 2.4). -/
def IsFormal (x : OlivineSpectrum Aplus) : Prop :=
  x ∈ boundedLocus Aplus ∧ ¬ x.IsDiscrete

/-- A point is formal exactly when it is bounded and not discrete. -/
theorem isFormal_iff (x : OlivineSpectrum Aplus) :
    x.IsFormal ↔ x ∈ boundedLocus Aplus ∧ ¬ x.IsDiscrete :=
  Iff.rfl

/-- A discrete point is bounded: its rank-at-most-one component takes only the values `0`
and `1`. -/
theorem IsDiscrete.mem_boundedLocus {x : OlivineSpectrum Aplus} (hx : x.IsDiscrete) :
    x ∈ boundedLocus Aplus := mem_boundedLocus_iff.mpr fun b ↦ by
  rcases (mem_range_trivialSection_iff _).mp ((isDiscrete_iff x).mp hx) b with h0 | h1
  · rw [← valuation_le_iff, map_zero, nonpos_iff_eq_zero] at h0
    rw [h0]
    exact zero_le
  · simpa using (valuation_le_iff _ _ _).mpr h1.2

/-- **The bounded locus consists of the discrete and the formal points.** -/
theorem mem_boundedLocus_iff_isDiscrete_or_isFormal (x : OlivineSpectrum Aplus) :
    x ∈ boundedLocus Aplus ↔ x.IsDiscrete ∨ x.IsFormal := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · by_cases hd : x.IsDiscrete
    exacts [.inl hd, .inr ⟨hx, hd⟩]
  · rintro (hd | hf)
    exacts [hd.mem_boundedLocus, hf.1]

/-- A bounded point is formal exactly when its deformation ideal is strictly larger than its
support. -/
theorem isFormal_iff_deformation_asIdeal_ne_supp (x : boundedLocus Aplus) :
    (x : OlivineSpectrum Aplus).IsFormal ↔
      (deformation x).asIdeal ≠ (x : OlivineSpectrum Aplus).point.supp := by
  rw [isFormal_iff, Ne, deformation_asIdeal_eq_supp_iff, and_iff_right x.property]

/-- If every element of `A` is integral, as for a formal Huber pair `(A, A)`, the whole olivine
spectrum is bounded: the vertical generization `|·|ᵃ` inherits `|b|ʰ ≤ 1`. -/
theorem boundedLocus_eq_univ (hplus : Aplus = ⊤) : boundedLocus Aplus = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ mem_boundedLocus_iff.mpr fun b ↦ ?_
  have hb : x.point.valuation b ≤ x.point.valuation 1 := by
    rw [map_one]
    exact valuation_le_one_of_mem_spa x.point_mem_spa (hplus ▸ Subring.mem_top b)
  simpa using valuation_le_of_specializes_of_supp_eq x.generization_specializes
    x.supp_generization hb

/-- **Formal points over analytic points.** If every element of `A` is integral, every analytic
point of the adic spectrum of a Huber ring is the image of a formal point. -/
theorem exists_isFormal_of_isAnalyticPoint [IsTopologicalRing A] [IsHuberRing A]
    (hplus : Aplus = ⊤) (z : spa Aplus) (hz : IsAnalyticPoint z.val) :
    ∃ x : OlivineSpectrum Aplus, x.toSpa = z ∧ x.IsFormal := by
  obtain ⟨x, rfl⟩ := toSpa_surjective z
  exact ⟨x, rfl, (boundedLocus_eq_univ hplus).symm ▸ Set.mem_univ x,
    fun hd ↦ hd.not_isAnalyticPoint (coe_toSpa x ▸ hz)⟩

/-- **With a pseudouniformizer the bounded locus is empty**: a topologically nilpotent unit `ϖ`
has `|ϖ|ᵃ < 1`, so `|ϖ⁻¹|ᵃ > 1`. In particular a Tate pair has no formal points. -/
theorem boundedLocus_eq_empty {ϖ : A} (hϖ : IsPseudoUniformizer ϖ) :
    boundedLocus Aplus = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
  obtain ⟨u, rfl⟩ := hϖ.isUnit
  have hlt : x.generization.valuation u < 1 :=
    ((isContinuous_def _).mp ((mem_spa_iff Aplus _).mp
      x.generization_mem_spa).1).lt_one_of_isTopologicallyNilpotent hϖ.isTopologicallyNilpotent
  have h1 : x.generization.valuation (u * u⁻¹ : Aˣ) = 1 := by
    rw [mul_inv_cancel, Units.val_one, map_one]
  rw [Units.val_mul, map_mul] at h1
  exact (mul_lt_one_of_lt_of_le hlt (mem_boundedLocus_iff.mp hx _)).ne h1

/-! ### Naturality -/

section Functoriality

variable {B : Type*} [CommRing B] [TopologicalSpace B] {Bplus : Subring B}

/-- Pulling back along a continuous ring map preserves boundedness. -/
theorem comap_mem_boundedLocus (φ : A →+* B) (hφ : Continuous φ)
    (hplus : ∀ a ∈ Aplus, φ a ∈ Bplus) {y : OlivineSpectrum Bplus} (hy : y ∈ boundedLocus Bplus) :
    comap φ hφ hplus y ∈ boundedLocus Aplus := mem_boundedLocus_iff.mpr fun a ↦ by
  rw [comap_generization, ← valuation_map_le_one_iff rfl]
  exact mem_boundedLocus_iff.mp hy (φ a)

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
