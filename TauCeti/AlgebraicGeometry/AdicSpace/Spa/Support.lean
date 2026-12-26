/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Comap
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Emptiness
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.HuberPair
public import TauCeti.RingTheory.Huber.UnitGroup
public import Mathlib.RingTheory.RingHom.FaithfullyFlat

import TauCeti.RingTheory.RingHom.FaithfullyFlat
import TauCeti.Topology.Algebra.Ring.Ideal

/-!
# Ideals contained in supports of points of the adic spectrum

Over a Huber pair `(A, A⁺)`, and more generally for any subring `A⁺` of the power-bounded
subring `A°`, an ideal `J` of `A` is contained in the support of some point of
`Spa (A, A⁺)` exactly when its closure is proper:

```text
closure J ≠ ⊤  ↔  ∃ v ∈ Spa (A, A⁺), J ⊆ supp v.
```

For `J = 0` this is the emptiness criterion of Wedhorn's Proposition 7.49(1). Over a henselian
Huber pair, for instance a complete Hausdorff one, no proper ideal is dense, so every proper ideal
lies in a support: this is Wedhorn's Proposition 7.51 in the form his §8 uses, and for a maximal
ideal the containment is an equality. Its standard consequences proved here are the unit criterion
of Proposition 7.52(2) and a test for faithful flatness: a flat ring map out of a henselian Huber
pair is faithfully flat as soon as the support of every point of `Spa (A, A⁺)` is contracted from
the target, since every maximal ideal is such a support. In particular a flat morphism of Huber
pairs out of a henselian pair that is surjective on adic spectra is faithfully flat.
Corollary 7.53, which characterizes when a finite set's standard rational family covers the
spectrum, is read off from it in
`TauCeti/AlgebraicGeometry/AdicSpace/Spa/RationalSubset/Cover.lean`.

## Comparison with the open-prime approach

`TauCeti.ValuationSpectrum.exists_mem_spa_supp_eq` produces a point with prescribed support from an
*open* prime ideal, using the trivial valuation there. It says nothing about the maximal ideals of a
**nonzero Tate ring**, where an ideal is open exactly when it is `⊤`
(`TauCeti.Huber.IsTateRing.isOpen_iff_eq_top`), so it does not reach the affinoid rings Wedhorn's §8
is about. The quotient-spectrum approach instead uses the following facts:

* the quotient Huber pair `(A/J, (A/J)⁺)` is again a Huber pair (`TauCeti.Huber.Pair.quotient`),
  and its spectrum is empty exactly when `1` lies in the closure of zero
  (`TauCeti.ValuationSpectrum.spa_eq_empty_iff_one_mem_closure_zero`, Wedhorn Proposition 7.49(1));
* `1` lies in the closure of zero in `A/J` exactly when it lies in the closure of `J`
  (`Ideal.Quotient.mk_mem_closure_zero_iff`), because the quotient map is open;
* a point of the quotient spectrum is a point of `Spa (A, A⁺)` whose support contains `J`, which
  is the range computation `TauCeti.ValuationSpectrum.range_spaComap_quotientMk`.

Conversely the support of a continuous valuation is closed
(`TauCeti.ValuationSpectrum.IsContinuous.isClosed_supp`), so it contains the closure of every
ideal it contains. Over a henselian Huber ring the unit group is open
(`TauCeti.Huber.isOpen_setOf_isUnit`), so the closure of a proper ideal is proper. Closedness of
the maximal ideals is all the argument uses, and henselianity supplies it. Wedhorn carries the
stronger hypothesis of completeness; Kedlaya–Liu, Lemma 2.2.2, observe that henselianity suffices.

## Main results

* `TauCeti.ValuationSpectrum.exists_mem_spa_le_supp_iff_closure_ne_top` : over a Huber pair, an
  ideal is contained in the support of a point exactly when its closure is proper.
* `TauCeti.ValuationSpectrum.exists_mem_spa_supp_eq_iff_isClosed` : over a Huber pair, a maximal
  ideal is the support of a point exactly when it is closed.
* `TauCeti.ValuationSpectrum.closure_span_eq_top_iff_forall_mem_spa_exists_notMem_supp` : over a
  Huber pair, a set generates a dense ideal exactly when no point of the spectrum kills all of it.
* `TauCeti.ValuationSpectrum.span_eq_top_iff_forall_mem_spa_exists_notMem_supp_of_isClosed` and
  `TauCeti.ValuationSpectrum.isUnit_iff_forall_mem_spa_notMem_supp_of_isClosed` : over a Huber pair
  whose maximal ideals are closed, a set generates the unit ideal exactly when no point of the
  spectrum kills all of it, and an element is a unit exactly when no point vanishes on it.
* `TauCeti.ValuationSpectrum.exists_mem_spa_le_supp_of_ne_top` : **Wedhorn Proposition 7.51** — a
  proper ideal of a henselian Huber pair is contained in the support of a point, with
  `TauCeti.ValuationSpectrum.ne_top_iff_exists_mem_spa_le_supp` the resulting criterion.
* `TauCeti.ValuationSpectrum.exists_mem_spa_supp_eq_of_isMaximal` : over a henselian Huber pair, a
  maximal ideal *is* the support of a point.
* `TauCeti.ValuationSpectrum.span_eq_top_iff_forall_mem_spa_exists_notMem_supp` : over a henselian
  Huber pair, a set generates the unit ideal exactly when no point of the spectrum kills all of
  it.
* `TauCeti.ValuationSpectrum.isUnit_iff_forall_mem_spa_notMem_supp` : **Wedhorn Proposition
  7.52(2)**, as a criterion.
* `TauCeti.ValuationSpectrum.faithfullyFlat_iff_flat_and_forall_mem_spa_supp_mem_range_comap` :
  over a henselian Huber pair, a ring map is faithfully flat exactly when it is flat and the
  support of every point of `Spa (A, A⁺)` is contracted from the target.
* `TauCeti.Huber.Pair.Hom.faithfullyFlat_of_surjective_spaComap` : a flat morphism of Huber pairs
  out of a henselian pair that is surjective on adic spectra is faithfully flat.

## References

* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), Propositions 7.49, 7.51
  and 7.52.
* K. Kedlaya, R. Liu, *Relative p-adic Hodge theory: Foundations*, §2.2, Lemma 2.2.2.

## Provenance

Developed here. AINTLIB reaches Propositions 7.51 and 7.52(2) through an open maximal ideal. Of
that route `TauCeti/AlgebraicGeometry/AdicSpace/Spa/Points.lean` retains only the construction of a
point supported on an open prime; the argument below shares nothing with it beyond the statements.
-/

public section

namespace TauCeti.ValuationSpectrum

open TauCeti.Huber

section HuberPair

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]

/-- **Ideals contained in supports.** An ideal of a Huber pair is contained in the support of a
point of `Spa (A, A⁺)` exactly when its closure is proper. For `J = 0` this is Wedhorn's
Proposition 7.49(1); over a henselian Huber pair it gives Wedhorn's Proposition 7.51,
`exists_mem_spa_le_supp_of_ne_top`. -/
theorem exists_mem_spa_le_supp_iff_closure_ne_top (Aplus : Subring A)
    (hplus : Aplus ≤ powerBoundedSubring A) (J : Ideal A) :
    (∃ v ∈ spa Aplus, J ≤ supp v) ↔ J.closure ≠ ⊤ := by
  constructor
  · -- the support of a continuous valuation is a closed proper ideal
    rintro ⟨v, hv, hle⟩ htop
    refine (inferInstance : v.supp.IsPrime).ne_top (top_le_iff.mp ?_)
    rw [← htop, ← SetLike.coe_subset_coe, Ideal.coe_closure]
    exact closure_minimal hle ((mem_spa_iff Aplus v).mp hv).1.isClosed_supp
  · -- a point of the quotient spectrum, which is nonempty, pulls back to such a point
    -- it is found in the spectrum for `A°`, which is contained in the spectrum for `A⁺`
    intro hJ
    let P := Pair.powerBounded A
    have hmapmem : ∀ a ∈ P.plus, Ideal.Quotient.mk J a ∈ P.plus.map (Ideal.Quotient.mk J) :=
      fun a ha ↦ (Subring.mem_map (f := Ideal.Quotient.mk J)).mpr ⟨a, ha, rfl⟩
    have hne : (spa (P.plus.map (Ideal.Quotient.mk J))).Nonempty := by
      rw [← Set.ne_empty_iff_nonempty]
      intro hempty
      refine hJ ((Ideal.eq_top_iff_one _).mpr ?_)
      rw [← SetLike.mem_coe, Ideal.coe_closure, ← Ideal.Quotient.mk_mem_closure_zero_iff, map_one]
      refine (spa_eq_empty_iff_one_mem_closure_zero (Pair.quotient P J).plus
        (Pair.quotient P J).isRingOfIntegralElements).mp ?_
      rwa [Pair.quotient_plus, spa_integralClosure]
    obtain ⟨w, hw⟩ := hne
    set v := spaComap (Ideal.Quotient.mk J) continuous_quotient_mk' P.plus _ hmapmem ⟨w, hw⟩
    have hsupp : v ∈ Subtype.val ⁻¹' {u : Spv A | J ≤ u.supp} :=
      range_spaComap_quotientMk J P.plus ▸ Set.mem_range_self (⟨w, hw⟩ : spa _)
    exact ⟨v.val, spa_antitone (by rwa [Pair.powerBounded_plus]) v.property, hsupp⟩

/-- A maximal ideal of a Huber pair is the support of a point of `Spa (A, A⁺)` exactly when it is
closed. -/
theorem exists_mem_spa_supp_eq_iff_isClosed (Aplus : Subring A)
    (hplus : Aplus ≤ powerBoundedSubring A) (𝔪 : Ideal A) [𝔪.IsMaximal] :
    (∃ v ∈ spa Aplus, supp v = 𝔪) ↔ IsClosed (𝔪 : Set A) := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ((mem_spa_iff Aplus v).mp hv).1.isClosed_supp
  · intro hclosed
    obtain ⟨v, hv, hle⟩ := (exists_mem_spa_le_supp_iff_closure_ne_top Aplus hplus 𝔪).mpr <| by
      rw [Ideal.closure_eq_of_isClosed 𝔪 hclosed]
      exact Ideal.IsMaximal.ne_top ‹_›
    exact ⟨v, hv, (Ideal.IsMaximal.eq_of_le ‹_› (Ideal.IsPrime.ne_top inferInstance) hle).symm⟩

/-- A subset of a Huber pair generates a dense ideal exactly when no point of `Spa (A, A⁺)` kills
all of it. -/
theorem closure_span_eq_top_iff_forall_mem_spa_exists_notMem_supp (Aplus : Subring A)
    (hplus : Aplus ≤ powerBoundedSubring A) {T : Set A} :
    (Ideal.span T).closure = ⊤ ↔ ∀ v ∈ spa Aplus, ∃ t ∈ T, t ∉ supp v := by
  rw [← not_iff_not, ← ne_eq, ← exists_mem_spa_le_supp_iff_closure_ne_top Aplus hplus]
  push Not
  simp only [Ideal.span_le, Set.subset_def, SetLike.mem_coe]

/-- If every maximal ideal of a Huber pair is closed, for instance because it is open or because
the pair is henselian, a subset generates the unit ideal exactly when no point of `Spa (A, A⁺)`
kills all of it. -/
theorem span_eq_top_iff_forall_mem_spa_exists_notMem_supp_of_isClosed (Aplus : Subring A)
    (hplus : Aplus ≤ powerBoundedSubring A)
    (hmax : ∀ 𝔪 : Ideal A, 𝔪.IsMaximal → IsClosed (𝔪 : Set A)) {T : Set A} :
    Ideal.span T = ⊤ ↔ ∀ v ∈ spa Aplus, ∃ t ∈ T, t ∉ supp v := by
  rw [← closure_span_eq_top_iff_forall_mem_spa_exists_notMem_supp Aplus hplus]
  refine ⟨fun h ↦ by rw [h]; exact Ideal.closure_eq_of_isClosed ⊤ isClosed_univ, fun h ↦ ?_⟩
  by_contra hne
  obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ hne
  refine h𝔪.ne_top (top_le_iff.mp ?_)
  rw [← h, ← SetLike.coe_subset_coe, Ideal.coe_closure]
  exact closure_minimal hle (hmax 𝔪 h𝔪)

/-- If every maximal ideal of a Huber pair is closed, an element is a unit exactly when no point of
`Spa (A, A⁺)` vanishes on it. -/
theorem isUnit_iff_forall_mem_spa_notMem_supp_of_isClosed (Aplus : Subring A)
    (hplus : Aplus ≤ powerBoundedSubring A)
    (hmax : ∀ 𝔪 : Ideal A, 𝔪.IsMaximal → IsClosed (𝔪 : Set A)) (f : A) :
    IsUnit f ↔ ∀ v ∈ spa Aplus, f ∉ supp v := by
  rw [← Ideal.span_singleton_eq_top,
    span_eq_top_iff_forall_mem_spa_exists_notMem_supp_of_isClosed Aplus hplus hmax]
  simp

end HuberPair

section Henselian

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  [IsHenselian A]

/-- **Wedhorn Proposition 7.51.** Every proper ideal of a henselian Huber pair, for instance of a
complete Hausdorff one, is contained in the support of a point of `Spa (A, A⁺)`. Wedhorn states the
maximal-ideal case for complete pairs, where the containment is an equality. -/
theorem exists_mem_spa_le_supp_of_ne_top (Aplus : Subring A)
    (hplus : Aplus ≤ powerBoundedSubring A) {J : Ideal A} (hJ : J ≠ ⊤) :
    ∃ v ∈ spa Aplus, J ≤ supp v :=
  (exists_mem_spa_le_supp_iff_closure_ne_top Aplus hplus J).mpr
    (Ideal.closure_ne_top_of_isOpen_isUnit isOpen_setOf_isUnit hJ)

/-- A proper ideal of a henselian Huber pair is exactly one contained in the support of some point
of `Spa (A, A⁺)`. -/
theorem ne_top_iff_exists_mem_spa_le_supp (Aplus : Subring A)
    (hplus : Aplus ≤ powerBoundedSubring A) (J : Ideal A) :
    J ≠ ⊤ ↔ ∃ v ∈ spa Aplus, J ≤ supp v := by
  refine ⟨exists_mem_spa_le_supp_of_ne_top Aplus hplus, ?_⟩
  rintro ⟨v, -, hle⟩ rfl
  exact (Ideal.IsPrime.ne_top inferInstance) (top_le_iff.mp hle)

/-- **Wedhorn Proposition 7.51, for a maximal ideal.** A maximal ideal of a henselian Huber pair is
the support of a point of `Spa (A, A⁺)`. -/
theorem exists_mem_spa_supp_eq_of_isMaximal (Aplus : Subring A)
    (hplus : Aplus ≤ powerBoundedSubring A) (𝔪 : Ideal A) [𝔪.IsMaximal] :
    ∃ v ∈ spa Aplus, supp v = 𝔪 :=
  (exists_mem_spa_supp_eq_iff_isClosed Aplus hplus 𝔪).mpr (isClosed_of_isMaximal 𝔪)

/-- A subset of a henselian Huber pair generates the unit ideal exactly when no point of
`Spa (A, A⁺)` kills all of it. -/
theorem span_eq_top_iff_forall_mem_spa_exists_notMem_supp (Aplus : Subring A)
    (hplus : Aplus ≤ powerBoundedSubring A) {T : Set A} :
    Ideal.span T = ⊤ ↔ ∀ v ∈ spa Aplus, ∃ t ∈ T, t ∉ supp v :=
  span_eq_top_iff_forall_mem_spa_exists_notMem_supp_of_isClosed Aplus hplus
    fun 𝔪 _ ↦ isClosed_of_isMaximal 𝔪

/-- **Wedhorn Proposition 7.52(2).** An element of a henselian Huber pair, for instance of a
complete Hausdorff one, is a unit exactly when no point of `Spa (A, A⁺)` vanishes on it. -/
theorem isUnit_iff_forall_mem_spa_notMem_supp (Aplus : Subring A)
    (hplus : Aplus ≤ powerBoundedSubring A) (f : A) :
    IsUnit f ↔ ∀ v ∈ spa Aplus, f ∉ supp v :=
  isUnit_iff_forall_mem_spa_notMem_supp_of_isClosed Aplus hplus
    (fun 𝔪 _ ↦ isClosed_of_isMaximal 𝔪) f

/-- **Faithful flatness is detected on the adic spectrum.** Over a henselian Huber pair
`(A, A⁺)`, a ring map `φ : A → B` is faithfully flat exactly when it is flat and the support of
every point of `Spa (A, A⁺)` is contracted from a prime of `B`. Compared with
`RingHom.FaithfullyFlat.iff_flat_and_comap_surjective`, only the supports of points of the adic
spectrum need to be hit; these include every maximal ideal (Wedhorn, Proposition 7.51). -/
theorem faithfullyFlat_iff_flat_and_forall_mem_spa_supp_mem_range_comap (Aplus : Subring A)
    (hplus : Aplus ≤ powerBoundedSubring A) {B : Type*} [CommRing B] (φ : A →+* B) :
    φ.FaithfullyFlat ↔
      φ.Flat ∧ ∀ v ∈ spa Aplus, suppFun v ∈ Set.range (PrimeSpectrum.comap φ) := by
  refine ⟨fun h ↦ ⟨h.flat, fun v _ ↦
    (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp h).2 _⟩, fun ⟨hflat, h⟩ ↦ ?_⟩
  refine RingHom.FaithfullyFlat.of_flat_of_forall_isMaximal_mem_range_comap hflat fun m hm ↦ ?_
  -- the maximal ideal `m` is the support of a point, hence contracted from a prime of `B`
  obtain ⟨v, hv, hvm⟩ := exists_mem_spa_supp_eq_of_isMaximal Aplus hplus m
  obtain ⟨q, hq⟩ := h v hv
  exact ⟨q, PrimeSpectrum.ext <| by rw [hq, suppFun_asIdeal, hvm]⟩

end Henselian

end TauCeti.ValuationSpectrum

namespace TauCeti.Huber.Pair.Hom

open TauCeti.ValuationSpectrum

variable {A B : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [IsHuberRing A] [IsHenselian A] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
  [IsHuberRing B] {S : Pair A} {T : Pair B}

/-- **A flat morphism of Huber pairs that is surjective on adic spectra is faithfully flat.** If
`f : (A, A⁺) → (B, B⁺)` is a morphism of Huber pairs with `A` henselian, for instance complete and
Hausdorff, `B` is flat over `A` and `Spa(B, B⁺) → Spa(A, A⁺)` is surjective, then `B` is faithfully
flat over `A`. -/
theorem faithfullyFlat_of_surjective_spaComap {f : Hom S T} (hflat : f.toRingHom.Flat)
    (hf : Function.Surjective f.spaComap) : f.toRingHom.FaithfullyFlat := by
  refine (faithfullyFlat_iff_flat_and_forall_mem_spa_supp_mem_range_comap S.plus
    S.isRingOfIntegralElements.le_powerBoundedSubring _).mpr ⟨hflat, fun v hv ↦ ?_⟩
  obtain ⟨w, hw⟩ := hf ⟨v, hv⟩
  exact ⟨suppFun w.val, by rw [← suppFun_comap, ← spaComap_val, hw]⟩

end TauCeti.Huber.Pair.Hom

end
