/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sets.Opens
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Spectral
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Comap
import TauCeti.AlgebraicGeometry.AdicSpace.Cont.DominatingUnit
import TauCeti.RingTheory.Huber.OpenIdeal
import TauCeti.RingTheory.Huber.ZeroSequenceOfUnits
import TauCeti.RingTheory.Valuation.Annulus
import TauCeti.Topology.Algebra.Ring.Ideal
import TauCeti.Topology.Maps.GeneralizingMap

/-!
# The rational basis of the adic spectrum

**Wedhorn, *Adic Spaces* (arXiv:1910.05934v1), Definition 7.29, Remark 7.30(4) and (5),
and Theorem 7.35.**

Let `P = (A₀,I)` be a pair of definition of a Huber ring. The rational subsets

```text
R(T/s) = {v ∈ Spa(A,A⁺) : v(t) ≤ v(s) ≠ 0 for every t ∈ T}
```

for which the ideal `T · A` is open form a basis of quasi-compact opens of `Spa(A,A⁺)`.
The proof compares them with the rational basis of `Spv(A,IA)`. By Wedhorn Lemma 6.6,
openness of `T · A` implies admissibility for `IA`; conversely, an admissible pair `(T,s)`
has open numerator ideal after inserting `s` among the numerators, which does not change its
rational subset. This comparison also transports closure under intersections and quasi-compactness.

Closure under intersection appears in two strengths. Remark 7.30(5) is the binary statement,
recorded here as `inter_mem_spaRationalFamily`; Theorem 7.35(2) asserts the stronger claim that
the basis is stable under *finite* intersection. The finite form is the one a common refinement
of a finite rational cover consumes, and it carries no nonemptiness hypothesis.

The plus ring is arbitrary here. The additional condition that it be a ring of integral
elements is part of calling the resulting space the adic spectrum of a Huber pair, but none of
the basis arguments uses it.

## Main definitions

* `TauCeti.ValuationSpectrum.spaRationalFamily`: the family of rational subsets with open
  numerator ideal, viewed as subsets of `spa Aplus`.
* `TauCeti.ValuationSpectrum.spaRationalOpens`: the same family presented as a set of `Opens`,
  the form the sheaf-theoretic consumers take.

## Main results

* `TauCeti.ValuationSpectrum.isInducing_spaComap_of_rational_preimage`: for a continuous ring map
  preserving the plus rings with Huber target, rational preimage descent implies inducing.

* `GeneralizingMap.exists_mem_spaRationalFamily_image_eq_univ`:
  for a generalizing map
  from the spectrum of a Huber ring, any neighborhood of a point over a common specialization of
  the target contains a rational neighborhood of that point with full image.

* `TauCeti.ValuationSpectrum.exists_span_eq_top_and_mem_rationalSubset_insert_pow`: if `A` has a
  pseudo-uniformiser, then at a point `x` of `Spa(A,A⁺)` finitely many elements bounded by
  `d ∉ supp x` are among the numerators of a rational subset `R(T/d)` containing `x`, with
  `T · A = A`.
* `TauCeti.ValuationSpectrum.val_preimage_rationalSubset_mem_spaRationalFamily_of_isUnit_mem`:
  if some numerator `u ∈ T` is a unit, then `R(T/s)` belongs to the rational family.
* `TauCeti.ValuationSpectrum.val_preimage_rationalSubset_mem_spaRationalFamily_of_isUnit`: a
  rational subset `R(T/s)` with unit denominator belongs to the family for every finite `T`, which
  is Wedhorn Remark 7.30(4); `TauCeti.ValuationSpectrum.setOf_vle_one_mem_spaRationalFamily` is
  its case `R(f/1) = {v : v(f) ≤ 1}`.
* `TauCeti.ValuationSpectrum.setOf_vle_or_vle_mem_spaRationalFamily`: for units `r, σ` with
  `v(r) < v(σ)` on `Spa(A,A⁺)`, the complement `{v : v(f) ≤ v(r) or v(σ) ≤ v(f)}` of an open
  annulus is the rational subset `R({σ f, f² - r σ} / (f² - r σ))`.
* `TauCeti.ValuationSpectrum.exists_unit_spaBasicOpen_le`: over a Tate ring, a unit `u` satisfies
  `v(u) ≤ v(s)` on the rational open `R(T/s)`.
* `TauCeti.ValuationSpectrum.inter_mem_spaRationalFamily`: the family is closed under binary
  intersections, which is Wedhorn Remark 7.30(5).
* `TauCeti.ValuationSpectrum.biInter_mem_spaRationalFamily`: the family is closed under *finite*
  intersections, which is the stability clause of Wedhorn Theorem 7.35(2). It is stated over a
  `Finset` index, with `TauCeti.ValuationSpectrum.iInter_mem_spaRationalFamily` for a finite index
  type and `TauCeti.ValuationSpectrum.sInter_mem_spaRationalFamily` for a finite subfamily, the
  form a refinement argument produces.
* `TauCeti.ValuationSpectrum.finiteInter_spaRationalFamily`: the same closure as Mathlib's
  `FiniteInter` structure, which the three forms above are read off.
* `TauCeti.ValuationSpectrum.inf_mem_spaRationalOpens` and
  `TauCeti.ValuationSpectrum.finsetInf_mem_spaRationalOpens`: the same two closure statements in
  the bundled `Opens` form, together with `TauCeti.ValuationSpectrum.top_mem_spaRationalOpens`.
* `TauCeti.ValuationSpectrum.isTopologicalBasis_spaRationalFamily`: the family is a basis for
  the topology of `spa Aplus`, with `TauCeti.ValuationSpectrum.isBasis_spaRationalOpens` the same
  statement in the `Opens.IsBasis` form.
* `TauCeti.ValuationSpectrum.isBasis_range_spaBasicOpen`: for a fixed pair of definition, the
  rational opens of admissible presentations form a basis, indexed by the presentations.
* `TauCeti.ValuationSpectrum.isCompact_of_mem_spaRationalFamily`: every member of the family is
  quasi-compact. Each result also has an `_of_pairOfDefinition` form for use with a specified
  pair of definition.
* `TauCeti.ValuationSpectrum.spaComap_preimage_mem_spaRationalFamily`: a rational open pulls back
  to a rational open when the ring map sends open ideals to open ideals.
* `TauCeti.ValuationSpectrum.bijOn_preimage_spaHomeomorphOfRingEquiv_spaRationalFamily`: preimage
  along `spaHomeomorphOfRingEquiv` bijects `spaRationalFamily B⁺` onto `spaRationalFamily A⁺`.
* `TauCeti.ValuationSpectrum.exists_finite_spaRationalFamily_refinement`: every open cover of a
  member of the family admits a finite refinement by members of the family — the basis and
  compactness results combined, and the form a sheaf criterion on this basis consumes.
* `TauCeti.ValuationSpectrum.spa_eq_biUnion_rationalSubset_of_isTateRing_of_isOpen`: over a Tate
  ring, if a finite set `T` generates an open ideal, then the standard rational subsets cover
  `spa Aplus` (Wedhorn Corollary 7.53 specialization).
* `TauCeti.ValuationSpectrum.exists_unit_forall_mem_spa_exists_vlt`: for a finite standard cover
  of a Tate ring, a unit is strictly dominated at every point by some numerator.

## References

* Peter Scholze, *Étale cohomology of diamonds*, §9, proof of Lemma 9.5.
* T. Wedhorn, *Adic Spaces*, arXiv:1910.05934v1, Definition 7.29, Remark 7.30, Theorem 7.35,
  Corollaries 7.32 and 7.53, Lemmas 6.6 and 8.34.

One correction to the source: Wedhorn's proof of Theorem 7.35(2) cites Remark 7.30(4) for
stability under finite intersection, but 7.30(4) is the statement that `R(T/s)` is rational
for a unit `s`. The binary intersection this file iterates is Remark 7.30(5).
-/

public section

namespace TauCeti.ValuationSpectrum

open Set Topology _root_.TopologicalSpace TauCeti TauCeti.Huber
  TauCeti.Huber.PairOfDefinition
open scoped Pointwise

variable {A : Type*} [CommRing A] [TopologicalSpace A]

/-! ### Open numerator ideals and admissibility -/

section TopologicalRing

variable [IsTopologicalRing A]

omit [IsTopologicalRing A] in
/-- An open numerator ideal is admissible for the extended ideal of every pair of definition.
This is Wedhorn Lemma 6.6 applied to the inclusion of the numerator span into the span obtained
after adjoining the denominator. -/
theorem isAdmissible_extendedIdealOfDefinition_of_isOpen_span (P : PairOfDefinition A)
    {T : Finset A} {s : A} (hT : IsOpen (Ideal.span (T : Set A) : Set A)) :
    IsAdmissible P.extendedIdealOfDefinition T s := by
  rw [isAdmissible_iff]
  exact (P.le_radical_of_isOpen hT).trans
    (Ideal.radical_mono (Ideal.span_mono (Set.subset_insert s (T : Set A))))

/-- An admissible numerator set becomes an open numerator ideal after adjoining its denominator.
The rational subset itself is unchanged by this operation. -/
theorem isOpen_span_insert_of_isAdmissible_extendedIdealOfDefinition (P : PairOfDefinition A)
    {T : Finset A} {s : A} (hT : IsAdmissible P.extendedIdealOfDefinition T s) :
    IsOpen (Ideal.span (insert s (T : Set A)) : Set A) := by
  rw [P.isOpen_iff_le_radical]
  exact isAdmissible_iff.mp hT

end TopologicalRing

/-! ### The rational family -/

/-- The rational family of `Spa(A,A⁺)`: rational subsets `R(T/s)` whose numerator ideal
`T · A` is open, viewed as subsets of the subtype `spa Aplus`. -/
def spaRationalFamily (Aplus : Subring A) : Set (Set (spa Aplus)) :=
  {U | ∃ (T : Finset A) (s : A), IsOpen (Ideal.span (T : Set A) : Set A) ∧
    U = Subtype.val ⁻¹' rationalSubset Aplus T s}

/-- Membership in the rational family is a presentation as `R(T/s)` with open numerator ideal. -/
@[simp]
theorem mem_spaRationalFamily_iff {Aplus : Subring A} {U : Set (spa Aplus)} :
    U ∈ spaRationalFamily Aplus ↔
      ∃ (T : Finset A) (s : A), IsOpen (Ideal.span (T : Set A) : Set A) ∧
        U = Subtype.val ⁻¹' rationalSubset Aplus T s := Iff.rfl

open scoped Classical in
/-- Rational opens pull back to rational opens when images of open ideals are open. -/
theorem spaComap_preimage_mem_spaRationalFamily {B : Type*} [CommRing B]
    [TopologicalSpace B] (φ : A →+* B) (hφ : Continuous φ)
    (Aplus : Subring A) (Bplus : Subring B) (hplus : ∀ a ∈ Aplus, φ a ∈ Bplus)
    (hopen : ∀ J : Ideal A, IsOpen (J : Set A) → IsOpen (Ideal.map φ J : Set B))
    {U : Set (spa Aplus)} (hU : U ∈ spaRationalFamily Aplus) :
    spaComap φ hφ Aplus Bplus hplus ⁻¹' U ∈ spaRationalFamily Bplus := by
  obtain ⟨V, s, hV, rfl⟩ := mem_spaRationalFamily_iff.mp hU
  rw [spaComap_preimage_rationalSubset]
  exact mem_spaRationalFamily_iff.mpr
    ⟨V.image φ, φ s, by
      rw [Finset.coe_image, ← Ideal.map_span]
      exact hopen _ hV, rfl⟩

/-- Preimage under `spaHomeomorphOfRingEquiv` bijects `spaRationalFamily B⁺` onto
`spaRationalFamily A⁺`. -/
theorem bijOn_preimage_spaHomeomorphOfRingEquiv_spaRationalFamily {B : Type*} [CommRing B]
    [TopologicalSpace B] {Aplus : Subring A} {Bplus : Subring B}
    (e : A ≃+* B) (he : Continuous e) (he' : Continuous e.symm)
    (hplus : Aplus.map (e : A →+* B) = Bplus) :
    Set.BijOn (fun V : Set (spa Bplus) ↦ spaHomeomorphOfRingEquiv e he he' hplus ⁻¹' V)
      (spaRationalFamily Bplus) (spaRationalFamily Aplus) := by
  refine ⟨fun V hV ↦ ?_,
    (spaHomeomorphOfRingEquiv e he he' hplus).surjective.preimage_injective.injOn,
    fun U hU ↦ ⟨(spaHomeomorphOfRingEquiv e he he' hplus).symm ⁻¹' U, ?_, ?_⟩⟩
  · rw [coe_spaHomeomorphOfRingEquiv]
    exact spaComap_preimage_mem_spaRationalFamily (e.symm : B →+* A) he' Bplus Aplus _
      (e.symm.isOpen_map_ideal he) hV
  · rw [coe_spaHomeomorphOfRingEquiv_symm]
    exact spaComap_preimage_mem_spaRationalFamily (e : A →+* B) he Aplus Bplus _
      (e.isOpen_map_ideal he') hU
  · ext x
    simp only [Set.mem_preimage, Homeomorph.symm_apply_apply]

/-- The whole adic spectrum belongs to its rational family, presented as `R({1}/1)`. -/
theorem univ_mem_spaRationalFamily (Aplus : Subring A) :
    Set.univ ∈ spaRationalFamily Aplus := by
  refine ⟨{1}, 1, ?_, ?_⟩
  · have hspan : Ideal.span (({1} : Finset A) : Set A) = ⊤ :=
      (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span (by simp))
    rw [hspan]
    exact isOpen_univ
  · rw [rationalSubset_singleton_one]
    exact (Subtype.coe_preimage_self (spa Aplus)).symm

/-- If one of the numerators `u ∈ T` is a unit, then `T · A = ⊤` is open and `R(T/s)` belongs to
`spaRationalFamily A⁺`. -/
theorem val_preimage_rationalSubset_mem_spaRationalFamily_of_isUnit_mem (Aplus : Subring A)
    {T : Finset A} {s u : A} (huT : u ∈ T) (hu : IsUnit u) :
    Subtype.val ⁻¹' rationalSubset Aplus T s ∈ spaRationalFamily Aplus := by
  refine ⟨T, s, ?_, rfl⟩
  rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Finset.mem_coe.mpr huT)) hu]
  exact isOpen_univ

/-- **Wedhorn Remark 7.30(4).** If the denominator `s` is a unit, then `R(T/s)` is a rational
subset for every finite `T`, whether or not `T · A` is open: it is also `R((T ∪ {s})/s)`, and the
numerator ideal of that presentation is the unit ideal. -/
theorem val_preimage_rationalSubset_mem_spaRationalFamily_of_isUnit (Aplus : Subring A)
    (T : Finset A) {s : A} (hs : IsUnit s) :
    Subtype.val ⁻¹' rationalSubset Aplus T s ∈ spaRationalFamily Aplus := by
  classical
  rw [← rationalSubset_insert_self]
  exact val_preimage_rationalSubset_mem_spaRationalFamily_of_isUnit_mem Aplus
    (Finset.mem_insert_self s T) hs

/-- **Wedhorn Remark 7.30(4)** for the denominator `1`: for every `f : A`, the locus
`{v : v(f) ≤ 1}` of `Spa(A, A⁺)` is the rational subset `R(f/1)`. -/
theorem setOf_vle_one_mem_spaRationalFamily (Aplus : Subring A) (f : A) :
    {v : spa Aplus | v.val.toValuativeRel.vle f 1} ∈ spaRationalFamily Aplus := by
  have h : {v : spa Aplus | v.val.toValuativeRel.vle f 1} =
      Subtype.val ⁻¹' rationalSubset Aplus {f} 1 := by
    ext v
    simp [v.val.toValuativeRel.not_vle_one_zero]
  exact h ▸ val_preimage_rationalSubset_mem_spaRationalFamily_of_isUnit Aplus {f} isUnit_one

open scoped Classical in
/-- **The complement of an open annulus is rational.** If `r` and `σ` are units with
`v(r) < v(σ)` at every point of `Spa(A,A⁺)`, then the points with `v(f) ≤ v(r)` or `v(σ) ≤ v(f)`
form the rational subset `R({σ f, f² - r σ} / (f² - r σ))`
(`Valuation.le_or_le_iff_map_mul_le_map_mul_self_sub`), whose numerators generate the unit
ideal. -/
theorem setOf_vle_or_vle_mem_spaRationalFamily (Aplus : Subring A) (f : A) {r σ : A}
    (hr : IsUnit r) (hσ : IsUnit σ) (hrσ : ∀ v ∈ spa Aplus, v.toValuativeRel.vlt r σ) :
    {v : spa Aplus | v.val.toValuativeRel.vle f r ∨ v.val.toValuativeRel.vle σ f} ∈
      spaRationalFamily Aplus := by
  refine ⟨{σ * f, f * f - r * σ}, f * f - r * σ, ?_, ?_⟩
  · -- `u w f · σ f - u (f² - r σ) = 1` for inverses `u` of `r σ` and `w` of `σ`
    obtain ⟨u, hu⟩ := (hr.mul hσ).exists_left_inv
    obtain ⟨w, hw⟩ := hσ.exists_left_inv
    have hspan : Ideal.span (({σ * f, f * f - r * σ} : Finset A) : Set A) = ⊤ := by
      have hone : (1 : A) = (u * w * f) * (σ * f) + (-u) * (f * f - r * σ) := by
        linear_combination (-1 : A) * hu - u * f * f * hw
      rw [Ideal.eq_top_iff_one, hone]
      exact add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    rw [hspan]
    exact isOpen_univ
  · ext v
    have h := v.val.valuation.le_or_le_iff_map_mul_le_map_mul_self_sub (f := f)
      (hr.map v.val.valuation).ne_zero ((valuation_lt_iff _ _ _).mpr (hrσ v.val v.property))
    simp only [mem_ofPred_eq, mem_preimage, mem_rationalSubset_iff, v.property, true_and,
      Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, ← valuation_le_iff,
      le_refl, and_true, map_zero, nonpos_iff_eq_zero]
    exact h

section TopologicalRing

variable [IsTopologicalRing A]

/-- **Wedhorn Remark 7.30(5).** Rational subsets with open numerator ideal are closed under
intersection. The set identity is `rationalSubset_inter`; admissibility is multiplicative in
`Spv(A,IA)`, and adjoining the product denominator turns it back into openness. -/
theorem inter_mem_spaRationalFamily_of_pairOfDefinition (P : PairOfDefinition A)
    {Aplus : Subring A}
    {U V : Set (spa Aplus)} (hU : U ∈ spaRationalFamily Aplus)
    (hV : V ∈ spaRationalFamily Aplus) : U ∩ V ∈ spaRationalFamily Aplus := by
  classical
  obtain ⟨T₁, s₁, hT₁, rfl⟩ := hU
  obtain ⟨T₂, s₂, hT₂, rfl⟩ := hV
  refine ⟨insert s₁ T₁ * insert s₂ T₂, s₁ * s₂,
    P.isOpen_span_insert_mul_insert hT₁ hT₂, ?_⟩
  rw [← Set.preimage_inter, rationalSubset_inter]

/-- **Wedhorn Remark 7.30(5).** Over a Huber ring, the rational family is closed under binary
intersection, without choosing a pair of definition. -/
theorem inter_mem_spaRationalFamily [IsHuberRing A] {Aplus : Subring A}
    {U V : Set (spa Aplus)} (hU : U ∈ spaRationalFamily Aplus)
    (hV : V ∈ spaRationalFamily Aplus) : U ∩ V ∈ spaRationalFamily Aplus :=
  (IsHuberRing.nonempty_pairOfDefinition (A := A)).elim
    fun P ↦ inter_mem_spaRationalFamily_of_pairOfDefinition P hU hV

/-- **The rational family is closed under finite intersection**, from a specified pair of
definition, as Mathlib's `FiniteInter` structure. -/
theorem finiteInter_spaRationalFamily_of_pairOfDefinition (P : PairOfDefinition A)
    (Aplus : Subring A) : FiniteInter (spaRationalFamily Aplus) where
  univ_mem := univ_mem_spaRationalFamily Aplus
  inter_mem _ hU _ hV := inter_mem_spaRationalFamily_of_pairOfDefinition P hU hV

/-- **The rational family is closed under finite intersection**, over a Huber ring. -/
theorem finiteInter_spaRationalFamily [IsHuberRing A] (Aplus : Subring A) :
    FiniteInter (spaRationalFamily Aplus) :=
  (IsHuberRing.nonempty_pairOfDefinition (A := A)).elim
    fun P ↦ finiteInter_spaRationalFamily_of_pairOfDefinition P Aplus

/-- **Wedhorn Theorem 7.35(2), finite-intersection half**, for a finite subfamily: an intersection
of finitely many rational subsets is again rational. This is the unindexed form, and the one a
refinement argument produces, where the finite family comes out of quasi-compactness rather than
out of an index type — see `exists_finite_spaRationalFamily_refinement`. -/
theorem sInter_mem_spaRationalFamily [IsHuberRing A] {Aplus : Subring A}
    {𝒮 : Set (Set (spa Aplus))} (h𝒮 : 𝒮.Finite) (h : 𝒮 ⊆ spaRationalFamily Aplus) :
    ⋂₀ 𝒮 ∈ spaRationalFamily Aplus := by
  rw [← h𝒮.coe_toFinset] at h ⊢
  exact (finiteInter_spaRationalFamily Aplus).finiteInter_mem _ h

/-- **Wedhorn Theorem 7.35(2), finite-intersection half**, indexed by a `Finset`. This is the form
Wedhorn's Theorem 7.35(2) states — "a basis of quasi-compact open subsets which is stable under
finite intersection" — whereas `inter_mem_spaRationalFamily` gives only the binary case. -/
theorem biInter_mem_spaRationalFamily [IsHuberRing A] {Aplus : Subring A} {ι : Type*}
    (s : Finset ι) {U : ι → Set (spa Aplus)} (h : ∀ i ∈ s, U i ∈ spaRationalFamily Aplus) :
    (⋂ i ∈ s, U i) ∈ spaRationalFamily Aplus := by
  rw [← Finset.set_biInter_coe, ← Set.sInter_image]
  exact sInter_mem_spaRationalFamily (s.finite_toSet.image U)
    (Set.image_subset_iff.mpr fun i hi ↦ h i hi)

/-- **Wedhorn Theorem 7.35(2), finite-intersection half**, for a finite index type. -/
theorem iInter_mem_spaRationalFamily [IsHuberRing A] {Aplus : Subring A} {ι : Type*} [Finite ι]
    {U : ι → Set (spa Aplus)} (h : ∀ i, U i ∈ spaRationalFamily Aplus) :
    (⋂ i, U i) ∈ spaRationalFamily Aplus := by
  classical
  cases nonempty_fintype ι
  simpa using biInter_mem_spaRationalFamily Finset.univ (U := U) fun i _ ↦ h i

/-! ### Basis and quasi-compactness -/

/-- **Rational subsets form a basis of `Spa(A,A⁺)`.** The statement is made from an explicit
pair of definition. Every rational neighbourhood in the basis of `Spv(A,IA)` becomes a member
of `spaRationalFamily` after adjoining its denominator. -/
theorem isTopologicalBasis_spaRationalFamily_of_pairOfDefinition
    (P : PairOfDefinition A) (Aplus : Subring A) :
    IsTopologicalBasis (spaRationalFamily Aplus) := by
  classical
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro U ⟨T, s, -, rfl⟩
    exact isOpen_val_preimage_rationalSubset Aplus T s
  · intro x U hx hU
    obtain ⟨O, hO, rfl⟩ := Topology.IsEmbedding.subtypeVal.isInducing.isOpen_iff.mp hU
    let hfg : ∃ J : Ideal A, J.FG ∧ P.extendedIdealOfDefinition.radical = J.radical :=
      ⟨P.extendedIdealOfDefinition, P.fg_extendedIdealOfDefinition, rfl⟩
    let xI : spvOfIdeal P.extendedIdealOfDefinition hfg :=
      ⟨x, spa_subset_spvOfIdeal P Aplus x.property⟩
    have hxO : xI ∈ Subtype.val ⁻¹' O := hx
    have hOI : IsOpen (Subtype.val ⁻¹' O : Set (spvOfIdeal P.extendedIdealOfDefinition hfg)) :=
      hO.preimage continuous_subtypeVal
    obtain ⟨V, hVr, hxV, hVO⟩ :=
      (isTopologicalBasis_rationalFamily P.extendedIdealOfDefinition hfg).isOpen_iff.mp hOI xI hxO
    obtain ⟨T, s, hadm, rfl⟩ := mem_rationalFamily_iff.mp hVr
    let W : Set (spa Aplus) := Subtype.val ⁻¹' rationalSubset Aplus (insert s T) s
    have hOpen : IsOpen (Ideal.span ((insert s T : Finset A) : Set A) : Set A) := by
      simpa only [Finset.coe_insert] using
        isOpen_span_insert_of_isAdmissible_extendedIdealOfDefinition P hadm
    have hW : W ∈ spaRationalFamily Aplus :=
      mem_spaRationalFamily_iff.mpr ⟨insert s T, s, hOpen, rfl⟩
    refine ⟨W, hW, ?_, ?_⟩
    · simp only [W]
      rw [rationalSubset_insert_self, val_preimage_rationalSubset]
      exact hxV
    · intro y hy
      simp only [W] at hy
      rw [rationalSubset_insert_self, val_preimage_rationalSubset] at hy
      let yI : spvOfIdeal P.extendedIdealOfDefinition hfg :=
        ⟨y, spa_subset_spvOfIdeal P Aplus y.property⟩
      exact hVO (a := yI) hy

/-- Every neighbourhood of a point of `Spa(A,A⁺)` contains the rational subset of an admissible
presentation containing the point. -/
theorem exists_presentation_mem_spaBasicOpen_le (P : PairOfDefinition A) {Aplus : Subring A}
    {U : Opens (spa Aplus)}
    {x : spa Aplus} (hx : x ∈ U) :
    ∃ p : Presentation P, IsOpen (Ideal.span (p.num : Set A) : Set A) ∧
      x ∈ spaBasicOpen Aplus p.num p.den ∧ spaBasicOpen Aplus p.num p.den ≤ U := by
  obtain ⟨W, hW, hxW, hWU⟩ :=
    (isTopologicalBasis_spaRationalFamily_of_pairOfDefinition P Aplus).exists_subset_of_mem_open
      hx U.isOpen
  obtain ⟨T, s, hT, rfl⟩ := mem_spaRationalFamily_iff.mp hW
  exact ⟨⟨T, s, P.hasDenominatorPower_of_isOpen_span T s _ hT⟩, hT, mem_spaBasicOpen.mpr hxW,
    fun y hy ↦ hWU (mem_spaBasicOpen.mp hy)⟩

/-- **The rational opens of admissible presentations form a basis of `Spa(A,A⁺)`**: the basic opens
`R(p.num / p.den)` of the presentations `p` relative to a fixed pair of definition whose numerator
ideal is open. This is `exists_presentation_mem_spaBasicOpen_le` in the `Opens.IsBasis` form, with
the basis indexed by presentations, as consumers comparing sections presentation by presentation
need. -/
theorem isBasis_range_spaBasicOpen (P : PairOfDefinition A) (Aplus : Subring A) :
    Opens.IsBasis (Set.range fun p : {p : Presentation P //
      IsOpen (Ideal.span (p.num : Set A) : Set A)} ↦ spaBasicOpen Aplus p.val.num p.val.den) := by
  refine Opens.isBasis_iff_nbhd.mpr fun {U x} hx ↦ ?_
  obtain ⟨p, hp, hxp, hle⟩ := exists_presentation_mem_spaBasicOpen_le P hx
  exact ⟨_, ⟨⟨p, hp⟩, rfl⟩, hxp, hle⟩

/-- **Rational subsets form a basis of `Spa(A,A⁺)`**, without choosing a pair of definition
of the Huber ring. -/
theorem isTopologicalBasis_spaRationalFamily [IsHuberRing A] (Aplus : Subring A) :
    IsTopologicalBasis (spaRationalFamily Aplus) :=
  (IsHuberRing.nonempty_pairOfDefinition (A := A)).elim
    fun P ↦ isTopologicalBasis_spaRationalFamily_of_pairOfDefinition P Aplus

omit [IsTopologicalRing A] in
/-- For a continuous ring map preserving the plus rings with Huber target, the map on adic
spectra is inducing if each rational subset upstairs is the preimage of one downstairs. -/
theorem isInducing_spaComap_of_rational_preimage {B : Type*} [CommRing B]
    [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B] {φ : A →+* B}
    (hφc : Continuous φ) (Aplus : Subring A) (Bplus : Subring B)
    (hplus : ∀ a ∈ Aplus, φ a ∈ Bplus)
    (h : ∀ U ∈ spaRationalFamily Bplus,
      ∃ W ∈ spaRationalFamily Aplus, spaComap φ hφc Aplus Bplus hplus ⁻¹' W = U) :
    IsInducing (spaComap φ hφc Aplus Bplus hplus) := by
  refine ⟨le_antisymm (continuous_spaComap φ hφc Aplus Bplus hplus).le_induced ?_⟩
  rw [(isTopologicalBasis_spaRationalFamily Bplus).eq_generateFrom]
  refine le_generateFrom fun U hU ↦ ?_
  obtain ⟨W, hW, rfl⟩ := h U hU
  obtain ⟨T, s, -, rfl⟩ := mem_spaRationalFamily_iff.mp hW
  exact isOpen_induced (isOpen_val_preimage_rationalSubset Aplus T s)

/-- Let `f` be a generalizing map from `Spa(A,A⁺)` for a Huber ring `A`.
If every point of the target specializes to `f x`, then each neighborhood `V` of
`x` contains a rational neighborhood of `x` whose image is the whole target. -/
theorem _root_.GeneralizingMap.exists_mem_spaRationalFamily_image_eq_univ
    [IsHuberRing A]
    {Aplus : Subring A} {Y : Type v} [TopologicalSpace Y] {f : spa Aplus → Y}
    (hf : GeneralizingMap f) {x : spa Aplus} (hx : ∀ y, y ⤳ f x)
    {V : Set (spa Aplus)} (hV : V ∈ 𝓝 x) :
    ∃ U ∈ spaRationalFamily Aplus, x ∈ U ∧ U ⊆ V ∧ f '' U = Set.univ :=
  hf.exists_mem_image_eq_univ (isTopologicalBasis_spaRationalFamily Aplus) hx hV

/-- Every member of the rational family of `Spa(A,A⁺)` is quasi-compact. Its counterpart in
`Spv(A,IA)` is a quasi-compact open, and its intersection with the pro-constructible trace of
`spa Aplus` stays quasi-compact. -/
theorem isCompact_of_mem_spaRationalFamily_of_pairOfDefinition
    (P : PairOfDefinition A) {Aplus : Subring A}
    {U : Set (spa Aplus)} (hU : U ∈ spaRationalFamily Aplus) : IsCompact U := by
  obtain ⟨T, s, hT, rfl⟩ := hU
  let hfg : ∃ J : Ideal A, J.FG ∧ P.extendedIdealOfDefinition.radical = J.radical :=
    ⟨P.extendedIdealOfDefinition, P.fg_extendedIdealOfDefinition, rfl⟩
  let S : Set (spvOfIdeal P.extendedIdealOfDefinition hfg) :=
    Subtype.val ⁻¹' spa Aplus
  let V : Set (spvOfIdeal P.extendedIdealOfDefinition hfg) :=
    Subtype.val ⁻¹' basicOpenFinset T s
  have := spectralSpace_spvOfIdeal P.extendedIdealOfDefinition hfg
  have hS : IsProConstructible S := isProConstructible_val_preimage_spa P Aplus
  have hVopen : IsOpen V := (isOpen_basicOpenFinset T s).preimage continuous_subtypeVal
  have hVmem : V ∈ rationalFamily P.extendedIdealOfDefinition hfg :=
    mem_rationalFamily_iff.mpr
      ⟨T, s, isAdmissible_extendedIdealOfDefinition_of_isOpen_span P hT, rfl⟩
  have hVcompact : IsCompact V :=
    isCompact_of_mem_rationalFamily P.extendedIdealOfDefinition hfg hVmem
  let e : S ≃ₜ spa Aplus := Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange
    (fun x hx ↦ ⟨⟨x, spa_subset_spvOfIdeal P Aplus hx⟩, rfl⟩)
  apply e.isCompact_preimage.mp
  have heval (x : S) : ((e x : spa Aplus) : Spv A) =
      ((x : spvOfIdeal P.extendedIdealOfDefinition hfg) : Spv A) := by
    simpa only [e] using
      (Topology.IsEmbedding.homeomorphOfSubsetRange_apply_coe
        Topology.IsEmbedding.subtypeVal
        (fun x hx ↦ ⟨⟨x, spa_subset_spvOfIdeal P Aplus hx⟩, rfl⟩) x)
  have hpre : e ⁻¹' (Subtype.val ⁻¹' rationalSubset Aplus T s : Set (spa Aplus)) =
      Subtype.val ⁻¹' V := by
    ext x
    simp only [Set.mem_preimage, val_preimage_rationalSubset, V]
    rw [heval]
  rw [hpre]
  exact hS.isSpectralMap_subtypeVal.isCompact_preimage_of_isOpen hVopen hVcompact

/-- Every rational subset with open numerator ideal in the adic spectrum of a Huber ring is
quasi-compact, without choosing a pair of definition. -/
theorem isCompact_of_mem_spaRationalFamily [IsHuberRing A] {Aplus : Subring A}
    {U : Set (spa Aplus)} (hU : U ∈ spaRationalFamily Aplus) : IsCompact U :=
  (IsHuberRing.nonempty_pairOfDefinition (A := A)).elim
    fun P ↦ isCompact_of_mem_spaRationalFamily_of_pairOfDefinition P hU

/-! ### The rational basis as a family of opens -/

/-- The rational family of `Spa(A,A⁺)`, presented as a set of `Opens` rather than of sets. This is
the form `Opens.IsBasis` and the sheaf criteria on a basis take. -/
def spaRationalOpens (Aplus : Subring A) : Set (Opens (spa Aplus)) :=
  {U : Opens (spa Aplus) | (U : Set (spa Aplus)) ∈ spaRationalFamily Aplus}

omit [IsTopologicalRing A] in
/-- An open lies in `spaRationalOpens` exactly when its underlying set is rational. -/
@[simp]
theorem mem_spaRationalOpens {Aplus : Subring A} {U : Opens (spa Aplus)} :
    U ∈ spaRationalOpens Aplus ↔ (U : Set (spa Aplus)) ∈ spaRationalFamily Aplus := Iff.rfl

omit [IsTopologicalRing A] in
/-- An open is a rational open exactly when it is a basic open `R(T/s)` whose numerator ideal
`T · A` is open. This is `mem_spaRationalFamily_iff` for `Opens`, with the basic open
`spaBasicOpen Aplus T s` in place of the preimage of `rationalSubset Aplus T s`. -/
theorem mem_spaRationalOpens_iff_exists_spaBasicOpen {Aplus : Subring A} {U : Opens (spa Aplus)} :
    U ∈ spaRationalOpens Aplus ↔ ∃ (T : Finset A) (s : A), IsOpen (Ideal.span (T : Set A) : Set A) ∧
      U = spaBasicOpen Aplus T s := by
  have (T : Finset A) (s : A) : (spaBasicOpen Aplus T s : Set (spa Aplus)) =
      Subtype.val ⁻¹' rationalSubset Aplus T s := Set.ext fun _ ↦ mem_spaBasicOpen
  simp only [mem_spaRationalOpens, mem_spaRationalFamily_iff, SetLike.ext'_iff, this]

/-- **The rational opens are a basis** in the `Opens.IsBasis` sense, which is the form the sheaf
criterion on a basis consumes. -/
theorem isBasis_spaRationalOpens [IsHuberRing A] (Aplus : Subring A) :
    Opens.IsBasis (spaRationalOpens Aplus) :=
  (isTopologicalBasis_spaRationalFamily Aplus).isBasis_opens

omit [IsTopologicalRing A] in
/-- The whole space is a rational open, presented as `R({1}/1)`. -/
theorem top_mem_spaRationalOpens (Aplus : Subring A) :
    (⊤ : Opens (spa Aplus)) ∈ spaRationalOpens Aplus :=
  mem_spaRationalOpens.mpr (univ_mem_spaRationalFamily Aplus)

omit [IsTopologicalRing A] in
/-- The basic open `R(T/s)` is a rational open as soon as its numerator ideal `T · A` is open. -/
theorem spaBasicOpen_mem_spaRationalOpens {Aplus : Subring A} {T : Finset A} {s : A}
    (hT : IsOpen (Ideal.span (T : Set A) : Set A)) :
    spaBasicOpen Aplus T s ∈ spaRationalOpens Aplus :=
  mem_spaRationalOpens_iff_exists_spaBasicOpen.mpr ⟨T, s, hT, rfl⟩

/-- **Wedhorn Remark 7.30(5)** in the bundled form: the rational opens are closed under binary
meet. Meet of `Opens` is intersection of the underlying sets, so this is
`inter_mem_spaRationalFamily` read through `mem_spaRationalOpens`. -/
theorem inf_mem_spaRationalOpens [IsHuberRing A] {Aplus : Subring A}
    {U V : Opens (spa Aplus)} (hU : U ∈ spaRationalOpens Aplus)
    (hV : V ∈ spaRationalOpens Aplus) : U ⊓ V ∈ spaRationalOpens Aplus :=
  mem_spaRationalOpens.mpr
    (inter_mem_spaRationalFamily (mem_spaRationalOpens.mp hU) (mem_spaRationalOpens.mp hV))

/-- **Wedhorn Theorem 7.35(2), finite-intersection half**, in the bundled form: the rational
opens are closed under `Finset.inf`. This is the shape a sheaf criterion on the basis takes,
where the finite intersections of a cover are formed in `Opens` rather than in `Set`. -/
theorem finsetInf_mem_spaRationalOpens [IsHuberRing A] {Aplus : Subring A} {ι : Type*}
    (s : Finset ι) {U : ι → Opens (spa Aplus)}
    (h : ∀ i ∈ s, U i ∈ spaRationalOpens Aplus) : s.inf U ∈ spaRationalOpens Aplus := by
  rw [mem_spaRationalOpens, Opens.coe_finset_inf, Finset.inf_set_eq_iInter]
  exact biInter_mem_spaRationalFamily s fun i hi ↦ mem_spaRationalOpens.mp (h i hi)

/-! ### Finite rational refinements -/

/-- **Every open cover of a rational subset admits a finite refinement by rational subsets.**
This is the previous two results combined: being a basis shrinks each point's cover member to a
rational neighbourhood, and quasi-compactness then keeps finitely many of them. It is the shape a
sheaf criterion on the rational basis consumes, where the cover is arbitrary but the Čech complex
must be built from the basis itself.

The two-step argument follows AINTLIB's `exists_finite_rational_refinement_huber` and its Tate-only
`exists_finite_rational_refinement` (branch `dev/adic-spaces`, commit `37bbdaeb`, Apache 2.0), in
`projects/AdicSpaces/Adic spaces/RestrictedLimitSheaf.lean`. Two differences: quasi-compactness is a
hypothesis there and is discharged here by `isCompact_of_mem_spaRationalFamily`; and the conclusion
there is a `Finset` of a bundled index type over `RationalLocData`, whereas this states a finite
subfamily of `spaRationalFamily` with the containment as a side condition, matching the vocabulary
this file already uses. -/
theorem exists_finite_spaRationalFamily_refinement [IsHuberRing A] {Aplus : Subring A}
    {U : Set (spa Aplus)} (hU : U ∈ spaRationalFamily Aplus) {ι : Type*}
    (V : ι → Set (spa Aplus)) (hVopen : ∀ i, IsOpen (V i)) (hcover : U ⊆ ⋃ i, V i) :
    ∃ 𝒲 ⊆ spaRationalFamily Aplus, 𝒲.Finite ∧ (∀ W ∈ 𝒲, ∃ i, W ⊆ V i) ∧ U ⊆ ⋃₀ 𝒲 := by
  have hcov : U ⊆ ⋃ W ∈ {W ∈ spaRationalFamily Aplus | ∃ i, W ⊆ V i}, W := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover hx)
    obtain ⟨W, hWmem, hxW, hWV⟩ :=
      (isTopologicalBasis_spaRationalFamily Aplus).exists_subset_of_mem_open hi (hVopen i)
    exact Set.mem_biUnion ⟨hWmem, i, hWV⟩ hxW
  obtain ⟨𝒲, h𝒲G, h𝒲fin, h𝒲cov⟩ :=
    (isCompact_of_mem_spaRationalFamily hU).elim_finite_subcover_image
      (b := {W ∈ spaRationalFamily Aplus | ∃ i, W ⊆ V i})
      (fun W hW ↦ (isTopologicalBasis_spaRationalFamily Aplus).isOpen hW.1) hcov
  exact ⟨𝒲, fun W hW ↦ (h𝒲G hW).1, h𝒲fin, fun W hW ↦ (h𝒲G hW).2,
    by simpa [Set.sUnion_eq_biUnion] using h𝒲cov⟩

/-! ### Standard rational covers -/

omit [IsTopologicalRing A] in
/-- **A rational neighbourhood with prescribed numerators.** Let `x ∈ Spa(A, A⁺)`, let `ϖ` be a
pseudo-uniformiser, and let `d` be outside `supp x`. If `x.valuation a ≤ x.valuation d` for every
`a ∈ F`, then for some `n` the numerators `F` and `ϖ ^ n` generate the unit ideal and
`R((F ∪ {ϖ ^ n}) / d)` contains `x`. -/
theorem exists_span_eq_top_and_mem_rationalSubset_insert_pow [DecidableEq A] {Aplus : Subring A}
    {x : Spv A} (hx : x ∈ spa Aplus) {ϖ : A} (hϖ : IsPseudoUniformizer ϖ) {F : Finset A} {d : A}
    (hd : x.valuation d ≠ 0) (hF : ∀ a ∈ F, x.valuation a ≤ x.valuation d) :
    ∃ n : ℕ, Ideal.span ((insert (ϖ ^ n) F : Finset A) : Set A) = ⊤ ∧
      x ∈ rationalSubset Aplus (insert (ϖ ^ n) F) d := by
  have hv : x.IsContinuous := ((mem_spa_iff _ _).mp hx).1
  obtain ⟨n, hn⟩ := hv.exists_pow_vlt_of_isTopologicallyNilpotent hϖ.isTopologicallyNilpotent
    (f := d) (fun h0 ↦ hd ((mem_supp_iff_valuation_eq_zero x d).mp h0))
  refine ⟨n, Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Finset.mem_insert_self _ _))
    (hϖ.isUnit.pow n), (mem_rationalSubset_iff _ _ _ _).mpr ⟨hx, fun a ha ↦ ?_, fun h0 ↦ hd ?_⟩⟩
  · rcases Finset.mem_insert.mp ha with rfl | ha
    · exact (x.toValuativeRel.vle_total _ _).resolve_right hn
    · exact (valuation_le_iff x a d).mp (hF a ha)
  · rwa [← valuation_le_iff, map_zero, nonpos_iff_eq_zero] at h0

section Tate

variable [IsTateRing A]

/-- Over a Tate ring, if a finite set `T` generates an open ideal, then the standard rational
subsets `(R(T/t))_{t ∈ T}` cover `spa Aplus`. -/
theorem spa_eq_biUnion_rationalSubset_of_isTateRing_of_isOpen (Aplus : Subring A) {T : Finset A}
    (hT : IsOpen ((Ideal.span (T : Set A) : Ideal A) : Set A)) :
    spa Aplus = ⋃ t ∈ T, rationalSubset Aplus T t :=
  spa_eq_biUnion_rationalSubset_of_span_eq_top Aplus
    ((IsTateRing.isOpen_iff_eq_top (Ideal.span (T : Set A))).mp hT)

/-- Over a Tate ring, every rational open has a presentation `R(T/s)` with `s ∈ T` and `T`
generating the unit ideal. -/
theorem exists_spaBasicOpen_of_mem_spaRationalOpens {Aplus : Subring A}
    {U : Opens (spa Aplus)} (hU : U ∈ spaRationalOpens Aplus) :
    ∃ T : Finset A, ∃ s ∈ T, Ideal.span (T : Set A) = ⊤ ∧ U = spaBasicOpen Aplus T s := by
  classical
  obtain ⟨T, s, hT, rfl⟩ := mem_spaRationalOpens_iff_exists_spaBasicOpen.mp hU
  refine ⟨insert s T, s, Finset.mem_insert_self s T, top_le_iff.mp ?_, ?_⟩
  · rw [← IsTateRing.eq_top_of_isOpen hT]
    exact Ideal.span_mono (by simp)
  · ext v
    simp only [SetLike.mem_coe, mem_spaBasicOpen, rationalSubset_insert_self]

/-- **A dominating unit for a standard rational cover** (the input to Wedhorn Lemma 8.34(ii)).
Let `A` be a Tate ring and `T` a finite set generating the unit ideal. Then some unit `ϖ` of `A`
is strictly dominated at every point of `Spa (A, A⁺)` by an element of `T`.

This supplies the unit used to form the Laurent generators `ϖ⁻¹ t` in part (ii). -/
theorem exists_unit_forall_mem_spa_exists_vlt (Aplus : Subring A) {T : Finset A}
    (hT : Ideal.span (T : Set A) = ⊤) :
    ∃ ϖ : Aˣ, ∀ v ∈ spa Aplus, ∃ t ∈ T, v.toValuativeRel.vlt (ϖ : A) t := by
  have hTopen : IsOpen (Ideal.span (T : Set A) : Set A) := by
    rw [hT]
    exact isOpen_univ
  -- Lemma 7.31 on each piece `R(T/t)` of the standard cover
  have hdom (t : A) : ∃ I ∈ 𝓝 (0 : A),
      ∀ a ∈ I, ∀ v ∈ rationalSubset Aplus T t, v.toValuativeRel.vlt a t := by
    have hcpt : IsCompact (rationalSubset Aplus T t) := by
      have h := (isCompact_of_mem_spaRationalFamily
        (mem_spaRationalFamily_iff.mpr ⟨T, t, hTopen, rfl⟩ :
          (Subtype.val ⁻¹' rationalSubset Aplus T t : Set (spa Aplus)) ∈
            spaRationalFamily Aplus)).image continuous_subtypeVal
      rwa [Subtype.image_preimage_coe,
        Set.inter_eq_right.mpr (rationalSubset_subset_spa Aplus T t)] at h
    exact exists_mem_nhds_zero_forall_vlt
      (fun v hv ↦ spa_subset_cont Aplus (rationalSubset_subset_spa Aplus T t hv))
      hcpt fun v hv ↦ ((mem_rationalSubset_iff _ _ _ _).mp hv).2.2
  choose I hI hIt using hdom
  -- a unit in the intersection of these neighbourhoods
  have hc : ContinuousAt (fun a : A ↦ a • (1 : A)) 0 := by fun_prop
  obtain ⟨ϖ, hϖ⟩ := HasZeroSequenceOfUnits.exists_unit_smul_mem (M := A) 1 (zero_smul A 1) hc
    ((Filter.biInter_finset_mem T).mpr fun t _ ↦ hI t)
  refine ⟨ϖ, fun v hv ↦ ?_⟩
  obtain ⟨t, ht, hvt⟩ := Set.mem_iUnion₂.mp
    ((spa_eq_biUnion_rationalSubset_of_span_eq_top Aplus hT).subset hv)
  exact ⟨t, ht, hIt t ϖ (by simpa using Set.mem_iInter₂.mp hϖ t ht) v hvt⟩

/-- **A unit below the denominator.** Over a Tate ring, let `R(T/s)` be a rational open, that is,
`T` generates an open ideal. Then some unit `u` of `A` satisfies `v(u) ≤ v(s)` for every
`v ∈ R(T/s)`. -/
theorem exists_unit_spaBasicOpen_le {Aplus : Subring A} {T : Finset A} {s : A}
    (hT : IsOpen (Ideal.span (T : Set A) : Set A)) :
    ∃ u : Aˣ, spaBasicOpen Aplus T s ≤ spaBasicOpen Aplus {(u : A)} s := by
  obtain ⟨u, hu⟩ := exists_unit_forall_mem_spa_exists_vlt Aplus (IsTateRing.eq_top_of_isOpen hT)
  refine ⟨u, fun v hv ↦ ?_⟩
  obtain ⟨hvT, hvs⟩ := mem_spaBasicOpen_iff_vle.mp hv
  obtain ⟨t, ht, hut⟩ := hu v v.property
  let := (v : Spv A).toValuativeRel
  simp only [mem_spaBasicOpen_iff_vle, Finset.mem_singleton, forall_eq]
  exact ⟨(ValuativeRel.vlt.trans_vle hut (hvT t ht)).vle, hvs⟩

end Tate

end TopologicalRing

end TauCeti.ValuationSpectrum

end
