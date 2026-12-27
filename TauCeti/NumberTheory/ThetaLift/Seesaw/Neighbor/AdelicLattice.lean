/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.ThetaLift.Seesaw.Neighbor.Lattice
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.PiIntegralAdeles
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ScaledRows
import TauCeti.NumberTheory.NumberField.Global.Adeles.Denominator
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Denominator
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.FiniteIndexIdeal
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.MulIndicator
import TauCeti.RingTheory.Ideal.Quotient.Star

/-!
# The adelic neighbour lattice and its away-from-`N` quotient

Over the finite adeles `𝔸ᶠ[E]` of a CM field `E`, let `P` be a set of finite places and
`γ = neighborMatrix e e'' (indicatorOne P) η π` the neighbour matrix of
`TauCeti.ThetaLift.neighborMatrix`. The *neighbour lattice* (`TauCeti.ThetaLift.neighborLattice`)
is the image of the integral matrices `Ô^{ι × X'}` under the Kronecker matrix `(γ * diag κ) ⊗ₖ 1`
(`TauCeti.ThetaLift.neighborLatticeMatrix`). Its elements that vanish on `P ∪ conj P` form the
away-from-`N` sublattice (`TauCeti.ThetaLift.awayNeighborLattice`), which unconditionally equals
the generic away-row lattice `IsDedekindDomain.FiniteAdeleRing.awayRowLattice` for `P ∪ conj P`
(`TauCeti.ThetaLift.awayNeighborLattice_eq_awayRowLattice`).

When `κ` has norm one off `P ∪ conj P` (that is, `(star (κ i) * κ i) v = 1` for all `i` and
`v ∉ P ∪ conj P`), membership in `neighborLattice` for matrices vanishing on `P ∪ conj P` is
simply `conj (κ i) * x (i, a) ∈ Ô`
(`TauCeti.ThetaLift.mem_neighborLattice_iff_of_projectPlaces_eq_zero`). The quotient
`TauCeti.ThetaLift.AwayNeighborQuotient` of `awayNeighborLattice` by its integral matrices is
always finite (`TauCeti.ThetaLift.instFiniteAwayNeighborQuotient`), and whenever `β ∈ Ô` clears
`κ` off `P ∪ conj P` (`(conj β * κ i) v ∈ 𝒪_v` for all `i` and `v ∉ P ∪ conj P`), its cardinality
divides `Nat.card (ι × X' → Ô ⧸ (β))` (`TauCeti.ThetaLift.natCard_awayNeighborQuotient_dvd`).

## Main definitions

* `TauCeti.ThetaLift.neighborLattice`: the image of `Ô^{ι × X'}` under `(γ * diag κ) ⊗ₖ 1`.
* `TauCeti.ThetaLift.awayNeighborLattice`: the elements of `neighborLattice` vanishing on
  `P ∪ conj P`.
* `TauCeti.ThetaLift.AwayNeighborQuotient`: the quotient of `awayNeighborLattice` by its integral
  matrices.

## Main results

* `TauCeti.ThetaLift.awayNeighborLattice_eq_awayRowLattice`: `awayNeighborLattice` equals
  `awayRowLattice (P ∪ conj P) κ X'`.
* `TauCeti.ThetaLift.mem_neighborLattice_iff_of_projectPlaces_eq_zero`: when
  `(star (κ i) * κ i) v = 1` for all `i` and `v ∉ P ∪ conj P`, a matrix vanishing on `P ∪ conj P`
  lies in `neighborLattice` iff `conj (κ i) * x (i, a) ∈ Ô` for every entry.
* `TauCeti.ThetaLift.instFiniteAwayNeighborQuotient`,
  `TauCeti.ThetaLift.natCard_awayNeighborQuotient_dvd` and
  `TauCeti.ThetaLift.exists_finset_awayNeighborLattice_cosetReps`: finiteness of
  `AwayNeighborQuotient`, its divisibility bound by `Nat.card (ι × X' → Ô ⧸ (β))`, and existence
  of a finite set of coset representatives.

## Provenance

Adapted from `grh-lean`, file `grh/src/New/UpperBound/Seesaw/NeighbourLattice.lean`
(https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Seesaw/NeighbourLattice.lean,
Apache 2.0, Copyright 2026 Anthropic, PBC), declarations `New.Seesaw.neighbourLattice`,
`New.Seesaw.awayLattice`, `New.Seesaw.AwayLatticeQuotient`,
`New.Seesaw.mem_neighbourLattice_iff_of_mem_vanishingAbove` and
`New.Seesaw.card_awayLatticeQuotient_dvd`. Here the away-from-`N` sublattice is identified
unconditionally with `IsDedekindDomain.FiniteAdeleRing.awayRowLattice`, and the finiteness,
divisibility, and coset-representative results reuse
`IsDedekindDomain.FiniteAdeleRing.relIndex_piIntegralAdeles_dvd_card` and
`IsDedekindDomain.FiniteAdeleRing.exists_finset_sub_mem_piIntegralAdeles_of_finite`.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField NumberField.IsCMField
open scoped NumberField NumberField.AdeleRing

namespace TauCeti.ThetaLift

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
variable (X' : Type*) [Fintype X'] [DecidableEq X']

/-- The **neighbour lattice** of a pair of edges over the finite adeles of `E`: the image of the
integral matrices `Ô^{ι × X'}` under left multiplication by `(γ * diag κ) ⊗ₖ 1`, where `γ` is the
neighbour matrix at the indicator of `P`. -/
noncomputable def neighborLattice (e e'' : ι) (P : Set (HeightOneSpectrum (𝓞 E)))
    (η : 𝔸ᶠ[E]) (π : (𝔸ᶠ[E])ˣ) (κ : ι → 𝔸ᶠ[E]) : AddSubgroup (ι × X' → 𝔸ᶠ[E]) :=
  (piIntegralAdeles (𝓞 E) E (ι × X')).map
    (neighborLatticeMatrix X' e e'' (indicatorOne P) η π κ).mulVecLin.toAddMonoidHom

/-- Unfolding lemma for `neighborLattice`. -/
theorem neighborLattice_def (e e'' : ι) (P : Set (HeightOneSpectrum (𝓞 E)))
    (η : 𝔸ᶠ[E]) (π : (𝔸ᶠ[E])ˣ) (κ : ι → 𝔸ᶠ[E]) :
    neighborLattice X' e e'' P η π κ =
      (piIntegralAdeles (𝓞 E) E (ι × X')).map
        (neighborLatticeMatrix X' e e'' (indicatorOne P) η π κ).mulVecLin.toAddMonoidHom :=
  (rfl)

/-- Membership in `neighborLattice` is being the image of an integral matrix under
`(γ * diag κ) ⊗ₖ 1`. -/
theorem mem_neighborLattice_iff {e e'' : ι} {P : Set (HeightOneSpectrum (𝓞 E))}
    {η : 𝔸ᶠ[E]} {π : (𝔸ᶠ[E])ˣ} {κ : ι → 𝔸ᶠ[E]} {x : ι × X' → 𝔸ᶠ[E]} :
    x ∈ neighborLattice X' e e'' P η π κ ↔
      ∃ x₀ ∈ piIntegralAdeles (𝓞 E) E (ι × X'),
        neighborLatticeMatrix X' e e'' (indicatorOne P) η π κ *ᵥ x₀ = x :=
  Iff.rfl

/-- The **away-from-`N` neighbour lattice**: the elements of `neighborLattice` that vanish at the
places of `P` and their conjugates. -/
noncomputable def awayNeighborLattice (e e'' : ι) (P : Set (HeightOneSpectrum (𝓞 E)))
    (η : 𝔸ᶠ[E]) (π : (𝔸ᶠ[E])ˣ) (κ : ι → 𝔸ᶠ[E]) : AddSubgroup (ι × X' → 𝔸ᶠ[E]) :=
  neighborLattice X' e e'' P η π κ ⊓
    ((indicatorOne (K := E) (P ∪ HeightOneSpectrum.conjPlace ⁻¹' P)) •
      AddMonoidHom.id (ι × X' → 𝔸ᶠ[E])).ker

/-- Unfolding lemma for `awayNeighborLattice`. -/
theorem awayNeighborLattice_def (e e'' : ι) (P : Set (HeightOneSpectrum (𝓞 E)))
    (η : 𝔸ᶠ[E]) (π : (𝔸ᶠ[E])ˣ) (κ : ι → 𝔸ᶠ[E]) :
    awayNeighborLattice X' e e'' P η π κ =
      neighborLattice X' e e'' P η π κ ⊓
        ((indicatorOne (K := E) (P ∪ HeightOneSpectrum.conjPlace ⁻¹' P)) •
          AddMonoidHom.id (ι × X' → 𝔸ᶠ[E])).ker :=
  (rfl)

/-- A matrix lies in `awayNeighborLattice` iff it lies in `neighborLattice` and its projection onto
`P ∪ conj P` is zero. -/
@[simp]
theorem mem_awayNeighborLattice_iff {e e'' : ι} {P : Set (HeightOneSpectrum (𝓞 E))}
    {η : 𝔸ᶠ[E]} {π : (𝔸ᶠ[E])ˣ} {κ : ι → 𝔸ᶠ[E]} {x : ι × X' → 𝔸ᶠ[E]} :
    x ∈ awayNeighborLattice X' e e'' P η π κ ↔
      x ∈ neighborLattice X' e e'' P η π κ ∧
        projectPlaces (P ∪ HeightOneSpectrum.conjPlace ⁻¹' P) x = 0 := by
  simp [awayNeighborLattice, projectPlaces_eq_smul]

/-- The quotient of `awayNeighborLattice` by its integral matrices. -/
abbrev AwayNeighborQuotient (e e'' : ι) (P : Set (HeightOneSpectrum (𝓞 E)))
    (η : 𝔸ᶠ[E]) (π : (𝔸ᶠ[E])ˣ) (κ : ι → 𝔸ᶠ[E]) : Type _ :=
  awayNeighborLattice X' e e'' P η π κ ⧸
    (piIntegralAdeles (𝓞 E) E (ι × X')).addSubgroupOf (awayNeighborLattice X' e e'' P η π κ)

/-- The away-from-`N` neighbour lattice coincides unconditionally with the generic away-row
lattice `awayRowLattice (P ∪ conj P) κ X'`, because the neighbour matrix `γ` is the identity at
every place outside `P ∪ conj P`. -/
theorem awayNeighborLattice_eq_awayRowLattice (e e'' : ι) (P : Set (HeightOneSpectrum (𝓞 E)))
    (η : 𝔸ᶠ[E]) (π : (𝔸ᶠ[E])ˣ) (κ : ι → 𝔸ᶠ[E]) :
    awayNeighborLattice X' e e'' P η π κ =
      awayRowLattice (P ∪ HeightOneSpectrum.conjPlace ⁻¹' P) κ X' := by
  have hγ : ∀ v ∉ P ∪ HeightOneSpectrum.conjPlace ⁻¹' P,
      (neighborMatrix e e'' (indicatorOne P) η π).map (fun a ↦ a v) = 1 := by
    intro v hv
    have hvP : v ∉ P := fun h ↦ hv (.inl h)
    have hvC : v ∉ HeightOneSpectrum.conjPlace ⁻¹' P := fun h ↦ hv (.inr h)
    ext i m
    simp only [Matrix.map_apply, neighborMatrix_apply, neighborScale_def, star_indicatorOne,
      FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply, indicatorOne_apply,
      ite_eq_right hvP, ite_eq_right hvC, zero_mul, add_zero, Matrix.one_apply]
    split_ifs <;> rfl
  ext x
  rw [mem_awayNeighborLattice_iff, mem_neighborLattice_iff,
    mem_awayRowLattice_iff_exists_mulVec (neighborMatrix e e'' (indicatorOne P) η π) hγ, and_comm]
  refine and_congr ?_ ?_
  · constructor
    · intro hx p v hv
      simpa [projectPlaces_apply, hv] using congrArg (fun f : ι × X' → 𝔸ᶠ[E] ↦ f p v) hx
    · intro hx
      funext p
      apply FiniteAdeleRing.ext E
      intro v
      rw [projectPlaces_apply]
      split_ifs with hv
      · exact hx p v hv
      · rfl
  · refine exists_congr fun z ↦ and_congr_right fun _ ↦ ?_
    constructor
    · rintro rfl i j
      exact neighborLatticeMatrix_mulVec X' e e'' (indicatorOne P) η π κ z (i, j)
    · intro h
      funext ⟨i, j⟩
      rw [neighborLatticeMatrix_mulVec]
      exact (h i j).symm

/-- Away from `P` and its conjugate places, when `κ` has norm one off `P ∪ conj P`
(`∀ i v, v ∉ P ∪ conj P → (star (κ i) * κ i) v = 1`), `neighborLattice` is the standard lattice
with its rows scaled by `κ`: a matrix vanishing on `P ∪ conj P` lies in `neighborLattice` iff
`conj (κ i) * x (i, a)` is integral in every entry. -/
theorem mem_neighborLattice_iff_of_projectPlaces_eq_zero {e e'' : ι}
    {P : Set (HeightOneSpectrum (𝓞 E))} (η : 𝔸ᶠ[E]) (π : (𝔸ᶠ[E])ˣ) {κ : ι → 𝔸ᶠ[E]}
    (hκ : ∀ i v, v ∉ P ∪ HeightOneSpectrum.conjPlace ⁻¹' P → (star (κ i) * κ i) v = 1)
    {x : ι × X' → 𝔸ᶠ[E]}
    (hx : projectPlaces (P ∪ HeightOneSpectrum.conjPlace ⁻¹' P) x = 0) :
    x ∈ neighborLattice X' e e'' P η π κ ↔
      ∀ p : ι × X', star (κ p.1) * x p ∈ integralAdeles (𝓞 E) E := by
  have hx_mem : x ∈ neighborLattice X' e e'' P η π κ ↔
      x ∈ awayRowLattice (P ∪ HeightOneSpectrum.conjPlace ⁻¹' P) κ X' := by
    rw [← awayNeighborLattice_eq_awayRowLattice X' e e'' P η π κ, mem_awayNeighborLattice_iff]
    exact (and_iff_left hx).symm
  rw [hx_mem, mem_awayRowLattice_iff]
  constructor
  · rintro ⟨z, hz, hxz⟩ p
    rw [mem_integralAdeles]
    intro v
    have hzv := mem_integralAdeles.mp (mem_piIntegralAdeles.mp hz p) v
    by_cases hv : v ∈ P ∪ HeightOneSpectrum.conjPlace ⁻¹' P
    · rw [hxz p, FiniteAdeleRing.mul_apply, FiniteAdeleRing.mul_apply, FiniteAdeleRing.mul_apply,
        indicatorOne_apply, ite_eq_right (Set.notMem_compl_iff.mpr hv), zero_mul, zero_mul,
        mul_zero]
      exact zero_mem _
    · have hκv : (star (κ p.1)) v * (κ p.1) v = 1 := by
        simpa [FiniteAdeleRing.mul_apply] using hκ p.1 v hv
      rw [hxz p, FiniteAdeleRing.mul_apply, FiniteAdeleRing.mul_apply, FiniteAdeleRing.mul_apply,
        indicatorOne_apply, ite_eq_left (Set.mem_compl hv), one_mul, ← mul_assoc, hκv, one_mul]
      exact hzv
  · intro h
    refine ⟨fun p ↦ star (κ p.1) * x p, mem_piIntegralAdeles.mpr h, fun p ↦ ?_⟩
    apply FiniteAdeleRing.ext E
    intro v
    by_cases hv : v ∈ P ∪ HeightOneSpectrum.conjPlace ⁻¹' P
    · have hxv : x p v = 0 := by
        simpa [projectPlaces_apply, hv] using congrArg (fun f : ι × X' → 𝔸ᶠ[E] ↦ f p v) hx
      rw [hxv, FiniteAdeleRing.mul_apply, FiniteAdeleRing.mul_apply, indicatorOne_apply,
        ite_eq_right (Set.notMem_compl_iff.mpr hv), zero_mul, zero_mul]
    · have hκv : (κ p.1) v * (star (κ p.1)) v = 1 := by
        rw [mul_comm]
        simpa [FiniteAdeleRing.mul_apply] using hκ p.1 v hv
      rw [FiniteAdeleRing.mul_apply, FiniteAdeleRing.mul_apply, FiniteAdeleRing.mul_apply,
        indicatorOne_apply, ite_eq_left (Set.mem_compl hv), one_mul, ← mul_assoc, hκv, one_mul]

/-- The away-from-`N` quotient `AwayNeighborQuotient` is always finite, because the finite matrix
`(γ * diag κ) ⊗ₖ 1` has a common positive integer denominator. -/
instance instFiniteAwayNeighborQuotient (e e'' : ι) (P : Set (HeightOneSpectrum (𝓞 E)))
    (η : 𝔸ᶠ[E]) (π : (𝔸ᶠ[E])ˣ) (κ : ι → 𝔸ᶠ[E]) :
    Finite (AwayNeighborQuotient X' e e'' P η π κ) := by
  set M := neighborLatticeMatrix X' e e'' (indicatorOne P) η π κ
  obtain ⟨m, hm0, hm⟩ := NumberField.FiniteAdeleRing.exists_natCast_mul_forall_mem_integralAdeles
    (fun pq : (ι × X') × (ι × X') ↦ M pq.1 pq.2)
  have hm_unit : IsUnit (((m : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E])) := by
    have hE : IsUnit (m : E) := Ne.isUnit (Nat.cast_ne_zero.mpr hm0)
    simpa only [SubringClass.coe_natCast, map_natCast] using hE.map (algebraMap E 𝔸ᶠ[E])
  refine finite_quotient_piIntegralAdeles_of_mul_mem _ (m : integralAdeles (𝓞 E) E) hm_unit ?_
  intro x hx p
  obtain ⟨x₀, hx₀, rfl⟩ :=
    (mem_neighborLattice_iff X').mp ((mem_awayNeighborLattice_iff X').mp hx).1
  rw [SubringClass.coe_natCast, mulVec, dotProduct, Finset.mul_sum]
  refine sum_mem fun q _ ↦ ?_
  rw [← mul_assoc]
  exact mul_mem (hm (p, q)) (mem_piIntegralAdeles.mp hx₀ q)

/-- Every matrix in `awayNeighborLattice` has denominator `conj β` whenever `conj β * κ i` is
integral at every place outside `P ∪ conj P`. -/
theorem star_mul_mem_integralAdeles_of_mem_awayNeighborLattice {e e'' : ι}
    {P : Set (HeightOneSpectrum (𝓞 E))} (η : 𝔸ᶠ[E]) (π : (𝔸ᶠ[E])ˣ) {κ : ι → 𝔸ᶠ[E]}
    {β : 𝔸ᶠ[E]}
    (hβκ : ∀ i v, v ∉ P ∪ HeightOneSpectrum.conjPlace ⁻¹' P →
      (star β * κ i) v ∈ v.adicCompletionIntegers E)
    {x : ι × X' → 𝔸ᶠ[E]} (hx : x ∈ awayNeighborLattice X' e e'' P η π κ) (p : ι × X') :
    star β * x p ∈ integralAdeles (𝓞 E) E := by
  rw [awayNeighborLattice_eq_awayRowLattice, mem_awayRowLattice_iff] at hx
  obtain ⟨z, hz, hxz⟩ := hx
  rw [mem_integralAdeles]
  intro v
  have hzv := mem_integralAdeles.mp (mem_piIntegralAdeles.mp hz p) v
  by_cases hv : v ∈ P ∪ HeightOneSpectrum.conjPlace ⁻¹' P
  · rw [hxz p, FiniteAdeleRing.mul_apply, FiniteAdeleRing.mul_apply, FiniteAdeleRing.mul_apply,
      indicatorOne_apply, ite_eq_right (Set.notMem_compl_iff.mpr hv), zero_mul, zero_mul, mul_zero]
    exact zero_mem _
  · rw [hxz p, FiniteAdeleRing.mul_apply, FiniteAdeleRing.mul_apply, FiniteAdeleRing.mul_apply,
      indicatorOne_apply, ite_eq_left (Set.mem_compl hv), one_mul, ← mul_assoc]
    exact mul_mem (hβκ p.1 v hv) hzv

/-- The number of classes of `awayNeighborLattice` modulo integral matrices divides
`Nat.card (ι × X' → Ô ⧸ (β))`, whenever `β ∈ Ô` clears `κ` off `P ∪ conj P`. -/
theorem natCard_awayNeighborQuotient_dvd {e e'' : ι} {P : Set (HeightOneSpectrum (𝓞 E))}
    (η : 𝔸ᶠ[E]) (π : (𝔸ᶠ[E])ˣ) {κ : ι → 𝔸ᶠ[E]} (β : integralAdeles (𝓞 E) E)
    (hβκ : ∀ i v, v ∉ P ∪ HeightOneSpectrum.conjPlace ⁻¹' P →
      (star (β : 𝔸ᶠ[E]) * κ i) v ∈ v.adicCompletionIntegers E) :
    Nat.card (AwayNeighborQuotient X' e e'' P η π κ) ∣
      Nat.card (ι × X' → integralAdeles (𝓞 E) E ⧸ Ideal.span {β}) := by
  by_cases hcard : (Ideal.span {β}).cardQuot = 0
  · rcases isEmpty_or_nonempty (ι × X') with hE | hNE
    · have : Subsingleton (AwayNeighborQuotient X' e e'' P η π κ) :=
        ⟨fun a b ↦ Quotient.inductionOn₂ a b fun x y ↦
          congrArg QuotientAddGroup.mk (Subsingleton.elim x y)⟩
      rw [Nat.card_unique]
      exact one_dvd _
    · rw [Nat.card_fun, ← Submodule.cardQuot_apply, hcard, zero_pow Nat.card_pos.ne']
      exact dvd_zero _
  · have hβ_unit : IsUnit (β : 𝔸ᶠ[E]) := isUnit_coe_of_cardQuot_span_singleton_ne_zero hcard
    have hstar_reg : IsLeftRegular ((star β : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) := by
      rw [coe_star_integralAdeles]
      exact hβ_unit.star.isRegular.left
    have hdvd := relIndex_piIntegralAdeles_dvd_card
      (awayNeighborLattice X' e e'' P η π κ) (star β) hstar_reg fun x hx p ↦ by
        rw [coe_star_integralAdeles]
        exact star_mul_mem_integralAdeles_of_mem_awayNeighborLattice X' η π hβκ hx p
    rw [AddSubgroup.relIndex, AddSubgroup.index_eq_card,
      Ideal.natCard_fun_quotient_span_star (ι × X') β] at hdvd
    exact hdvd

/-- Choose one representative in `awayNeighborLattice` for every class modulo integral matrices:
whenever `β ∈ Ô` clears `κ` off `P ∪ conj P`, the number of representatives divides
`Nat.card (ι × X' → Ô ⧸ (β))`. -/
theorem exists_finset_awayNeighborLattice_cosetReps {e e'' : ι}
    {P : Set (HeightOneSpectrum (𝓞 E))} (η : 𝔸ᶠ[E]) (π : (𝔸ᶠ[E])ˣ) {κ : ι → 𝔸ᶠ[E]}
    (β : integralAdeles (𝓞 E) E)
    (hβκ : ∀ i v, v ∉ P ∪ HeightOneSpectrum.conjPlace ⁻¹' P →
      (star (β : 𝔸ᶠ[E]) * κ i) v ∈ v.adicCompletionIntegers E) :
    ∃ t : Finset (awayNeighborLattice X' e e'' P η π κ),
      t.card ∣ Nat.card (ι × X' → integralAdeles (𝓞 E) E ⧸ Ideal.span {β}) ∧
        ∀ x : awayNeighborLattice X' e e'' P η π κ,
          ∃! y, y ∈ t ∧ x.val - y.val ∈ piIntegralAdeles (𝓞 E) E (ι × X') := by
  obtain ⟨t, ht_card, ht⟩ :=
    exists_finset_sub_mem_piIntegralAdeles_of_finite (awayNeighborLattice X' e e'' P η π κ)
  exact ⟨t, ht_card ▸ natCard_awayNeighborQuotient_dvd X' η π β hβκ, ht⟩

end TauCeti.ThetaLift
