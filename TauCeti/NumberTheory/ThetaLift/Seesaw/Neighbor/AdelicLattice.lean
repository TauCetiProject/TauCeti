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
import TauCeti.GroupTheory.Coset.SubgroupOf
import TauCeti.NumberTheory.NumberField.Global.Adeles.Denominator
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.MulIndicator
import TauCeti.RingTheory.Ideal.Quotient.Star

/-!
# The adelic neighbour lattice and its away-from-`N` quotient

Over the finite adeles `𝔸ᶠ[E]` of a CM field `E`, fix a set `P` of finite places, marked row
indices `e, e'' : ι`, a column index type `X'`, an adele `η : 𝔸ᶠ[E]`, a finite idele
`π : (𝔸ᶠ[E])ˣ`, and row scaling factors `κ : ι → 𝔸ᶠ[E]`. In the seesaw application, `P` is a set
of places above a split prime `N`, so vanishing on `P ∪ conj P` is the away-from-`N` condition.
Writing `γ = neighborMatrix e e'' (indicatorOne P) η π` for the neighbour matrix of
`TauCeti.ThetaLift.neighborMatrix`, the *neighbour lattice* (`TauCeti.ThetaLift.neighborLattice`)
is the image of the integral matrices `Ô^{ι × X'}` under the Kronecker matrix `(γ * diag κ) ⊗ₖ 1`
(`TauCeti.ThetaLift.neighborLatticeMatrix`). Its elements that vanish on `P ∪ conj P` form the
away-from-`N` sublattice (`TauCeti.ThetaLift.awayNeighborLattice`), which unconditionally equals
the generic away-row lattice `IsDedekindDomain.FiniteAdeleRing.awayRowLattice` for `P ∪ conj P`
(`TauCeti.ThetaLift.awayNeighborLattice_eq_awayRowLattice`).

When `κ` has norm one off `P ∪ conj P` (that is, `(star (κ i) * κ i) v = 1` for all `i` and
`v ∉ P ∪ conj P`), membership in `neighborLattice` for matrices vanishing on `P ∪ conj P` is
simply `conj (κ i) * x (i, a) ∈ Ô`
(`TauCeti.ThetaLift.mem_neighborLattice_iff_of_projectPlaces_eq_zero`). Both `neighborLattice` and
`awayNeighborLattice` have finite quotient modulo integral matrices
(`TauCeti.ThetaLift.instFiniteNeighborQuotient`,
`TauCeti.ThetaLift.instFiniteAwayNeighborQuotient`); these quotients index translates of the
integral lattice `Ô^{ι × X'}` in the theta-lift coset decomposition. Whenever `β ∈ Ô` is such that
`conj β` clears `κ` off `P ∪ conj P` (that is, `(conj β * κ i) v ∈ 𝒪_v` for all `i` and
`v ∉ P ∪ conj P`), the cardinality of `TauCeti.ThetaLift.AwayNeighborQuotient` divides
`Nat.card (ι × X' → Ô ⧸ (β))` (`TauCeti.ThetaLift.natCard_awayNeighborQuotient_dvd`).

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
* `TauCeti.ThetaLift.instFiniteNeighborQuotient`,
  `TauCeti.ThetaLift.instFiniteAwayNeighborQuotient`,
  `TauCeti.ThetaLift.natCard_awayNeighborQuotient_dvd` and
  `TauCeti.ThetaLift.exists_finset_awayNeighborLattice_cosetReps`: finiteness of the quotients
  modulo integral matrices, the divisibility bound for `AwayNeighborQuotient` by
  `Nat.card (ι × X' → Ô ⧸ (β))`, and existence of a finite set of coset representatives.

## Provenance

Adapted from `grh-lean`, file `grh/src/New/UpperBound/Seesaw/NeighbourLattice.lean`
(https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Seesaw/NeighbourLattice.lean,
Apache 2.0, Copyright 2026 Anthropic, PBC), declarations `New.Seesaw.neighbourLattice`,
`New.Seesaw.awayLattice`, `New.Seesaw.AwayLatticeQuotient`,
`New.Seesaw.mem_neighbourLattice_iff_of_mem_vanishingAbove` and
`New.Seesaw.card_awayLatticeQuotient_dvd`. Here the away-from-`N` sublattice is identified
unconditionally with `IsDedekindDomain.FiniteAdeleRing.awayRowLattice`, and the membership,
finiteness, divisibility, and coset-representative results specialize the generic lemmas in
`ScaledRows.lean`, `Global/Adeles/Denominator.lean`, and `GroupTheory/Coset/SubgroupOf.lean`.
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
lattice `awayRowLattice (P ∪ conj P) κ X'`. -/
theorem awayNeighborLattice_eq_awayRowLattice (e e'' : ι) (P : Set (HeightOneSpectrum (𝓞 E)))
    (η : 𝔸ᶠ[E]) (π : (𝔸ᶠ[E])ˣ) (κ : ι → 𝔸ᶠ[E]) :
    awayNeighborLattice X' e e'' P η π κ =
      awayRowLattice (P ∪ HeightOneSpectrum.conjPlace ⁻¹' P) κ X' := by
  -- The neighbour matrix `γ` is the identity at every place outside `P ∪ conj P`.
  have hγ : ∀ v ∉ P ∪ HeightOneSpectrum.conjPlace ⁻¹' P,
      (neighborMatrix e e'' (indicatorOne P) η π).map (fun a ↦ a v) = 1 := by
    intro v hv
    have hvP : v ∉ P := fun h ↦ hv (.inl h)
    have hvC : v ∉ HeightOneSpectrum.conjPlace ⁻¹' P := fun h ↦ hv (.inr h)
    ext i m
    simp only [Matrix.map_apply, neighborMatrix_apply, neighborScale_def, star_indicatorOne,
      FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply, indicatorOne_apply,
      ite_eq_right hvP, ite_eq_right hvC, zero_mul, add_zero, Matrix.one_apply]
    split_ifs <;> simp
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
      · simp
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
  rw [hx_mem]
  refine mem_awayRowLattice_iff_forall_mul_mem_integralAdeles hκ fun p v hv ↦ ?_
  simpa [projectPlaces_apply, hv] using congrArg (fun f : ι × X' → 𝔸ᶠ[E] ↦ f p v) hx

/-- The quotient of `neighborLattice` by its integral matrices is finite for every `P`, `η`, `π`,
and `κ`. -/
instance instFiniteNeighborQuotient (e e'' : ι) (P : Set (HeightOneSpectrum (𝓞 E)))
    (η : 𝔸ᶠ[E]) (π : (𝔸ᶠ[E])ˣ) (κ : ι → 𝔸ᶠ[E]) :
    Finite (neighborLattice X' e e'' P η π κ ⧸
      (piIntegralAdeles (𝓞 E) E (ι × X')).addSubgroupOf
        (neighborLattice X' e e'' P η π κ)) :=
  NumberField.FiniteAdeleRing.finite_quotient_piIntegralAdeles_of_le_map_mulVec _ le_rfl

/-- The away-from-`N` quotient `AwayNeighborQuotient` is finite for every `P`, `η`, `π`, and `κ`.
-/
instance instFiniteAwayNeighborQuotient (e e'' : ι) (P : Set (HeightOneSpectrum (𝓞 E)))
    (η : 𝔸ᶠ[E]) (π : (𝔸ᶠ[E])ˣ) (κ : ι → 𝔸ᶠ[E]) :
    Finite (AwayNeighborQuotient X' e e'' P η π κ) :=
  NumberField.FiniteAdeleRing.finite_quotient_piIntegralAdeles_of_le_map_mulVec _ inf_le_left

/-- Every matrix in `awayNeighborLattice` has denominator `conj β` whenever `conj β * κ i` is
integral at every place outside `P ∪ conj P`. -/
theorem star_mul_mem_integralAdeles_of_mem_awayNeighborLattice {e e'' : ι}
    {P : Set (HeightOneSpectrum (𝓞 E))} (η : 𝔸ᶠ[E]) (π : (𝔸ᶠ[E])ˣ) {κ : ι → 𝔸ᶠ[E]}
    {β : 𝔸ᶠ[E]}
    (hβκ : ∀ i v, v ∉ P ∪ HeightOneSpectrum.conjPlace ⁻¹' P →
      (star β * κ i) v ∈ v.adicCompletionIntegers E)
    {x : ι × X' → 𝔸ᶠ[E]} (hx : x ∈ awayNeighborLattice X' e e'' P η π κ) (p : ι × X') :
    star β * x p ∈ integralAdeles (𝓞 E) E := by
  rw [awayNeighborLattice_eq_awayRowLattice] at hx
  exact mul_mem_integralAdeles_of_mem_awayRowLattice hx p (hβκ p.1)

/-- The number of classes of `awayNeighborLattice` modulo integral matrices divides
`Nat.card (ι × X' → Ô ⧸ (β))`, whenever `conj β * κ i` is integral at every place outside
`P ∪ conj P`. -/
theorem natCard_awayNeighborQuotient_dvd {e e'' : ι} {P : Set (HeightOneSpectrum (𝓞 E))}
    (η : 𝔸ᶠ[E]) (π : (𝔸ᶠ[E])ˣ) {κ : ι → 𝔸ᶠ[E]} (β : integralAdeles (𝓞 E) E)
    (hβκ : ∀ i v, v ∉ P ∪ HeightOneSpectrum.conjPlace ⁻¹' P →
      (star (β : 𝔸ᶠ[E]) * κ i) v ∈ v.adicCompletionIntegers E) :
    Nat.card (AwayNeighborQuotient X' e e'' P η π κ) ∣
      Nat.card (ι × X' → integralAdeles (𝓞 E) E ⧸ Ideal.span {β}) := by
  rw [AwayNeighborQuotient, awayNeighborLattice_eq_awayRowLattice,
    ← Ideal.natCard_fun_quotient_span_star (ι × X') β]
  exact natCard_awayRowLattice_quotient_dvd (P ∪ HeightOneSpectrum.conjPlace ⁻¹' P) κ X' (star β)
    fun i v hv ↦ by simpa only [coe_star_integralAdeles] using hβκ i v hv

/-- Choose one representative in `awayNeighborLattice` for every class modulo integral matrices:
whenever `conj β * κ i` is integral at every place outside `P ∪ conj P`, the number of
representatives divides `Nat.card (ι × X' → Ô ⧸ (β))`. -/
theorem exists_finset_awayNeighborLattice_cosetReps {e e'' : ι}
    {P : Set (HeightOneSpectrum (𝓞 E))} (η : 𝔸ᶠ[E]) (π : (𝔸ᶠ[E])ˣ) {κ : ι → 𝔸ᶠ[E]}
    (β : integralAdeles (𝓞 E) E)
    (hβκ : ∀ i v, v ∉ P ∪ HeightOneSpectrum.conjPlace ⁻¹' P →
      (star (β : 𝔸ᶠ[E]) * κ i) v ∈ v.adicCompletionIntegers E) :
    ∃ t : Finset (awayNeighborLattice X' e e'' P η π κ),
      t.card ∣ Nat.card (ι × X' → integralAdeles (𝓞 E) E ⧸ Ideal.span {β}) ∧
        ∀ x : awayNeighborLattice X' e e'' P η π κ,
          ∃! y, y ∈ t ∧ x.val - y.val ∈ piIntegralAdeles (𝓞 E) E (ι × X') := by
  obtain ⟨t, ht_card, ht⟩ := AddSubgroup.exists_finset_sub_mem_of_finite
    (piIntegralAdeles (𝓞 E) E (ι × X')) (awayNeighborLattice X' e e'' P η π κ)
  exact ⟨t, ht_card ▸ natCard_awayNeighborQuotient_dvd X' η π β hβκ, ht⟩

end TauCeti.ThetaLift
