/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.ThetaLift.Seesaw.Neighbor.Lattice
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.PiIntegralAdeles
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.NumberTheory.NumberField.Global.Adeles.Denominator
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Denominator
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.FiniteIndexIdeal
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.MulIndicator

/-!
# The adelic neighbour lattice and its away-from-`N` quotient

Over a commutative star ring `R`, let `γ = neighborMatrix e e'' j η π` be the neighbour matrix of
`TauCeti.ThetaLift.neighborMatrix` and `κ : ι → R` row scaling factors. The matrix
`(γ * diag κ) ⊗ₖ 1` (`TauCeti.ThetaLift.neighborLatticeMatrix`) acts on `ι × X'` matrices by
scaling each row `i` by `κ i` and then multiplying each column by `γ`. When `e ≠ e''`, `j` is an
idempotent with `j * conj j = 0`, and each `κ i` has norm one, this matrix is unitary
(`TauCeti.ThetaLift.neighborLatticeUnitary`). On vectors killed by `j + conj j` it acts purely by
row scaling (`TauCeti.ThetaLift.neighborLatticeMatrix_mulVec_of_add_star_mul_eq_zero`), and when
each `κ i` acts as `1` on `j` and `conj j`, `γ` commutes with `diag κ`
(`TauCeti.ThetaLift.commute_neighborMatrix_diagonal`).

Over the finite adeles `𝔸ᶠ[E]` of a CM field `E`, with `j` the indicator of a set `P` of finite
places disjoint from its conjugate `conj P`, the *neighbour lattice*
(`TauCeti.ThetaLift.neighborLattice`) is the image of the integral matrices `Ô^{ι × X'}` under
`(γ * diag κ) ⊗ₖ 1`. Its elements that vanish on `P ∪ conj P` form the away-from-`N` sublattice
(`TauCeti.ThetaLift.awayNeighborLattice`), where membership is simply `conj (κ i) * x (i, a) ∈ Ô`
(`TauCeti.ThetaLift.mem_neighborLattice_iff_of_projectPlaces_eq_zero`). The quotient
`TauCeti.ThetaLift.AwayNeighborQuotient` of `awayNeighborLattice` by its integral matrices is
always finite (`TauCeti.ThetaLift.instFiniteAwayNeighborQuotient`), and whenever `β ∈ Ô` satisfies
`conj β * κ i ∈ Ô` for all `i`, its cardinality divides `Nat.card (ι × X' → Ô ⧸ (β))`
(`TauCeti.ThetaLift.natCard_awayNeighborQuotient_dvd`).

## Main definitions

* `TauCeti.ThetaLift.neighborLatticeMatrix`, `TauCeti.ThetaLift.neighborLatticeUnitary`: the
  matrix `(γ * diag κ) ⊗ₖ 1` and its lift to `Matrix.unitaryGroup (ι × X') R`.
* `TauCeti.ThetaLift.neighborLattice`: the image of `Ô^{ι × X'}` under `(γ * diag κ) ⊗ₖ 1`.
* `TauCeti.ThetaLift.awayNeighborLattice`: the elements of `neighborLattice` vanishing on
  `P ∪ conj P`.
* `TauCeti.ThetaLift.AwayNeighborQuotient`: the quotient of `awayNeighborLattice` by its integral
  matrices.

## Main results

* `TauCeti.ThetaLift.commute_neighborMatrix_diagonal`: `γ` commutes with `diag κ` when `κ` acts as
  `1` on `j` and `conj j`.
* `TauCeti.ThetaLift.neighborLatticeMatrix_mem_unitaryGroup`: `(γ * diag κ) ⊗ₖ 1` is unitary.
* `TauCeti.ThetaLift.mem_neighborLattice_iff_of_projectPlaces_eq_zero`: off `P ∪ conj P`, a matrix
  lies in `neighborLattice` iff `conj (κ i) * x (i, a) ∈ Ô` for every entry.
* `TauCeti.ThetaLift.instFiniteAwayNeighborQuotient`,
  `TauCeti.ThetaLift.natCard_awayNeighborQuotient_dvd` and
  `TauCeti.ThetaLift.exists_finset_awayNeighborLattice_cosetReps`: finiteness of
  `AwayNeighborQuotient`, its divisibility bound by `Nat.card (ι × X' → Ô ⧸ (β))`, and existence
  of a finite set of coset representatives.

## Provenance

Adapted from `grh-lean`, file `grh/src/New/UpperBound/Seesaw/NeighbourLattice.lean`
(https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Seesaw/NeighbourLattice.lean,
Apache 2.0, Copyright 2026 Anthropic, PBC), declarations
`New.Seesaw.commute_neighbourMatrix_diagonal`, `New.Seesaw.latticeUnitary`,
`New.Seesaw.neighbourLattice`, `New.Seesaw.awayLattice`, `New.Seesaw.AwayLatticeQuotient`,
`New.Seesaw.latticeUnitary_smul_of_mem_vanishingAbove`,
`New.Seesaw.mem_neighbourLattice_iff_of_mem_vanishingAbove` and
`New.Seesaw.card_awayLatticeQuotient_dvd`. Here the algebraic layer is stated over any commutative
star ring for arbitrary index types `ι`, `X'` and two marked indices `e ≠ e''`, and the adelic
divisibility bound reuses `IsDedekindDomain.FiniteAdeleRing.relIndex_piIntegralAdeles_dvd_card`.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField NumberField.IsCMField
open scoped Kronecker NumberField NumberField.AdeleRing

namespace TauCeti.ThetaLift

section Ring

variable {R ι : Type*} [CommRing R] [StarRing R] [DecidableEq ι]

/-- The neighbour matrix `γ = neighborMatrix e e'' j η π` commutes with `diagonal κ` when every
scaling factor `κ i` acts as `1` on `j` and `star j`. -/
theorem commute_neighborMatrix_diagonal [Fintype ι] (e e'' : ι) {j : R} (η : R) (π : Rˣ)
    {κ : ι → R} (hj : ∀ i, j * κ i = j) (hj' : ∀ i, star j * κ i = star j) :
    Commute (neighborMatrix e e'' j η π) (diagonal κ) := by
  have h_scale (i : ι) : neighborScale j π * κ i = neighborScale j π := by
    rw [neighborScale_def, add_mul, mul_right_comm j, hj i, mul_right_comm (star j), hj' i]
  rw [Commute, SemiconjBy]
  ext i m
  rw [mul_diagonal, diagonal_mul, neighborMatrix_apply]
  by_cases him : i = m
  · subst him
    simp only [↓reduceIte, one_mul, mul_one, add_mul, mul_add]
    congr 1
    ring
  · simp only [him, ↓reduceIte, zero_add]
    calc
      neighborScale j π * (neighborAxis e e'' j η i * star (neighborAxis e e'' j η m)) * κ m
        = (neighborScale j π * κ m) *
            (neighborAxis e e'' j η i * star (neighborAxis e e'' j η m)) := by ring
      _ = (neighborScale j π * κ i) *
            (neighborAxis e e'' j η i * star (neighborAxis e e'' j η m)) := by
        rw [h_scale m, h_scale i]
      _ = κ i * (neighborScale j π *
            (neighborAxis e e'' j η i * star (neighborAxis e e'' j η m))) := by ring

variable (X' : Type*) [DecidableEq X']

/-- The matrix `(γ * diag κ) ⊗ₖ 1` acting on `ι × X'` matrices by scaling row `i` by `κ i` and
then applying `γ = neighborMatrix e e'' j η π` to each column. -/
def neighborLatticeMatrix [Fintype ι] (e e'' : ι) (j η : R) (π : Rˣ) (κ : ι → R) :
    Matrix (ι × X') (ι × X') R :=
  (neighborMatrix e e'' j η π * diagonal κ) ⊗ₖ (1 : Matrix X' X' R)

/-- Unfolding lemma for `neighborLatticeMatrix`. -/
theorem neighborLatticeMatrix_def [Fintype ι] (e e'' : ι) (j η : R) (π : Rˣ) (κ : ι → R) :
    neighborLatticeMatrix X' e e'' j η π κ =
      (neighborMatrix e e'' j η π * diagonal κ) ⊗ₖ (1 : Matrix X' X' R) :=
  (rfl)

variable [Fintype ι] [Fintype X']

/-- Left multiplication by `(γ * diag κ) ⊗ₖ 1` scales row `i` by `κ i` and then multiplies each
column by `γ`. -/
theorem neighborLatticeMatrix_mulVec (e e'' : ι) (j η : R) (π : Rˣ) (κ : ι → R)
    (x : ι × X' → R) (p : ι × X') :
    (neighborLatticeMatrix X' e e'' j η π κ *ᵥ x) p =
      (neighborMatrix e e'' j η π *ᵥ fun i ↦ κ i * x (i, p.2)) p.1 := by
  simp [neighborLatticeMatrix_def, mulVec, dotProduct, kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_diagonal, mul_assoc]

/-- On a matrix `x` killed by `j + star j`, where `j` is an idempotent with `j * star j = 0`, the
matrix `(γ * diag κ) ⊗ₖ 1` acts purely by row scaling `κ`. -/
theorem neighborLatticeMatrix_mulVec_of_add_star_mul_eq_zero (e e'' : ι) {j : R}
    (hj : IsIdempotentElem j) (hjj : j * star j = 0) (η : R) (π : Rˣ) (κ : ι → R)
    {x : ι × X' → R} (hx : ∀ p, (j + star j) * x p = 0) (p : ι × X') :
    (neighborLatticeMatrix X' e e'' j η π κ *ᵥ x) p = κ p.1 * x p := by
  have hjx (q : ι × X') : j * x q = 0 := by
    have h := congrArg (j * ·) (hx q)
    rw [mul_zero, ← mul_assoc, mul_add, hj.eq, hjj, add_zero] at h
    exact h
  have hsx (q : ι × X') : star j * x q = 0 := by
    have h := congrArg (star j * ·) (hx q)
    rw [mul_zero, ← mul_assoc, mul_add, mul_comm (star j) j, hjj, zero_add, hj.star.eq] at h
    exact h
  have hAx (q : ι × X') : neighborScale j π * (κ q.1 * x q) = 0 := by
    rw [neighborScale_def, add_mul]
    have h1 : j * ((π : R) - 1) * (κ q.1 * x q) = ((π : R) - 1) * κ q.1 * (j * x q) := by ring
    have h2 : star j * (star (↑π⁻¹ : R) - 1) * (κ q.1 * x q) =
        (star (↑π⁻¹ : R) - 1) * κ q.1 * (star j * x q) := by ring
    rw [h1, h2, hjx q, hsx q, mul_zero, mul_zero, add_zero]
  rw [neighborLatticeMatrix_mulVec, neighborMatrix_mulVec]
  have hsum : neighborScale j π * (κ e * x (e, p.2) + η * j * (κ e'' * x (e'', p.2))) = 0 := by
    rw [mul_add, hAx (e, p.2), zero_add]
    calc
      neighborScale j π * (η * j * (κ e'' * x (e'', p.2)))
        = η * j * (neighborScale j π * (κ e'' * x (e'', p.2))) := by ring
      _ = 0 := by rw [hAx (e'', p.2), mul_zero]
  rw [hsum, zero_mul, add_zero]

/-- For `e ≠ e''`, an idempotent `j` with `j * star j = 0`, and row factors `κ` of norm one, the
matrix `(γ * diag κ) ⊗ₖ 1` is unitary. -/
theorem neighborLatticeMatrix_mem_unitaryGroup {e e'' : ι} (hne : e ≠ e'') {j : R}
    (hj : IsIdempotentElem j) (hjj : j * star j = 0) (η : R) (π : Rˣ) {κ : ι → R}
    (hκ : ∀ i, star (κ i) * κ i = 1) :
    neighborLatticeMatrix X' e e'' j η π κ ∈ unitaryGroup (ι × X') R := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, neighborLatticeMatrix_def,
    conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, one_mul, conjTranspose_mul,
    diagonal_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc (neighborMatrix e e'' j η π)ᴴ,
    conjTranspose_neighborMatrix_mul_self hne hj hjj η π, Matrix.one_mul,
    diagonal_mul_diagonal]
  have hdiag : diagonal (fun i ↦ star κ i * κ i) = (1 : Matrix ι ι R) := by
    simp [hκ]
  rw [hdiag, one_kronecker_one]

/-- The matrix `(γ * diag κ) ⊗ₖ 1` as an element of `Matrix.unitaryGroup (ι × X') R`. -/
def neighborLatticeUnitary {e e'' : ι} (hne : e ≠ e'') {j : R}
    (hj : IsIdempotentElem j) (hjj : j * star j = 0) (η : R) (π : Rˣ) {κ : ι → R}
    (hκ : ∀ i, star (κ i) * κ i = 1) : unitaryGroup (ι × X') R :=
  ⟨neighborLatticeMatrix X' e e'' j η π κ,
    neighborLatticeMatrix_mem_unitaryGroup X' hne hj hjj η π hκ⟩

/-- The underlying matrix of `neighborLatticeUnitary` is `neighborLatticeMatrix`. -/
@[simp]
theorem coe_neighborLatticeUnitary {e e'' : ι} (hne : e ≠ e'') {j : R}
    (hj : IsIdempotentElem j) (hjj : j * star j = 0) (η : R) (π : Rˣ) {κ : ι → R}
    (hκ : ∀ i, star (κ i) * κ i = 1) :
    (neighborLatticeUnitary X' hne hj hjj η π hκ : Matrix (ι × X') (ι × X') R) =
      neighborLatticeMatrix X' e e'' j η π κ :=
  (rfl)

end Ring

section Adelic

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
variable (X' : Type*) [Fintype X'] [DecidableEq X']

/-- The **neighbour lattice** of a pair of edges over the finite adeles of `E`: the image of the
integral matrices `Ô^{ι × X'}` under left multiplication by `(γ * diag κ) ⊗ₖ 1`, where `γ` is the
neighbour matrix at the indicator of `P`. -/
noncomputable def neighborLattice (e e'' : ι) (P : Set (HeightOneSpectrum (𝓞 E)))
    (η : 𝔸ᶠ[E]) (π : (𝔸ᶠ[E])ˣ) (κ : ι → 𝔸ᶠ[E]) : AddSubgroup (ι × X' → 𝔸ᶠ[E]) :=
  (piIntegralAdeles (𝓞 E) E (ι × X')).map
    (neighborLatticeMatrix X' e e'' (indicatorOne P) η π κ).mulVecLin.toAddMonoidHom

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

/-- Away from `P` and its conjugate places, `neighborLattice` is the standard lattice with its rows
scaled by `κ`: a matrix vanishing on `P ∪ conj P` lies in `neighborLattice` iff `conj (κ i) * x` is
integral in every entry. -/
theorem mem_neighborLattice_iff_of_projectPlaces_eq_zero {e e'' : ι} (hne : e ≠ e'')
    {P : Set (HeightOneSpectrum (𝓞 E))}
    (hP : Disjoint P (HeightOneSpectrum.conjPlace ⁻¹' P))
    (η : 𝔸ᶠ[E]) (π : (𝔸ᶠ[E])ˣ) {κ : ι → 𝔸ᶠ[E]} (hκ : ∀ i, star (κ i) * κ i = 1)
    {x : ι × X' → 𝔸ᶠ[E]}
    (hx : projectPlaces (P ∪ HeightOneSpectrum.conjPlace ⁻¹' P) x = 0) :
    x ∈ neighborLattice X' e e'' P η π κ ↔
      ∀ p : ι × X', star (κ p.1) * x p ∈ integralAdeles (𝓞 E) E := by
  have hj : IsIdempotentElem (indicatorOne (K := E) P) := isIdempotentElem_indicatorOne P
  have hjj : indicatorOne (K := E) P * star (indicatorOne (K := E) P) = 0 := by
    rw [star_indicatorOne, indicatorOne_mul_indicatorOne_of_disjoint hP]
  have hind : indicatorOne (K := E) (P ∪ HeightOneSpectrum.conjPlace ⁻¹' P) =
      indicatorOne P + star (indicatorOne P) := by
    rw [indicatorOne_union_of_disjoint hP, star_indicatorOne]
  have hx0 (p : ι × X') : (indicatorOne (K := E) P + star (indicatorOne P)) * x p = 0 := by
    simpa only [projectPlaces_eq_smul, hind, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
      congrFun hx p
  have hvanish (p : ι × X') :
      (indicatorOne (K := E) P + star (indicatorOne P)) * (star (κ p.1) * x p) = 0 := by
    rw [mul_left_comm, hx0 p, mul_zero]
  have himg : neighborLatticeMatrix X' e e'' (indicatorOne P) η π κ *ᵥ
      (fun p ↦ star (κ p.1) * x p) = x := by
    funext p
    rw [neighborLatticeMatrix_mulVec_of_add_star_mul_eq_zero X' e e'' hj hjj η π κ hvanish p,
      ← mul_assoc, mul_comm (κ p.1), hκ p.1, one_mul]
  rw [mem_neighborLattice_iff]
  refine ⟨fun ⟨x₀, hx₀, h_eq⟩ p ↦ ?_, fun h ↦ ⟨_, mem_piIntegralAdeles.mpr h, himg⟩⟩
  have hU : (neighborLatticeMatrix X' e e'' (indicatorOne P) η π κ)ᴴ *
      neighborLatticeMatrix X' e e'' (indicatorOne P) η π κ = 1 := by
    rw [← star_eq_conjTranspose]
    exact mem_unitaryGroup_iff'.mp (neighborLatticeMatrix_mem_unitaryGroup X' hne hj hjj η π hκ)
  have hx₀_eq : x₀ = fun p ↦ star (κ p.1) * x p := by
    calc
      x₀ = (1 : Matrix (ι × X') (ι × X') 𝔸ᶠ[E]) *ᵥ x₀ := (one_mulVec x₀).symm
      _ = (neighborLatticeMatrix X' e e'' (indicatorOne P) η π κ)ᴴ *ᵥ
            (neighborLatticeMatrix X' e e'' (indicatorOne P) η π κ *ᵥ x₀) := by
        rw [← hU, mulVec_mulVec]
      _ = (neighborLatticeMatrix X' e e'' (indicatorOne P) η π κ)ᴴ *ᵥ
            (neighborLatticeMatrix X' e e'' (indicatorOne P) η π κ *ᵥ
              fun p ↦ star (κ p.1) * x p) := by rw [h_eq, himg]
      _ = fun p ↦ star (κ p.1) * x p := by rw [mulVec_mulVec, hU, one_mulVec]
  simpa only [hx₀_eq] using mem_piIntegralAdeles.mp hx₀ p

omit [Fintype ι] [DecidableEq ι] [Fintype X'] [DecidableEq X'] in
private theorem natCard_quotient_span_star_eq (β : integralAdeles (𝓞 E) E) :
    Nat.card (ι × X' → integralAdeles (𝓞 E) E ⧸ Ideal.span {star β}) =
      Nat.card (ι × X' → integralAdeles (𝓞 E) E ⧸ Ideal.span {β}) := by
  let e : integralAdeles (𝓞 E) E ≃+* integralAdeles (𝓞 E) E := starRingAut
  have hmap : Ideal.span {star β} = Ideal.map e.toRingHom (Ideal.span {β}) := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  let q : integralAdeles (𝓞 E) E ⧸ Ideal.span {β} ≃+*
      integralAdeles (𝓞 E) E ⧸ Ideal.span {star β} :=
    Ideal.quotientEquiv (Ideal.span {β}) (Ideal.span {star β}) e hmap
  exact (Nat.card_congr (Equiv.piCongrRight fun _ ↦ q.toEquiv)).symm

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
  have hdenom : ∀ x ∈ awayNeighborLattice X' e e'' P η π κ, ∀ p : ι × X',
      (((m : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E])) * x p ∈ integralAdeles (𝓞 E) E := by
    intro x hx p
    obtain ⟨x₀, hx₀, rfl⟩ :=
      (mem_neighborLattice_iff X').mp ((mem_awayNeighborLattice_iff X').mp hx).1
    rw [SubringClass.coe_natCast, mulVec, dotProduct, Finset.mul_sum]
    refine sum_mem fun q _ ↦ ?_
    rw [← mul_assoc]
    exact mul_mem (hm (p, q)) (mem_piIntegralAdeles.mp hx₀ q)
  let _ := finite_quotient_span_singleton_of_isUnit (m : integralAdeles (𝓞 E) E) hm_unit
  have hdvd := relIndex_piIntegralAdeles_dvd_card (awayNeighborLattice X' e e'' P η π κ)
    (m : integralAdeles (𝓞 E) E) hm_unit.isRegular.left hdenom
  rw [AddSubgroup.relIndex, AddSubgroup.index_eq_card] at hdvd
  exact Nat.finite_of_card_ne_zero fun h0 ↦ Nat.card_pos.ne' (Nat.zero_dvd.mp (h0 ▸ hdvd))

/-- Every matrix in `awayNeighborLattice` has denominator `conj β` whenever `conj β * κ i ∈ Ô`
for all `i`. -/
theorem star_mul_mem_integralAdeles_of_mem_awayNeighborLattice {e e'' : ι} (hne : e ≠ e'')
    {P : Set (HeightOneSpectrum (𝓞 E))}
    (hP : Disjoint P (HeightOneSpectrum.conjPlace ⁻¹' P))
    (η : 𝔸ᶠ[E]) (π : (𝔸ᶠ[E])ˣ) {κ : ι → 𝔸ᶠ[E]} (hκ : ∀ i, star (κ i) * κ i = 1)
    {β : 𝔸ᶠ[E]} (hβκ : ∀ i, star β * κ i ∈ integralAdeles (𝓞 E) E)
    {x : ι × X' → 𝔸ᶠ[E]} (hx : x ∈ awayNeighborLattice X' e e'' P η π κ) (p : ι × X') :
    star β * x p ∈ integralAdeles (𝓞 E) E := by
  obtain ⟨hx_lat, hx_van⟩ := (mem_awayNeighborLattice_iff X').mp hx
  have h_int := (mem_neighborLattice_iff_of_projectPlaces_eq_zero X' hne hP η π hκ hx_van).mp
    hx_lat p
  have h_eq : star β * x p = (star β * κ p.1) * (star (κ p.1) * x p) := by
    rw [mul_assoc, ← mul_assoc (κ p.1), mul_comm (κ p.1), hκ p.1, one_mul]
  rw [h_eq]
  exact mul_mem (hβκ p.1) h_int

/-- The number of classes of `awayNeighborLattice` modulo integral matrices divides
`Nat.card (ι × X' → Ô ⧸ (β))`, whenever `β ∈ Ô` satisfies `conj β * κ i ∈ Ô` for every `i`. -/
theorem natCard_awayNeighborQuotient_dvd {e e'' : ι} (hne : e ≠ e'')
    {P : Set (HeightOneSpectrum (𝓞 E))}
    (hP : Disjoint P (HeightOneSpectrum.conjPlace ⁻¹' P))
    (η : 𝔸ᶠ[E]) (π : (𝔸ᶠ[E])ˣ) {κ : ι → 𝔸ᶠ[E]} (hκ : ∀ i, star (κ i) * κ i = 1)
    (β : integralAdeles (𝓞 E) E)
    (hβκ : ∀ i, star (β : 𝔸ᶠ[E]) * κ i ∈ integralAdeles (𝓞 E) E) :
    Nat.card (AwayNeighborQuotient X' e e'' P η π κ) ∣
      Nat.card (ι × X' → integralAdeles (𝓞 E) E ⧸ Ideal.span {β}) := by
  by_cases hβ : IsLeftRegular (β : 𝔸ᶠ[E])
  · have hstar_reg : IsLeftRegular ((star β : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) := by
      intro a b hab
      have hab' := congrArg star hab
      simp only [coe_star_integralAdeles, star_mul', star_star] at hab'
      exact star_injective (hβ (by simpa only [mul_comm] using hab'))
    have hdvd := relIndex_piIntegralAdeles_dvd_card
      (awayNeighborLattice X' e e'' P η π κ) (star β) hstar_reg fun x hx p ↦ by
        rw [coe_star_integralAdeles]
        exact star_mul_mem_integralAdeles_of_mem_awayNeighborLattice X' hne hP η π hκ hβκ hx p
    rw [AddSubgroup.relIndex, AddSubgroup.index_eq_card, natCard_quotient_span_star_eq X' β] at hdvd
    exact hdvd
  · rcases isEmpty_or_nonempty (ι × X') with hE | hNE
    · have : Subsingleton (AwayNeighborQuotient X' e e'' P η π κ) :=
        ⟨fun a b ↦ Quotient.inductionOn₂ a b fun x y ↦
          congrArg QuotientAddGroup.mk (Subsingleton.elim x y)⟩
      rw [Nat.card_unique]
      exact one_dvd _
    · have hw : ∃ w : HeightOneSpectrum (𝓞 E), (β : 𝔸ᶠ[E]) w = 0 := by
        by_contra! hne0
        exact hβ fun a b hab ↦ RestrictedProduct.ext_iff.mpr fun w ↦ by
          have h : (β : 𝔸ᶠ[E]) w * a w = (β : 𝔸ᶠ[E]) w * b w := by
            simpa only [FiniteAdeleRing.mul_apply] using congrArg (fun z : 𝔸ᶠ[E] ↦ z w) hab
          exact mul_left_cancel₀ (hne0 w) h
      obtain ⟨w, hw0⟩ := hw
      have hker : Ideal.span {β} ≤ RingHom.ker (integralProj E w) := by
        rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
        exact Subtype.ext (by rw [coe_integralProj_apply, hw0, ZeroMemClass.coe_zero])
      let f : integralAdeles (𝓞 E) E ⧸ Ideal.span {β} →+* w.adicCompletionIntegers E :=
        Ideal.Quotient.lift (Ideal.span {β}) (integralProj E w) fun _ ha ↦
          RingHom.mem_ker.mp (hker ha)
      have hf_surj : Function.Surjective f := fun y ↦ by
        classical
        refine ⟨Ideal.Quotient.mk _ ((integralAdelesEquivPi E).symm
          fun v ↦ if h : v = w then h ▸ y else 0), ?_⟩
        dsimp only [f]
        rw [Ideal.Quotient.lift_mk, integralProj_integralAdelesEquivPi_symm, dite_eq_left rfl]
      have : Infinite (integralAdeles (𝓞 E) E ⧸ Ideal.span {β}) :=
        Infinite.of_surjective f hf_surj
      have : Infinite (ι × X' → integralAdeles (𝓞 E) E ⧸ Ideal.span {β}) :=
        Pi.infinite_of_right
      rw [Nat.card_eq_zero_of_infinite (α := ι × X' → integralAdeles (𝓞 E) E ⧸ Ideal.span {β})]
      exact dvd_zero _

/-- Choose one representative in `awayNeighborLattice` for every class modulo integral matrices:
whenever `β ∈ Ô` satisfies `conj β * κ i ∈ Ô`, the number of representatives divides
`Nat.card (ι × X' → Ô ⧸ (β))`. -/
theorem exists_finset_awayNeighborLattice_cosetReps {e e'' : ι} (hne : e ≠ e'')
    {P : Set (HeightOneSpectrum (𝓞 E))}
    (hP : Disjoint P (HeightOneSpectrum.conjPlace ⁻¹' P))
    (η : 𝔸ᶠ[E]) (π : (𝔸ᶠ[E])ˣ) {κ : ι → 𝔸ᶠ[E]} (hκ : ∀ i, star (κ i) * κ i = 1)
    (β : integralAdeles (𝓞 E) E)
    (hβκ : ∀ i, star (β : 𝔸ᶠ[E]) * κ i ∈ integralAdeles (𝓞 E) E) :
    ∃ t : Finset (awayNeighborLattice X' e e'' P η π κ),
      t.card ∣ Nat.card (ι × X' → integralAdeles (𝓞 E) E ⧸ Ideal.span {β}) ∧
        ∀ x : awayNeighborLattice X' e e'' P η π κ,
          ∃! y, y ∈ t ∧ x.val - y.val ∈ piIntegralAdeles (𝓞 E) E (ι × X') := by
  classical
  let _ := Fintype.ofFinite (AwayNeighborQuotient X' e e'' P η π κ)
  let emb : AwayNeighborQuotient X' e e'' P η π κ ↪ awayNeighborLattice X' e e'' P η π κ :=
    ⟨Quotient.out, Quotient.out_injective⟩
  refine ⟨Finset.univ.map emb, ?_, fun x ↦ ?_⟩
  · rw [Finset.card_map, Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact natCard_awayNeighborQuotient_dvd X' hne hP η π hκ β hβκ
  · have he (q : AwayNeighborQuotient X' e e'' P η π κ) :
        (emb q : AwayNeighborQuotient X' e e'' P η π κ) = q := QuotientAddGroup.out_eq' q
    have hm (y : awayNeighborLattice X' e e'' P η π κ) :
        x.val - y.val ∈ piIntegralAdeles (𝓞 E) E (ι × X') ↔
          (y : AwayNeighborQuotient X' e e'' P η π κ) = x := by
      rw [QuotientAddGroup.eq, ← sub_eq_neg_add]
      rfl
    refine ⟨emb (x : AwayNeighborQuotient X' e e'' P η π κ),
      ⟨Finset.mem_map.mpr ⟨x, Finset.mem_univ _, rfl⟩, (hm _).mpr (he _)⟩, ?_⟩
    rintro y ⟨hy, hxy⟩
    obtain ⟨q, -, rfl⟩ := Finset.mem_map.mp hy
    exact congrArg emb ((he q).symm.trans ((hm _).mp hxy))

end Adelic

end TauCeti.ThetaLift
