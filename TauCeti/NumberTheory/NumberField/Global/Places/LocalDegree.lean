/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Sum
public import TauCeti.NumberTheory.NumberField.Frobenius.Restriction
public import TauCeti.NumberTheory.NumberField.Global.Places.Basic
public import TauCeti.NumberTheory.NumberField.Global.Places.Under
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Tower
public import TauCeti.NumberTheory.NumberField.PlacesOver.Ramification
public import TauCeti.Order.Filter.TendstoCofinite
import TauCeti.NumberTheory.NumberField.InfinitePlace.Mult
import TauCeti.RingTheory.DedekindDomain.PrimesAbove

/-!
# Restriction and local degrees of places

For the weighted pullback of a divisor, each place upstairs contributes its local degree
to the coefficient above the place below it, `TauCeti.GlobalNumberFields.Place.under`.
Restriction commutes with the Galois action
and the weight is positive (`localDegree_pos`) and constant on orbits,
including at the infinite places.
The fibres of restriction are finite and the local degrees above each place sum to the
extension degree (`mapDomain_localDegree`). In a Galois extension, the number of places above a
place times the local degree at one of them is the extension degree
(`ncard_preimage_mul_localDegree`).

In a tower of fields, restriction is transitive (`under_under`). For number fields at the
top and middle, local degrees multiply (`localDegree_tower`). At an infinite place,
`mult_mul_localDegree_inr` relates the weight to the multiplicities of the two places.
-/

public section

open NumberField IsDedekindDomain
open scoped Pointwise

namespace TauCeti.GlobalNumberFields.Place

variable {F K L : Type*} [Field F] [Field K] [Field L]
  [Algebra K L]

variable (L) in
/-- The fibre over an infinite place consists of the infinite places lying over it. -/
theorem preimage_under_inr (v : InfinitePlace K) :
    (under K : Place L → Place K) ⁻¹' {Sum.inr v} = Sum.inr '' v.placesOver L := by
  ext w
  cases w <;> simp [InfinitePlace.liesOver_iff_comap_eq]

variable (K L) in
/-- In an algebraic extension, every place of the base field has a place above it. -/
theorem under_surjective [Algebra.IsAlgebraic K L] :
    Function.Surjective (under K : Place L → Place K) :=
  (HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 L)).sumMap InfinitePlace.comap_surjective

/-- Two places above the same place are conjugate, at finite and infinite places alike. -/
theorem exists_smul_eq_of_under_eq [IsGalois K L] {v w : Place L}
    (h : under K v = under K w) :
    ∃ σ : L ≃ₐ[K] L, σ • v = w := by
  cases v <;> cases w <;> simp only [under_inl, under_inr] at h
  · rename_i p q
    obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_under_eq_ringOfIntegers (K := K)
      p.asIdeal q.asIdeal (congrArg HeightOneSpectrum.asIdeal (Sum.inl.inj h))
    refine ⟨σ, ?_⟩
    rw [Sum.smul_inl]
    apply congrArg Sum.inl
    apply HeightOneSpectrum.ext
    rw [HeightOneSpectrum.asIdeal_smul, hσ]
  · cases h
  · cases h
  · obtain ⟨σ, hσ⟩ := InfinitePlace.exists_smul_eq_of_comap_eq (Sum.inr.inj h)
    exact ⟨σ, by rw [Sum.smul_inr, hσ]⟩

variable [NumberField L]

variable (K) in
/-- The local degree over the place below, at finite and infinite places alike. -/
noncomputable def localDegree : Place L → ℕ
  | .inl p => (FinitePlace.mk p).localDegree K
  | .inr w => (w.comap (algebraMap K L)).inertiaDeg w

variable (K) in
/-- At a finite place the weight is the finite local degree. -/
@[simp] theorem localDegree_inl (p : HeightOneSpectrum (𝓞 L)) :
    localDegree K (.inl p) = (FinitePlace.mk p).localDegree K := (rfl)

variable (K) in
/-- At an infinite place the weight is the inertia degree over its restriction. -/
@[simp] theorem localDegree_inr (w : InfinitePlace L) :
    localDegree K (.inr w) = (w.comap (algebraMap K L)).inertiaDeg w := (rfl)

variable (K) in
/-- At an infinite place of a number field, the multiplicity below times the local degree
equals the multiplicity above. -/
theorem mult_mul_localDegree_inr (w : InfinitePlace L) :
    (w.comap (algebraMap K L)).mult * localDegree K (.inr w) = w.mult := by
  let := AbsoluteValue.Completion.algebraOfLiesOver (w.comap (algebraMap K L)).val w.val
  rw [localDegree_inr, InfinitePlace.inertiaDeg_eq_finrank, InfinitePlace.mult_mul_finrank]

variable (K) in
/-- The local degree over the place below is positive at every place. -/
theorem localDegree_pos (v : Place L) : 0 < localDegree K v := by
  cases v with
  | inl p =>
    have : CharZero K := (algebraMap K L).charZero
    have : NumberField K := NumberField.of_tower ℚ L K
    rw [localDegree_inl]
    exact FinitePlace.localDegree_pos (K := K) _
  | inr w =>
    exact Nat.pos_of_ne_zero (right_ne_zero_of_mul (by
      rw [mult_mul_localDegree_inr]
      exact InfinitePlace.mult_pos.ne'))

section Fibres

open Filter Filter.TendstoCofinite

variable (L) in
/-- The fibre over a finite place consists of the primes of the finite places over it. -/
theorem preimage_under_inl [NumberField K] (p : HeightOneSpectrum (𝓞 K)) :
    (under K : Place L → Place K) ⁻¹' {Sum.inl p} =
      (fun w : FinitePlace L ↦ Sum.inl w.maximalIdeal) '' (FinitePlace.mk p).placesOver L := by
  rw [← Set.image_image Sum.inl FinitePlace.maximalIdeal,
    Set.image_eq_preimage_of_inverse FinitePlace.mk_maximalIdeal FinitePlace.maximalIdeal_mk]
  ext w
  cases w <;> simp [FinitePlace.mem_placesOver, FinitePlace.mk_liesOver_mk_iff,
    HeightOneSpectrum.under_eq_iff_liesOver]

/-- Only finitely many places of a number field lie over any place of a subfield. -/
instance : TendstoCofinite (under K : Place L → Place K) := by
  apply (tendstoCofinite_iff_finite_preimage_singleton _).mpr
  rintro (p | v)
  · have : CharZero K := (algebraMap K L).charZero
    have : NumberField K := NumberField.of_tower ℚ L K
    rw [preimage_under_inl]
    exact (FinitePlace.finite_placesOver (F := L) _).image _
  · rw [preimage_under_inr]
    exact (Set.toFinite _).image _

variable (K L)

open scoped Classical in
attribute [local instance] Fintype.ofFinite in
/-- At each place of the subfield, the sum of local degrees equals the global degree. -/
theorem mapDomain_localDegree (v : Place K) :
    mapDomain (under K : Place L → Place K) (localDegree K) v = Module.finrank K L := by
  have : CharZero K := (algebraMap K L).charZero
  have : NumberField K := NumberField.of_tower ℚ L K
  rw [mapDomain_apply]
  cases v with
  | inl p =>
    have h : (finite_preimage_singleton (under K : Place L → Place K) (.inl p)).toFinset =
        ((FinitePlace.mk p).placesOver L).toFinset.image (fun w ↦ Sum.inl w.maximalIdeal) := by
      apply Finset.coe_injective
      rw [Set.Finite.coe_toFinset, Finset.coe_image, Set.coe_toFinset, preimage_under_inl]
    have hinj : Function.Injective (fun w : FinitePlace L ↦ (Sum.inl w.maximalIdeal : Place L)) :=
      Sum.inl_injective.comp FinitePlace.maximalIdeal_injective
    rw [h, Finset.sum_image hinj.injOn]
    simpa only [localDegree_inl, FinitePlace.mk_maximalIdeal] using
      FinitePlace.sum_localDegree (F := L) (FinitePlace.mk p)
  | inr v =>
    have h : (finite_preimage_singleton (under K : Place L → Place K) (.inr v)).toFinset =
        (v.placesOver L).toFinset.image Sum.inr := by
      apply Finset.coe_injective
      rw [Set.Finite.coe_toFinset, Finset.coe_image, Set.coe_toFinset, preimage_under_inr]
    rw [h, Finset.sum_image Sum.inr_injective.injOn,
      ← InfinitePlace.sum_inertiaDeg_eq_finrank K L v]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hw' := InfinitePlace.mem_placesOver.mp (Set.mem_toFinset.mp hw)
    rw [localDegree_inr, InfinitePlace.liesOver_iff_comap_eq.mp hw']

end Fibres

section Tower

variable (F K)
variable [Algebra F K] [Algebra F L] [IsScalarTower F K L]

omit [NumberField L] in
/-- Restricting a place through an intermediate field agrees with direct restriction. -/
@[simp] theorem under_under (v : Place L) : under F (under K v) = under F v := by
  cases v with
  | inl p => rw [under_inl, under_inl, under_inl, HeightOneSpectrum.under_under]
  | inr w =>
    rw [under_inr, under_inr, under_inr, IsScalarTower.algebraMap_eq F K L,
      InfinitePlace.comap_comp]

/-- In a tower with number fields at the top and middle, the local degree at any place
is the product of the two successive local degrees. -/
theorem localDegree_tower [NumberField K] (v : Place L) :
    localDegree F v = localDegree F (under K v) * localDegree K v := by
  cases v with
  | inl p =>
    simp only [under_inl, localDegree_inl, FinitePlace.localDegree_def,
      FinitePlace.maximalIdeal_mk]
    rw [Ideal.ramificationIdx_tower (p.under (𝓞 K)).asIdeal p.asIdeal,
      Ideal.inertiaDeg_tower (p.under (𝓞 K)).asIdeal p.asIdeal, mul_mul_mul_comm]
  | inr w =>
    rw [under_inr]
    apply Nat.eq_of_mul_eq_mul_left
      (InfinitePlace.mult_pos (w := w.comap (algebraMap F L)))
    rw [mult_mul_localDegree_inr, ← mul_assoc]
    rw [IsScalarTower.algebraMap_eq F K L, InfinitePlace.comap_comp, mult_mul_localDegree_inr,
      mult_mul_localDegree_inr]

end Tower

variable [Algebra F K] [Algebra F L] [IsScalarTower F K L] [Normal F K]

omit [NumberField L] in
/-- Restriction of places commutes with restriction of automorphisms. -/
@[simp] theorem _root_.AlgEquiv.restrictNormal_smul_placeUnder (σ : L ≃ₐ[F] L) (v : Place L) :
    σ.restrictNormal K • under K v = under K (σ • v) := by
  cases v with
  | inl p => simp only [under_inl, Sum.smul_inl, AlgEquiv.restrictNormal_smul_under]
  | inr w => simp only [under_inr, Sum.smul_inr, AlgEquiv.restrictNormal_smul_comap]

omit [NumberField L] in
/-- An automorphism of `L` over `K` does not change the place of `K` below. -/
@[simp] theorem _root_.AlgEquiv.placeUnder_smul (σ : L ≃ₐ[K] L) (v : Place L) :
    under K (σ • v) = under K v := by
  rw [← σ.restrictNormal_smul_placeUnder (K := K), Subsingleton.elim (σ.restrictNormal K) 1]
  exact one_smul (K ≃ₐ[K] K) (under K v)

variable (K) in
/-- Conjugate places have the same local degree over a normal intermediate field. -/
@[simp] theorem localDegree_smul (σ : L ≃ₐ[F] L) (v : Place L) :
    localDegree K (σ • v) = localDegree K v := by
  cases v with
  | inl p =>
    have : CharZero K := (algebraMap K L).charZero
    have : NumberField K := NumberField.of_tower ℚ L K
    simp only [Sum.smul_inl, localDegree_inl, FinitePlace.localDegree_def,
      FinitePlace.maximalIdeal_mk,
      HeightOneSpectrum.asIdeal_smul, AlgEquiv.ramificationIdx_smul, AlgEquiv.inertiaDeg_smul]
  | inr w =>
    rw [Sum.smul_inr, localDegree_inr, localDegree_inr, ← AlgEquiv.restrictNormal_smul_comap,
      AlgEquiv.infinitePlace_inertiaDeg_smul]

section Galois

open Filter.TendstoCofinite Module

/-- In a Galois extension, the number of places over `v` times the local degree at one of them is
the global degree. -/
theorem ncard_preimage_mul_localDegree [IsGalois K L] (w : Place L) :
    (under K ⁻¹' {under K w} : Set (Place L)).ncard * localDegree K w = finrank K L := by
  classical
  rw [← mapDomain_localDegree K L (under K w), mapDomain_apply,
    Set.ncard_eq_toFinset_card _ (finite_preimage_singleton (under K) (under K w)),
    Finset.sum_const_nat]
  intro v hv
  obtain ⟨σ, rfl⟩ := exists_smul_eq_of_under_eq (K := K) (v := w) (w := v)
    (by simpa [eq_comm] using hv)
  exact localDegree_smul K σ w

/-- In a Galois extension, `[L : K] / [L_w : K_v]` is the number of places over `v`. -/
theorem finrank_div_localDegree [IsGalois K L] (w : Place L) :
    finrank K L / localDegree K w = (under K ⁻¹' {under K w} : Set (Place L)).ncard := by
  have : CharZero K := (algebraMap K L).charZero
  have : NumberField K := .of_tower ℚ L K
  have h := ncard_preimage_mul_localDegree (K := K) w
  refine Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero fun h0 ↦ ?_) h.symm
  exact (finrank_pos (R := K) (M := L)).ne (by rw [← h, h0, mul_zero])

end Galois

end TauCeti.GlobalNumberFields.Place
