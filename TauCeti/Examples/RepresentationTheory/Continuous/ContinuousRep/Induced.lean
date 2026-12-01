/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RepresentationTheory.Coinduced
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Induced.Basic

/-!
# Checks for continuous induction from open subgroups

* **`Ind 1` is the permutation representation on `H\Γ`.** For an open subgroup `H` of `Γ`, the
  induced module of the trivial representation on `A` is the module of functions on the right
  cosets `H\Γ`, with `Γ` acting by right translation of cosets
  (`TauCeti.Examples.ContinuousRep.indTrivialEquiv`,
  `TauCeti.Examples.ContinuousRep.indTrivialEquiv_ind`); for `H` of finite index it has rank
  `[Γ : H]`.
* **The construction needs `H` open.** For the closed subgroup `{0}` of `ℤ_p` (written
  multiplicatively), every function `ℤ_p → K` is equivariant, and the module of such functions is
  not finitely generated over a field `K`. With values in a discrete ring, the indicator of `{0}`
  is equivariant but not continuous.
-/

public section

open Topology

namespace TauCeti.Examples.ContinuousRep

open TauCeti.ContinuousRep

section Permutation

variable {Γ A : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  {H : Subgroup Γ} (hH : IsOpen (H : Set Γ))

omit [IsTopologicalGroup Γ] in
/-- An element of the induced module of the trivial representation is constant on right cosets
of `H`. -/
theorem apply_eq_of_rightRel (f : indV H (trivial H A A)) {x y : Γ}
    (hxy : QuotientGroup.rightRel H x y) : (f : C(Γ, A)) x = (f : C(Γ, A)) y := by
  rw [QuotientGroup.rightRel_apply] at hxy
  have h := (mem_indV _).1 f.property ⟨y * x⁻¹, hxy⟩ x
  rw [inv_mul_cancel_right, trivial_apply] at h
  exact h.symm

/-- **`Ind 1` is the module of functions on the right cosets `H\Γ`.** -/
noncomputable def indTrivialEquiv :
    indV H (trivial H A A) ≃ₗ[A] (Quotient (QuotientGroup.rightRel H) → A) where
  toFun f := Quotient.lift (f : C(Γ, A)) fun _ _ ↦ apply_eq_of_rightRel f
  invFun φ := indVMk (trivial H A A) hH (fun x ↦ φ (Quotient.mk _ x)) fun h x ↦ by
    rw [trivial_apply]
    exact congrArg φ (Quotient.sound (by simp [QuotientGroup.rightRel_apply]))
  map_add' _ _ := funext fun q ↦ Quotient.inductionOn q fun _ ↦ (rfl)
  map_smul' _ _ := funext fun q ↦ Quotient.inductionOn q fun _ ↦ (rfl)
  left_inv f := Subtype.ext (ContinuousMap.ext fun x ↦ indVMk_apply _ hH _ _ x)
  right_inv φ := funext fun q ↦ Quotient.inductionOn q fun x ↦ indVMk_apply _ hH _ _ x

@[simp]
theorem indTrivialEquiv_apply_mk (f : indV H (trivial H A A)) (x : Γ) :
    indTrivialEquiv hH f (Quotient.mk _ x) = (f : C(Γ, A)) x :=
  (rfl)

/-- **`Ind 1` is the permutation representation.** Under `indTrivialEquiv`, `g` acts by right
translation of the right cosets, `Hx ↦ Hxg`. -/
theorem indTrivialEquiv_ind [LocallyCompactSpace Γ] (g : Γ) (f : indV H (trivial H A A)) (x : Γ) :
    indTrivialEquiv hH (ind H (trivial H A A) g f) (Quotient.mk _ x) =
      indTrivialEquiv hH f (Quotient.mk _ (x * g)) := by
  rw [indTrivialEquiv_apply_mk, indTrivialEquiv_apply_mk, ind_apply_apply]

include hH in
/-- For `H` of finite index, `Ind 1` has rank `[Γ : H]`. -/
theorem finrank_indV_trivial [Nontrivial A] [H.FiniteIndex] :
    Module.finrank A (indV H (trivial H A A)) = H.index := by
  have := H.fintypeQuotientOfFiniteIndex
  have : Finite (Quotient (QuotientGroup.rightRel H)) :=
    .of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel H).symm
  have := Fintype.ofFinite (Quotient (QuotientGroup.rightRel H))
  rw [(indTrivialEquiv hH).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel H),
    Subgroup.index_eq_card, Nat.card_eq_fintype_card]

end Permutation

section ClosedSubgroup

variable (p : ℕ) [Fact p.Prime]

/-- `{0}` is not open in `ℤ_p`. -/
theorem not_isOpen_singleton_zero : ¬IsOpen ({0} : Set ℤ_[p]) := by
  intro h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_singleton_iff.1 h
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε
    (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt) : (p : ℝ)⁻¹ < 1)
  have hp : (p : ℤ_[p]) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  refine hp (hball _ ?_)
  rw [dist_zero_right, PadicInt.norm_p_pow, zpow_neg, zpow_natCast, ← inv_pow]
  exact hn

variable (K : Type*) [Field K]

/-- For the closed subgroup `{0}` of `ℤ_p`, every function is equivariant: the coinduced module
of the trivial representation is the whole space of functions `ℤ_p → K`. -/
theorem coindV_bot_eq_top :
    Representation.coindV (⊥ : Subgroup (Multiplicative ℤ_[p])).subtype
      (Representation.trivial K (⊥ : Subgroup (Multiplicative ℤ_[p])) K) = ⊤ := by
  refine eq_top_iff.2 fun F _ ↦ (Representation.mem_coindV _ _ F).2 fun g x ↦ ?_
  obtain rfl : g = 1 := Subsingleton.elim _ _
  simp

/-- The space of functions `ℤ_p → K` is not finitely generated, so induction from the closed
subgroup `{0}` does not give a finite module. -/
theorem not_finite_pi : ¬Module.Finite K (Multiplicative ℤ_[p] → K) := by
  intro h
  have : Infinite (Multiplicative ℤ_[p]) :=
    Infinite.of_injective (fun n : ℕ ↦ Multiplicative.ofAdd (n : ℤ_[p]))
      fun _ _ hmn ↦ Nat.cast_injective (Multiplicative.ofAdd.injective hmn)
  classical
  have := LinearIndependent.finite_of_isNoetherian
    (Pi.linearIndependent_single_one (Multiplicative ℤ_[p]) K)
  exact not_finite (Multiplicative ℤ_[p])

/-- With values in a discrete nontrivial ring, the indicator of `{0}` on `ℤ_p` is equivariant for
the closed subgroup `{0}` but not continuous. -/
theorem not_continuous_indicator_zero (R : Type*) [Ring R] [Nontrivial R] [TopologicalSpace R]
    [DiscreteTopology R] : ¬Continuous (({0} : Set ℤ_[p]).indicator (1 : ℤ_[p] → R)) := by
  intro h
  refine not_isOpen_singleton_zero p ?_
  convert (isOpen_discrete ({1} : Set R)).preimage h using 1
  ext x
  by_cases hx : x = 0 <;> simp [hx]

end ClosedSubgroup

end TauCeti.Examples.ContinuousRep
