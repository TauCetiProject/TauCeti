/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Order.Defs.PartialOrder

/-!
# Partially defined solutions, ordered by extension

The solutions of an evolution problem are pairs `(D, U)` of a domain `D` and a field `U` on `D`,
subject to a condition `P D U`. They are ordered by extension: `(D₁, U₁) ≤ (D₂, U₂)` when `D₁ ⊆ D₂`
and `U₂ = U₁` on `D₁`. They are *compatible* when `U₁ = U₂` on `D₁ ∩ D₂`.

This file defines the partially ordered type of these pairs for an arbitrary predicate `P`. The
field is a function on the whole space; it is normalised to vanish off the domain, so that a pair is
determined by its domain and the values of its field there. The developments of initial data for the
compressible Euler equations (`TauCeti.CompressibleEuler.EquationOfState.Development`) and for the
barotropic Euler equations (`TauCeti.CompressibleEuler.BarotropicEquationOfState.Development`) are
of this form.

## Main declarations

* `TauCeti.PartialSolution`: the type of pairs `(D, U)` satisfying `P`, with its partial order.
* `TauCeti.PartialSolution.ofIndicator`: the term given by a pair which need not be normalised.
* `TauCeti.PartialSolution.Compatible`: compatibility.
-/

public section

open Set

namespace TauCeti

variable {X V : Type*} [Zero V]

/-- The pairs `(D, U)` of a set `D` and a field `U` on `D` which satisfy the predicate `P`. The
field is a function on the whole space, normalised to vanish off `D`, so that a pair is determined
by its domain and the values of its field there (`PartialSolution.ext`). -/
structure PartialSolution (P : Set X → (X → V) → Prop) where
  /-- The domain `D`. -/
  domain : Set X
  /-- The field `U`. -/
  field : X → V
  /-- The pair `(D, U)` satisfies the predicate. -/
  prop : P domain field
  /-- The field vanishes off the domain. -/
  field_eq_zero_of_notMem : ∀ q ∉ domain, field q = 0

namespace PartialSolution

variable {P : Set X → (X → V) → Prop} {d d₁ d₂ : PartialSolution P} {D D₁ D₂ : Set X}
  {U U₁ U₂ : X → V}

/-- Two pairs are equal if they have the same domain and their fields agree on it. -/
@[ext (iff := false)]
theorem ext (hD : d₁.domain = d₂.domain) (hU : EqOn d₁.field d₂.field d₁.domain) : d₁ = d₂ := by
  have h : d₁.field = d₂.field := funext fun q ↦ by
    by_cases hq : q ∈ d₁.domain
    · exact hU hq
    · rw [d₁.field_eq_zero_of_notMem q hq, d₂.field_eq_zero_of_notMem q (hD ▸ hq)]
  cases d₁
  cases d₂
  subst hD h
  rfl

/-- Two pairs are equal exactly when they have the same domain and their fields agree on it. -/
theorem ext_iff :
    d₁ = d₂ ↔ d₁.domain = d₂.domain ∧ EqOn d₁.field d₂.field d₁.domain :=
  ⟨fun h ↦ h ▸ ⟨rfl, eqOn_refl _ _⟩, fun h ↦ ext h.1 h.2⟩

/-! ### Pairs which need not be normalised -/

/-- The term given by a set `D` and a function `U`; the field is `U` on `D` and vanishes
off `D`. -/
noncomputable def ofIndicator (D : Set X) (U : X → V) (h : P D (D.indicator U)) :
    PartialSolution P where
  domain := D
  field := D.indicator U
  prop := h
  field_eq_zero_of_notMem _ hq := indicator_of_notMem hq U

/-- The domain of the term given by `(D, U)` is `D`. -/
@[simp]
theorem domain_ofIndicator (h : P D (D.indicator U)) : (ofIndicator D U h).domain = D := (rfl)

/-- The field of the term given by `(D, U)` is `U`, extended by zero from `D`. -/
@[simp]
theorem field_ofIndicator (h : P D (D.indicator U)) :
    (ofIndicator D U h).field = D.indicator U := (rfl)

/-- A term is the one given by its domain and its field. -/
@[simp]
theorem ofIndicator_domain_field (d : PartialSolution P)
    (h : P d.domain (d.domain.indicator d.field)) : ofIndicator d.domain d.field h = d :=
  ext rfl eqOn_indicator

/-- Equality in terms of pairs `(D, U)` which need not be normalised. -/
@[simp]
theorem ofIndicator_inj (h₁ : P D₁ (D₁.indicator U₁)) (h₂ : P D₂ (D₂.indicator U₂)) :
    ofIndicator D₁ U₁ h₁ = ofIndicator D₂ U₂ h₂ ↔ D₁ = D₂ ∧ EqOn U₁ U₂ D₁ := by
  simp only [ext_iff, domain_ofIndicator, field_ofIndicator]
  refine and_congr_right fun hD ↦ forall₂_congr fun q hq ↦ ?_
  rw [indicator_of_mem hq, indicator_of_mem (hD ▸ hq)]

/-! ### The order by extension -/

/-- **Pairs are partially ordered by extension**: `(D₁, U₁) ≤ (D₂, U₂)` when `D₁ ⊆ D₂` and
`U₂ = U₁` on `D₁`. -/
instance instPartialOrder : PartialOrder (PartialSolution P) where
  le d₁ d₂ := d₁.domain ⊆ d₂.domain ∧ EqOn d₂.field d₁.field d₁.domain
  le_refl _ := ⟨Subset.rfl, eqOn_refl _ _⟩
  le_trans _ _ _ h₁₂ h₂₃ := ⟨h₁₂.1.trans h₂₃.1, (h₂₃.2.mono h₁₂.1).trans h₁₂.2⟩
  le_antisymm _ _ h₁₂ h₂₁ := ext (h₁₂.1.antisymm h₂₁.1) h₁₂.2.symm

/-- The order by extension: the domain grows and the fields agree on the smaller domain. -/
theorem le_iff :
    d₁ ≤ d₂ ↔ d₁.domain ⊆ d₂.domain ∧ EqOn d₂.field d₁.field d₁.domain := Iff.rfl

/-- The order by extension in terms of pairs `(D, U)` which need not be normalised. -/
@[simp]
theorem ofIndicator_le_ofIndicator_iff (h₁ : P D₁ (D₁.indicator U₁))
    (h₂ : P D₂ (D₂.indicator U₂)) :
    ofIndicator D₁ U₁ h₁ ≤ ofIndicator D₂ U₂ h₂ ↔ D₁ ⊆ D₂ ∧ EqOn U₂ U₁ D₁ := by
  simp only [le_iff, domain_ofIndicator, field_ofIndicator]
  refine and_congr_right fun hsub ↦ forall₂_congr fun q hq ↦ ?_
  rw [indicator_of_mem hq, indicator_of_mem (hsub hq)]

/-! ### Compatibility -/

/-- Two pairs are compatible when their fields agree on the intersection of their domains. -/
def Compatible (d₁ d₂ : PartialSolution P) : Prop :=
  EqOn d₁.field d₂.field (d₁.domain ∩ d₂.domain)

/-- The definition of compatibility. -/
theorem compatible_def :
    d₁.Compatible d₂ ↔ EqOn d₁.field d₂.field (d₁.domain ∩ d₂.domain) := Iff.rfl

/-- Compatibility in terms of pairs `(D, U)` which need not be normalised. -/
@[simp]
theorem compatible_ofIndicator_iff (h₁ : P D₁ (D₁.indicator U₁)) (h₂ : P D₂ (D₂.indicator U₂)) :
    (ofIndicator D₁ U₁ h₁).Compatible (ofIndicator D₂ U₂ h₂) ↔ EqOn U₁ U₂ (D₁ ∩ D₂) := by
  simp only [compatible_def, domain_ofIndicator, field_ofIndicator]
  refine forall₂_congr fun q hq ↦ ?_
  rw [indicator_of_mem hq.1, indicator_of_mem hq.2]

/-- Every pair is compatible with itself. -/
@[refl, simp]
theorem Compatible.refl (d : PartialSolution P) : d.Compatible d := eqOn_refl _ _

instance instReflCompatible : Std.Refl (Compatible (P := P)) := ⟨Compatible.refl⟩

/-- Compatibility is symmetric. -/
@[symm]
theorem Compatible.symm (h : d₁.Compatible d₂) : d₂.Compatible d₁ := by
  rw [compatible_def, inter_comm]
  exact EqOn.symm h

instance instSymmCompatible : Std.Symm (Compatible (P := P)) := ⟨fun _ _ ↦ Compatible.symm⟩

/-- Compatibility passes to smaller pairs. -/
theorem Compatible.mono {d₁' d₂' : PartialSolution P} (h : d₁.Compatible d₂)
    (h₁ : d₁' ≤ d₁) (h₂ : d₂' ≤ d₂) : d₁'.Compatible d₂' := fun q hq ↦ by
  rw [← h₁.2 hq.1, ← h₂.2 hq.2]
  exact h ⟨h₁.1 hq.1, h₂.1 hq.2⟩

/-- Two pairs with a common extension are compatible. -/
theorem compatible_of_le_of_le (h₁ : d₁ ≤ d) (h₂ : d₂ ≤ d) : d₁.Compatible d₂ :=
  (Compatible.refl d).mono h₁ h₂

/-- Among compatible pairs, one extends another exactly when its domain is larger. -/
theorem Compatible.le_iff_domain_subset (h : d₁.Compatible d₂) :
    d₁ ≤ d₂ ↔ d₁.domain ⊆ d₂.domain :=
  ⟨fun hle ↦ hle.1, fun hsub ↦ ⟨hsub, fun _ hq ↦ (h ⟨hq, hsub hq⟩).symm⟩⟩

end PartialSolution

end TauCeti
