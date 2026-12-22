/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Multiplicity
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# Multiplicities in finite flags as dimensions of Hom spaces

Let `Θ` be a family of objects in an abelian category that is linear over a field, and let `Y` be
an object with `Ext¹(Θ j, Y) = 0` for all `j` and `Hom(Θ j, Y) = 0` for all `j ≠ i`. If `X` has a
finite flag with factors `Θ j`, then `dim Hom(X, Y)` is the number of factors `Θ i` times
`dim Hom(Θ i, Y)`. So this number does not depend on the flag if `Hom(Θ i, Y)` is nonzero and
finite-dimensional.

In a highest weight category this computes the multiplicity `(X : Δ(i))` of a standard object as
`dim Hom(X, ∇(i))`. The family `Θ` can be infinite.

## Main results

* `TauCeti.ExactStructure.FiniteFlag.IsLabeling.rank_hom_eq` and
  `TauCeti.ExactStructure.FiniteFlag.IsLabeling.finrank_hom_eq`: the formula for a labeled flag.
* `TauCeti.ExactStructure.hasFiniteFlag.finrank_hom_eq`: the formula for the chosen multiplicities.
* `TauCeti.ExactStructure.hasFiniteFlag.multiplicities_apply_eq_card_of_finrank_hom`: every labeled
  flag computes the chosen multiplicity.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace TauCeti.ExactStructure

universe t

variable {C : Type*} [Category* C] [Abelian C] [HasExt.{t} C] (k : Type*) [Field k] [Linear k C]
  {P : ObjectProperty C} {X Y : C} {n : ℕ} {ι : Type*} {Θ : ι → C} {i : ι}

/-- The dimension of `Hom(-, Y)` is additive on a short exact sequence whose third term has no
first extensions by `Y`. -/
private theorem rank_hom_eq_add {S : ShortComplex C} (hS : S.ShortExact)
    (h : ∀ x : Ext.{t} S.X₃ Y 1, x = 0) :
    Module.rank k (S.X₂ ⟶ Y) = Module.rank k (S.X₁ ⟶ Y) + Module.rank k (S.X₃ ⟶ Y) := by
  have := hS.epi_g
  let f := Linear.leftComp k Y S.f
  let g := Linear.leftComp k Y S.g
  have hg : Function.Injective g := fun a b hab => (cancel_epi S.g).mp hab
  have hf : Function.Surjective f := fun a => by
    obtain ⟨b, hb⟩ := Ext.contravariant_sequence_exact₁ hS Y (Ext.mk₀ a) (zero_add 1) (h _)
    obtain ⟨b, rfl⟩ := Ext.homEquiv₀.symm.surjective b
    exact ⟨b, Ext.homEquiv₀.symm.injective ((Ext.mk₀_comp_mk₀ _ _).symm.trans hb)⟩
  have hfg : Function.Exact g f := fun a => by
    constructor
    · intro ha
      exact ⟨hS.exact.desc a ha, hS.exact.g_desc a ha⟩
    · rintro ⟨b, rfl⟩
      exact (S.zero_assoc b).trans zero_comp
  rw [← LinearMap.rank_range_add_rank_ker f, rank_range_of_surjective f hf,
    hfg.linearMap_ker_eq, rank_range_of_injective g hg]

/-- The formula in terms of the list of factors. -/
private theorem rank_hom_eq_of_factors [DecidableEq ι] (F : FiniteFlag (abelian C) P X n)
    (h₀ : ∀ j, j ≠ i → ∀ f : Θ j ⟶ Y, f = 0) (h₁ : ∀ j, ∀ x : Ext.{t} (Θ j) Y 1, x = 0)
    (l : List ι) (hl : F.factors = l.map fun j => toSkeleton (Θ j)) :
    Module.rank k (X ⟶ Y) = l.count i * Module.rank k (Θ i ⟶ Y) := by
  refine F.induction_on_factors (motive := fun _ Z L => ∀ l : List ι,
    L = l.map (fun j => toSkeleton (Θ j)) →
      Module.rank k (Z ⟶ Y) = l.count i * Module.rank k (Θ i ⟶ Y)) ?_ ?_ l hl
  · intro Z hZ l hl
    obtain rfl := List.map_eq_nil_iff.mp hl.symm
    have : Subsingleton (Z ⟶ Y) := ⟨fun f g => hZ.eq_of_src f g⟩
    simp [rank_subsingleton']
  · intro _ S L hS ih _ l hl
    obtain ⟨l₁, l₂, rfl, h₁', h₂'⟩ := List.map_eq_append_iff.mp hl.symm
    obtain ⟨j, rfl, hj⟩ := List.map_eq_singleton_iff.mp h₂'
    obtain ⟨e⟩ := toSkeleton_eq_toSkeleton_iff.mp hj
    let c : (S.X₃ ⟶ Y) ≃ₗ[k] (Θ j ⟶ Y) := Linear.homCongr k e.symm (Iso.refl Y)
    have hc : Module.rank k (S.X₃ ⟶ Y) = [j].count i * Module.rank k (Θ i ⟶ Y) := by
      by_cases hji : j = i
      · subst hji
        simpa using c.rank_eq
      · have : Subsingleton (Θ j ⟶ Y) := ⟨fun f g => (h₀ j hji f).trans (h₀ j hji g).symm⟩
        simp [c.rank_eq, rank_subsingleton', hji]
    have hext (x : Ext.{t} S.X₃ Y 1) : x = 0 := by
      have hx := h₁ j ((Ext.mk₀ e.hom).comp x (zero_add 1))
      have := congrArg (fun z => (Ext.mk₀ e.inv).comp z (zero_add 1)) hx
      simpa using this
    rw [rank_hom_eq_add k ((abelian_conflation S).mp hS) hext, ih l₁ h₁'.symm, hc,
      List.count_append, Nat.cast_add, add_mul]

/-- **Multiplicities as dimensions of Hom spaces**, as an equality of cardinals: if `Y` has no
first extensions with any `Θ j` and no maps from `Θ j` for `j ≠ i`, then `dim Hom(X, Y)` is the
number of steps of a labeled flag of `X` with label `i`, times `dim Hom(Θ i, Y)`. -/
theorem FiniteFlag.IsLabeling.rank_hom_eq [DecidableEq ι] {F : FiniteFlag (abelian C) P X n}
    {l : Fin n → ι} (hl : F.IsLabeling Θ l) (h₀ : ∀ j, j ≠ i → ∀ f : Θ j ⟶ Y, f = 0)
    (h₁ : ∀ j, ∀ x : Ext.{t} (Θ j) Y 1, x = 0) :
    Module.rank k (X ⟶ Y) =
      (Finset.univ.filter fun m => l m = i).card * Module.rank k (Θ i ⟶ Y) := by
  rw [rank_hom_eq_of_factors k F h₀ h₁ (List.ofFn l) hl.factors_eq_map, List.count_ofFn]

/-- **Multiplicities as dimensions of Hom spaces**: `dim Hom(X, Y)` is the number of steps of a
labeled flag of `X` with label `i`, times `dim Hom(Θ i, Y)`. -/
theorem FiniteFlag.IsLabeling.finrank_hom_eq [DecidableEq ι] {F : FiniteFlag (abelian C) P X n}
    {l : Fin n → ι} (hl : F.IsLabeling Θ l) (h₀ : ∀ j, j ≠ i → ∀ f : Θ j ⟶ Y, f = 0)
    (h₁ : ∀ j, ∀ x : Ext.{t} (Θ j) Y 1, x = 0) :
    Module.finrank k (X ⟶ Y) =
      (Finset.univ.filter fun m => l m = i).card * Module.finrank k (Θ i ⟶ Y) := by
  rw [Module.finrank, hl.rank_hom_eq k h₀ h₁, Cardinal.toNat_mul, Cardinal.toNat_natCast,
    Module.finrank]

namespace hasFiniteFlag

variable (hX : (abelian C).hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure X)

include hX

/-- **Multiplicities as dimensions of Hom spaces**, for the chosen multiplicities. -/
theorem finrank_hom_eq (h₀ : ∀ j, j ≠ i → ∀ f : Θ j ⟶ Y, f = 0)
    (h₁ : ∀ j, ∀ x : Ext.{t} (Θ j) Y 1, x = 0) :
    Module.finrank k (X ⟶ Y) = hX.multiplicities i * Module.finrank k (Θ i ⟶ Y) := by
  classical
  obtain ⟨_, F, l, hl, hm⟩ := hX.exists_labeling_multiplicities
  rw [hl.finrank_hom_eq k h₀ h₁, hm, Finsupp.sum_single_one_apply, Nat.cast_id]

/-- `Hom(X, Y)` is finite-dimensional if `Hom(Θ i, Y)` is, where `X` has a finite flag with
factors `Θ j` and only `Θ i` has nonzero maps to `Y`. -/
theorem finite_hom [Module.Finite k (Θ i ⟶ Y)] (h₀ : ∀ j, j ≠ i → ∀ f : Θ j ⟶ Y, f = 0)
    (h₁ : ∀ j, ∀ x : Ext.{t} (Θ j) Y 1, x = 0) : Module.Finite k (X ⟶ Y) := by
  classical
  obtain ⟨_, F, l, hl, -⟩ := hX.exists_labeling_multiplicities
  rw [← Module.rank_lt_aleph0_iff, hl.rank_hom_eq k h₀ h₁]
  exact Cardinal.mul_lt_aleph0 Cardinal.natCast_lt_aleph0 (Module.rank_lt_aleph0 k _)

/-- If `Hom(Θ i, Y)` is nonzero and finite-dimensional, every labeled flag of `X` has the same
number of steps with label `i`. -/
theorem multiplicities_apply_eq_card_of_finrank_hom [DecidableEq ι]
    (h₀ : ∀ j, j ≠ i → ∀ f : Θ j ⟶ Y, f = 0) (h₁ : ∀ j, ∀ x : Ext.{t} (Θ j) Y 1, x = 0)
    (hi : Module.finrank k (Θ i ⟶ Y) ≠ 0) {F : FiniteFlag (abelian C) P X n} {l : Fin n → ι}
    (hl : F.IsLabeling Θ l) :
    hX.multiplicities i = (Finset.univ.filter fun m => l m = i).card :=
  Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hi)
    ((hX.finrank_hom_eq k h₀ h₁).symm.trans (hl.finrank_hom_eq k h₀ h₁))

end hasFiniteFlag

end TauCeti.ExactStructure
