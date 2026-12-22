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
import TauCeti.Algebra.Homology.Ext.LowDegree

/-!
# Multiplicities in finite flags as dimensions of Hom spaces

Let `Θ` be a family of objects in an abelian category that is linear over a field, and let `Y` be
an object with `Ext¹(Θ j, Y) = 0` for all `j`. If `X` has a finite flag with factors `Θ j`, then
`dim Hom(X, Y)` is the sum of `dim Hom(Θ j, Y)` over the factors. If in addition `Hom(Θ j, Y) = 0`
for all `j ≠ i`, then `dim Hom(X, Y)` is the number of factors `Θ i` times `dim Hom(Θ i, Y)`. So
this number does not depend on the flag if `Hom(Θ i, Y)` is nonzero and finite-dimensional.

In a highest weight category this computes the multiplicity `(X : Δ(i))` of a standard object as
`dim Hom(X, ∇(i))`. The family `Θ` can be infinite.

## Main results

* `TauCeti.ExactStructure.FiniteFlag.IsLabeling.rank_hom_eq_sum`,
  `TauCeti.ExactStructure.FiniteFlag.IsLabeling.finrank_hom_eq_sum` and
  `TauCeti.ExactStructure.hasFiniteFlag.finrank_hom_eq_sum`: the dimension of `Hom(X, Y)` as a sum
  over the factors.
* `TauCeti.ExactStructure.FiniteFlag.IsLabeling.rank_hom_eq`,
  `TauCeti.ExactStructure.FiniteFlag.IsLabeling.finrank_hom_eq` and
  `TauCeti.ExactStructure.hasFiniteFlag.finrank_hom_eq`: the case of a single label.
* `TauCeti.ExactStructure.hasFiniteFlag.multiplicities_apply_eq_card_of_finrank_hom`: every labeled
  flag computes the chosen multiplicity.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, Pure and Applied Mathematics 131, Academic
  Press, 1987, Part II, 4.16, for the multiplicity formula for good filtrations.
* H. H. Andersen, C. Stroppel, D. Tubbenhauer, *Cellular structures using `U_q`-tilting modules*,
  Pacific J. Math. 292 (2018), 21–59, arXiv:1503.00224, Corollary 2.3, for the formula for quantum
  groups.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace TauCeti.ExactStructure

universe t

variable {C : Type*} [Category* C] [Abelian C] (k : Type*) [Field k] [Linear k C]
  {P : ObjectProperty C} {X Y : C} {n : ℕ} {ι : Type*} {Θ : ι → C} {i : ι}

section Ext

variable [HasExt.{t} C]

/-- The dimension formula in terms of the list of factors. -/
private theorem rank_hom_eq_sum_of_factors (F : FiniteFlag (abelian C) P X n)
    (h₁ : ∀ j, ∀ x : Ext.{t} (Θ j) Y 1, x = 0) (l : List ι)
    (hl : F.factors = l.map fun j => toSkeleton (Θ j)) :
    Module.rank k (X ⟶ Y) = (l.map fun j => Module.rank k (Θ j ⟶ Y)).sum := by
  refine F.induction_on_factors (motive := fun _ Z L => ∀ l : List ι,
    L = l.map (fun j => toSkeleton (Θ j)) →
      Module.rank k (Z ⟶ Y) = (l.map fun j => Module.rank k (Θ j ⟶ Y)).sum) ?_ ?_ l hl
  · intro Z hZ l hl
    obtain rfl := List.map_eq_nil_iff.mp hl.symm
    have : Subsingleton (Z ⟶ Y) := ⟨fun f g => hZ.eq_of_src f g⟩
    simp [rank_subsingleton']
  · intro _ S L hS ih _ l hl
    obtain ⟨l₁, l₂, rfl, h₁', h₂'⟩ := List.map_eq_append_iff.mp hl.symm
    obtain ⟨j, rfl, hj⟩ := List.map_eq_singleton_iff.mp h₂'
    obtain ⟨e⟩ := toSkeleton_eq_toSkeleton_iff.mp hj
    let c : (S.X₃ ⟶ Y) ≃ₗ[k] (Θ j ⟶ Y) := Linear.homCongr k e.symm (Iso.refl Y)
    rw [rank_hom_eq_add_of_ext_one_eq_zero k ((abelian_conflation S).mp hS)
      (ext_eq_zero_of_iso e.symm (h₁ j)), ih l₁ h₁'.symm, c.rank_eq]
    simp

namespace FiniteFlag.IsLabeling

variable {F : FiniteFlag (abelian C) P X n} {l : Fin n → ι}

/-- **The dimension of `Hom(X, Y)` for a labeled flag**, as an equality of cardinals: if `Y` has no
first extensions by any `Θ j`, then `dim Hom(X, Y)` is the sum of `dim Hom(Θ j, Y)` over the labels
`j` of the steps. -/
theorem rank_hom_eq_sum (hl : F.IsLabeling Θ l) (h₁ : ∀ j, ∀ x : Ext.{t} (Θ j) Y 1, x = 0) :
    Module.rank k (X ⟶ Y) = ∑ m, Module.rank k (Θ (l m) ⟶ Y) := by
  rw [rank_hom_eq_sum_of_factors k F h₁ (List.ofFn l) hl.factors_eq_map, List.map_ofFn,
    List.sum_ofFn]
  rfl

/-- If `Y` has no first extensions by any `Θ j` and every `Hom(Θ j, Y)` is finite-dimensional, then
`dim Hom(X, Y)` is the sum of `dim Hom(Θ j, Y)` over the labels `j` of the steps of a labeled flag
of `X`. -/
theorem finrank_hom_eq_sum [∀ j, Module.Finite k (Θ j ⟶ Y)] (hl : F.IsLabeling Θ l)
    (h₁ : ∀ j, ∀ x : Ext.{t} (Θ j) Y 1, x = 0) :
    Module.finrank k (X ⟶ Y) = ∑ m, Module.finrank k (Θ (l m) ⟶ Y) :=
  Module.finrank_eq_of_rank_eq <| by
    rw [hl.rank_hom_eq_sum k h₁, Nat.cast_sum]
    simp only [Module.finrank_eq_rank]

/-- **Multiplicities as dimensions of Hom spaces**, as an equality of cardinals: if `Y` has no
first extensions by any `Θ j` and no maps from `Θ j` for `j ≠ i`, then `dim Hom(X, Y)` is the
number of steps of a labeled flag of `X` with label `i`, times `dim Hom(Θ i, Y)`. -/
theorem rank_hom_eq [DecidableEq ι] (hl : F.IsLabeling Θ l)
    (h₀ : ∀ j, j ≠ i → ∀ f : Θ j ⟶ Y, f = 0) (h₁ : ∀ j, ∀ x : Ext.{t} (Θ j) Y 1, x = 0) :
    Module.rank k (X ⟶ Y) =
      (Finset.univ.filter fun m => l m = i).card * Module.rank k (Θ i ⟶ Y) := by
  have h (m : Fin n) : Module.rank k (Θ (l m) ⟶ Y) =
      if l m = i then Module.rank k (Θ i ⟶ Y) else 0 := by
    split_ifs with hm
    · rw [hm]
    · have : Subsingleton (Θ (l m) ⟶ Y) := ⟨fun f g => (h₀ _ hm f).trans (h₀ _ hm g).symm⟩
      exact rank_subsingleton' ..
  rw [hl.rank_hom_eq_sum k h₁, Finset.sum_congr rfl fun m _ => h m, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul]

/-- **Multiplicities as dimensions of Hom spaces**: if `Y` has no first extensions by any `Θ j` and
no maps from `Θ j` for `j ≠ i`, then `dim Hom(X, Y)` is the number of steps of a labeled flag of `X`
with label `i`, times `dim Hom(Θ i, Y)`. -/
theorem finrank_hom_eq [DecidableEq ι] (hl : F.IsLabeling Θ l)
    (h₀ : ∀ j, j ≠ i → ∀ f : Θ j ⟶ Y, f = 0) (h₁ : ∀ j, ∀ x : Ext.{t} (Θ j) Y 1, x = 0) :
    Module.finrank k (X ⟶ Y) =
      (Finset.univ.filter fun m => l m = i).card * Module.finrank k (Θ i ⟶ Y) := by
  rw [Module.finrank, hl.rank_hom_eq k h₀ h₁, Cardinal.toNat_mul, Cardinal.toNat_natCast,
    Module.finrank]

end FiniteFlag.IsLabeling

end Ext

namespace hasFiniteFlag

variable (hX : (abelian C).hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure X)

include hX

/-- If `X` has a finite flag with factors `Θ j` and every `Hom(Θ j, Y)` is finite-dimensional, then
`Hom(X, Y)` is finite-dimensional. -/
theorem finite_hom [∀ j, Module.Finite k (Θ j ⟶ Y)] : Module.Finite k (X ⟶ Y) := by
  refine hX.induction_on (motive := fun Z => Module.Finite k (Z ⟶ Y)) (fun {Z} hZ => ?_)
    fun {S} hS ih => ?_
  · have : Subsingleton (Z ⟶ Y) := ⟨fun f g => hZ.eq_of_src f g⟩
    infer_instance
  · rintro ⟨_, ⟨j⟩, ⟨e⟩⟩
    have : Module.Finite k (S.X₃ ⟶ Y) :=
      Module.Finite.equiv (Linear.homCongr k e.symm (Iso.refl Y))
    exact (exact_leftComp k ((abelian_conflation S).mp hS) Y).moduleFinite

variable [HasExt.{t} C]

/-- If `Y` has no first extensions by any `Θ j` and every `Hom(Θ j, Y)` is finite-dimensional, then
`dim Hom(X, Y)` is the sum of `dim Hom(Θ j, Y)`, weighted by the chosen multiplicities. -/
theorem finrank_hom_eq_sum [∀ j, Module.Finite k (Θ j ⟶ Y)]
    (h₁ : ∀ j, ∀ x : Ext.{t} (Θ j) Y 1, x = 0) :
    Module.finrank k (X ⟶ Y) =
      hX.multiplicities.sum fun j c => c * Module.finrank k (Θ j ⟶ Y) := by
  classical
  obtain ⟨_, F, l, hl, hm⟩ := hX.exists_labeling_multiplicities
  rw [hl.finrank_hom_eq_sum k h₁, hm, ← Finsupp.sum_finsetSum_index (by simp)
    (fun _ _ _ => add_mul _ _ _)]
  simp

/-- **Multiplicities as dimensions of Hom spaces**, for the chosen multiplicities: if `Y` has no
first extensions by any `Θ j` and no maps from `Θ j` for `j ≠ i`, then `dim Hom(X, Y)` is the
multiplicity of `i` times `dim Hom(Θ i, Y)`. -/
theorem finrank_hom_eq (h₀ : ∀ j, j ≠ i → ∀ f : Θ j ⟶ Y, f = 0)
    (h₁ : ∀ j, ∀ x : Ext.{t} (Θ j) Y 1, x = 0) :
    Module.finrank k (X ⟶ Y) = hX.multiplicities i * Module.finrank k (Θ i ⟶ Y) := by
  classical
  obtain ⟨_, F, l, hl, hm⟩ := hX.exists_labeling_multiplicities
  rw [hl.finrank_hom_eq k h₀ h₁, hm, Finsupp.sum_single_one_apply, Nat.cast_id]

/-- If `Y` has no first extensions by any `Θ j`, no maps from `Θ j` for `j ≠ i`, and
`Hom(Θ i, Y)` is nonzero and finite-dimensional, then every labeled flag of `X` has
`hX.multiplicities i` steps with label `i`. -/
theorem multiplicities_apply_eq_card_of_finrank_hom [DecidableEq ι]
    (h₀ : ∀ j, j ≠ i → ∀ f : Θ j ⟶ Y, f = 0) (h₁ : ∀ j, ∀ x : Ext.{t} (Θ j) Y 1, x = 0)
    (hi : Module.finrank k (Θ i ⟶ Y) ≠ 0) {F : FiniteFlag (abelian C) P X n} {l : Fin n → ι}
    (hl : F.IsLabeling Θ l) :
    hX.multiplicities i = (Finset.univ.filter fun m => l m = i).card :=
  Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hi)
    ((hX.finrank_hom_eq k h₀ h₁).symm.trans (hl.finrank_hom_eq k h₀ h₁))

end hasFiniteFlag

end TauCeti.ExactStructure
