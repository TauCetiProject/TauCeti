/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Noetherian.Defs
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Multiplicity
import TauCeti.Algebra.Homology.Ext.LowDegree
import TauCeti.CategoryTheory.Limits.Shapes.Kernels
import TauCeti.Data.Fin.PartialProd
import TauCeti.RingTheory.Length.Free

/-!
# Multiplicities in finite flags from dimensions and lengths of Hom modules

Let `Θ` be a family of objects in an abelian category that is linear over a field, and let `Y` be
an object with `Ext¹(Θ j, Y) = 0` for all `j`. If `X` has a finite flag with factors `Θ j`, then
`dim Hom(X, Y)` is the sum of `dim Hom(Θ j, Y)` over the factors. If in addition `Hom(Θ j, Y) = 0`
for all `j ≠ i`, then `dim Hom(X, Y)` is the number of factors `Θ i` times `dim Hom(Θ i, Y)`. So
this number does not depend on the flag if `Hom(Θ i, Y)` is nonzero and finite-dimensional.

In a highest weight category, let `Θ` be the family of standard objects `Δ(j)` and let `Y` be the
costandard object `∇(i)`. Then `dim Hom(X, ∇(i))` is the multiplicity `(X : Δ(i))` times
`dim Hom(Δ(i), ∇(i))`. If `dim Hom(Δ(i), ∇(i)) = 1`, for example over a splitting field, then
`(X : Δ(i)) = dim Hom(X, ∇(i))`. The family `Θ` can be infinite.

Over an arbitrary ring, Hom lengths play the role of dimensions. For a flag in an exact
category, it suffices that maps to `Y` extend along every step. Partial sums give this
identity even for infinite lengths, where subtraction would lose information. In an
abelian category, first Ext vanishing gives the extension property for flags in any
exact structure. A finite positive diagonal length suffices to recover the multiplicity.
Over a division ring, applying `ENat.toNat` to the length identities gives the corresponding
`finrank` formulas when only one label contributes.

## Main results

* `TauCeti.ExactStructure.FiniteFlag.IsLabeling.rank_hom_eq_sum`,
  `TauCeti.ExactStructure.FiniteFlag.IsLabeling.finrank_hom_eq_sum` and
  `TauCeti.ExactStructure.hasFiniteFlag.finrank_hom_eq_sum`: the dimension of `Hom(X, Y)` as a sum
  over the factors. For a labeled flag the hypotheses concern only the labels that occur.
* `TauCeti.ExactStructure.FiniteFlag.IsLabeling.rank_hom_eq_card_mul`,
  `TauCeti.ExactStructure.FiniteFlag.IsLabeling.finrank_hom_eq_card_mul` and
  `TauCeti.ExactStructure.hasFiniteFlag.finrank_hom_eq_multiplicities_mul`: the case where only one
  label contributes.
* `TauCeti.ExactStructure.hasFiniteFlag.finite_hom`: over a Noetherian ring, `Hom(X, Y)` is finitely
  generated if every `Hom(Θ j, Y)` is.
* `TauCeti.ExactStructure.hasFiniteFlag.multiplicities_apply_eq_card_of_finrank_hom`: every labeled
  flag computes the chosen multiplicity.
* `TauCeti.ExactStructure.FiniteFlag.length_hom_eq_sum_of_extension`: additivity of lengths
  when morphisms to the test object extend at each step.
* `TauCeti.ExactStructure.FiniteFlag.IsLabeling.length_hom_eq_card_mul` and
  `TauCeti.ExactStructure.hasFiniteFlag.multiplicities_apply_eq_card_of_length_hom`: computation
  of Hom lengths from a single count and recovery of that count.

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

section Dimension

variable {C : Type*} [Category* C] [Abelian C] (k : Type*) [Field k] [Linear k C]
  {P : ObjectProperty C} {X Y : C} {n : ℕ} {ι : Type*} {Θ : ι → C} {i : ι}

section Ext

variable [HasExt.{t} C]

/-- The dimension formula in terms of the list of factors. -/
private theorem rank_hom_eq_sum_of_factors (F : FiniteFlag (abelian C) P X n)
    (l : List ι) (hl : F.factors = l.map fun j => toSkeleton (Θ j))
    (h₁ : ∀ j ∈ l, ∀ x : Ext.{t} (Θ j) Y 1, x = 0) :
    Module.rank k (X ⟶ Y) = (l.map fun j => Module.rank k (Θ j ⟶ Y)).sum := by
  refine F.induction_on_factors (motive := fun _ Z L => ∀ l : List ι,
    L = l.map (fun j => toSkeleton (Θ j)) → (∀ j ∈ l, ∀ x : Ext.{t} (Θ j) Y 1, x = 0) →
      Module.rank k (Z ⟶ Y) = (l.map fun j => Module.rank k (Θ j ⟶ Y)).sum) ?_ ?_ l hl h₁
  · intro Z hZ l hl _
    obtain rfl := List.map_eq_nil_iff.mp hl.symm
    have : Subsingleton (Z ⟶ Y) := ⟨fun f g => hZ.eq_of_src f g⟩
    simp [rank_subsingleton']
  · intro _ S L hS ih _ l hl h₁
    obtain ⟨l₁, l₂, rfl, h₁', h₂'⟩ := List.map_eq_append_iff.mp hl.symm
    obtain ⟨j, rfl, hj⟩ := List.map_eq_singleton_iff.mp h₂'
    obtain ⟨e⟩ := toSkeleton_eq_toSkeleton_iff.mp hj
    let c : (S.X₃ ⟶ Y) ≃ₗ[k] (Θ j ⟶ Y) := Linear.homCongr k e.symm (Iso.refl Y)
    rw [rank_hom_eq_add_of_ext_one_eq_zero k ((abelian_conflation S).mp hS)
      (ext_eq_zero_of_iso e.symm (h₁ j (by simp))),
      ih l₁ h₁'.symm fun j hj => h₁ j (List.mem_append_left _ hj), c.rank_eq]
    simp

namespace FiniteFlag.IsLabeling

variable {F : FiniteFlag (abelian C) P X n} {l : Fin n → ι}

/-- **The dimension of `Hom(X, Y)` for a labeled flag**, as an equality of cardinals: if
`Ext¹(Θ j, Y) = 0` for every label `j` of a step, then `dim Hom(X, Y)` is the sum of
`dim Hom(Θ j, Y)` over the labels `j` of the steps. -/
theorem rank_hom_eq_sum (hl : F.IsLabeling Θ l) (h₁ : ∀ m, ∀ x : Ext.{t} (Θ (l m)) Y 1, x = 0) :
    Module.rank k (X ⟶ Y) = ∑ m, Module.rank k (Θ (l m) ⟶ Y) := by
  rw [rank_hom_eq_sum_of_factors k F (List.ofFn l) hl.factors_eq_map
    (List.forall_mem_ofFn_iff.mpr h₁), List.map_ofFn, List.sum_ofFn]
  rfl

/-- If `Ext¹(Θ j, Y) = 0` and `Hom(Θ j, Y)` is finite-dimensional for every label `j` of a step of a
labeled flag of `X`, then `dim Hom(X, Y)` is the sum of `dim Hom(Θ j, Y)` over the labels `j` of the
steps. -/
theorem finrank_hom_eq_sum [∀ m, Module.Finite k (Θ (l m) ⟶ Y)] (hl : F.IsLabeling Θ l)
    (h₁ : ∀ m, ∀ x : Ext.{t} (Θ (l m)) Y 1, x = 0) :
    Module.finrank k (X ⟶ Y) = ∑ m, Module.finrank k (Θ (l m) ⟶ Y) :=
  Module.finrank_eq_of_rank_eq <| by
    rw [hl.rank_hom_eq_sum k h₁, Nat.cast_sum]
    simp only [Module.finrank_eq_rank]

/-- **Multiplicities as dimensions of Hom spaces**, as an equality of cardinals: if
`Ext¹(Θ j, Y) = 0` for every label `j` of a step of a labeled flag of `X`, and `Hom(Θ j, Y) = 0`
for every such `j ≠ i`, then `dim Hom(X, Y)` is the number of steps with label `i`, times
`dim Hom(Θ i, Y)`. -/
theorem rank_hom_eq_card_mul [DecidableEq ι] (hl : F.IsLabeling Θ l)
    (h₀ : ∀ m, l m ≠ i → ∀ f : Θ (l m) ⟶ Y, f = 0) (h₁ : ∀ m, ∀ x : Ext.{t} (Θ (l m)) Y 1, x = 0) :
    Module.rank k (X ⟶ Y) =
      (Finset.univ.filter fun m => l m = i).card * Module.rank k (Θ i ⟶ Y) := by
  have h (m : Fin n) : Module.rank k (Θ (l m) ⟶ Y) =
      if l m = i then Module.rank k (Θ i ⟶ Y) else 0 := by
    split_ifs with hm
    · rw [hm]
    · exact rank_zero_iff_forall_zero.mpr (h₀ m hm)
  rw [hl.rank_hom_eq_sum k h₁, Finset.sum_congr rfl fun m _ => h m, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul]

end FiniteFlag.IsLabeling

end Ext

namespace hasFiniteFlag

variable (hX : (abelian C).hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure X)

include hX

/-- Let `C` be linear over a Noetherian ring `R`. If `X` has a finite flag with factors `Θ j` and
every `Hom(Θ j, Y)` is finitely generated over `R`, then `Hom(X, Y)` is finitely generated over
`R`. -/
theorem finite_hom (R : Type*) [Ring R] [IsNoetherianRing R] [Linear R C]
    [∀ j, Module.Finite R (Θ j ⟶ Y)] : Module.Finite R (X ⟶ Y) := by
  refine hX.induction_on (motive := fun Z => Module.Finite R (Z ⟶ Y)) (fun {Z} hZ => ?_)
    fun {S} hS ih => ?_
  · have : Subsingleton (Z ⟶ Y) := ⟨fun f g => hZ.eq_of_src f g⟩
    infer_instance
  · rintro ⟨_, ⟨j⟩, ⟨e⟩⟩
    have : Module.Finite R (S.X₃ ⟶ Y) :=
      Module.Finite.equiv (Linear.homCongr R e.symm (Iso.refl Y))
    have hex : Function.Exact (Linear.leftComp R Y S.g) (Linear.leftComp R Y S.f) :=
      ((abelian_conflation S).mp hS).gIsCokernel.exact_precomp Y
    exact hex.moduleFinite

variable [HasExt.{t} C]

/-- If `Ext¹(Θ j, Y) = 0` and `Hom(Θ j, Y)` is finite-dimensional for every `j`, then
`dim Hom(X, Y)` is the sum of `dim Hom(Θ j, Y)`, weighted by the chosen multiplicities. -/
theorem finrank_hom_eq_sum [∀ j, Module.Finite k (Θ j ⟶ Y)]
    (h₁ : ∀ j, ∀ x : Ext.{t} (Θ j) Y 1, x = 0) :
    Module.finrank k (X ⟶ Y) =
      hX.multiplicities.sum fun j c => c * Module.finrank k (Θ j ⟶ Y) := by
  classical
  obtain ⟨_, F, l, hl, hm⟩ := hX.exists_labeling_multiplicities
  rw [hl.finrank_hom_eq_sum k fun m => h₁ (l m), hm, ← Finsupp.sum_finsetSum_index (by simp)
    (fun _ _ _ => add_mul _ _ _)]
  simp

end hasFiniteFlag

end Dimension

section Length

section Exact

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  (R : Type*) [Ring R] [Linear R C] {E : ExactStructure C} {P : ObjectProperty C}
  {X Y : C} {n : ℕ}

/-- The length of `Hom(X, Y)` adds over the pieces of a flag of `X` if every map to
`Y` from a stage extends to the next stage. -/
theorem FiniteFlag.length_hom_eq_sum_of_extension (F : FiniteFlag E P X n)
    (h : ∀ i : Fin n, ∀ f : F.filtration.obj i.castSucc ⟶ Y,
      ∃ g, F.filtration.flagStep i ≫ g = f) :
    Module.length R (X ⟶ Y) = ∑ i, Module.length R (F.piece i ⟶ Y) := by
  have stage (i : Fin (n + 1)) : Module.length R (F.filtration.obj i ⟶ Y) =
      Fin.partialSum (fun j ↦ Module.length R (F.piece j ⟶ Y)) i := by
    induction i using Fin.induction with
    | zero =>
      have : Subsingleton (F.filtration.obj 0 ⟶ Y) := ⟨F.bottom.eq_of_src⟩
      rw [Module.length_eq_zero, Fin.partialSum_zero]
    | succ i ih =>
      have p := E.isKernelCokernelPair _ (F.conflation i)
      rw [Fin.partialSum_succ, ← ih, add_comm (Module.length _ _)]
      exact Module.length_eq_add_of_exact (Linear.leftComp R Y (F.π i))
        (Linear.leftComp R Y (F.filtration.flagStep i))
        ((epi_iff_forall_injective _).mp p.epi_g Y) (h i) (p.gIsCokernel.exact_precomp Y)
  have := F.top
  let e : F.filtration.obj (Fin.last n) ≅ X := asIso (F.filtration.ι.app (Fin.last n))
  rw [← (Linear.homCongr R e (Iso.refl Y)).length_eq, stage, Fin.partialSum_last]

end Exact

variable {C : Type*} [Category* C] [Abelian C] [HasExt.{t} C]
  (R : Type*) [Ring R] [Linear R C] {E : ExactStructure C} {P : ObjectProperty C}
  {X Y : C} {n : ℕ} {ι : Type*} {Θ : ι → C} {i : ι}

namespace FiniteFlag.IsLabeling

variable {F : FiniteFlag E P X n} {l : Fin n → ι}

/-- Compute a Hom length from a labeled flag with first Ext vanishing on its factors. -/
theorem length_hom_eq_sum (hl : F.IsLabeling Θ l)
    (h₁ : ∀ m, ∀ x : Ext.{t} (Θ (l m)) Y 1, x = 0) :
    Module.length R (X ⟶ Y) = ∑ m, Module.length R (Θ (l m) ⟶ Y) := by
  let e (m : Fin n) := ((isLabeling_iff ..).mp hl m).some
  refine (F.length_hom_eq_sum_of_extension R (Y := Y) ?_).trans
    (Finset.sum_congr rfl fun m _ ↦ (Linear.homCongr R (e m) (Iso.refl Y)).length_eq)
  exact fun m ↦ (E.shortExact_of_conflation (F.conflation m)).exists_f_comp_eq_of_ext_eq_zero
    (ext_eq_zero_of_iso (e m) (h₁ m))

/-- If only label `i` contributes, its count times the diagonal Hom length is the
Hom length of the filtered object. Both vanishing tests concern only labels in this flag. -/
theorem length_hom_eq_card_mul [DecidableEq ι] (hl : F.IsLabeling Θ l)
    (h₀ : ∀ m, l m ≠ i → ∀ f : Θ (l m) ⟶ Y, f = 0)
    (h₁ : ∀ m, ∀ x : Ext.{t} (Θ (l m)) Y 1, x = 0) :
    Module.length R (X ⟶ Y) =
      (Finset.univ.filter fun m ↦ l m = i).card * Module.length R (Θ i ⟶ Y) := by
  rw [hl.length_hom_eq_sum R h₁, ← nsmul_eq_mul, ← Finset.sum_const,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  split_ifs with h
  · rw [h]
  · exact Module.length_eq_zero_iff.mpr ⟨fun f g ↦ (h₀ m h f).trans (h₀ m h g).symm⟩

end FiniteFlag.IsLabeling

namespace hasFiniteFlag

variable (hX : E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure X)

include hX

/-- Compute the Hom length from the chosen multiplicity of the only contributing label. -/
theorem length_hom_eq_multiplicities_mul (h₀ : ∀ j, j ≠ i → ∀ f : Θ j ⟶ Y, f = 0)
    (h₁ : ∀ j, ∀ x : Ext.{t} (Θ j) Y 1, x = 0) :
    Module.length R (X ⟶ Y) = hX.multiplicities i * Module.length R (Θ i ⟶ Y) := by
  classical
  obtain ⟨_, _, l, hl, hm⟩ := hX.exists_labeling_multiplicities
  rw [hl.length_hom_eq_card_mul R (fun m ↦ h₀ (l m)) (fun m ↦ h₁ (l m)), hm,
    Finsupp.sum_single_one_apply, Nat.cast_id]

/-- Every labeled flag computes the chosen multiplicity of `i` if its diagonal
Hom module has finite positive length, all off-diagonal Hom modules vanish, and first
extensions from the factors to the test object vanish. The two flags may use different
exact structures. -/
theorem multiplicities_apply_eq_card_of_length_hom [DecidableEq ι]
    (h₀ : ∀ j, j ≠ i → ∀ f : Θ j ⟶ Y, f = 0)
    (h₁ : ∀ j, ∀ x : Ext.{t} (Θ j) Y 1, x = 0)
    (hi : 0 < (Module.length R (Θ i ⟶ Y)).toNat)
    {E' : ExactStructure C} {F : FiniteFlag E' P X n} {l : Fin n → ι} (hl : F.IsLabeling Θ l) :
    hX.multiplicities i = (Finset.univ.filter fun m ↦ l m = i).card := by
  apply Nat.eq_of_mul_eq_mul_right hi
  have he := (hX.length_hom_eq_multiplicities_mul R h₀ h₁).symm.trans
    (hl.length_hom_eq_card_mul R (fun m ↦ h₀ (l m)) (fun m ↦ h₁ (l m)))
  simpa using congrArg ENat.toNat he

end hasFiniteFlag

end Length

section Finrank

variable {C : Type*} [Category* C] [Abelian C] [HasExt.{t} C]
  (k : Type*) [DivisionRing k] [Linear k C] {E : ExactStructure C} {P : ObjectProperty C}
  {X Y : C} {n : ℕ} {ι : Type*} {Θ : ι → C} {i : ι}

namespace FiniteFlag.IsLabeling

variable {F : FiniteFlag E P X n} {l : Fin n → ι}

/-- **Multiplicities as dimensions of Hom spaces**: if `Ext¹(Θ j, Y) = 0` for every label `j`
of a step of a labeled flag of `X`, and `Hom(Θ j, Y) = 0` for every such `j ≠ i`, then
`dim Hom(X, Y)` is the number of steps with label `i`, times `dim Hom(Θ i, Y)`. -/
theorem finrank_hom_eq_card_mul [DecidableEq ι] (hl : F.IsLabeling Θ l)
    (h₀ : ∀ m, l m ≠ i → ∀ f : Θ (l m) ⟶ Y, f = 0) (h₁ : ∀ m, ∀ x : Ext.{t} (Θ (l m)) Y 1, x = 0) :
    Module.finrank k (X ⟶ Y) =
      (Finset.univ.filter fun m => l m = i).card * Module.finrank k (Θ i ⟶ Y) := by
  simpa only [ENat.toNat_mul, ENat.toNat_natCast, Module.toNat_length_eq_finrank] using
    congrArg ENat.toNat (hl.length_hom_eq_card_mul k h₀ h₁)

end FiniteFlag.IsLabeling

namespace hasFiniteFlag

variable (hX : E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure X)

include hX

/-- **Multiplicities as dimensions of Hom spaces**, for the chosen multiplicities: if
`Ext¹(Θ j, Y) = 0` for every `j` and `Hom(Θ j, Y) = 0` for `j ≠ i`, then `dim Hom(X, Y)` is the
multiplicity of `i` times `dim Hom(Θ i, Y)`. -/
theorem finrank_hom_eq_multiplicities_mul (h₀ : ∀ j, j ≠ i → ∀ f : Θ j ⟶ Y, f = 0)
    (h₁ : ∀ j, ∀ x : Ext.{t} (Θ j) Y 1, x = 0) :
    Module.finrank k (X ⟶ Y) = hX.multiplicities i * Module.finrank k (Θ i ⟶ Y) := by
  simpa only [ENat.toNat_mul, ENat.toNat_natCast, Module.toNat_length_eq_finrank] using
    congrArg ENat.toNat (hX.length_hom_eq_multiplicities_mul k h₀ h₁)

/-- If `Ext¹(Θ j, Y) = 0` for every `j`, `Hom(Θ j, Y) = 0` for `j ≠ i`, and `Hom(Θ i, Y)` is nonzero
and finite-dimensional, then every labeled flag of `X` has `hX.multiplicities i` steps with label
`i`. -/
theorem multiplicities_apply_eq_card_of_finrank_hom [DecidableEq ι]
    (h₀ : ∀ j, j ≠ i → ∀ f : Θ j ⟶ Y, f = 0) (h₁ : ∀ j, ∀ x : Ext.{t} (Θ j) Y 1, x = 0)
    (hi : Module.finrank k (Θ i ⟶ Y) ≠ 0)
    {E' : ExactStructure C} {F : FiniteFlag E' P X n} {l : Fin n → ι}
    (hl : F.IsLabeling Θ l) :
    hX.multiplicities i = (Finset.univ.filter fun m => l m = i).card :=
  hX.multiplicities_apply_eq_card_of_length_hom k h₀ h₁
    (by rw [Module.toNat_length_eq_finrank]; exact Nat.pos_of_ne_zero hi) hl

end hasFiniteFlag

end Finrank

end TauCeti.ExactStructure
