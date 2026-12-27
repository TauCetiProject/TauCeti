/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Basis.Flag
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.Algebra.BigOperators.Finset.PartialSum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Int.LeastGreatest
import TauCeti.Algebra.Module.Filtration.Finrank
import TauCeti.Algebra.BigOperators.Finset.LayerCake
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Algebra.Module.Submodule.FilteredIntersection
import TauCeti.Combinatorics.Hall.Threshold
import TauCeti.Data.Fin.PrefixCount
import TauCeti.Data.Fintype.Fin
import TauCeti.LinearAlgebra.Basis.Flag
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.LinearAlgebra.Quotient.Subquotient
import TauCeti.Order.Monotone.FiberCard

/-!
# The Hodge number and the type of a filtration

Let `V` be a finite-dimensional vector space with a decreasing filtration `Fil` indexed by `ℤ`. Its
*Hodge number* is `t_H(V) = ∑ᵢ i dim (Filⁱ / Filⁱ⁺¹)`. The filtration has *type* `w`, for a finite
family `w` of integers with `dim V` members, if `dim Filⁱ` is the number of members of `w` that are
at least `i`; equivalently, `w` lists the jumps of `Fil`, each `i` occurring `dim (Filⁱ / Filⁱ⁺¹)`
times. Then `t_H(V) = ∑ⱼ wⱼ`.

The main result bounds the Hodge number of the filtration induced on a subspace `U` of dimension
`r`. If the type is listed in decreasing order, `w₀ ≥ ⋯ ≥ wₙ₋₁`, then `t_H(U)` is at least the sum
`wₙ₋ᵣ + ⋯ + wₙ₋₁` of the `r` smallest jumps. Equality holds if `U` is in general position to the
filtration, that is, if some complement of `U` is comparable with every `Filⁱ`.

## Main definitions

* `TauCeti.hodgeNumber Fil`: the Hodge number of a filtration.
* `TauCeti.HasFiltrationType Fil w`: the filtration `Fil` is of type `w`.

## Main results

* `TauCeti.hodgeNumber_eq_mul_finrank_add_sum`: if `Filᵃ = V` and `Filᵇ = 0`, then
  `t_H(V) = a dim V + ∑_{a < i ≤ b} dim Filⁱ`.
* `TauCeti.exists_antitone_hasFiltrationType_iff`: a filtration has a type exactly when it is
  decreasing, exhaustive and separated.
* `TauCeti.HasFiltrationType.hodgeNumber_eq`: the Hodge number of a filtration of type `w` is the
  sum of `w`.
* `TauCeti.HasFiltrationType.finrank_gradedPiece`: the multiplicity of `i` in the type is the
  dimension of `Filⁱ / Filⁱ⁺¹`.
* `TauCeti.HasFiltrationType.eq_of_antitone`: the type listed in decreasing order is unique.
* `Module.Basis.hasFiltrationType_flag`: the members of the flag of a basis can be indexed so as to
  form a filtration of any given type.
* `TauCeti.hodgeNumber_comap_linearEquiv`, `TauCeti.HasFiltrationType.comap_linearEquiv`: the
  Hodge number and the type are invariant under linear equivalences.
* `TauCeti.HasFiltrationType.sum_sub_prefixSum_le_hodgeNumber_comap`,
  `TauCeti.HasFiltrationType.hodgeNumber_comap_eq`: the lower bound for the Hodge number of the
  induced filtration on a subspace, and its value in general position.
* `TauCeti.hodgeNumber_le_sum`, `TauCeti.sum_le_hodgeNumber`: comparison of the Hodge number with a
  sum of integers through the dimensions of the members.
* `Module.Basis.sum_le_hodgeNumber`, `TauCeti.hodgeNumber_le_sum_of_injective`: the bounds given by
  a basis whose vectors lie in prescribed members, and by coordinates vanishing on them.

## References

* J.-M. Fontaine and M. Rapoport, *Existence de filtrations admissibles sur des isocristaux*,
  Bull. Soc. Math. France 133 (2005), 73–86.
-/

public section

open Finset Module

namespace TauCeti

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- The **Hodge number** `t_H = ∑ᵢ i dim (Filⁱ / Filⁱ⁺¹)` of a decreasing filtration. The sum is
finite if `V` is finite-dimensional and the filtration is exhaustive and separated. -/
noncomputable def hodgeNumber (Fil : ℤ → Submodule K V) : ℤ :=
  ∑ᶠ i : ℤ, i * finrank K (Fil i ⧸ (Fil (i + 1)).comap (Fil i).subtype)

/-- The defining formula of the Hodge number. -/
theorem hodgeNumber_def (Fil : ℤ → Submodule K V) :
    hodgeNumber Fil = ∑ᶠ i : ℤ, i * finrank K (Fil i ⧸ (Fil (i + 1)).comap (Fil i).subtype) := by
  rw [hodgeNumber]

/-- The Hodge number is invariant under linear equivalences. -/
@[simp]
theorem hodgeNumber_comap_linearEquiv {V' : Type*} [AddCommGroup V'] [Module K V']
    (g : V' ≃ₗ[K] V) (Fil : ℤ → Submodule K V) :
    hodgeNumber (fun i ↦ (Fil i).comap g.toLinearMap) = hodgeNumber Fil := by
  rw [hodgeNumber_def, hodgeNumber_def]
  refine finsum_congr fun i ↦ ?_
  rw [(Submodule.Subquotient.congr g
    (Submodule.map_comap_eq_of_surjective g.surjective (Fil i))
    (Submodule.map_comap_eq_of_surjective g.surjective (Fil (i + 1)))).finrank_eq]

section

variable [FiniteDimensional K V] {Fil : ℤ → Submodule K V}

/-- **The Hodge number from the dimensions of the members.** If `Filᵃ = V` and `Filᵇ = 0`, then
`t_H = a dim V + ∑_{a < i ≤ b} dim Filⁱ`. -/
theorem hodgeNumber_eq_mul_finrank_add_sum (hFil : Antitone Fil) {a b : ℤ} (ha : Fil a = ⊤)
    (hb : Fil b = ⊥) :
    hodgeNumber Fil = a * finrank K V + ∑ i ∈ Ioc a b, (finrank K (Fil i) : ℤ) := by
  have hgr (i : ℤ) : (finrank K (Fil i ⧸ (Fil (i + 1)).comap (Fil i).subtype) : ℤ) =
      finrank K (Fil i) - finrank K (Fil (i + 1)) := by
    rw [← finrank_gradedPiece_add_finrank hFil i]
    simp
  simp_rw [hodgeNumber_def, hgr]
  rcases le_total b a with hba | hab
  · have htop : (⊤ : Submodule K V) = ⊥ := le_bot_iff.1 (ha ▸ hb ▸ hFil hba)
    have hzero (U : Submodule K V) : finrank K U = 0 := by
      rw [le_bot_iff.1 (le_top.trans htop.le : U ≤ ⊥), finrank_bot]
    have hV : finrank K V = 0 := (finrank_top K V).symm.trans (hzero ⊤)
    simp [hzero, hV]
  rw [finsum_eq_sum_of_support_subset (s := Ico a b)]
  · have key := sum_Ico_zsmul_sub_add_one (fun i ↦ (finrank K (Fil i) : ℤ)) hab
    simp only [smul_eq_mul] at key
    rw [key, ha, hb, finrank_top, finrank_bot]
    simp
  · intro i hi
    simp only [Function.mem_support] at hi
    rw [coe_Ico, Set.mem_Ico]
    refine ⟨not_lt.1 fun h ↦ hi ?_, not_le.1 fun h ↦ hi ?_⟩
    · rw [top_le_iff.1 (ha.ge.trans (hFil h.le)),
        top_le_iff.1 (ha.ge.trans (hFil (Int.add_one_le_of_lt h))), sub_self, mul_zero]
    · rw [le_bot_iff.1 ((hFil h).trans hb.le),
        le_bot_iff.1 ((hFil (h.trans (Int.le_add_one le_rfl))).trans hb.le), sub_self, mul_zero]

end

/-- The decreasing filtration `Fil` is of **type** `w`, for a family `w` of integers indexed by a
finite type with `dim V` elements: the dimension of `Filⁱ` is the number of members of `w` that are
at least `i`. So `w` lists the jumps of the filtration with their multiplicities, in any order. -/
structure HasFiltrationType {ι : Type*} [Fintype ι] (Fil : ℤ → Submodule K V) (w : ι → ℤ) :
    Prop where
  /-- The filtration is decreasing. -/
  antitone : Antitone Fil
  /-- The type has `dim V` members. -/
  finrank_eq_card : finrank K V = Fintype.card ι
  /-- `Filⁱ` has as many dimensions as there are members of the type that are at least `i`. -/
  finrank_eq (i : ℤ) : finrank K (Fil i) = #{j | i ≤ w j}

/-- Any prescribed type is realised by members of the flag of a basis. -/
theorem _root_.Module.Basis.hasFiltrationType_flag {n : ℕ} (b : Basis (Fin n) K V)
    (w : Fin n → ℤ) :
    HasFiltrationType (fun i : ℤ ↦ b.flag ⟨#{j | i ≤ w j},
      Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin n))⟩) w where
  antitone i i' h := b.flag_mono <| Fin.mk_le_mk.2 <|
    card_le_card fun j ↦ by simpa using h.trans
  finrank_eq_card := finrank_eq_card_basis b
  finrank_eq i := by simp [b.finrank_flag]

namespace HasFiltrationType

/-- The type of a filtration is invariant under linear equivalences. -/
theorem comap_linearEquiv {ι : Type*} [Fintype ι] {w : ι → ℤ} {Fil : ℤ → Submodule K V}
    (h : HasFiltrationType Fil w) {V' : Type*} [AddCommGroup V'] [Module K V']
    (g : V' ≃ₗ[K] V) : HasFiltrationType (fun i ↦ (Fil i).comap g.toLinearMap) w where
  antitone _ _ hij := Submodule.comap_mono (h.antitone hij)
  finrank_eq_card := g.finrank_eq.trans h.finrank_eq_card
  finrank_eq i := (g.ofSubmodule' (Fil i)).finrank_eq.trans (h.finrank_eq i)

/-- The members of the type of a filtration may be listed in any order. -/
theorem comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] {w : ι → ℤ} {Fil : ℤ → Submodule K V}
    (h : HasFiltrationType Fil w) (ε : κ ≃ ι) : HasFiltrationType Fil (w ∘ ε) where
  antitone := h.antitone
  finrank_eq_card := h.finrank_eq_card.trans (Fintype.card_congr ε).symm
  finrank_eq i := (h.finrank_eq i).trans
    (card_equiv ε fun j ↦ by simp only [mem_filter_univ, Function.comp_apply]).symm

variable [FiniteDimensional K V] {Fil : ℤ → Submodule K V}

section

variable {ι : Type*} [Fintype ι] {w : ι → ℤ}

/-- A filtration is everything up to the smallest member of its type. -/
theorem eq_top (h : HasFiltrationType Fil w) {a : ℤ} (ha : ∀ j, a ≤ w j) : Fil a = ⊤ :=
  Submodule.eq_top_of_finrank_eq <| by
    rw [h.finrank_eq, h.finrank_eq_card, filter_true_of_mem fun j _ ↦ ha j, card_univ]

/-- A filtration vanishes beyond the largest member of its type. -/
theorem eq_bot (h : HasFiltrationType Fil w) {b : ℤ} (hb : ∀ j, w j < b) : Fil b = ⊥ :=
  Submodule.finrank_eq_zero.1 <| by
    rw [h.finrank_eq, filter_false_of_mem fun j _ ↦ (hb j).not_ge, card_empty]

/-- A filtration with a type is exhaustive. -/
theorem iSup_eq_top (h : HasFiltrationType Fil w) : ⨆ i, Fil i = ⊤ := by
  obtain ⟨a, ha⟩ := (Set.finite_range w).bddBelow
  exact top_le_iff.1 ((h.eq_top fun j ↦ ha ⟨j, rfl⟩).ge.trans (le_iSup Fil a))

/-- A filtration with a type is separated. -/
theorem iInf_eq_bot (h : HasFiltrationType Fil w) : ⨅ i, Fil i = ⊥ := by
  obtain ⟨b, hb⟩ := (Set.finite_range w).bddAbove
  exact le_bot_iff.1 ((iInf_le Fil (b + 1)).trans
    (h.eq_bot fun j ↦ Int.lt_add_one_of_le (hb ⟨j, rfl⟩)).le)

/-- The multiplicity of `i` in the type of a filtration is the dimension of `Filⁱ / Filⁱ⁺¹`. -/
theorem finrank_gradedPiece (h : HasFiltrationType Fil w) (i : ℤ) :
    finrank K (Fil i ⧸ (Fil (i + 1)).comap (Fil i).subtype) = #{j | w j = i} := by
  have h₁ := finrank_gradedPiece_add_finrank h.antitone i
  have h₂ := card_filter_add_card_filter_not (s := {j | i ≤ w j}) (fun j ↦ w j = i)
  rw [filter_filter, filter_filter, filter_congr fun j _ ↦ (show i ≤ w j ∧ w j = i ↔ w j = i by
    omega), filter_congr fun j _ ↦ (show i ≤ w j ∧ ¬w j = i ↔ i + 1 ≤ w j by omega)] at h₂
  rw [h.finrank_eq, h.finrank_eq] at h₁
  omega

omit [FiniteDimensional K V] in
/-- **Uniqueness of the type.** Two types of a filtration that are listed in decreasing order are
equal. -/
theorem eq_of_antitone [LinearOrder ι] {w' : ι → ℤ} (h : HasFiltrationType Fil w)
    (h' : HasFiltrationType Fil w') (hw : Antitone w) (hw' : Antitone w') : w = w' := by
  cases isEmpty_or_nonempty ι
  · exact Subsingleton.elim _ _
  have : FiniteDimensional K V := .of_finrank_pos (h.finrank_eq_card ▸ Fintype.card_pos)
  exact hw.eq_of_card_filter_eq hw' fun i ↦ by
    rw [← h.finrank_gradedPiece, ← h'.finrank_gradedPiece]

/-- The Hodge number of a filtration of type `w` is the sum of `w`. -/
theorem hodgeNumber_eq (h : HasFiltrationType Fil w) : hodgeNumber Fil = ∑ j, w j := by
  obtain ⟨a, ha⟩ := (Set.finite_range w).bddBelow
  obtain ⟨b, hb⟩ := (Set.finite_range w).bddAbove
  replace ha (j) : a ≤ w j := ha ⟨j, rfl⟩
  replace hb (j) : w j ≤ b := hb ⟨j, rfl⟩
  rw [hodgeNumber_eq_mul_finrank_add_sum h.antitone (h.eq_top ha)
    (h.eq_bot fun j ↦ Int.lt_add_one_of_le (hb j))]
  simp_rw [h.finrank_eq]
  rw [sum_Ioc_card_filter_le univ (fun j _ ↦ ha j) fun j _ ↦ (hb j).trans (by omega),
    sum_sub_distrib, h.finrank_eq_card]
  simp [mul_comm]

end

section Comap

variable {U : Type*} [AddCommGroup U] [Module K U] {n : ℕ} {w : Fin n → ℤ} {f : U →ₗ[K] V}

/-- The Hodge number of an induced filtration minus the sum of the smallest jumps, as a sum of
dimensions. -/
private theorem exists_hodgeNumber_comap_sub_eq (h : HasFiltrationType Fil w) (hw : Antitone w)
    (hf : Function.Injective f) :
    ∃ s : Finset ℤ, hodgeNumber (fun i ↦ (Fil i).comap f) -
        (∑ j, w j - prefixSum (n - finrank K U) w) =
      ∑ i ∈ s, ((finrank K ((Fil i).comap f) : ℤ) -
        (finrank K (Fil i) - (n - finrank K U) : ℕ)) := by
  have := Module.Finite.of_injective f hf
  have hU : finrank K U ≤ n := by
    simpa [h.finrank_eq_card] using LinearMap.finrank_le_finrank_of_injective hf
  obtain ⟨a, ha⟩ := (Set.finite_range w).bddBelow
  obtain ⟨b, hb⟩ := (Set.finite_range w).bddAbove
  replace ha (j) : a ≤ w j := ha ⟨j, rfl⟩
  replace hb (j) : w j ≤ b := hb ⟨j, rfl⟩
  refine ⟨Ioc a (b + 1), ?_⟩
  -- The sum of the smallest jumps, by layer-cake counting.
  let S : Finset (Fin n) := {j | n - finrank K U ≤ j.val}
  have hS : #S = finrank K U := by rw [Fin.card_filter_le_val, Nat.sub_sub_self hU]
  have hsum : ∑ j, w j - prefixSum (n - finrank K U) w = ∑ j ∈ S, w j :=
    (prefixSum_comp_rev_eq_sum_sub _ w).symm.trans (prefixSum_comp_rev hU w)
  have hcake := sum_Ioc_card_filter_le S (w := w) (a := a) (b := b + 1) (fun j _ ↦ ha j)
    fun j _ ↦ (hb j).trans (by omega)
  have hcard (i : ℤ) : #{j ∈ S | i ≤ w j} = finrank K (Fil i) - (n - finrank K U) := by
    rw [h.finrank_eq, ← Fin.card_filter_le_val_and_eq_sub fun j j' hj hi ↦ hi.trans (hw hj),
      filter_filter]
  simp_rw [hcard, sum_sub_distrib, sum_const, hS, nsmul_eq_mul] at hcake
  rw [hodgeNumber_eq_mul_finrank_add_sum (fun i j hij ↦ Submodule.comap_mono (h.antitone hij))
      (a := a) (b := b + 1) (by rw [h.eq_top ha, Submodule.comap_top])
      (by rw [h.eq_bot fun j ↦ Int.lt_add_one_of_le (hb j), Submodule.comap_bot,
        LinearMap.ker_eq_bot.2 hf]), hsum, sum_sub_distrib, hcake]
  ring

/-- **Lower bound for the Hodge number of a subspace.** Let `V` have a filtration of type
`w₀ ≥ ⋯ ≥ wₙ₋₁` and let `U` be a subspace of dimension `r`. The Hodge number of the filtration
induced on `U` is at least the sum `wₙ₋ᵣ + ⋯ + wₙ₋₁` of the `r` smallest jumps. -/
theorem sum_sub_prefixSum_le_hodgeNumber_comap (h : HasFiltrationType Fil w) (hw : Antitone w)
    (hf : Function.Injective f) :
    ∑ j, w j - prefixSum (n - finrank K U) w ≤ hodgeNumber fun i ↦ (Fil i).comap f := by
  have := Module.Finite.of_injective f hf
  obtain ⟨s, hs⟩ := h.exists_hodgeNumber_comap_sub_eq hw hf
  rw [← sub_nonneg, hs]
  refine sum_nonneg fun i _ ↦ sub_nonneg.2 (Nat.cast_le.2 ?_)
  have := Submodule.finrank_add_finrank_le_finrank_comap_add_finrank f (Fil i)
  rw [h.finrank_eq_card, Fintype.card_fin] at this
  omega

/-- **The Hodge number of a subspace in general position.** Let `V` have a filtration of type
`w₀ ≥ ⋯ ≥ wₙ₋₁` and let `U` be a subspace of dimension `r` with a complement `F` that is comparable
with every member of the filtration. Then the Hodge number of the filtration induced on `U` is the
sum `wₙ₋ᵣ + ⋯ + wₙ₋₁` of the `r` smallest jumps. -/
theorem hodgeNumber_comap_eq (h : HasFiltrationType Fil w) (hw : Antitone w)
    (hf : Function.Injective f) {F : Submodule K V} (hF : IsCompl F (LinearMap.range f))
    (hcomp : ∀ i, Fil i ≤ F ∨ F ≤ Fil i) :
    hodgeNumber (fun i ↦ (Fil i).comap f) = ∑ j, w j - prefixSum (n - finrank K U) w := by
  obtain ⟨s, hs⟩ := h.exists_hodgeNumber_comap_sub_eq hw hf
  rw [← sub_eq_zero, hs]
  refine sum_eq_zero fun i _ ↦ sub_eq_zero.2 (Nat.cast_inj.2 ?_)
  have hr : finrank K (LinearMap.range f) = finrank K U := LinearMap.finrank_range_of_inj hf
  have hFr := Submodule.finrank_add_eq_of_isCompl hF
  rw [h.finrank_eq_card, Fintype.card_fin, hr] at hFr
  have hinf : finrank K ((Fil i).comap f) =
      finrank K (Fil i ⊓ LinearMap.range f : Submodule K V) := by
    have := Module.Finite.of_injective f hf
    rw [LinearMap.finrank_comap, LinearMap.ker_eq_bot.2 hf, finrank_bot, add_zero, inf_comm]
  rw [hinf]
  rcases hcomp i with hi | hi
  · rw [(hF.disjoint.mono_left hi).eq_bot, finrank_bot]
    have := Submodule.finrank_mono hi
    omega
  · have := Submodule.finrank_sup_add_finrank_inf_eq (Fil i) (LinearMap.range f)
    rw [eq_top_iff.2 (hF.sup_eq_top.ge.trans (sup_le_sup_right hi _)), finrank_top,
      h.finrank_eq_card, Fintype.card_fin, hr] at this
    omega

end Comap

end HasFiltrationType

/-- Reordering a family of integers does not change whether it is the type of a filtration. -/
theorem hasFiltrationType_comp_equiv_iff {ι κ : Type*} [Fintype ι] [Fintype κ] {w : ι → ℤ}
    {Fil : ℤ → Submodule K V} (ε : κ ≃ ι) :
    HasFiltrationType Fil (w ∘ ε) ↔ HasFiltrationType Fil w :=
  ⟨fun h ↦ by simpa [Function.comp_assoc] using h.comp_equiv ε.symm, fun h ↦ h.comp_equiv ε⟩

/-- **Existence of the type.** A filtration of a finite-dimensional space has a type, which can be
listed in decreasing order, exactly when it is decreasing, exhaustive and separated. -/
theorem exists_antitone_hasFiltrationType_iff [FiniteDimensional K V] {Fil : ℤ → Submodule K V} :
    (∃ w : Fin (finrank K V) → ℤ, Antitone w ∧ HasFiltrationType Fil w) ↔
      Antitone Fil ∧ ⨆ i, Fil i = ⊤ ∧ ⨅ i, Fil i = ⊥ := by
  refine ⟨fun ⟨w, _, h⟩ ↦ ⟨h.antitone, h.iSup_eq_top, h.iInf_eq_bot⟩, fun ⟨hFil, htop, hbot⟩ ↦ ?_⟩
  obtain ⟨a, ha⟩ := exists_eq_top_of_antitone_iSup_eq_top hFil htop
  obtain ⟨b, hb⟩ := Submodule.exists_forall_inf_eq_bot_of_antitone ⊤ Fil hFil hbot
  have hb₀ (i : ℤ) (hi : b ≤ i) : finrank K (Fil i) = 0 := by
    rw [← top_inf_eq (Fil i), hb i hi, finrank_bot]
  -- The `j`-th jump is the last index `i` with `j < dim Filⁱ`.
  have hw (j : Fin (finrank K V)) : ∃ m : ℤ, ∀ i, i ≤ m ↔ j.val < finrank K (Fil i) := by
    obtain ⟨m, hm, hmax⟩ := Int.exists_greatest_of_bdd (P := fun i ↦ j.val < finrank K (Fil i))
      ⟨b, fun i hi ↦ not_lt.1 fun hbi ↦ (hb₀ i hbi.le ▸ hi).not_ge j.val.zero_le⟩
      ⟨a, by rw [ha, finrank_top]; exact j.isLt⟩
    exact ⟨m, fun i ↦ ⟨fun h ↦ hm.trans_le (Submodule.finrank_mono (hFil h)), hmax i⟩⟩
  choose w hw using hw
  refine ⟨w, fun j j' hj ↦ (hw j _).2 ((Fin.le_def.1 hj).trans_lt ((hw j' _).1 le_rfl)), hFil,
    by simp, fun i ↦ ?_⟩
  simp_rw [hw]
  rw [Fin.card_filter_val_lt, min_eq_right (Fil i).finrank_le]

section Bounds

variable [FiniteDimensional K V] {Fil : ℤ → Submodule K V} {ι : Type*} [Fintype ι] {w : ι → ℤ}

/-- Let `w` be a family of `dim V` integers. If, for every `i`, the dimension of `Filⁱ` is at most
the number of members of `w` that are at least `i`, then the Hodge number is at most the sum
of `w`. -/
theorem hodgeNumber_le_sum (hFil : Antitone Fil) (htop : ⨆ i, Fil i = ⊤)
    (hcard : finrank K V = Fintype.card ι) (h : ∀ i, finrank K (Fil i) ≤ #{j | i ≤ w j}) :
    hodgeNumber Fil ≤ ∑ j, w j := by
  have hbot : ⨅ i, Fil i = ⊥ := by
    obtain ⟨b, hb⟩ := (Set.finite_range w).bddAbove
    refine le_bot_iff.1 ((iInf_le Fil (b + 1)).trans (Submodule.finrank_eq_zero.1 ?_).le)
    refine Nat.le_zero.1 ((h _).trans_eq (card_eq_zero.2 (filter_eq_empty_iff.2 fun j _ ↦ ?_)))
    exact (Int.lt_add_one_of_le (hb ⟨j, rfl⟩)).not_ge
  obtain ⟨w', -, hw'⟩ := exists_antitone_hasFiltrationType_iff.2 ⟨hFil, htop, hbot⟩
  obtain ⟨τ, hτ, hle⟩ := (Fintype.exists_injective_forall_le_iff_forall_card_le w' w).2
    fun i ↦ (hw'.finrank_eq i).ge.trans (h i)
  have hτ' : Function.Bijective τ :=
    (Fintype.bijective_iff_injective_and_card τ).2 ⟨hτ, by simp [hcard]⟩
  rw [hw'.hodgeNumber_eq, ← hτ'.sum_comp w]
  exact sum_le_sum fun j _ ↦ hle j

/-- Let `w` be a family of `dim V` integers. If, for every `i`, the dimension of `Filⁱ` is at least
the number of members of `w` that are at least `i`, then the Hodge number is at least the sum
of `w`. -/
theorem sum_le_hodgeNumber (hFil : Antitone Fil) (hbot : ⨅ i, Fil i = ⊥)
    (hcard : finrank K V = Fintype.card ι) (h : ∀ i, #{j | i ≤ w j} ≤ finrank K (Fil i)) :
    ∑ j, w j ≤ hodgeNumber Fil := by
  have htop : ⨆ i, Fil i = ⊤ := by
    obtain ⟨a, ha⟩ := (Set.finite_range w).bddBelow
    have hle : finrank K V ≤ finrank K (Fil a) := (h a).trans' <| by
      rw [hcard, filter_true_of_mem fun j _ ↦ ha ⟨j, rfl⟩, card_univ]
    exact top_le_iff.1 ((Submodule.eq_top_of_finrank_eq ((Fil a).finrank_le.antisymm hle)).ge.trans
      (le_iSup Fil a))
  obtain ⟨w', -, hw'⟩ := exists_antitone_hasFiltrationType_iff.2 ⟨hFil, htop, hbot⟩
  obtain ⟨τ, hτ, hle⟩ := (Fintype.exists_injective_forall_le_iff_forall_card_le w w').2
    fun i ↦ (h i).trans (hw'.finrank_eq i).le
  have hτ' : Function.Bijective τ :=
    (Fintype.bijective_iff_injective_and_card τ).2 ⟨hτ, by simp [hcard]⟩
  rw [hw'.hodgeNumber_eq, ← hτ'.sum_comp w']
  exact sum_le_sum fun j _ ↦ hle j

omit [FiniteDimensional K V] in
/-- If the vectors of a basis `b` lie in the members `Fil (w j)` of a decreasing separated
filtration, then the sum of the integers `w j` is at most the Hodge number. -/
theorem _root_.Module.Basis.sum_le_hodgeNumber (b : Basis ι K V) (hFil : Antitone Fil)
    (hbot : ⨅ i, Fil i = ⊥) (hb : ∀ j, b j ∈ Fil (w j)) : ∑ j, w j ≤ hodgeNumber Fil := by
  classical
  have := Module.Finite.of_basis b
  refine TauCeti.sum_le_hodgeNumber hFil hbot (finrank_eq_card_basis b) fun i ↦ ?_
  have hli : LinearIndependent K fun j : {j // i ≤ w j} ↦ (⟨b j, hFil j.property (hb j)⟩ : Fil i) :=
    .of_comp (Fil i).subtype (b.linearIndependent.comp _ Subtype.val_injective)
  simpa [Fintype.card_subtype] using hli.fintype_card_le_finrank

omit [FiniteDimensional K V] in
/-- If `dim V` coordinates on `V` are jointly injective and the coordinate `j` vanishes on `Filⁱ`
for all `i > w j`, then the Hodge number is at most the sum of the integers `w j`. -/
theorem hodgeNumber_le_sum_of_injective (hFil : Antitone Fil) (htop : ⨆ i, Fil i = ⊤)
    (hcard : finrank K V = Fintype.card ι) {f : V →ₗ[K] ι → K} (hf : Function.Injective f)
    (h : ∀ i, ∀ x ∈ Fil i, ∀ j, w j < i → f x j = 0) : hodgeNumber Fil ≤ ∑ j, w j := by
  classical
  have := Module.Finite.of_injective f hf
  refine hodgeNumber_le_sum hFil htop hcard fun i ↦ ?_
  -- The coordinates `j` with `i ≤ w j` are injective on `Fil i`.
  have hinj : Function.Injective
      ((LinearMap.funLeft K K (Subtype.val : {j // i ≤ w j} → ι)) ∘ₗ f ∘ₗ (Fil i).subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    refine fun x hx ↦ Subtype.ext (hf (funext fun j ↦ ?_))
    rcases lt_or_ge (w j) i with hj | hj
    · simpa using h i x x.property j hj
    · simpa using congrFun hx ⟨j, hj⟩
  simpa [Fintype.card_subtype] using LinearMap.finrank_le_finrank_of_injective hinj

end Bounds

end TauCeti
