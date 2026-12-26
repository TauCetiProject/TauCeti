/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import TauCeti.Algebra.Module.CharacterModule
import TauCeti.Algebra.BigOperators.Pi
import TauCeti.Algebra.Module.CharacterModule.Torsion
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.Algebra.Module.Torsion.EulerQuotient
import TauCeti.GroupTheory.Divisible.Extension
import TauCeti.LinearAlgebra.Pi

/-!
# Torsion counting bounds for reductions of character-valued relations

This file establishes an abstract Pontryagin-duality cardinality bound for reductions modulo `r` of
submodules of character-valued functions `G → CharacterModule M`:

* `Submodule.natCard_torsionBy_pow_le_mul`: if every tuple `ν : ι → CharacterModule M` orthogonal
  to the image of `values : C →ₗ[R] (ι → M)` is realized as `i ↦ y (φ i)` for some `y ∈ Rel`,
  then `Nat.card (torsionBy R M r) ^ Fintype.card ι` is bounded by the product of the cardinality
  of the reduction of `Rel` modulo `r` and `Nat.card (torsionBy R C r)`. The type `C` and the
  reduction of `Rel` are assumed finite; `M` need not be.

## Provenance

Adapted from `New.RelationSetting.pow_le_card_reductions_mul` in
`grh/src/Lib/ClassField/GreenbergWiles/RelationsModL.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from Galois cocycle relations and
natural-number torsion `ℓ : ℕ` to modules `M` and `C` over a commutative ring `R`, where `C` has
finitely many elements, and an arbitrary scalar `r : R`.
-/

public section

open Submodule
open scoped Pointwise

namespace CharacterModule

/-- Any character on `X ⧸ f.ker`, where `f : X →+ (ι → M) ⧸ values.range` is the composition of
inclusion and quotient, lifts to a tuple `ν : ι → CharacterModule M` that vanishes on `values` and
whose sum agrees with `χ` on `X`. -/
private theorem exists_tuple_sum_eq {M C ι : Type*} [AddCommGroup M] [AddCommGroup C] [Fintype ι]
    {X : AddSubgroup (ι → M)} {values : C →+ (ι → M)}
    (χ : CharacterModule (X ⧸ ((QuotientAddGroup.mk' values.range).comp X.subtype).ker)) :
    ∃ ν : ι → CharacterModule M, (∀ c : C, ∑ i : ι, ν i (values c i) = 0) ∧
      ∀ x : X, ∑ i : ι, ν i (x.val i) = χ (QuotientAddGroup.mk x) := by
  classical
  let f : X →+ (ι → M) ⧸ values.range := (QuotientAddGroup.mk' values.range).comp X.subtype
  let χ' : CharacterModule X :=
    AddMonoidHom.comp (χ : X ⧸ f.ker →+ AddCircle (1 : ℚ)) (QuotientAddGroup.mk' f.ker)
  obtain ⟨η, hη⟩ := (f.exists_comp_eq_iff_ker_le_ker_of_isDivisibleBy χ').2 fun x hx ↦
    (congrArg χ ((QuotientAddGroup.eq_zero_iff x).mpr hx)).trans (map_zero χ)
  let e := Pi.addMonoidHomAddEquiv (fun _ : ι ↦ M) (AddCircle (1 : ℚ))
  let η' : (ι → M) →+ AddCircle (1 : ℚ) := η.comp (QuotientAddGroup.mk' values.range)
  let ν : ι → CharacterModule M := e η'
  have hν_sum (x : ι → M) : ∑ i : ι, ν i (x i) = η (QuotientAddGroup.mk x) :=
    (Pi.addMonoidHomAddEquiv_symm_apply (e η') x).symm.trans
      (DFunLike.congr_fun (e.symm_apply_apply η') x)
  refine ⟨ν, fun c ↦ ?_, fun x ↦ (hν_sum x.val).trans (DFunLike.congr_fun hη x)⟩
  have hq : (QuotientAddGroup.mk (values c) : (ι → M) ⧸ values.range) = 0 :=
    (QuotientAddGroup.eq_zero_iff (values c)).mpr ⟨c, rfl⟩
  rw [hν_sum, hq, map_zero]

end CharacterModule

namespace Submodule

/-- Pontryagin-duality counting bound for reductions of character-valued relations: if every tuple
`ν : ι → CharacterModule M` orthogonal to the image of `values : C →ₗ[R] (ι → M)` is realized at
`φ : ι → G` by some `y ∈ Rel`, then `Nat.card (torsionBy R M r) ^ Fintype.card ι` is at most the
product of the cardinality of the reduction of `Rel` modulo `r` and
`Nat.card (torsionBy R C r)`. -/
theorem natCard_torsionBy_pow_le_mul {R M C ι G : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup C] [Module R C] [Finite C]
    [Fintype ι] (Rel : Submodule R (G → CharacterModule M)) (r : R)
    (values : C →ₗ[R] (ι → M)) (φ : ι → G)
    [Finite (Rel.map ((r • (⊤ : Submodule R (CharacterModule M))).mkQ.compLeft G))]
    (h_forms : ∀ ν : ι → CharacterModule M, (∀ c : C, ∑ i : ι, ν i (values c i) = 0) →
      ∃ y ∈ Rel, ∀ i : ι, y (φ i) = ν i) :
    Nat.card (torsionBy R M r) ^ Fintype.card ι ≤
      Nat.card (Rel.map ((r • (⊤ : Submodule R (CharacterModule M))).mkQ.compLeft G)) *
        Nat.card (torsionBy R C r) := by
  classical
  let X : Submodule R (ι → M) := torsionBy R (ι → M) r
  let f : X →+ (ι → M) ⧸ values.toAddMonoidHom.range :=
    (QuotientAddGroup.mk' values.toAddMonoidHom.range).comp X.toAddSubgroup.subtype
  have h_rel (χ : CharacterModule (X ⧸ f.ker)) :
      ∃ y ∈ Rel, ∀ x : X, ∑ i : ι, y (φ i) (x.val i) = χ (QuotientAddGroup.mk x) := by
    obtain ⟨ν, hν_kills, hν_sum⟩ := χ.exists_tuple_sum_eq
    obtain ⟨y, hy, hy_val⟩ := h_forms ν hν_kills
    exact ⟨y, hy, fun x ↦ by simp only [hy_val]; exact hν_sum x⟩
  choose y hy hy_sum using h_rel
  have h_chars :
      Nat.card (CharacterModule (X ⧸ f.ker)) ≤
        Nat.card (Rel.map ((r • (⊤ : Submodule R (CharacterModule M))).mkQ.compLeft G)) := by
    refine Nat.card_le_card_of_injective
      (fun χ ↦ ⟨_, Submodule.mem_map_of_mem (hy χ)⟩) fun χ χ' h ↦ ?_
    ext q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    have h_sum : ∑ i : ι, y χ (φ i) (x.val i) = ∑ i : ι, y χ' (φ i) (x.val i) :=
      Finset.sum_congr rfl fun i _ ↦ CharacterModule.apply_eq_of_mk_eq (y χ (φ i)) (y χ' (φ i))
        (congrFun (Subtype.ext_iff.mp h) (φ i))
        (congrFun ((mem_torsionBy_iff r x.val).mp x.property) i)
    exact (hy_sum χ x).symm.trans (h_sum.trans (hy_sum χ' x))
  let S : Submodule R (ι → M) := LinearMap.range values
  have : Finite S := .of_surjective _ values.surjective_rangeRestrict
  have h_ker : Nat.card f.ker ≤ Nat.card (torsionBy R S r) := by
    have h_eq : (f.ker : Set X) = Set.range (TauCeti.torsionByMap r S.subtype) := by
      ext x
      rw [← TauCeti.exact_torsionByMap (r := r) (LinearMap.exact_subtype_mkQ S)
        S.injective_subtype x, Subtype.ext_iff, TauCeti.coe_torsionByMap_apply]
      exact (QuotientAddGroup.eq_zero_iff x.val).trans (Submodule.Quotient.mk_eq_zero S).symm
    exact (congrArg (fun s : Set X ↦ Nat.card s) h_eq).trans_le (Finite.card_range_le _)
  calc Nat.card (torsionBy R M r) ^ Fintype.card ι
    _ = Nat.card (torsionBy R (ι → M) r) := by
      rw [torsionBy_pi, Nat.card_congr (piEquiv _).toEquiv, Nat.card_fun,
        Nat.card_eq_fintype_card (α := ι)]
    _ = Nat.card (CharacterModule (X ⧸ f.ker)) * Nat.card f.ker := by
      rw [TauCeti.natCard_characterModule, ← f.ker.card_eq_card_quotient_mul_card_addSubgroup]
    _ ≤ _ := Nat.mul_le_mul h_chars (h_ker.trans
      (values.rangeRestrict.natCard_torsionBy_le_of_surjective r
        values.surjective_rangeRestrict))

end Submodule
