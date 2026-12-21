/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.RingTheory.QuotSMulTop
public import TauCeti.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Injective
import Mathlib.GroupTheory.Index

/-!
# Torsion counting bounds for reductions of character-valued relations

This file establishes abstract cardinality bounds for `r`-torsion submodules and reductions modulo
`r` of submodules of character-valued functions `G → CharacterModule M`:

* `LinearMap.natCard_torsionBy_le_of_surjective`: a surjective `R`-linear map `p : Y →ₗ[R] B`
  from a finite `R`-module satisfies `Nat.card (torsionBy R B r) ≤ Nat.card (torsionBy R Y r)`.
* `CharacterModule.exists_extend`: any character `χ : CharacterModule A` vanishing on `f.ker`
  extends along `f : A →+ B` to a character `η : CharacterModule B`.
* `CharacterModule.apply_eq_of_mkQ_eq`: two characters `χ, χ' : CharacterModule M` with the same
  image in `QuotSMulTop r (CharacterModule M)` agree on every `a : M` killed by `r`.
* `CharacterModule.exists_tuple_sum_eq`: a character on `X ⧸ f.ker` lifts to a tuple
  `ν : ι → CharacterModule M` vanishing on `values` whose sum agrees with `χ` on `X`.
* `Submodule.pow_natCard_torsionBy_le_mul`: if every tuple `ν : ι → CharacterModule M` orthogonal
  to the image of `values : C →ₗ[R] (ι → M)` is realized as `i ↦ y (φ i)` for some `y ∈ Rel`,
  then `Nat.card (torsionBy R M r) ^ Fintype.card ι` is bounded by the product of the cardinality
  of the reduction of `Rel` modulo `r` and `Nat.card (torsionBy R C r)`.

## Provenance

Adapted from `New.card_torsionBy_le_of_surjective`, `New.RelationSetting.apply_eq_of_mkQ_eq`,
and `New.RelationSetting.pow_le_card_reductions_mul` in
`grh/src/Lib/ClassField/GreenbergWiles/RelationsModL.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from Galois cocycle relations and
natural-number torsion `ℓ : ℕ` to arbitrary finite modules over a commutative semiring/ring `R`
and arbitrary scalar `r : R`.
-/

public section

open Submodule
open scoped Pointwise

namespace LinearMap

/-- A surjective `R`-linear map `p : Y →ₗ[R] B` from a finite `R`-module does not increase the
cardinality of `r`-torsion. -/
theorem natCard_torsionBy_le_of_surjective {R Y B : Type*} [CommSemiring R]
    [AddCommGroup Y] [AddCommGroup B] [Module R Y] [Module R B] [Finite Y]
    (p : Y →ₗ[R] B) (hp : Function.Surjective p) (r : R) :
    Nat.card (torsionBy R B r) ≤ Nat.card (torsionBy R Y r) := by
  have : Finite B := .of_surjective p hp
  let mulY : Y →+ Y := (r • (LinearMap.id : Y →ₗ[R] Y)).toAddMonoidHom
  let mulB : B →+ B := (r • (LinearMap.id : B →ₗ[R] B)).toAddMonoidHom
  have h_map : mulY.range.map p.toAddMonoidHom = mulB.range := by
    ext b
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨p y, by simp [mulY, mulB]⟩
    · rintro ⟨b', rfl⟩
      obtain ⟨y, rfl⟩ := hp b'
      exact ⟨mulY y, ⟨y, rfl⟩, by simp [mulY, mulB]⟩
  have h_eqY : Nat.card (torsionBy R Y r) = Nat.card mulY.ker :=
    Nat.card_congr (Equiv.subtypeEquivRight fun y ↦ by simp [mem_torsionBy_iff, mulY])
  have h_eqB : Nat.card (torsionBy R B r) = Nat.card mulB.ker :=
    Nat.card_congr (Equiv.subtypeEquivRight fun b ↦ by simp [mem_torsionBy_iff, mulB])
  have h_dvd : mulB.range.index ∣ mulY.range.index := by
    rw [← h_map]
    exact mulY.range.index_map_dvd hp
  rw [h_eqB, h_eqY]
  calc Nat.card mulB.ker
    _ = mulB.range.index := AddSubgroup.index_range.symm
    _ ≤ mulY.range.index :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite) h_dvd
    _ = Nat.card mulY.ker := AddSubgroup.index_range

end LinearMap

namespace CharacterModule

/-- Any character `χ : CharacterModule A` that vanishes on the kernel of `f : A →+ B` extends to a
character `η : CharacterModule B` with `η (f a) = χ a`. -/
theorem exists_extend {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (χ : CharacterModule A) (f : A →+ B) (hker : ∀ a : A, f a = 0 → χ a = 0) :
    ∃ η : CharacterModule B, ∀ a : A, η (f a) = χ a := by
  let g : f.range →+ AddCircle (1 : ℚ) :=
    f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective
      ⟨χ, fun a ha ↦ hker a (congrArg Subtype.val ha)⟩
  obtain ⟨η, hη⟩ :=
    (Module.Baer.of_isDivisibleBy (AddCircle (1 : ℚ))).extension_property_addMonoidHom
      f.range.subtype Subtype.val_injective g
  refine ⟨η, fun a ↦ ?_⟩
  have h1 : η (f a) = g (f.rangeRestrict a) := DFunLike.congr_fun hη (f.rangeRestrict a)
  exact h1.trans (f.rangeRestrict.liftOfRightInverse_comp_apply _ _ _ a)

/-- Two characters of `M` that have the same image in `QuotSMulTop r (CharacterModule M)` agree on
every element of `M` killed by `r`. -/
theorem apply_eq_of_mkQ_eq {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {r : R} (χ χ' : CharacterModule M)
    (h_mk : (Submodule.Quotient.mk χ : QuotSMulTop r (CharacterModule M)) =
      Submodule.Quotient.mk χ')
    {a : M} (ha : r • a = 0) : χ a = χ' a := by
  obtain ⟨η, -, hη⟩ :=
    (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 ((Submodule.Quotient.eq _).1 h_mk)
  have h_val : η (r • a) = χ a - χ' a := DFunLike.congr_fun hη a
  rwa [ha, map_zero, eq_comm, sub_eq_zero] at h_val

/-- Any character on `X ⧸ f.ker`, where `f : X →+ (ι → M) ⧸ values.range` is the composition of
inclusion and quotient, lifts to a tuple `ν : ι → CharacterModule M` that vanishes on `values` and
whose sum agrees with `χ` on `X`. -/
theorem exists_tuple_sum_eq {M C ι : Type*} [AddCommGroup M] [AddCommGroup C] [Fintype ι]
    {X : AddSubgroup (ι → M)} {values : C →+ (ι → M)}
    (χ : CharacterModule (X ⧸ ((QuotientAddGroup.mk' values.range).comp X.subtype).ker)) :
    ∃ ν : ι → CharacterModule M, (∀ c : C, ∑ i : ι, ν i (values c i) = 0) ∧
      ∀ x : X, ∑ i : ι, ν i (x.val i) = χ (QuotientAddGroup.mk x) := by
  classical
  let f : X →+ (ι → M) ⧸ values.range := (QuotientAddGroup.mk' values.range).comp X.subtype
  let χ' : CharacterModule X :=
    AddMonoidHom.comp (χ : X ⧸ f.ker →+ AddCircle (1 : ℚ)) (QuotientAddGroup.mk' f.ker)
  obtain ⟨η, hη⟩ := χ'.exists_extend f fun x hx ↦
    (congrArg χ ((QuotientAddGroup.eq_zero_iff x).2 hx)).trans (map_zero χ)
  let ν (i : ι) : CharacterModule M :=
    AddMonoidHom.comp (η : (ι → M) ⧸ values.range →+ AddCircle (1 : ℚ))
      ((QuotientAddGroup.mk' values.range).comp (AddMonoidHom.single (fun _ : ι ↦ M) i))
  have hν_sum (x : ι → M) : ∑ i : ι, ν i (x i) = η (QuotientAddGroup.mk x) := by
    conv_rhs => rw [← Finset.univ_sum_single x]
    rw [← QuotientAddGroup.mk'_apply, map_sum, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  refine ⟨ν, fun c ↦ ?_, fun x ↦ (hν_sum x.val).trans (hη x)⟩
  have hq : (QuotientAddGroup.mk (values c) : (ι → M) ⧸ values.range) = 0 :=
    (QuotientAddGroup.eq_zero_iff (values c)).2 ⟨c, rfl⟩
  rw [hν_sum, hq, map_zero]

end CharacterModule

namespace Submodule

/-- Pontryagin-duality counting bound for reductions of character-valued relations: if every tuple
`ν : ι → CharacterModule M` orthogonal to the image of `values : C →ₗ[R] (ι → M)` is realized at
`φ : ι → G` by some `y ∈ Rel`, then `Nat.card (torsionBy R M r) ^ Fintype.card ι` is at most the
product of the cardinality of the reduction of `Rel` modulo `r` and
`Nat.card (torsionBy R C r)`. -/
theorem pow_natCard_torsionBy_le_mul {R M C ι G : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Finite M] [AddCommGroup C] [Module R C] [Finite C]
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
      Finset.sum_congr rfl fun i _ ↦ CharacterModule.apply_eq_of_mkQ_eq (y χ (φ i)) (y χ' (φ i))
        (congrFun (Subtype.ext_iff.1 h) (φ i))
        (congrFun ((mem_torsionBy_iff r x.val).1 x.property) i)
    exact (hy_sum χ x).symm.trans (h_sum.trans (hy_sum χ' x))
  have h_ker : Nat.card f.ker ≤ Nat.card (torsionBy R (LinearMap.range values) r) :=
    Nat.card_le_card_of_injective
      (fun x ↦ ⟨⟨x.val.val, (QuotientAddGroup.eq_zero_iff _).1 x.property⟩,
        (mem_torsionBy_iff r _).2 (Subtype.ext ((mem_torsionBy_iff r x.val.val).1 x.val.property))⟩)
      fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z ↦ z.val.val) h))
  calc Nat.card (torsionBy R M r) ^ Fintype.card ι
    _ = Nat.card X := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_fun]
      exact Nat.card_congr (Equiv.subtypePiEquivPi.symm.trans
        (Equiv.subtypeEquivRight fun x ↦ by simp [X, mem_torsionBy_iff, funext_iff]))
    _ = Nat.card (CharacterModule (X ⧸ f.ker)) * Nat.card f.ker := by
      rw [TauCeti.natCard_characterModule, ← f.ker.card_eq_card_quotient_mul_card_addSubgroup]
    _ ≤ Nat.card (Rel.map ((r • (⊤ : Submodule R (CharacterModule M))).mkQ.compLeft G)) *
          Nat.card (torsionBy R C r) :=
      Nat.mul_le_mul h_chars (h_ker.trans (values.rangeRestrict.natCard_torsionBy_le_of_surjective
        (LinearMap.surjective_rangeRestrict values) r))

end Submodule
