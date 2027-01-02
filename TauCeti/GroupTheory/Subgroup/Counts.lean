/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.SetLike.Fintype
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.NumberTheory.Divisors
import Mathlib.GroupTheory.IndexNormal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TFAE
import TauCeti.Algebra.Group.Subgroup.Conjugates
import TauCeti.GroupTheory.Perm.FinThree.Subgroup
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Subgroups
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
import TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic

/-!
# Subgroup counts and Dedekind group characterization

For a group `G`, this module defines the four subgroup-counting invariants via `Nat.card`:
`TauCeti.subgroupCount G` (`s(G)`), `TauCeti.subgroupConjClassCount G` (`c(G)`, the number of
orbits of `ConjAct G` on `Subgroup G`), `TauCeti.normalSubgroupCount G` (`n(G)`), and
`TauCeti.characteristicSubgroupCount G` (`ch(G)`).

Combining `Subgroup.index_normalizer_eq_ncard_orbit` and `TauCeti.sum_subgroups_eq_sum_conjugacy`
yields the subgroup class equation `s(G) = ∑ᶠ C, [G : N_G(C.out)]` and its split form separating
normal subgroups from non-normal conjugacy classes. Under minimal finiteness hypotheses (all
inferred automatically from `[Finite G]`, equivalent to `[Finite (Subgroup G)]`), the four counts
satisfy `ch(G) ≤ n(G) ≤ c(G) ≤ s(G)`; equality of any pair among `n, c, s` characterizes Dedekind
groups (every subgroup normal), and `ch(G) = n(G)` holds iff every normal subgroup is
characteristic. All four counts are invariant under `≃*`, equal `1` on subsingleton groups, and
equal `(Nat.card G).divisors.card` on any cyclic group (finite or infinite). Concrete evaluations
verify `Q₈` (`3 < 6 = 6 = 6`) and `S₃` (`3 = 3 < 4 < 6`), and sharpness examples demonstrate the
necessity of the finiteness hypotheses.

## Main definitions

* `TauCeti.SubgroupConjClasses`: conjugacy classes of subgroups of `G`.
* `TauCeti.subgroupCount`, `TauCeti.subgroupConjClassCount`, `TauCeti.normalSubgroupCount`,
  `TauCeti.characteristicSubgroupCount`: the four subgroup-counting invariants `s, c, n, ch`.
* `TauCeti.normalSubgroupEquiv`, `TauCeti.characteristicSubgroupEquiv`: bijections on normal and
  characteristic subgroups induced by a multiplicative equivalence.

## Main statements

* `TauCeti.subgroupConjClasses_mk_eq_iff`, `TauCeti.normal_iff_orbit_conjAct_eq_singleton`,
  `TauCeti.normal_iff_natCard_orbit_conjAct_eq_one`, `TauCeti.characteristic_of_unique_card`:
  orbit criteria for normality and cardinality uniqueness for characteristic subgroups.
* `TauCeti.finite_subgroup_iff_finite`: `Finite (Subgroup G) ↔ Finite G`.
* `TauCeti.subgroupCount_eq_finsum_index_normalizer`,
  `TauCeti.subgroupCount_eq_sum_index_normalizer`,
  `TauCeti.subgroupCount_eq_normalSubgroupCount_add_finsum`: subgroup class equations.
* `TauCeti.characteristicSubgroupCount_le_normalSubgroupCount`,
  `TauCeti.normalSubgroupCount_le_subgroupConjClassCount`,
  `TauCeti.subgroupConjClassCount_le_subgroupCount`: monotonicity chain `ch ≤ n ≤ c ≤ s`.
* `TauCeti.normalSubgroupCount_eq_tfae`,
  `TauCeti.characteristicSubgroupCount_eq_normalSubgroupCount_iff`: Dedekind and characteristic
  equality characterizations.
* `TauCeti.subgroupCount_congr`, `TauCeti.subgroupConjClassCount_congr`,
  `TauCeti.normalSubgroupCount_congr`, `TauCeti.characteristicSubgroupCount_congr`: `≃*`
  invariance.
* `TauCeti.characteristic_of_isCyclic`, `TauCeti.subgroupCount_of_isCyclic`,
  `TauCeti.subgroupConjClassCount_of_isCyclic`, `TauCeti.normalSubgroupCount_of_isCyclic`,
  `TauCeti.characteristicSubgroupCount_of_isCyclic`, `TauCeti.subgroupCounts_multiplicative_zmod`.
* Concrete counts for `QuaternionGroup 2` and `Equiv.Perm (Fin 3)`.
-/

public section

open scoped BigOperators Pointwise

namespace TauCeti

/-! ### Definitions -/

/-- Conjugacy classes of subgroups of `G`: orbits of `ConjAct G` on `Subgroup G`. -/
abbrev SubgroupConjClasses (G : Type*) [Group G] : Type _ :=
  MulAction.orbitRel.Quotient (ConjAct G) (Subgroup G)

/-- The number of subgroups of `G` (`s(G)`), or `0` when `Subgroup G` is infinite. -/
noncomputable def subgroupCount (G : Type*) [Group G] : ℕ :=
  Nat.card (Subgroup G)

/-- The number of conjugacy classes of subgroups of `G` (`c(G)`), or `0` when infinite. -/
noncomputable def subgroupConjClassCount (G : Type*) [Group G] : ℕ :=
  Nat.card (SubgroupConjClasses G)

/-- The number of normal subgroups of `G` (`n(G)`), or `0` when infinite. -/
noncomputable def normalSubgroupCount (G : Type*) [Group G] : ℕ :=
  Nat.card {H : Subgroup G // H.Normal}

/-- The number of characteristic subgroups of `G` (`ch(G)`), or `0` when infinite. -/
noncomputable def characteristicSubgroupCount (G : Type*) [Group G] : ℕ :=
  Nat.card {H : Subgroup G // H.Characteristic}

section General

variable {G : Type*} [Group G]

/-! ### Conjugation orbits and normality criteria -/

/-- Two subgroups lie in the same conjugacy class iff an inner automorphism maps one to the
other. -/
theorem subgroupConjClasses_mk_eq_iff {H K : Subgroup G} :
    (Quotient.mk'' H : SubgroupConjClasses G) = Quotient.mk'' K ↔
      ∃ g : G, MulAut.conj g • H = K := by
  rw [eq_comm, Quotient.eq'', MulAction.orbitRel_apply, mem_orbit_conjAct_iff]
  rfl

/-- A subgroup is normal iff its conjugation orbit is the singleton `{H}`. -/
theorem normal_iff_orbit_conjAct_eq_singleton (H : Subgroup G) :
    H.Normal ↔ MulAction.orbit (ConjAct G) H = {H} := by
  refine ⟨fun hH ↦ ?_, fun horb ↦ Subgroup.Normal.of_conjugate_fixed fun g ↦ ?_⟩
  · ext K
    simp only [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨g, hg⟩ ↦ by rw [← hg, hH.conjAct g], fun hK ↦ ⟨1, by rw [one_smul, hK]⟩⟩
  · have hmem : MulAut.conj g • H ∈ MulAction.orbit (ConjAct G) H := by
      rw [← Subgroup.toConjAct_smul_eq_mulAut_conj_smul]
      exact MulAction.mem_orbit _ _
    exact Set.mem_singleton_iff.mp (horb ▸ hmem)

/-- A subgroup is normal iff its conjugation orbit has cardinality `1`. -/
theorem normal_iff_natCard_orbit_conjAct_eq_one (H : Subgroup G) :
    H.Normal ↔ Nat.card (MulAction.orbit (ConjAct G) H) = 1 := by
  rw [Nat.card_coe_set_eq, ← Subgroup.index_normalizer_eq_ncard_orbit,
    Subgroup.index_eq_one, Subgroup.normalizer_eq_top_iff]

/-- A subgroup uniquely determined among all subgroups by its cardinality is characteristic. -/
theorem characteristic_of_unique_card {H : Subgroup G}
    (huniq : ∀ K : Subgroup G, Nat.card K = Nat.card H → K = H) : H.Characteristic :=
  Subgroup.characteristic_iff_map_eq.mpr fun ϕ ↦
    huniq _ (Nat.card_congr (ϕ.subgroupMap H).symm.toEquiv)

/-! ### Finiteness and the class equation for subgroups -/

/-- A group has finitely many subgroups if and only if it is finite. -/
theorem finite_subgroup_iff_finite : Finite (Subgroup G) ↔ Finite G := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  have hfin : ∀ g : G, IsOfFinOrder g := fun g ↦ by
    by_contra hinf
    have hord : orderOf g = 0 := orderOf_eq_zero hinf
    have : Finite ℕ := Finite.of_injective (fun n : ℕ ↦ Subgroup.zpowers (g ^ (n : ℤ)))
      fun m n hmn ↦ by rw [Subgroup.zpowers_eq_zpowers_iff', hord] at hmn; simpa using hmn
    exact not_finite ℕ
  have huniv : (Set.univ : Set G) = ⋃ H ∈ Set.range (Subgroup.zpowers : G → Subgroup G), H := by
    ext g
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_range, true_iff]
    exact ⟨Subgroup.zpowers g, ⟨g, rfl⟩, Subgroup.mem_zpowers g⟩
  refine Set.finite_univ_iff.mp (huniv ▸ (Set.toFinite _).biUnion ?_)
  rintro _ ⟨g, rfl⟩
  have : Finite (Subgroup.zpowers g) := finite_zpowers.mpr (hfin g)
  exact Set.toFinite _

/-- **Class equation for subgroups (`Finset.sum` form).** -/
theorem subgroupCount_eq_sum_index_normalizer [Finite (Subgroup G)]
    [Fintype (SubgroupConjClasses G)] :
    subgroupCount G = ∑ C : SubgroupConjClasses G, (Subgroup.normalizer (C.out : Set G)).index := by
  classical
  have : Finite G := finite_subgroup_iff_finite.mp ‹_›
  have : Fintype G := Fintype.ofFinite G
  have h := sum_subgroups_eq_sum_conjugacy (G := G) (fun _ ↦ (1 : ℕ)) (fun _ _ ↦ rfl)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card] at h
  rw [subgroupCount]
  convert h

/-- **Class equation for subgroups (`finsum` form).** -/
theorem subgroupCount_eq_finsum_index_normalizer [Finite (Subgroup G)] :
    subgroupCount G =
      ∑ᶠ C : SubgroupConjClasses G, (Subgroup.normalizer (C.out : Set G)).index := by
  have := Fintype.ofFinite (SubgroupConjClasses G)
  rw [finsum_eq_sum_of_fintype, subgroupCount_eq_sum_index_normalizer]

private theorem normal_out_of_normal {H : Subgroup G} (hH : H.Normal) :
    (Quotient.mk'' H : SubgroupConjClasses G).out = H := by
  have heq : (Quotient.mk'' (Quotient.mk'' H : SubgroupConjClasses G).out :
      SubgroupConjClasses G) = Quotient.mk'' H := Quotient.out_eq' _
  obtain ⟨_, hg⟩ := subgroupConjClasses_mk_eq_iff.mp heq.symm
  rw [← hg, hH.conj_smul_eq_self]

private noncomputable def normalSubgroupEquivNormalClasses :
    {H : Subgroup G // H.Normal} ≃ {C : SubgroupConjClasses G // C.out.Normal} where
  toFun H := ⟨Quotient.mk'' H.val, by rw [normal_out_of_normal H.property]; exact H.property⟩
  invFun C := ⟨C.val.out, C.property⟩
  left_inv H := Subtype.ext (normal_out_of_normal H.property)
  right_inv C := Subtype.ext (Quotient.out_eq' C.val)

/-- **Split class equation for subgroups**, separating normal (singleton) classes from non-normal
classes. -/
theorem subgroupCount_eq_normalSubgroupCount_add_finsum [Finite (Subgroup G)] :
    subgroupCount G = normalSubgroupCount G +
      ∑ᶠ C : {C : SubgroupConjClasses G // ¬ C.out.Normal},
        (Subgroup.normalizer (C.val.out : Set G)).index := by
  classical
  have := Fintype.ofFinite (SubgroupConjClasses G)
  let p : SubgroupConjClasses G → Prop := fun C ↦ C.out.Normal
  rw [subgroupCount_eq_sum_index_normalizer, finsum_eq_sum_of_fintype,
    ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := p)]
  congr 1
  · have h1 : ∑ C ∈ Finset.univ.filter p, (Subgroup.normalizer (C.out : Set G)).index =
        ∑ C ∈ Finset.univ.filter p, 1 := Finset.sum_congr rfl fun C hC ↦
      Subgroup.index_eq_one.mpr
        (Subgroup.normalizer_eq_top_iff.mpr (Finset.mem_filter.mp hC).right)
    rw [h1, Finset.sum_const, smul_eq_mul, mul_one, ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card, ← Nat.card_congr normalSubgroupEquivNormalClasses]
    rfl
  · exact Finset.sum_subtype (Finset.univ.filter fun C ↦ ¬ p C) (fun _ ↦ by simp [p])
      (fun C : SubgroupConjClasses G ↦ (Subgroup.normalizer (C.out : Set G)).index)

/-! ### Monotonicity chain and equality characterizations -/

private theorem mk_normalSubgroup_injective :
    Function.Injective (fun H : {H : Subgroup G // H.Normal} ↦
      (Quotient.mk'' H.val : SubgroupConjClasses G)) := fun H _ hHK ↦ by
  obtain ⟨_, hg⟩ := subgroupConjClasses_mk_eq_iff.mp hHK
  rw [H.property.conj_smul_eq_self] at hg
  exact Subtype.ext hg

/-- Every characteristic subgroup is normal, so `ch(G) ≤ n(G)`. -/
theorem characteristicSubgroupCount_le_normalSubgroupCount [Finite {H : Subgroup G // H.Normal}] :
    characteristicSubgroupCount G ≤ normalSubgroupCount G :=
  Nat.card_le_card_of_injective (fun H : {H : Subgroup G // H.Characteristic} ↦
      (⟨H.val, @Subgroup.normal_of_characteristic G _ H.val H.property⟩ :
        {H : Subgroup G // H.Normal}))
    (fun _ _ h ↦ Subtype.ext (congrArg (fun S : {H : Subgroup G // H.Normal} ↦ S.val) h))

/-- Every normal subgroup forms a singleton conjugacy class, so `n(G) ≤ c(G)`. -/
theorem normalSubgroupCount_le_subgroupConjClassCount [Finite (SubgroupConjClasses G)] :
    normalSubgroupCount G ≤ subgroupConjClassCount G :=
  Nat.card_le_card_of_injective _ mk_normalSubgroup_injective

/-- Conjugacy classes partition the subgroups, so `c(G) ≤ s(G)`. -/
theorem subgroupConjClassCount_le_subgroupCount [Finite (Subgroup G)] :
    subgroupConjClassCount G ≤ subgroupCount G :=
  Nat.card_le_card_of_surjective (Quotient.mk'' : Subgroup G → SubgroupConjClasses G)
    Quotient.mk''_surjective

/-- `ch(G) = n(G)` iff every normal subgroup of `G` is characteristic. -/
theorem characteristicSubgroupCount_eq_normalSubgroupCount_iff
    [Finite {H : Subgroup G // H.Characteristic}] :
    characteristicSubgroupCount G = normalSubgroupCount G ↔
      ∀ H : Subgroup G, H.Normal → H.Characteristic := by
  let f : {H : Subgroup G // H.Characteristic} → {H : Subgroup G // H.Normal} :=
    fun H ↦ ⟨H.val, @Subgroup.normal_of_characteristic G _ H.val H.property⟩
  have hf : Function.Injective f := fun _ _ h ↦
    Subtype.ext (congrArg (fun S : {H : Subgroup G // H.Normal} ↦ S.val) h)
  rw [characteristicSubgroupCount, normalSubgroupCount]
  refine ⟨fun hcard H hN ↦ ?_, fun hall ↦
    Nat.card_eq_of_bijective f ⟨hf, fun ⟨H, hN⟩ ↦ ⟨⟨H, hall H hN⟩, Subtype.ext rfl⟩⟩⟩
  have : Nonempty {H : Subgroup G // H.Characteristic} := ⟨⟨⊥, inferInstance⟩⟩
  have : Finite {H : Subgroup G // H.Normal} :=
    Nat.finite_of_card_ne_zero (hcard ▸ Nat.card_pos.ne')
  obtain ⟨K, hK⟩ := ((Nat.bijective_iff_injective_and_card f).mpr ⟨hf, hcard⟩).surjective ⟨H, hN⟩
  have hval : K.val = H := congrArg Subtype.val hK
  exact hval ▸ K.property

/-- `n(G) = c(G)` iff every subgroup of `G` is normal. -/
theorem normalSubgroupCount_eq_subgroupConjClassCount_iff [Finite {H : Subgroup G // H.Normal}] :
    normalSubgroupCount G = subgroupConjClassCount G ↔ ∀ H : Subgroup G, H.Normal := by
  let f : {H : Subgroup G // H.Normal} → SubgroupConjClasses G := fun H ↦ Quotient.mk'' H.val
  have hf : Function.Injective f := mk_normalSubgroup_injective
  rw [normalSubgroupCount, subgroupConjClassCount]
  refine ⟨fun hcard H ↦ ?_, fun hall ↦ Nat.card_eq_of_bijective f ⟨hf, fun C ↦ ?_⟩⟩
  · have : Nonempty {H : Subgroup G // H.Normal} := ⟨⟨⊥, inferInstance⟩⟩
    have : Finite (SubgroupConjClasses G) := Nat.finite_of_card_ne_zero (hcard ▸ Nat.card_pos.ne')
    obtain ⟨⟨N, hN⟩, hNH⟩ :=
      ((Nat.bijective_iff_injective_and_card f).mpr ⟨hf, hcard⟩).surjective (Quotient.mk'' H)
    obtain ⟨_, hg⟩ := subgroupConjClasses_mk_eq_iff.mp hNH
    rw [hN.conj_smul_eq_self] at hg
    exact hg ▸ hN
  · obtain ⟨H, rfl⟩ := Quotient.exists_rep C
    exact ⟨⟨H, hall H⟩, rfl⟩

/-- `c(G) = s(G)` iff every subgroup of `G` is normal. -/
theorem subgroupConjClassCount_eq_subgroupCount_iff [Finite (SubgroupConjClasses G)] :
    subgroupConjClassCount G = subgroupCount G ↔ ∀ H : Subgroup G, H.Normal := by
  let q : Subgroup G → SubgroupConjClasses G := Quotient.mk''
  have hsurj : Function.Surjective q := Quotient.mk''_surjective
  rw [subgroupConjClassCount, subgroupCount, eq_comm]
  refine ⟨fun hcard H ↦ ?_, fun hall ↦ Nat.card_eq_of_bijective q ⟨fun H _ hHK ↦ ?_, hsurj⟩⟩
  · have : Nonempty (SubgroupConjClasses G) := ⟨Quotient.mk'' ⊥⟩
    have : Finite (Subgroup G) := Nat.finite_of_card_ne_zero (hcard.symm ▸ Nat.card_pos.ne')
    have hbij := (Nat.bijective_iff_surjective_and_card q).mpr ⟨hsurj, hcard⟩
    refine Subgroup.Normal.of_conjugate_fixed fun g ↦ hbij.injective <|
      subgroupConjClasses_mk_eq_iff.mpr ⟨g⁻¹, by rw [map_inv, inv_smul_smul]⟩
  · obtain ⟨_, hg⟩ := subgroupConjClasses_mk_eq_iff.mp hHK
    rw [(hall H).conj_smul_eq_self] at hg
    exact hg

/-- `n(G) = s(G)` iff every subgroup of `G` is normal. -/
theorem normalSubgroupCount_eq_subgroupCount_iff [Finite {H : Subgroup G // H.Normal}] :
    normalSubgroupCount G = subgroupCount G ↔ ∀ H : Subgroup G, H.Normal := by
  rw [normalSubgroupCount, subgroupCount]
  refine ⟨fun hcard H ↦ ?_, fun hall ↦ Nat.card_congr (Equiv.subtypeUnivEquiv hall)⟩
  have : Nonempty {H : Subgroup G // H.Normal} := ⟨⟨⊥, inferInstance⟩⟩
  have : Finite (Subgroup G) := Nat.finite_of_card_ne_zero (hcard ▸ Nat.card_pos.ne')
  obtain ⟨K, rfl⟩ := ((Nat.bijective_iff_injective_and_card Subtype.val).mpr
    ⟨Subtype.val_injective, hcard⟩).surjective H
  exact K.property

/-- **Dedekind group characterization.** For a group with finitely many subgroup conjugacy classes,
`n(G) = c(G)`, `c(G) = s(G)`, `n(G) = s(G)`, and every subgroup being normal are pairwise
equivalent. -/
theorem normalSubgroupCount_eq_tfae [Finite (SubgroupConjClasses G)] :
    List.TFAE
      [normalSubgroupCount G = subgroupConjClassCount G,
       subgroupConjClassCount G = subgroupCount G,
       normalSubgroupCount G = subgroupCount G,
       ∀ H : Subgroup G, H.Normal] := by
  have : Finite {H : Subgroup G // H.Normal} := Finite.of_injective _ mk_normalSubgroup_injective
  tfae_have 1 ↔ 4 := normalSubgroupCount_eq_subgroupConjClassCount_iff
  tfae_have 2 ↔ 4 := subgroupConjClassCount_eq_subgroupCount_iff
  tfae_have 3 ↔ 4 := normalSubgroupCount_eq_subgroupCount_iff
  tfae_finish

/-! ### Trivial groups and cyclic groups -/

/-- A trivial group has `s(G) = 1`. -/
@[simp]
theorem subgroupCount_eq_one_of_subsingleton [Subsingleton G] : subgroupCount G = 1 :=
  Nat.card_unique

/-- A trivial group has `c(G) = 1`. -/
@[simp]
theorem subgroupConjClassCount_eq_one_of_subsingleton [Subsingleton G] :
    subgroupConjClassCount G = 1 :=
  Nat.card_eq_one_iff_unique.mpr ⟨⟨fun C D ↦ Quotient.inductionOn₂ C D fun H K ↦
    congrArg Quotient.mk'' (Subsingleton.elim H K)⟩, ⟨Quotient.mk'' ⊥⟩⟩

/-- A trivial group has `n(G) = 1`. -/
@[simp]
theorem normalSubgroupCount_eq_one_of_subsingleton [Subsingleton G] : normalSubgroupCount G = 1 :=
  Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨⟨⊥, inferInstance⟩⟩⟩

/-- A trivial group has `ch(G) = 1`. -/
@[simp]
theorem characteristicSubgroupCount_eq_one_of_subsingleton [Subsingleton G] :
    characteristicSubgroupCount G = 1 :=
  Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨⟨⊥, inferInstance⟩⟩⟩

/-- Every subgroup of a cyclic group (finite or infinite) is characteristic. -/
theorem characteristic_of_isCyclic [IsCyclic G] (H : Subgroup G) : H.Characteristic := by
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp ‹IsCyclic G›
  obtain ⟨i, rfl⟩ := Subgroup.exists_zpowers_eq_of_zpowers_eq_top hg H
  rw [Subgroup.characteristic_iff_map_le]
  intro ϕ
  obtain ⟨k, hk⟩ := (Subgroup.eq_top_iff' _).mp hg (ϕ g)
  rw [MonoidHom.map_zpowers, Subgroup.zpowers_le, MulEquiv.coe_toMonoidHom, map_zpow, ← hk,
    ← zpow_mul, mul_comm, zpow_mul]
  exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) k

/-- For any cyclic group (finite or infinite), `s(G) = (Nat.card G).divisors.card`. -/
theorem subgroupCount_of_isCyclic [IsCyclic G] :
    subgroupCount G = (Nat.card G).divisors.card := by
  cases finite_or_infinite G with
  | inl _ => exact card_subgroups_eq_card_divisors
  | inr _ =>
    have : Infinite (Subgroup G) := not_finite_iff_infinite.mp fun h ↦ by
      have : Finite G := finite_subgroup_iff_finite.mp h
      exact not_finite G
    rw [subgroupCount, Nat.card_eq_zero_of_infinite, Nat.card_eq_zero_of_infinite,
      Nat.divisors_zero, Finset.card_empty]

/-- For any cyclic group, `c(G) = (Nat.card G).divisors.card`. -/
theorem subgroupConjClassCount_of_isCyclic [IsCyclic G] :
    subgroupConjClassCount G = (Nat.card G).divisors.card := by
  have hbij : Function.Bijective (Quotient.mk'' : Subgroup G → SubgroupConjClasses G) :=
    ⟨fun H _ hHK ↦ by
      obtain ⟨_, hg⟩ := subgroupConjClasses_mk_eq_iff.mp hHK
      have hN : H.Normal := @Subgroup.normal_of_characteristic G _ H (characteristic_of_isCyclic H)
      rw [hN.conj_smul_eq_self] at hg
      exact hg,
     Quotient.mk''_surjective⟩
  rw [subgroupConjClassCount, ← Nat.card_eq_of_bijective _ hbij]
  exact subgroupCount_of_isCyclic

/-- For any cyclic group, `n(G) = (Nat.card G).divisors.card`. -/
theorem normalSubgroupCount_of_isCyclic [IsCyclic G] :
    normalSubgroupCount G = (Nat.card G).divisors.card := by
  rw [normalSubgroupCount, Nat.card_congr (Equiv.subtypeUnivEquiv fun H ↦
    @Subgroup.normal_of_characteristic G _ H (characteristic_of_isCyclic H))]
  exact subgroupCount_of_isCyclic

/-- For any cyclic group, `ch(G) = (Nat.card G).divisors.card`. -/
theorem characteristicSubgroupCount_of_isCyclic [IsCyclic G] :
    characteristicSubgroupCount G = (Nat.card G).divisors.card := by
  rw [characteristicSubgroupCount,
    Nat.card_congr (Equiv.subtypeUnivEquiv characteristic_of_isCyclic)]
  exact subgroupCount_of_isCyclic

end General

/-- In `C_n = Multiplicative (ZMod n)`, all four subgroup counts equal `(Nat.divisors n).card`. -/
theorem subgroupCounts_multiplicative_zmod (n : ℕ) :
    subgroupCount (Multiplicative (ZMod n)) = n.divisors.card ∧
      subgroupConjClassCount (Multiplicative (ZMod n)) = n.divisors.card ∧
      normalSubgroupCount (Multiplicative (ZMod n)) = n.divisors.card ∧
      characteristicSubgroupCount (Multiplicative (ZMod n)) = n.divisors.card := by
  have hc : Nat.card (Multiplicative (ZMod n)) = n := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  exact ⟨subgroupCount_of_isCyclic.trans (by rw [hc]),
    subgroupConjClassCount_of_isCyclic.trans (by rw [hc]),
    normalSubgroupCount_of_isCyclic.trans (by rw [hc]),
    characteristicSubgroupCount_of_isCyclic.trans (by rw [hc])⟩

/-! ### Invariance under multiplicative equivalences -/

section Invariance

variable {G H : Type*} [Group G] [Group H]

private theorem characteristic_map_mulEquiv (e : G ≃* H) {K : Subgroup G} (hK : K.Characteristic) :
    (K.map e.toMonoidHom).Characteristic := by
  rw [Subgroup.characteristic_iff_map_eq] at hK ⊢
  intro ϕ
  let ψ : G ≃* G := (e.trans ϕ).trans e.symm
  have hcomp : ϕ.toMonoidHom.comp e.toMonoidHom = e.toMonoidHom.comp ψ.toMonoidHom := by
    ext g
    simp [ψ]
  rw [Subgroup.map_map, hcomp, ← Subgroup.map_map, hK ψ]

/-- A multiplicative equivalence induces a bijection on normal subgroups. -/
def normalSubgroupEquiv (e : G ≃* H) :
    {K : Subgroup G // K.Normal} ≃ {L : Subgroup H // L.Normal} where
  toFun K := ⟨K.val.map e.toMonoidHom, K.property.map e.toMonoidHom e.surjective⟩
  invFun L := ⟨L.val.map e.symm.toMonoidHom, L.property.map e.symm.toMonoidHom e.symm.surjective⟩
  left_inv _ := Subtype.ext (by dsimp only; rw [Subgroup.map_map]; simp)
  right_inv _ := Subtype.ext (by dsimp only; rw [Subgroup.map_map]; simp)

/-- `TauCeti.normalSubgroupEquiv e` sends a normal subgroup to its image under `e`. -/
@[simp]
theorem coe_normalSubgroupEquiv_apply (e : G ≃* H) (K : {K : Subgroup G // K.Normal}) :
    (normalSubgroupEquiv e K : Subgroup H) = K.val.map (e : G →* H) :=
  (rfl)

/-- The inverse of `TauCeti.normalSubgroupEquiv e` sends a normal subgroup to its image under
`e.symm`. -/
@[simp]
theorem coe_normalSubgroupEquiv_symm_apply (e : G ≃* H) (L : {L : Subgroup H // L.Normal}) :
    ((normalSubgroupEquiv e).symm L : Subgroup G) = L.val.map (e.symm : H →* G) :=
  (rfl)

/-- A multiplicative equivalence induces a bijection on characteristic subgroups. -/
def characteristicSubgroupEquiv (e : G ≃* H) :
    {K : Subgroup G // K.Characteristic} ≃ {L : Subgroup H // L.Characteristic} where
  toFun K := ⟨K.val.map e.toMonoidHom, characteristic_map_mulEquiv e K.property⟩
  invFun L := ⟨L.val.map e.symm.toMonoidHom, characteristic_map_mulEquiv e.symm L.property⟩
  left_inv _ := Subtype.ext (by dsimp only; rw [Subgroup.map_map]; simp)
  right_inv _ := Subtype.ext (by dsimp only; rw [Subgroup.map_map]; simp)

/-- `TauCeti.characteristicSubgroupEquiv e` sends a characteristic subgroup to its image under
`e`. -/
@[simp]
theorem coe_characteristicSubgroupEquiv_apply (e : G ≃* H)
    (K : {K : Subgroup G // K.Characteristic}) :
    (characteristicSubgroupEquiv e K : Subgroup H) = K.val.map (e : G →* H) :=
  (rfl)

/-- The inverse of `TauCeti.characteristicSubgroupEquiv e` sends a characteristic subgroup to its
image under `e.symm`. -/
@[simp]
theorem coe_characteristicSubgroupEquiv_symm_apply (e : G ≃* H)
    (L : {L : Subgroup H // L.Characteristic}) :
    ((characteristicSubgroupEquiv e).symm L : Subgroup G) = L.val.map (e.symm : H →* G) :=
  (rfl)

/-- Isomorphic groups have the same number of subgroups. -/
theorem subgroupCount_congr (e : G ≃* H) : subgroupCount G = subgroupCount H :=
  Nat.card_congr e.mapSubgroup.toEquiv

/-- Isomorphic groups have the same number of conjugacy classes of subgroups. -/
theorem subgroupConjClassCount_congr (e : G ≃* H) :
    subgroupConjClassCount G = subgroupConjClassCount H :=
  Nat.card_congr e.orbitRelQuotientSubgroupEquiv

/-- Isomorphic groups have the same number of normal subgroups. -/
theorem normalSubgroupCount_congr (e : G ≃* H) : normalSubgroupCount G = normalSubgroupCount H :=
  Nat.card_congr (normalSubgroupEquiv e)

/-- Isomorphic groups have the same number of characteristic subgroups. -/
theorem characteristicSubgroupCount_congr (e : G ≃* H) :
    characteristicSubgroupCount G = characteristicSubgroupCount H :=
  Nat.card_congr (characteristicSubgroupEquiv e)

end Invariance

/-! ### Concrete checks: `Q₈` and `S₃` -/

section ConcreteChecks

open QuaternionGroup

private theorem orderOf_q8_xa (i : ZMod (2 * 2)) :
    orderOf (QuaternionGroup.xa i : QuaternionGroup 2) = 4 := by
  have hdvd : orderOf (QuaternionGroup.xa i : QuaternionGroup 2) ∣ 4 :=
    orderOf_dvd_of_pow_eq_one (QuaternionGroup.xa_pow_four i)
  have hne2 : ¬ orderOf (QuaternionGroup.xa i : QuaternionGroup 2) ∣ 2 := by
    rw [orderOf_dvd_iff_pow_eq_one, QuaternionGroup.xa_sq]
    exact quaternionGroup_a_self_ne_one
  have hle : orderOf (QuaternionGroup.xa i : QuaternionGroup 2) ≤ 4 :=
    Nat.le_of_dvd (by decide) hdvd
  interval_cases h : orderOf (QuaternionGroup.xa i : QuaternionGroup 2) <;> simp_all

private theorem mem_zpowers_q8_xa_iff (i : ZMod (2 * 2)) (g : QuaternionGroup 2) :
    g ∈ Subgroup.zpowers (QuaternionGroup.xa i) ↔
      g = 1 ∨ g = QuaternionGroup.xa i ∨ g = QuaternionGroup.a 2 ∨
        g = QuaternionGroup.xa (i + 2) := by
  have h3 : (QuaternionGroup.xa i : QuaternionGroup 2) ^ (3 : ℕ) =
      QuaternionGroup.xa (i + 2) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ', QuaternionGroup.xa_sq, xa_mul_a]; rfl
  refine ⟨fun hg ↦ ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    have h4 : (QuaternionGroup.xa i : QuaternionGroup 2) ^ k =
        (QuaternionGroup.xa i) ^ ((k % 4).toNat : ℕ) := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k (by decide))]
      exact zpow_eq_zpow_emod' k (QuaternionGroup.xa_pow_four i)
    have hlt : (k % 4).toNat < 4 := by omega
    rw [h4]
    interval_cases (k % 4).toNat
    exacts [Or.inl (pow_zero _), Or.inr (Or.inl (pow_one _)),
      Or.inr (Or.inr (Or.inl (QuaternionGroup.xa_sq i))), Or.inr (Or.inr (Or.inr h3))]
  · rintro (rfl | rfl | rfl | rfl)
    exacts [one_mem _, Subgroup.mem_zpowers _,
      QuaternionGroup.xa_sq i ▸ pow_mem (Subgroup.mem_zpowers _) 2,
      h3 ▸ pow_mem (Subgroup.mem_zpowers _) 3]

private theorem mem_center_q8_iff (g : QuaternionGroup 2) :
    g ∈ Subgroup.center (QuaternionGroup 2) ↔ g = 1 ∨ g = QuaternionGroup.a 2 := by
  rw [center_quaternionGroup_eq_zpowers (n := 2) (by decide),
    Subgroup.mem_zpowers_iff_of_orderOf_eq_two (orderOf_quaternionGroup_a_self (n := 2))]
  rfl

private theorem q8_eq_of_mem_iff {H K : Subgroup (QuaternionGroup 2)}
    (h2 : (a 2 : QuaternionGroup 2) ∈ H ↔ (a 2 : QuaternionGroup 2) ∈ K)
    (hi : (a 1 : QuaternionGroup 2) ∈ H ↔ (a 1 : QuaternionGroup 2) ∈ K)
    (hj : (xa 0 : QuaternionGroup 2) ∈ H ↔ (xa 0 : QuaternionGroup 2) ∈ K)
    (hk : (xa 1 : QuaternionGroup 2) ∈ H ↔ (xa 1 : QuaternionGroup 2) ∈ K) : H = K := by
  have helem : ∀ x : QuaternionGroup 2, x = a 0 ∨ x = a 1 ∨ x = a 2 ∨ x = a 3 ∨
      x = xa 0 ∨ x = xa 1 ∨ x = xa 2 ∨ x = xa 3 := by decide
  have hinv : (a 1 : QuaternionGroup 2)⁻¹ = a 3 ∧ (xa 0 : QuaternionGroup 2)⁻¹ = xa 2 ∧
      (xa 1 : QuaternionGroup 2)⁻¹ = xa 3 := by decide
  ext x
  rcases helem x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact iff_of_true H.one_mem K.one_mem | exact hi | exact h2 | exact hj | exact hk
    | (rw [← hinv.left, H.inv_mem_iff, K.inv_mem_iff]; exact hi)
    | (rw [← hinv.right.left, H.inv_mem_iff, K.inv_mem_iff]; exact hj)
    | (rw [← hinv.right.right, H.inv_mem_iff, K.inv_mem_iff]; exact hk)

private theorem q8_subgroups_cases (H : Subgroup (QuaternionGroup 2)) :
    H = ⊥ ∨ H = Subgroup.center (QuaternionGroup 2) ∨ H = quaternionRotations 2 ∨
      H = Subgroup.zpowers (xa 0) ∨ H = Subgroup.zpowers (xa 1) ∨ H = ⊤ := by
  have hsq : (a 1 : QuaternionGroup 2) * a 1 = a 2 ∧ (xa 0 : QuaternionGroup 2) * xa 0 = a 2 ∧
      (xa 1 : QuaternionGroup 2) * xa 1 = a 2 := by decide
  have hmul : ((a 1 : QuaternionGroup 2) * xa 0)⁻¹ = xa 1 ∧
      ((xa 0 : QuaternionGroup 2) * xa 1)⁻¹ = a 1 ∧
      (a 1 : QuaternionGroup 2) * xa 1 = xa 0 := by decide
  by_cases hi : (a 1 : QuaternionGroup 2) ∈ H <;>
    by_cases hj : (xa 0 : QuaternionGroup 2) ∈ H <;>
    by_cases hk : (xa 1 : QuaternionGroup 2) ∈ H <;> first
    | exact (hk (hmul.left ▸ H.inv_mem (H.mul_mem hi hj))).elim
    | exact (hj (hmul.right.right ▸ H.mul_mem hi hk)).elim
    | exact (hi (hmul.right.left ▸ H.inv_mem (H.mul_mem hj hk))).elim
    | exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| q8_eq_of_mem_iff
        (iff_of_true (hsq.left ▸ H.mul_mem hi hi) trivial) (iff_of_true hi trivial)
        (iff_of_true hj trivial) (iff_of_true hk trivial)
    | exact Or.inr <| Or.inr <| Or.inl <| q8_eq_of_mem_iff
        (iff_of_true (hsq.left ▸ H.mul_mem hi hi) (a_mem_quaternionRotations 2))
        (iff_of_true hi (a_mem_quaternionRotations 1))
        (iff_of_false hj (xa_notMem_quaternionRotations 0))
        (iff_of_false hk (xa_notMem_quaternionRotations 1))
    | exact Or.inr <| Or.inr <| Or.inr <| Or.inl <| q8_eq_of_mem_iff
        (iff_of_true (hsq.right.left ▸ H.mul_mem hj hj)
          ((mem_zpowers_q8_xa_iff 0 _).mpr (by decide)))
        (iff_of_false hi (mt (mem_zpowers_q8_xa_iff 0 _).mp (by decide)))
        (iff_of_true hj (Subgroup.mem_zpowers _))
        (iff_of_false hk (mt (mem_zpowers_q8_xa_iff 0 _).mp (by decide)))
    | exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl <| q8_eq_of_mem_iff
        (iff_of_true (hsq.right.right ▸ H.mul_mem hk hk)
          ((mem_zpowers_q8_xa_iff 1 _).mpr (by decide)))
        (iff_of_false hi (mt (mem_zpowers_q8_xa_iff 1 _).mp (by decide)))
        (iff_of_false hj (mt (mem_zpowers_q8_xa_iff 1 _).mp (by decide)))
        (iff_of_true hk (Subgroup.mem_zpowers _))
    | by_cases h2 : (a 2 : QuaternionGroup 2) ∈ H
      · exact Or.inr <| Or.inl <| q8_eq_of_mem_iff
          (iff_of_true h2 (quaternionGroup_a_self_mem_center 2))
          (iff_of_false hi (mt (mem_center_q8_iff _).mp (by decide)))
          (iff_of_false hj (mt (mem_center_q8_iff _).mp (by decide)))
          (iff_of_false hk (mt (mem_center_q8_iff _).mp (by decide)))
      · exact Or.inl <| q8_eq_of_mem_iff
          (iff_of_false h2 (by simp only [Subgroup.mem_bot]; decide))
          (iff_of_false hi (by simp only [Subgroup.mem_bot]; decide))
          (iff_of_false hj (by simp only [Subgroup.mem_bot]; decide))
          (iff_of_false hk (by simp only [Subgroup.mem_bot]; decide))

private theorem q8_zpowers_xa_normal (i : ZMod (2 * 2)) :
    (Subgroup.zpowers (QuaternionGroup.xa i : QuaternionGroup 2)).Normal := by
  refine Subgroup.normal_of_index_eq_two ?_
  have h := (Subgroup.zpowers (QuaternionGroup.xa i : QuaternionGroup 2)).card_mul_index
  rw [Nat.card_zpowers, orderOf_q8_xa, natCard_quaternionGroup] at h
  omega

private theorem q8_forall_normal (H : Subgroup (QuaternionGroup 2)) : H.Normal := by
  rcases q8_subgroups_cases H with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | infer_instance | exact q8_zpowers_xa_normal _

private noncomputable def q8Cycle : QuaternionGroup 2 ≃* QuaternionGroup 2 :=
  quaternionGroupMulEquiv (n := 2) (r := xa 0) (s := xa 1) (by decide) (by decide)
    (orderOf_q8_xa 0) (by
      set S := Subgroup.closure ({(xa 0 : QuaternionGroup 2), xa 1} : Set (QuaternionGroup 2))
      have h0 : (xa 0 : QuaternionGroup 2) ∈ S := Subgroup.subset_closure (by simp)
      have h1 : (xa 1 : QuaternionGroup 2) ∈ S := Subgroup.subset_closure (by simp)
      rcases q8_subgroups_cases S with hS | hS | hS | hS | hS | hS
      · exact absurd (hS ▸ h0) (by simp only [Subgroup.mem_bot]; decide)
      · exact absurd ((mem_center_q8_iff _).mp (hS ▸ h0)) (by decide)
      · exact absurd (hS ▸ h0) (xa_notMem_quaternionRotations 0)
      · exact absurd ((mem_zpowers_q8_xa_iff 0 _).mp (hS ▸ h1)) (by decide)
      · exact absurd ((mem_zpowers_q8_xa_iff 1 _).mp (hS ▸ h0)) (by decide)
      · exact hS)

private theorem q8_not_char_order_four :
    ¬ (quaternionRotations 2).Characteristic ∧
      ¬ (Subgroup.zpowers (xa 0 : QuaternionGroup 2)).Characteristic ∧
      ¬ (Subgroup.zpowers (xa 1 : QuaternionGroup 2)).Characteristic := by
  have hnot (S : Subgroup (QuaternionGroup 2)) (x : QuaternionGroup 2)
      (hx : x ∈ S) (hmx : q8Cycle x ∉ S) : ¬ S.Characteristic := fun h ↦
    hmx (Subgroup.characteristic_iff_map_eq.mp h q8Cycle ▸ ⟨x, hx, rfl⟩)
  have ha1 : q8Cycle (a 1) = xa 0 := by
    simp only [q8Cycle, quaternionGroupMulEquiv_apply, quaternionHom_a]
    decide
  have hxa0 : q8Cycle (xa 0) = xa 1 := by simp [q8Cycle]
  have hxa1 : q8Cycle (xa 1) = a 1 := by
    simp only [q8Cycle, quaternionGroupMulEquiv_apply, quaternionHom_xa]
    decide
  exact ⟨hnot _ (a 1) (a_mem_quaternionRotations 1) (ha1 ▸ xa_notMem_quaternionRotations 0),
    hnot _ (xa 0) (Subgroup.mem_zpowers _) (by rw [hxa0, mem_zpowers_q8_xa_iff]; decide),
    hnot _ (xa 1) (Subgroup.mem_zpowers _) (by rw [hxa1, mem_zpowers_q8_xa_iff]; decide)⟩

/-- The quaternion group `Q₈` has `6` subgroups (`s(Q₈) = 6`). -/
theorem subgroupCount_quaternionTwo : subgroupCount (QuaternionGroup 2) = 6 := by
  let f : Fin 6 → Subgroup (QuaternionGroup 2) := fun
    | 0 => ⊥ | 1 => Subgroup.center (QuaternionGroup 2) | 2 => quaternionRotations 2
    | 3 => Subgroup.zpowers (xa 0) | 4 => Subgroup.zpowers (xa 1) | 5 => ⊤
  have hcard : ∀ i : Fin 6, Nat.card (f i) = ![1, 2, 4, 4, 4, 8] i := fun i ↦ by
    fin_cases i
    · exact Subgroup.card_bot
    · exact natCard_center_quaternionGroup (by decide)
    · exact natCard_quaternionRotations 2
    · exact (Nat.card_zpowers _).trans (orderOf_q8_xa 0)
    · exact (Nat.card_zpowers _).trans (orderOf_q8_xa 1)
    · exact Subgroup.card_top.trans (natCard_quaternionGroup 2)
  have hbij : Function.Bijective f := by
    refine ⟨fun i j hij ↦ ?_, fun H ↦ ?_⟩
    · have hc : ![1, 2, 4, 4, 4, 8] i = ![1, 2, 4, 4, 4, 8] j := by
        rw [← hcard i, ← hcard j, hij]
      fin_cases i <;> fin_cases j <;> dsimp only [f] at hij <;> first
        | rfl | (exfalso; revert hc; decide)
        | exact absurd ((mem_zpowers_q8_xa_iff 0 _).mp (hij ▸ a_mem_quaternionRotations 1))
            (by decide)
        | exact absurd ((mem_zpowers_q8_xa_iff 1 _).mp (hij ▸ a_mem_quaternionRotations 1))
            (by decide)
        | exact absurd ((mem_zpowers_q8_xa_iff 1 _).mp
            (hij ▸ Subgroup.mem_zpowers (xa (0 : ZMod (2 * 2)) : QuaternionGroup 2))) (by decide)
    · rcases q8_subgroups_cases H with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩]
  rw [subgroupCount, ← Nat.card_eq_of_bijective f hbij, Nat.card_fin]

/-- Every subgroup of `Q₈` is normal, so `c(Q₈) = 6`. -/
theorem subgroupConjClassCount_quaternionTwo :
    subgroupConjClassCount (QuaternionGroup 2) = 6 := by
  rw [subgroupConjClassCount_eq_subgroupCount_iff.mpr q8_forall_normal, subgroupCount_quaternionTwo]

/-- Every subgroup of `Q₈` is normal, so `n(Q₈) = 6`. -/
theorem normalSubgroupCount_quaternionTwo : normalSubgroupCount (QuaternionGroup 2) = 6 := by
  rw [normalSubgroupCount_eq_subgroupCount_iff.mpr q8_forall_normal, subgroupCount_quaternionTwo]

/-- `Q₈` has `3` characteristic subgroups (`⊥`, the center `Subgroup.center (QuaternionGroup 2)`,
and `⊤`), so `ch(Q₈) = 3`. -/
theorem characteristicSubgroupCount_quaternionTwo :
    characteristicSubgroupCount (QuaternionGroup 2) = 3 := by
  let f : Fin 3 → {H : Subgroup (QuaternionGroup 2) // H.Characteristic} := fun
    | 0 => ⟨⊥, inferInstance⟩
    | 1 => ⟨Subgroup.center (QuaternionGroup 2), inferInstance⟩
    | 2 => ⟨⊤, inferInstance⟩
  have hcard : ∀ i : Fin 3, Nat.card (f i).val = ![1, 2, 8] i := fun i ↦ by
    fin_cases i
    · exact Subgroup.card_bot
    · exact natCard_center_quaternionGroup (by decide)
    · exact Subgroup.card_top.trans (natCard_quaternionGroup 2)
  have hbij : Function.Bijective f := by
    refine ⟨fun i j hij ↦ ?_, fun ⟨H, hH⟩ ↦ ?_⟩
    · have hc : ![1, 2, 8] i = ![1, 2, 8] j := by
        rw [← hcard i, ← hcard j, hij]
      fin_cases i <;> fin_cases j <;> simp_all
    · have hnc := q8_not_char_order_four
      rcases q8_subgroups_cases H with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, (hnc.left hH).elim, (hnc.right.left hH).elim,
        (hnc.right.right hH).elim, ⟨2, rfl⟩]
  rw [characteristicSubgroupCount, ← Nat.card_eq_of_bijective f hbij, Nat.card_fin]

/-- The symmetric group `S₃` has `6` subgroups (`s(S₃) = 6`). -/
theorem subgroupCount_permFinThree : subgroupCount (Equiv.Perm (Fin 3)) = 6 := by
  classical
  have h := Subgroup.finsum_fin_three (fun _ ↦ (1 : ℕ))
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card] at h
  exact h

/-- The symmetric group `S₃` has `4` conjugacy classes of subgroups (`c(S₃) = 4`). -/
theorem subgroupConjClassCount_permFinThree :
    subgroupConjClassCount (Equiv.Perm (Fin 3)) = 4 := by
  let rep : Fin 4 → Subgroup (Equiv.Perm (Fin 3)) := fun
    | 0 => ⊥
    | 1 => MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)
    | 2 => alternatingGroup (Fin 3)
    | 3 => ⊤
  let f : Fin 4 → SubgroupConjClasses (Equiv.Perm (Fin 3)) := fun i ↦ Quotient.mk'' (rep i)
  have hcard : ∀ i : Fin 4, Nat.card (rep i) = ![1, 2, 3, 6] i := fun i ↦ by
    fin_cases i
    · exact Subgroup.card_bot
    · exact card_stabilizer_perm_fin_three 0
    · exact card_alternatingGroup_fin_three
    · rw [Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  have h01 : (Quotient.mk'' (MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)) :
      SubgroupConjClasses (Equiv.Perm (Fin 3))) =
      Quotient.mk'' (MulAction.stabilizer (Equiv.Perm (Fin 3)) (1 : Fin 3)) :=
    subgroupConjClasses_mk_eq_iff.mpr ⟨_, conj_swap_smul_stabilizer_add_one (2 : Fin 3)⟩
  have h12 : (Quotient.mk'' (MulAction.stabilizer (Equiv.Perm (Fin 3)) (1 : Fin 3)) :
      SubgroupConjClasses (Equiv.Perm (Fin 3))) =
      Quotient.mk'' (MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3)) :=
    subgroupConjClasses_mk_eq_iff.mpr ⟨_, conj_swap_smul_stabilizer_add_one (0 : Fin 3)⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun i j hij ↦ ?_, fun C ↦ ?_⟩
    · obtain ⟨g, hg⟩ := subgroupConjClasses_mk_eq_iff.mp hij
      have hc : ![1, 2, 3, 6] i = ![1, 2, 3, 6] j := by
        rw [← hcard i, ← hcard j, ← hg]
        exact Nat.card_congr ((MulAut.conj g).subgroupMap (rep i)).toEquiv
      fin_cases i <;> fin_cases j <;> simp_all
    · obtain ⟨H, rfl⟩ := Quotient.exists_rep C
      rcases Subgroup.fin_three_cases H with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨1, h01⟩, ⟨1, h01.trans h12⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  rw [subgroupConjClassCount, ← Nat.card_eq_of_bijective f hbij, Nat.card_fin]

/-- The symmetric group `S₃` has `3` normal subgroups (`⊥`, `alternatingGroup (Fin 3)`, `⊤`), so
`n(S₃) = 3`. -/
theorem normalSubgroupCount_permFinThree : normalSubgroupCount (Equiv.Perm (Fin 3)) = 3 := by
  let f : Fin 3 → {H : Subgroup (Equiv.Perm (Fin 3)) // H.Normal} := fun
    | 0 => ⟨⊥, inferInstance⟩
    | 1 => ⟨alternatingGroup (Fin 3), inferInstance⟩
    | 2 => ⟨⊤, inferInstance⟩
  have hcard : ∀ i : Fin 3, Nat.card (f i).val = ![1, 3, 6] i := fun i ↦ by
    fin_cases i
    · exact Subgroup.card_bot
    · exact card_alternatingGroup_fin_three
    · rw [Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  have hbij : Function.Bijective f := by
    refine ⟨fun i j hij ↦ ?_, fun ⟨H, hH⟩ ↦ ?_⟩
    · have hc : ![1, 3, 6] i = ![1, 3, 6] j := by
        rw [← hcard i, ← hcard j, hij]
      fin_cases i <;> fin_cases j <;> simp_all
    · rcases Subgroup.fin_three_cases H with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [⟨0, rfl⟩, (not_normal_stabilizer_perm_fin_three 0 hH).elim,
        (not_normal_stabilizer_perm_fin_three 1 hH).elim,
        (not_normal_stabilizer_perm_fin_three 2 hH).elim, ⟨1, rfl⟩, ⟨2, rfl⟩]
  rw [normalSubgroupCount, ← Nat.card_eq_of_bijective f hbij, Nat.card_fin]

/-- The symmetric group `S₃` has `3` characteristic subgroups (`⊥`, `alternatingGroup (Fin 3)`,
`⊤`), so `ch(S₃) = 3`. -/
theorem characteristicSubgroupCount_permFinThree :
    characteristicSubgroupCount (Equiv.Perm (Fin 3)) = 3 := by
  have hall : ∀ H : Subgroup (Equiv.Perm (Fin 3)), H.Normal → H.Characteristic := fun H hN ↦ by
    rcases Subgroup.fin_three_cases H with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | infer_instance | exact (not_normal_stabilizer_perm_fin_three _ hN).elim
  rw [characteristicSubgroupCount_eq_normalSubgroupCount_iff.mpr hall,
    normalSubgroupCount_permFinThree]

end ConcreteChecks

/-! ### Sharpness examples for finiteness hypotheses -/

section Sharpness

private theorem dihedralZero_infinite_normal :
    Infinite {H : Subgroup (DihedralGroup 0) // H.Normal} := by
  have hnorm (k : ℕ) : (Subgroup.zpowers (DihedralGroup.r (k : ZMod 0))).Normal := ⟨fun _ hn g ↦ by
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
    rw [Subgroup.mem_zpowers_iff]
    cases g with
    | r _ => exact ⟨m, by simp [DihedralGroup.r_zpow]⟩
    | sr _ => exact ⟨-m, by simp [DihedralGroup.r_zpow, DihedralGroup.sr_mul_r]⟩⟩
  refine Infinite.of_injective (fun k : ℕ ↦
    (⟨Subgroup.zpowers (DihedralGroup.r (k : ZMod 0)), hnorm k⟩ :
      {H : Subgroup (DihedralGroup 0) // H.Normal})) fun a b hab ↦ ?_
  have hval : Subgroup.zpowers (DihedralGroup.r (a : ZMod 0)) =
      Subgroup.zpowers (DihedralGroup.r (b : ZMod 0)) := congrArg Subtype.val hab
  have hba : (b : ℤ) ∣ (a : ℤ) :=
    mem_zpowers_dihedralR_iff.mp (hval ▸ Subgroup.mem_zpowers _)
  have hab' : (a : ℤ) ∣ (b : ℤ) :=
    mem_zpowers_dihedralR_iff.mp (hval.symm ▸ Subgroup.mem_zpowers _)
  exact Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp hab') (Int.natCast_dvd_natCast.mp hba)

/-- In `D_∞ = DihedralGroup 0`, `n = c = s = 0` yet `⟨sr 0⟩` is not normal, showing finiteness
cannot be dropped from `TauCeti.normalSubgroupCount_eq_tfae`. -/
example :
    normalSubgroupCount (DihedralGroup 0) = 0 ∧ subgroupConjClassCount (DihedralGroup 0) = 0 ∧
      subgroupCount (DihedralGroup 0) = 0 ∧ ∃ H : Subgroup (DihedralGroup 0), ¬ H.Normal := by
  have : Infinite {H : Subgroup (DihedralGroup 0) // H.Normal} := dihedralZero_infinite_normal
  have : Infinite (SubgroupConjClasses (DihedralGroup 0)) :=
    Infinite.of_injective _ mk_normalSubgroup_injective
  have : Infinite (Subgroup (DihedralGroup 0)) := Infinite.of_injective
    (Subtype.val : {H : Subgroup (DihedralGroup 0) // H.Normal} → _) Subtype.val_injective
  refine ⟨by rw [normalSubgroupCount, Nat.card_eq_zero_of_infinite],
    by rw [subgroupConjClassCount, Nat.card_eq_zero_of_infinite],
    by rw [subgroupCount, Nat.card_eq_zero_of_infinite],
    Subgroup.zpowers (DihedralGroup.sr (0 : ZMod 0)), fun hN ↦ ?_⟩
  have hconj := hN.conj_mem _ (Subgroup.mem_zpowers _) (DihedralGroup.r (1 : ZMod 0))
  rw [dihedralR_mul_sr_mul_inv, mem_zpowers_dihedralSr_iff] at hconj
  rcases hconj with h1 | h0
  · exact dihedralSr_ne_one _ h1
  · simp at h0

private theorem zmodTwo_exists_addEquiv {x y : ℕ → ZMod 2} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ e : (ℕ → ZMod 2) ≃+ (ℕ → ZMod 2), e x = y := by
  have hadd : ∀ a : ZMod 2, a + a = 0 := by decide
  have hne : ∀ z : ℕ → ZMod 2, z ≠ 0 → ∃ i, z i = 1 := fun z hz ↦ by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    exact ⟨i, (by decide : ∀ c : ZMod 2, c ≠ 0 → c = 1) (z i) hi⟩
  obtain ⟨i, hi⟩ := hne x hx
  obtain ⟨j, hj⟩ := hne y hy
  let swapE : (ℕ → ZMod 2) ≃+ (ℕ → ZMod 2) :=
    { toFun := fun v k ↦ v (Equiv.swap i j k), invFun := fun v k ↦ v (Equiv.swap i j k),
      left_inv := fun _ ↦ funext fun _ ↦ by simp, right_inv := fun _ ↦ funext fun _ ↦ by simp,
      map_add' := fun _ _ ↦ rfl }
  have hx' : swapE x j = 1 := by simp [swapE, hi]
  have hw : (y + swapE x) j = 0 := by rw [Pi.add_apply, hj, hx']; decide
  let transE : (ℕ → ZMod 2) ≃+ (ℕ → ZMod 2) :=
    { toFun := fun v k ↦ v k + v j * (y + swapE x) k
      invFun := fun v k ↦ v k + v j * (y + swapE x) k
      left_inv := fun _ ↦ funext fun _ ↦ by simp only [hw, mul_zero, add_zero, add_assoc, hadd]
      right_inv := fun _ ↦ funext fun _ ↦ by simp only [hw, mul_zero, add_zero, add_assoc, hadd]
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp only [Pi.add_apply]; ring }
  refine ⟨swapE.trans transE, funext fun k ↦ ?_⟩
  simp only [AddEquiv.trans_apply, transE, AddEquiv.coe_mk, Equiv.coe_fn_mk, Pi.add_apply, hx',
    one_mul]
  calc swapE x k + (y k + swapE x k) = y k + (swapE x k + swapE x k) := by ring
    _ = y k := by rw [hadd, add_zero]

/-- In `G = Multiplicative (ℕ → ZMod 2)`, `ch(G) = 2` while `n(G) = 0`, showing
`[Finite {H : Subgroup G // H.Normal}]` is necessary for
`TauCeti.characteristicSubgroupCount_le_normalSubgroupCount`. -/
example :
    characteristicSubgroupCount (Multiplicative (ℕ → ZMod 2)) = 2 ∧
      normalSubgroupCount (Multiplicative (ℕ → ZMod 2)) = 0 := by
  let b : ℕ → ℕ → ZMod 2 := fun n ↦ Pi.single (M := fun _ ↦ ZMod 2) n 1
  have : Infinite {H : Subgroup (Multiplicative (ℕ → ZMod 2)) // H.Normal} :=
    Infinite.of_injective (fun n ↦
      (⟨Subgroup.zpowers (Multiplicative.ofAdd (b n)), inferInstance⟩ :
        {H : Subgroup (Multiplicative (ℕ → ZMod 2)) // H.Normal})) fun m n hmn ↦ by
      have hval : Subgroup.zpowers (Multiplicative.ofAdd (b m)) =
          Subgroup.zpowers (Multiplicative.ofAdd (b n)) := congrArg Subtype.val hmn
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hval ▸ Subgroup.mem_zpowers _)
      have hk' : k • b n = b m := by simpa [← ofAdd_zsmul] using hk
      by_contra hne
      have h0 : (k • b n) m = 0 := by simp [b, Pi.single_eq_of_ne hne]
      rw [hk'] at h0
      simp [b] at h0
  refine ⟨?_, by rw [normalSubgroupCount, Nat.card_eq_zero_of_infinite]⟩
  rw [characteristicSubgroupCount, Nat.card_eq_two_iff]
  refine ⟨⟨⊥, inferInstance⟩, ⟨⊤, inferInstance⟩, fun h ↦ ?_, ?_⟩
  · have hval : (⊥ : Subgroup (Multiplicative (ℕ → ZMod 2))) = ⊤ := congrArg Subtype.val h
    have hmem : Multiplicative.ofAdd (fun _ : ℕ ↦ (1 : ZMod 2)) ∈
        (⊥ : Subgroup (Multiplicative (ℕ → ZMod 2))) := hval.symm ▸ Subgroup.mem_top _
    exact one_ne_zero (congrFun (congrArg Multiplicative.toAdd (Subgroup.mem_bot.mp hmem)) 0)
  · ext ⟨H, hH⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true, Subtype.mk.injEq]
    by_cases hbot : H = ⊥
    · exact Or.inl hbot
    · refine Or.inr (eq_top_iff.mpr fun y _ ↦ ?_)
      by_cases hy : y = 1
      · exact hy ▸ H.one_mem
      · obtain ⟨x, hxH, hx1⟩ : ∃ x ∈ H, x ≠ 1 := H.bot_or_exists_ne_one.resolve_left hbot
        obtain ⟨e, he⟩ := zmodTwo_exists_addEquiv (x := Multiplicative.toAdd x)
          (y := Multiplicative.toAdd y) hx1 hy
        rw [← Subgroup.characteristic_iff_map_eq.mp hH e.toMultiplicative]
        exact ⟨x, hxH, congrArg Multiplicative.ofAdd he⟩

end Sharpness

end TauCeti
