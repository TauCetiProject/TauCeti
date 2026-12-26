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
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TFAE

/-!
# Subgroup counts

For a group `G`, this module defines the four subgroup-counting invariants via `Nat.card`:
`TauCeti.subgroupCount G` (`s(G)`), `TauCeti.subgroupConjClassCount G` (`c(G)`, orbits of
`ConjAct G` / `MulAut.conj` on `Subgroup G`), `TauCeti.normalSubgroupCount G` (`n(G)`), and
`TauCeti.characteristicSubgroupCount G` (`ch(G)`).

The conjugation orbit of `H` has size `(Subgroup.normalizer (H : Set G)).index` with no finiteness
assumption, giving the subgroup class equation `s(G) = ∑ᶠ C, [G : N_G(C.out)]`. Under the minimal
finiteness hypotheses (automatic for `[Finite G]`, equivalent to `[Finite (Subgroup G)]`),
`ch(G) ≤ n(G) ≤ c(G) ≤ s(G)`; equality of any pair among `n, c, s` characterizes Dedekind groups
(every subgroup normal), and `ch(G) = n(G)` holds iff every normal subgroup is characteristic.
All four counts are invariant under `≃*`, equal `1` on trivial groups, and equal
`(Nat.card G).divisors.card` on any cyclic group (finite or infinite). Concrete evaluations verify
`Q₈` (`3 ≤ 6 ≤ 6 ≤ 6`) and `S₃` (`3 ≤ 3 ≤ 4 ≤ 6`), with sharpness examples for finiteness.

## Main statements

* `TauCeti.natCard_orbit_conjAct_subgroup`, `TauCeti.subgroupCount_eq_finsum_index_normalizer`,
  `TauCeti.subgroupCount_eq_normalSubgroupCount_add_finsum`: orbit sizes and class equation.
* `TauCeti.characteristicSubgroupCount_le_normalSubgroupCount`,
  `TauCeti.normalSubgroupCount_le_subgroupConjClassCount`,
  `TauCeti.subgroupConjClassCount_le_subgroupCount`: monotonicity chain `ch ≤ n ≤ c ≤ s`.
* `TauCeti.normalSubgroupCount_eq_tfae`,
  `TauCeti.characteristicSubgroupCount_eq_normalSubgroupCount_iff`: equality characterizations.
* `TauCeti.subgroupCount_congr`, `TauCeti.subgroupConjClassCount_congr`,
  `TauCeti.normalSubgroupCount_congr`, `TauCeti.characteristicSubgroupCount_congr`: invariance.
* `TauCeti.subgroupCount_of_isCyclic`, `TauCeti.subgroupConjClassCount_of_isCyclic`,
  `TauCeti.normalSubgroupCount_of_isCyclic`, `TauCeti.characteristicSubgroupCount_of_isCyclic`.
* Concrete counts for `QuaternionGroup 2` and `Equiv.Perm (Fin 3)`.
-/

public section

open scoped BigOperators Pointwise

namespace TauCeti

/-! ### Definitions -/

/-- Conjugacy classes of subgroups of `G`: orbits of `ConjAct G` (equivalently `MulAut.conj`). -/
abbrev SubgroupConjClasses (G : Type*) [Group G] : Type _ :=
  MulAction.orbitRel.Quotient (ConjAct G) (Subgroup G)

/-- The number of subgroups of `G` (`s(G)`), or `0` when `Subgroup G` is infinite. -/
noncomputable def subgroupCount (G : Type*) [Group G] : ℕ := Nat.card (Subgroup G)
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

/-! ### Conjugation orbits of subgroups -/

/-- The pointwise action of `ConjAct.toConjAct g` on subgroups agrees with `MulAut.conj g`. -/
theorem conjAct_smul_subgroup_eq_mulAut_conj (g : G) (H : Subgroup G) :
    ConjAct.toConjAct g • H = MulAut.conj g • H := by
  ext x; simp only [Subgroup.mem_smul_pointwise_iff_exists, ConjAct.toConjAct_smul, MulAut.smul_def,
    MulAut.conj_apply]

/-- Two subgroups lie in the same conjugacy class iff an inner automorphism maps one to the
other. -/
theorem subgroupConjClasses_mk_eq_iff {H K : Subgroup G} :
    (Quotient.mk'' H : SubgroupConjClasses G) = Quotient.mk'' K ↔
      ∃ g : G, MulAut.conj g • H = K := by
  rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  refine ⟨fun ⟨g, hg⟩ => ⟨(ConjAct.ofConjAct g)⁻¹, ?_⟩, fun ⟨g, hg⟩ => ⟨ConjAct.toConjAct g⁻¹, ?_⟩⟩
  · rw [← conjAct_smul_subgroup_eq_mulAut_conj, ConjAct.toConjAct_inv,
      ConjAct.toConjAct_ofConjAct, ← hg, inv_smul_smul]
  · rw [ConjAct.toConjAct_inv, ← hg, ← conjAct_smul_subgroup_eq_mulAut_conj, inv_smul_smul]

/-- The normalizer of `H` is the preimage of the conjugation stabilizer of `H`. -/
theorem normalizer_eq_comap_stabilizer (H : Subgroup G) :
    Subgroup.normalizer (H : Set G) =
      (MulAction.stabilizer (ConjAct G) H).comap ConjAct.toConjAct.toMonoidHom := by
  ext g; exact Subgroup.conjAct_pointwise_smul_iff.symm

private def quotientStabilizerEquivQuotientNormalizer (H : Subgroup G) :
    ConjAct G ⧸ MulAction.stabilizer (ConjAct G) H ≃ G ⧸ Subgroup.normalizer (H : Set G) where
  toFun := Quotient.map' ConjAct.ofConjAct fun _ _ hab => by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    exact Subgroup.conjAct_pointwise_smul_iff.mp (by simpa [map_mul, map_inv] using hab)
  invFun := Quotient.map' ConjAct.toConjAct fun _ _ hab => by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    simpa [MulAction.mem_stabilizer_iff, map_mul, map_inv] using
      Subgroup.conjAct_pointwise_smul_iff.mpr hab
  left_inv q := Quotient.inductionOn q fun g => congrArg _ (ConjAct.toConjAct_ofConjAct g)
  right_inv q := Quotient.inductionOn q fun g => congrArg _ (ConjAct.ofConjAct_toConjAct g)

/-- Orbit-stabilizer bijection between the conjugacy class of `H` and
`G ⧸ Subgroup.normalizer (H : Set G)`. -/
noncomputable def orbitConjActSubgroupEquivQuotientNormalizer (H : Subgroup G) :
    MulAction.orbit (ConjAct G) H ≃ G ⧸ Subgroup.normalizer (H : Set G) :=
  (MulAction.orbitEquivQuotientStabilizer (ConjAct G) H).trans
    (quotientStabilizerEquivQuotientNormalizer H)

/-- The number of conjugates of `H` equals `(Subgroup.normalizer (H : Set G)).index`. -/
theorem natCard_orbit_conjAct_subgroup (H : Subgroup G) :
    Nat.card (MulAction.orbit (ConjAct G) H) = (Subgroup.normalizer (H : Set G)).index := by
  rw [Nat.card_congr (orbitConjActSubgroupEquivQuotientNormalizer H), Subgroup.index_eq_card]

/-- A subgroup is normal iff its conjugation orbit is the singleton `{H}`. -/
theorem normal_iff_orbit_conjAct_eq_singleton (H : Subgroup G) :
    H.Normal ↔ MulAction.orbit (ConjAct G) H = {H} := by
  refine ⟨fun hH => ?_, fun horb => Subgroup.Normal.of_conjugate_fixed fun g => ?_⟩
  · ext K; simp only [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨g, hg⟩ => by rw [← hg, hH.conjAct g], fun hK => ⟨1, by rw [one_smul, hK]⟩⟩
  · have hmem : MulAut.conj g • H ∈ MulAction.orbit (ConjAct G) H := by
      rw [← conjAct_smul_subgroup_eq_mulAut_conj]; exact MulAction.mem_orbit _ _
    exact Set.mem_singleton_iff.mp (horb ▸ hmem)

/-- A subgroup is normal iff its conjugation orbit has cardinality `1`. -/
theorem normal_iff_natCard_orbit_conjAct_eq_one (H : Subgroup G) :
    H.Normal ↔ Nat.card (MulAction.orbit (ConjAct G) H) = 1 := by
  rw [natCard_orbit_conjAct_subgroup, Subgroup.index_eq_one, Subgroup.normalizer_eq_top_iff]

/-- A subgroup uniquely determined among all subgroups by its cardinality is characteristic. -/
theorem characteristic_of_unique_card {H : Subgroup G}
    (huniq : ∀ K : Subgroup G, Nat.card K = Nat.card H → K = H) : H.Characteristic :=
  Subgroup.characteristic_iff_map_eq.mpr fun ϕ =>
    huniq _ (Nat.card_congr (ϕ.subgroupMap H).symm.toEquiv)

/-! ### Finiteness and the class equation for subgroups -/

/-- A group has finitely many subgroups if and only if it is finite. -/
theorem finite_subgroup_iff_finite : Finite (Subgroup G) ↔ Finite G := by
  refine ⟨fun _ => ?_, fun _ => inferInstance⟩
  have hfin : ∀ g : G, IsOfFinOrder g := fun g => by
    by_contra hinf
    have hord : orderOf g = 0 := orderOf_eq_zero hinf
    have : Finite ℕ := Finite.of_injective (fun n : ℕ => Subgroup.zpowers (g ^ (n : ℤ)))
      fun m n hmn => by rw [Subgroup.zpowers_eq_zpowers_iff', hord] at hmn; simpa using hmn
    exact not_finite ℕ
  have huniv : (Set.univ : Set G) = ⋃ H ∈ Set.range (Subgroup.zpowers : G → Subgroup G), H := by
    ext g; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_range, true_iff]
    exact ⟨Subgroup.zpowers g, ⟨g, rfl⟩, Subgroup.mem_zpowers g⟩
  refine Set.finite_univ_iff.mp (huniv ▸ (Set.toFinite _).biUnion ?_)
  rintro _ ⟨g, rfl⟩; have : Finite (Subgroup.zpowers g) := finite_zpowers.mpr (hfin g)
  exact Set.toFinite _

/-- **Class equation for subgroups (`finsum` form).** -/
theorem subgroupCount_eq_finsum_index_normalizer [Finite (Subgroup G)] :
    subgroupCount G =
      ∑ᶠ C : SubgroupConjClasses G, (Subgroup.normalizer (C.out : Set G)).index := by
  classical
  have := Fintype.ofFinite (SubgroupConjClasses G)
  rw [subgroupCount, finsum_eq_sum_of_fintype,
    Nat.card_congr (MulAction.selfEquivSigmaOrbits' (ConjAct G) (Subgroup G)), Nat.card_sigma]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [← natCard_orbit_conjAct_subgroup C.out]
  exact Nat.card_congr (Set.equivOfEq (MulAction.orbitRel.Quotient.orbit_eq_orbit_out C
    Quotient.out_eq'))

/-- **Class equation for subgroups (`Finset.sum` form).** -/
theorem subgroupCount_eq_sum_index_normalizer [Finite (Subgroup G)]
    [Fintype (SubgroupConjClasses G)] :
    subgroupCount G = ∑ C : SubgroupConjClasses G, (Subgroup.normalizer (C.out : Set G)).index := by
  rw [subgroupCount_eq_finsum_index_normalizer, finsum_eq_sum_of_fintype]

private theorem normal_out_of_normal {H : Subgroup G} (hH : H.Normal) :
    (Quotient.mk'' H : SubgroupConjClasses G).out = H := by
  have heq : (Quotient.mk'' (Quotient.mk'' H : SubgroupConjClasses G).out :
      SubgroupConjClasses G) = Quotient.mk'' H := Quotient.out_eq' _
  obtain ⟨_, hg⟩ := subgroupConjClasses_mk_eq_iff.mp heq.symm
  rw [← hg, ← conjAct_smul_subgroup_eq_mulAut_conj, hH.conjAct]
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
  let p : SubgroupConjClasses G → Prop := fun C => C.out.Normal
  rw [subgroupCount_eq_sum_index_normalizer, finsum_eq_sum_of_fintype,
    ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := p)]
  congr 1
  · have h1 : ∑ C ∈ Finset.univ.filter p, (Subgroup.normalizer (C.out : Set G)).index =
        ∑ C ∈ Finset.univ.filter p, 1 := Finset.sum_congr rfl fun C hC =>
      Subgroup.index_eq_one.mpr (Subgroup.normalizer_eq_top_iff.mpr (Finset.mem_filter.mp hC).right)
    rw [h1, Finset.sum_const, smul_eq_mul, mul_one, ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card, ← Nat.card_congr normalSubgroupEquivNormalClasses]; rfl
  · exact Finset.sum_subtype (Finset.univ.filter fun C => ¬ p C) (fun _ => by simp [p])
      (fun C : SubgroupConjClasses G => (Subgroup.normalizer (C.out : Set G)).index)

/-! ### Monotonicity chain and equality characterizations -/

private theorem mk_normalSubgroup_injective :
    Function.Injective (fun H : {H : Subgroup G // H.Normal} =>
      (Quotient.mk'' H.val : SubgroupConjClasses G)) := fun H _ hHK => by
  obtain ⟨_, hg⟩ := subgroupConjClasses_mk_eq_iff.mp hHK
  rw [← conjAct_smul_subgroup_eq_mulAut_conj, H.property.conjAct] at hg; exact Subtype.ext hg

/-- Every characteristic subgroup is normal, so `ch(G) ≤ n(G)`. -/
theorem characteristicSubgroupCount_le_normalSubgroupCount [Finite {H : Subgroup G // H.Normal}] :
    characteristicSubgroupCount G ≤ normalSubgroupCount G :=
  Nat.card_le_card_of_injective (fun H : {H : Subgroup G // H.Characteristic} =>
      (⟨H.val, @Subgroup.normal_of_characteristic G _ H.val H.property⟩ :
        {H : Subgroup G // H.Normal}))
    (fun _ _ h => Subtype.ext (by simpa [Subtype.ext_iff] using h))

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
    [Finite {H : Subgroup G // H.Normal}] :
    characteristicSubgroupCount G = normalSubgroupCount G ↔
      ∀ H : Subgroup G, H.Normal → H.Characteristic := by
  let f : {H : Subgroup G // H.Characteristic} → {H : Subgroup G // H.Normal} :=
    fun H => ⟨H.val, @Subgroup.normal_of_characteristic G _ H.val H.property⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (by simpa [f, Subtype.ext_iff] using h)
  rw [characteristicSubgroupCount, normalSubgroupCount]
  refine ⟨fun hcard H hN => ?_, fun hall =>
    Nat.card_eq_of_bijective f ⟨hf, fun ⟨H, hN⟩ => ⟨⟨H, hall H hN⟩, Subtype.ext rfl⟩⟩⟩
  obtain ⟨K, hK⟩ := ((Nat.bijective_iff_injective_and_card f).mpr ⟨hf, hcard⟩).surjective ⟨H, hN⟩
  have hval : K.val = H := congrArg Subtype.val hK; exact hval ▸ K.property

/-- `n(G) = c(G)` iff every subgroup of `G` is normal. -/
theorem normalSubgroupCount_eq_subgroupConjClassCount_iff [Finite (SubgroupConjClasses G)] :
    normalSubgroupCount G = subgroupConjClassCount G ↔ ∀ H : Subgroup G, H.Normal := by
  let f : {H : Subgroup G // H.Normal} → SubgroupConjClasses G := fun H => Quotient.mk'' H.val
  have hf : Function.Injective f := mk_normalSubgroup_injective
  rw [normalSubgroupCount, subgroupConjClassCount]
  refine ⟨fun hcard H => ?_, fun hall => Nat.card_eq_of_bijective f ⟨hf, fun C => ?_⟩⟩
  · obtain ⟨⟨N, hN⟩, hNH⟩ :=
      ((Nat.bijective_iff_injective_and_card f).mpr ⟨hf, hcard⟩).surjective (Quotient.mk'' H)
    obtain ⟨_, hg⟩ := subgroupConjClasses_mk_eq_iff.mp hNH
    rw [← conjAct_smul_subgroup_eq_mulAut_conj, hN.conjAct] at hg; exact hg ▸ hN
  · obtain ⟨H, rfl⟩ := Quotient.exists_rep C; exact ⟨⟨H, hall H⟩, rfl⟩

/-- `c(G) = s(G)` iff every subgroup of `G` is normal. -/
theorem subgroupConjClassCount_eq_subgroupCount_iff [Finite (Subgroup G)] :
    subgroupConjClassCount G = subgroupCount G ↔ ∀ H : Subgroup G, H.Normal := by
  let q : Subgroup G → SubgroupConjClasses G := Quotient.mk''
  have hsurj : Function.Surjective q := Quotient.mk''_surjective
  rw [subgroupConjClassCount, subgroupCount, eq_comm]
  refine ⟨fun hcard H => ?_, fun hall => Nat.card_eq_of_bijective q ⟨fun H _ hHK => ?_, hsurj⟩⟩
  · have hbij := (Nat.bijective_iff_surjective_and_card q).mpr ⟨hsurj, hcard⟩
    refine Subgroup.Normal.of_conjugate_fixed fun g => hbij.injective <|
      subgroupConjClasses_mk_eq_iff.mpr ⟨g⁻¹, by
        rw [← conjAct_smul_subgroup_eq_mulAut_conj, ← conjAct_smul_subgroup_eq_mulAut_conj,
          ConjAct.toConjAct_inv, inv_smul_smul]⟩
  · obtain ⟨_, hg⟩ := subgroupConjClasses_mk_eq_iff.mp hHK
    rw [← conjAct_smul_subgroup_eq_mulAut_conj, (hall H).conjAct] at hg; exact hg

/-- `n(G) = s(G)` iff every subgroup of `G` is normal. -/
theorem normalSubgroupCount_eq_subgroupCount_iff [Finite (Subgroup G)] :
    normalSubgroupCount G = subgroupCount G ↔ ∀ H : Subgroup G, H.Normal :=
  ⟨fun h => subgroupConjClassCount_eq_subgroupCount_iff.mp (le_antisymm
      subgroupConjClassCount_le_subgroupCount (h ▸ normalSubgroupCount_le_subgroupConjClassCount)),
   fun hall => (normalSubgroupCount_eq_subgroupConjClassCount_iff.mpr hall).trans
    (subgroupConjClassCount_eq_subgroupCount_iff.mpr hall)⟩

/-- **Dedekind group characterization.** For a group with finitely many subgroups, `n(G) = c(G)`,
`c(G) = s(G)`, `n(G) = s(G)`, and every subgroup being normal are pairwise equivalent. -/
theorem normalSubgroupCount_eq_tfae [Finite (Subgroup G)] :
    List.TFAE
      [normalSubgroupCount G = subgroupConjClassCount G,
       subgroupConjClassCount G = subgroupCount G,
       normalSubgroupCount G = subgroupCount G,
       ∀ H : Subgroup G, H.Normal] := by
  tfae_have 1 ↔ 4 := normalSubgroupCount_eq_subgroupConjClassCount_iff
  tfae_have 2 ↔ 4 := subgroupConjClassCount_eq_subgroupCount_iff
  tfae_have 3 ↔ 4 := normalSubgroupCount_eq_subgroupCount_iff
  tfae_finish

/-! ### Trivial groups and cyclic groups -/

private instance subsingletonSubgroup [Subsingleton G] : Subsingleton (Subgroup G) :=
  ⟨fun _ _ => by ext x; simp [Subsingleton.elim x 1]⟩

/-- A trivial group has `s(G) = 1`. -/
theorem subgroupCount_eq_one_of_subsingleton [Subsingleton G] : subgroupCount G = 1 :=
  Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨⊥⟩⟩
/-- A trivial group has `c(G) = 1`. -/
theorem subgroupConjClassCount_eq_one_of_subsingleton [Subsingleton G] :
    subgroupConjClassCount G = 1 :=
  Nat.card_eq_one_iff_unique.mpr ⟨⟨fun C D => Quotient.inductionOn₂ C D fun H K =>
    congrArg Quotient.mk'' (Subsingleton.elim H K)⟩, ⟨Quotient.mk'' ⊥⟩⟩
/-- A trivial group has `n(G) = 1`. -/
theorem normalSubgroupCount_eq_one_of_subsingleton [Subsingleton G] : normalSubgroupCount G = 1 :=
  Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun H K => Subtype.ext (Subsingleton.elim H.val K.val)⟩, ⟨⟨⊥, inferInstance⟩⟩⟩
/-- A trivial group has `ch(G) = 1`. -/
theorem characteristicSubgroupCount_eq_one_of_subsingleton [Subsingleton G] :
    characteristicSubgroupCount G = 1 :=
  Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun H K => Subtype.ext (Subsingleton.elim H.val K.val)⟩, ⟨⟨⊥, inferInstance⟩⟩⟩

/-- Every subgroup of a cyclic group (finite or infinite) is characteristic. -/
theorem characteristic_of_isCyclic [hG : IsCyclic G] (H : Subgroup G) : H.Characteristic := by
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hG
  obtain ⟨i, rfl⟩ := Subgroup.exists_zpowers_eq_of_zpowers_eq_top hg H
  rw [Subgroup.characteristic_iff_map_le]; intro ϕ
  obtain ⟨k, hk⟩ := (Subgroup.eq_top_iff' _).mp hg (ϕ g)
  rw [MonoidHom.map_zpowers, Subgroup.zpowers_le, MulEquiv.coe_toMonoidHom, map_zpow, ← hk,
    ← zpow_mul, mul_comm, zpow_mul]
  exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) k

private noncomputable def cyclicSubgroupEquivDivisors [hG : IsCyclic G] [Finite G] :
    Subgroup G ≃ {d : ℕ // d ∈ (Nat.card G).divisors} := by
  let g : G := (isCyclic_iff_exists_zpowers_eq_top.mp hG).choose
  have hg : Subgroup.zpowers g = ⊤ := (isCyclic_iff_exists_zpowers_eq_top.mp hG).choose_spec
  have hord : orderOf g = Nat.card G := orderOf_eq_card_of_zpowers_eq_top hg
  exact
    { toFun := fun H => ⟨H.index, Nat.mem_divisors.mpr ⟨H.index_dvd_card, Nat.card_pos.ne'⟩⟩
      invFun := fun d => Subgroup.zpowers (g ^ (d.val : ℤ))
      left_inv := fun H => by
        obtain ⟨i, rfl⟩ := Subgroup.exists_zpowers_eq_of_zpowers_eq_top hg H; dsimp only
        rw [Subgroup.index_zpowers_zpow hg i, Subgroup.zpowers_eq_zpowers_iff',
          Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast, Int.natAbs_natCast,
          Nat.gcd_eq_left (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right i (orderOf g)))]
      right_inv := fun d => Subtype.ext <| by
        dsimp only; rw [Subgroup.index_zpowers_zpow hg, hord, Int.gcd_eq_natAbs_gcd_natAbs,
          Int.natAbs_natCast, Int.natAbs_natCast,
          Nat.gcd_eq_left (Nat.dvd_of_mem_divisors d.property)] }

/-- For any cyclic group (finite or infinite), `s(G) = (Nat.card G).divisors.card`. -/
theorem subgroupCount_of_isCyclic [IsCyclic G] :
    subgroupCount G = (Nat.card G).divisors.card := by
  cases finite_or_infinite G with
  | inl _ => rw [subgroupCount, Nat.card_congr cyclicSubgroupEquivDivisors,
      Nat.card_eq_fintype_card, Fintype.card_coe]
  | inr _ =>
    have : Infinite (Subgroup G) := not_finite_iff_infinite.mp fun h => by
      have : Finite G := finite_subgroup_iff_finite.mp h; exact not_finite G
    rw [subgroupCount, Nat.card_eq_zero_of_infinite, Nat.card_eq_zero_of_infinite,
      Nat.divisors_zero, Finset.card_empty]

/-- For any cyclic group, `c(G) = (Nat.card G).divisors.card`. -/
theorem subgroupConjClassCount_of_isCyclic [IsCyclic G] :
    subgroupConjClassCount G = (Nat.card G).divisors.card := by
  have hbij : Function.Bijective (Quotient.mk'' : Subgroup G → SubgroupConjClasses G) :=
    ⟨fun H _ hHK => by
      obtain ⟨_, hg⟩ := subgroupConjClasses_mk_eq_iff.mp hHK
      have hN : H.Normal := @Subgroup.normal_of_characteristic G _ H (characteristic_of_isCyclic H)
      rw [← conjAct_smul_subgroup_eq_mulAut_conj, hN.conjAct] at hg; exact hg,
     Quotient.mk''_surjective⟩
  rw [subgroupConjClassCount, ← Nat.card_eq_of_bijective _ hbij]; exact subgroupCount_of_isCyclic
/-- For any cyclic group, `n(G) = (Nat.card G).divisors.card`. -/
theorem normalSubgroupCount_of_isCyclic [IsCyclic G] :
    normalSubgroupCount G = (Nat.card G).divisors.card := by
  rw [normalSubgroupCount, Nat.card_congr (Equiv.subtypeUnivEquiv fun H =>
    @Subgroup.normal_of_characteristic G _ H (characteristic_of_isCyclic H))]
  exact subgroupCount_of_isCyclic
/-- For any cyclic group, `ch(G) = (Nat.card G).divisors.card`. -/
theorem characteristicSubgroupCount_of_isCyclic [IsCyclic G] :
    characteristicSubgroupCount G = (Nat.card G).divisors.card := by
  rw [characteristicSubgroupCount,
    Nat.card_congr (Equiv.subtypeUnivEquiv characteristic_of_isCyclic)]
  exact subgroupCount_of_isCyclic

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

end General

/-! ### Invariance under multiplicative equivalences -/

section Invariance

variable {G H : Type*} [Group G] [Group H]

private theorem map_conjAct_smul (e : G ≃* H) (g : G) (K : Subgroup G) :
    (ConjAct.toConjAct g • K).map e.toMonoidHom =
      ConjAct.toConjAct (e g) • K.map e.toMonoidHom := by
  ext y; simp only [Subgroup.mem_map, Subgroup.mem_smul_pointwise_iff_exists,
    ConjAct.toConjAct_smul, MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨e x, ⟨x, hx, rfl⟩, by simp [map_mul, map_inv]⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨g * x * g⁻¹, ⟨x, hx, rfl⟩, by simp [map_mul, map_inv]⟩

private theorem characteristic_map_mulEquiv (e : G ≃* H) {K : Subgroup G} (hK : K.Characteristic) :
    (K.map e.toMonoidHom).Characteristic := by
  rw [Subgroup.characteristic_iff_map_eq] at hK ⊢; intro ϕ
  let ψ : G ≃* G := (e.trans ϕ).trans e.symm
  have hcomp : ϕ.toMonoidHom.comp e.toMonoidHom = e.toMonoidHom.comp ψ.toMonoidHom := by
    ext g; simp [ψ]
  rw [Subgroup.map_map, hcomp, ← Subgroup.map_map, hK ψ]

private def mapSubgroupConjClasses (e : G ≃* H) :
    SubgroupConjClasses G → SubgroupConjClasses H :=
  Quotient.map' (fun K => K.map e.toMonoidHom) fun _ _ hKL => by
    obtain ⟨g, hg⟩ := subgroupConjClasses_mk_eq_iff.mp (Quotient.sound' hKL)
    refine Quotient.exact' (subgroupConjClasses_mk_eq_iff.mpr ⟨e g, ?_⟩)
    rw [← conjAct_smul_subgroup_eq_mulAut_conj, ← map_conjAct_smul,
      conjAct_smul_subgroup_eq_mulAut_conj, hg]

/-- A multiplicative equivalence induces a bijection on conjugacy classes of subgroups. -/
def subgroupConjClassesEquiv (e : G ≃* H) : SubgroupConjClasses G ≃ SubgroupConjClasses H where
  toFun := mapSubgroupConjClasses e
  invFun := mapSubgroupConjClasses e.symm
  left_inv C := Quotient.inductionOn C fun K => congrArg Quotient.mk'' (by
    dsimp only; rw [Subgroup.map_map]; simp)
  right_inv C := Quotient.inductionOn C fun K => congrArg Quotient.mk'' (by
    dsimp only; rw [Subgroup.map_map]; simp)

/-- A multiplicative equivalence induces a bijection on normal subgroups. -/
def normalSubgroupEquiv (e : G ≃* H) :
    {K : Subgroup G // K.Normal} ≃ {L : Subgroup H // L.Normal} where
  toFun K := ⟨K.val.map e.toMonoidHom, K.property.map e.toMonoidHom (by exact e.surjective)⟩
  invFun L := ⟨L.val.map e.symm.toMonoidHom,
    L.property.map e.symm.toMonoidHom (by exact e.symm.surjective)⟩
  left_inv _ := Subtype.ext (by dsimp only; rw [Subgroup.map_map]; simp)
  right_inv _ := Subtype.ext (by dsimp only; rw [Subgroup.map_map]; simp)

/-- A multiplicative equivalence induces a bijection on characteristic subgroups. -/
def characteristicSubgroupEquiv (e : G ≃* H) :
    {K : Subgroup G // K.Characteristic} ≃ {L : Subgroup H // L.Characteristic} where
  toFun K := ⟨K.val.map e.toMonoidHom, characteristic_map_mulEquiv e K.property⟩
  invFun L := ⟨L.val.map e.symm.toMonoidHom, characteristic_map_mulEquiv e.symm L.property⟩
  left_inv _ := Subtype.ext (by dsimp only; rw [Subgroup.map_map]; simp)
  right_inv _ := Subtype.ext (by dsimp only; rw [Subgroup.map_map]; simp)

/-- Isomorphic groups have the same number of subgroups. -/
theorem subgroupCount_congr (e : G ≃* H) : subgroupCount G = subgroupCount H :=
  Nat.card_congr e.mapSubgroup.toEquiv
/-- Isomorphic groups have the same number of conjugacy classes of subgroups. -/
theorem subgroupConjClassCount_congr (e : G ≃* H) :
    subgroupConjClassCount G = subgroupConjClassCount H :=
  Nat.card_congr (subgroupConjClassesEquiv e)
/-- Isomorphic groups have the same number of normal subgroups. -/
theorem normalSubgroupCount_congr (e : G ≃* H) : normalSubgroupCount G = normalSubgroupCount H :=
  Nat.card_congr (normalSubgroupEquiv e)
/-- Isomorphic groups have the same number of characteristic subgroups. -/
theorem characteristicSubgroupCount_congr (e : G ≃* H) :
    characteristicSubgroupCount G = characteristicSubgroupCount H :=
  Nat.card_congr (characteristicSubgroupEquiv e)

end Invariance

/-! ### Concrete checks: `Q₈` and `S₃` -/

private def subgroupOfBool {G : Type*} [Group G] (p : G → Bool)
    (h1 : p 1 = true) (hmul : ∀ a b, p a = true → p b = true → p (a * b) = true)
    (hinv : ∀ a, p a = true → p a⁻¹ = true) : Subgroup G :=
  { carrier := {x | p x = true}, one_mem' := h1,
    mul_mem' := fun ha hb => hmul _ _ ha hb, inv_mem' := fun ha => hinv _ ha }
private instance decidablePredSubgroupOfBool {G : Type*} [Group G] (p : G → Bool)
    (h1 : p 1 = true) (hmul : ∀ a b, p a = true → p b = true → p (a * b) = true)
    (hinv : ∀ a, p a = true → p a⁻¹ = true) : DecidablePred (· ∈ subgroupOfBool p h1 hmul hinv) :=
  fun x => inferInstanceAs (Decidable (p x = true))
private instance decidablePredBot {G : Type*} [Group G] [DecidableEq G] :
    DecidablePred (· ∈ (⊥ : Subgroup G)) :=
  fun x => decidable_of_iff (x = 1) Subgroup.mem_bot.symm
private instance decidablePredTop {G : Type*} [Group G] : DecidablePred (· ∈ (⊤ : Subgroup G)) :=
  fun _ => decidable_of_iff True (iff_true_intro (Subgroup.mem_top _)).symm
private theorem natCard_subgroupOfBool {G : Type*} [Group G] [Fintype G] (p : G → Bool)
    (h1 hmul hinv) :
    Nat.card (subgroupOfBool p h1 hmul hinv) = (Finset.univ.filter fun x => p x = true).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
private theorem natCard_eq_six_of_cover {α : Type*} {a b c d e f : α}
    (hcov : ∀ x, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e ∨ x = f)
    (hinj : Function.Injective (fun
      | (0 : Fin 6) => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f)) : Nat.card α = 6 := by
  have hbij : Function.Bijective (fun
      | (0 : Fin 6) => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f) := ⟨hinj, fun x => by
    rcases hcov x with rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩
      | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩⟩
  rw [← Nat.card_eq_of_bijective _ hbij, Nat.card_fin]
private theorem natCard_eq_three_of_cover {α : Type*} {a b c : α}
    (hcov : ∀ x, x = a ∨ x = b ∨ x = c)
    (hinj : Function.Injective (fun | (0 : Fin 3) => a | 1 => b | 2 => c)) : Nat.card α = 3 := by
  have hbij : Function.Bijective (fun | (0 : Fin 3) => a | 1 => b | 2 => c) := ⟨hinj, fun x => by
    rcases hcov x with rfl | rfl | rfl <;>
      first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩⟩
  rw [← Nat.card_eq_of_bijective _ hbij, Nat.card_fin]

section ConcreteChecks

open QuaternionGroup

private abbrev q8a (i : ZMod (2 * 2)) : QuaternionGroup 2 := QuaternionGroup.a i
private abbrev q8xa (i : ZMod (2 * 2)) : QuaternionGroup 2 := QuaternionGroup.xa i
private abbrev q8Z : Subgroup (QuaternionGroup 2) :=
  subgroupOfBool (fun x => x == q8a 0 || x == q8a 2) (by decide) (by decide) (by decide)
private abbrev q8I : Subgroup (QuaternionGroup 2) :=
  subgroupOfBool (fun x => match x with | a _ => true | xa _ => false)
    (by decide) (by decide) (by decide)
private abbrev q8J : Subgroup (QuaternionGroup 2) :=
  subgroupOfBool (fun x => x == q8a 0 || x == q8a 2 || x == q8xa 0 || x == q8xa 2)
    (by decide) (by decide) (by decide)
private abbrev q8K : Subgroup (QuaternionGroup 2) :=
  subgroupOfBool (fun x => x == q8a 0 || x == q8a 2 || x == q8xa 1 || x == q8xa 3)
    (by decide) (by decide) (by decide)

private theorem q8_eq_of_mem_iff {H K : Subgroup (QuaternionGroup 2)}
    (h2 : q8a 2 ∈ H ↔ q8a 2 ∈ K) (hi : q8a 1 ∈ H ↔ q8a 1 ∈ K)
    (hj : q8xa 0 ∈ H ↔ q8xa 0 ∈ K) (hk : q8xa 1 ∈ H ↔ q8xa 1 ∈ K) : H = K := by
  have helem : ∀ x : QuaternionGroup 2, x = q8a 0 ∨ x = q8a 1 ∨ x = q8a 2 ∨ x = q8a 3 ∨
      x = q8xa 0 ∨ x = q8xa 1 ∨ x = q8xa 2 ∨ x = q8xa 3 := by decide
  have hinv : (q8a 1)⁻¹ = q8a 3 ∧ (q8xa 0)⁻¹ = q8xa 2 ∧ (q8xa 1)⁻¹ = q8xa 3 := by decide
  ext x; rcases helem x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact iff_of_true H.one_mem K.one_mem | exact hi | exact h2 | exact hj | exact hk
    | (rw [← hinv.left, H.inv_mem_iff, K.inv_mem_iff]; exact hi)
    | (rw [← hinv.right.left, H.inv_mem_iff, K.inv_mem_iff]; exact hj)
    | (rw [← hinv.right.right, H.inv_mem_iff, K.inv_mem_iff]; exact hk)

private theorem q8_subgroups_list (H : Subgroup (QuaternionGroup 2)) :
    H = ⊥ ∨ H = q8Z ∨ H = q8I ∨ H = q8J ∨ H = q8K ∨ H = ⊤ := by
  have hsq : q8a 1 * q8a 1 = q8a 2 ∧ q8xa 0 * q8xa 0 = q8a 2 ∧ q8xa 1 * q8xa 1 = q8a 2 := by decide
  have hmul : (q8a 1 * q8xa 0)⁻¹ = q8xa 1 ∧ (q8xa 0 * q8xa 1)⁻¹ = q8a 1 ∧
      q8a 1 * q8xa 1 = q8xa 0 := by decide
  by_cases h2 : q8a 2 ∈ H <;> by_cases hi : q8a 1 ∈ H <;>
    by_cases hj : q8xa 0 ∈ H <;> by_cases hk : q8xa 1 ∈ H <;> first
    | exact (h2 (hsq.left ▸ H.mul_mem hi hi)).elim
    | exact (h2 (hsq.right.left ▸ H.mul_mem hj hj)).elim
    | exact (h2 (hsq.right.right ▸ H.mul_mem hk hk)).elim
    | exact (hk (hmul.left ▸ H.inv_mem (H.mul_mem hi hj))).elim
    | exact (hj (hmul.right.right ▸ H.mul_mem hi hk)).elim
    | exact (hi (hmul.right.left ▸ H.inv_mem (H.mul_mem hj hk))).elim
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (q8_eq_of_mem_iff (iff_of_true h2 trivial)
        (iff_of_true hi trivial) (iff_of_true hj trivial) (iff_of_true hk trivial))))))
    | exact Or.inr (Or.inr (Or.inl (q8_eq_of_mem_iff (iff_of_true h2 (by decide))
        (iff_of_true hi (by decide)) (iff_of_false hj (by decide)) (iff_of_false hk (by decide)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inl (q8_eq_of_mem_iff (iff_of_true h2 (by decide))
        (iff_of_false hi (by decide)) (iff_of_true hj (by decide)) (iff_of_false hk (by decide))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (q8_eq_of_mem_iff
        (iff_of_true h2 (by decide)) (iff_of_false hi (by decide))
        (iff_of_false hj (by decide)) (iff_of_true hk (by decide)))))))
    | exact Or.inr (Or.inl (q8_eq_of_mem_iff (iff_of_true h2 (by decide))
        (iff_of_false hi (by decide)) (iff_of_false hj (by decide)) (iff_of_false hk (by decide))))
    | exact Or.inl (q8_eq_of_mem_iff (iff_of_false h2 (by decide))
        (iff_of_false hi (by decide)) (iff_of_false hj (by decide)) (iff_of_false hk (by decide)))

private theorem q8_forall_normal (H : Subgroup (QuaternionGroup 2)) : H.Normal := by
  rcases q8_subgroups_list H with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | infer_instance | exact ⟨fun n hn g => by revert n g hn; decide⟩
private def q8CycleFun : QuaternionGroup 2 → QuaternionGroup 2
  | a 0 => a 0 | a 1 => xa 0 | a 2 => a 2 | a 3 => xa 2
  | xa 0 => xa 1 | xa 1 => a 1 | xa 2 => xa 3 | xa 3 => a 3
private def q8Cycle : QuaternionGroup 2 ≃* QuaternionGroup 2 :=
  { toFun := q8CycleFun, invFun := q8CycleFun ∘ q8CycleFun,
    left_inv := by decide, right_inv := by decide, map_mul' := by decide }
private theorem q8Z_characteristic : q8Z.Characteristic := by
  refine characteristic_of_unique_card fun K hK => ?_
  have hbot : Nat.card (⊥ : Subgroup (QuaternionGroup 2)) = 1 := by simp
  have hZ : Nat.card q8Z = 2 := (natCard_subgroupOfBool _ _ _ _).trans (by decide)
  have hI : Nat.card q8I = 4 := (natCard_subgroupOfBool _ _ _ _).trans (by decide)
  have hJ : Nat.card q8J = 4 := (natCard_subgroupOfBool _ _ _ _).trans (by decide)
  have hK4 : Nat.card q8K = 4 := (natCard_subgroupOfBool _ _ _ _).trans (by decide)
  have htop : Nat.card (⊤ : Subgroup (QuaternionGroup 2)) = 8 := by
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card]; decide
  rcases q8_subgroups_list K with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | rfl | (rw [hZ, hbot] at hK; omega) | (rw [hZ, hI] at hK; omega)
    | (rw [hZ, hJ] at hK; omega) | (rw [hZ, hK4] at hK; omega) | (rw [hZ, htop] at hK; omega)
private theorem q8_not_char_IJK :
    ¬ q8I.Characteristic ∧ ¬ q8J.Characteristic ∧ ¬ q8K.Characteristic := by
  have hnot (S : Subgroup (QuaternionGroup 2)) [DecidablePred (· ∈ S)] (x : QuaternionGroup 2)
      (hx : x ∈ S) (hmx : q8Cycle x ∉ S) : ¬ S.Characteristic := fun h =>
    hmx (Subgroup.characteristic_iff_map_eq.mp h q8Cycle ▸ ⟨x, hx, rfl⟩)
  exact ⟨hnot q8I (q8a 1) (by decide) (by decide), hnot q8J (q8xa 0) (by decide) (by decide),
    hnot q8K (q8xa 1) (by decide) (by decide)⟩
/-- The quaternion group `Q₈` has `6` subgroups (`s(Q₈) = 6`). -/
theorem subgroupCount_quaternionTwo : subgroupCount (QuaternionGroup 2) = 6 :=
  natCard_eq_six_of_cover q8_subgroups_list fun i j hij => by
    have h := fun x => congrArg (x ∈ ·) hij
    fin_cases i <;> fin_cases j <;> first | rfl | (dsimp only at h; exfalso; revert h; decide)
/-- Every subgroup of `Q₈` is normal, so `c(Q₈) = 6`. -/
theorem subgroupConjClassCount_quaternionTwo :
    subgroupConjClassCount (QuaternionGroup 2) = 6 := by
  rw [subgroupConjClassCount_eq_subgroupCount_iff.mpr q8_forall_normal, subgroupCount_quaternionTwo]
/-- Every subgroup of `Q₈` is normal, so `n(Q₈) = 6`. -/
theorem normalSubgroupCount_quaternionTwo : normalSubgroupCount (QuaternionGroup 2) = 6 := by
  rw [normalSubgroupCount_eq_subgroupCount_iff.mpr q8_forall_normal, subgroupCount_quaternionTwo]

/-- `Q₈` has `3` characteristic subgroups (`⊥`, the center `⟨a²⟩`, and `⊤`), so `ch(Q₈) = 3`. -/
theorem characteristicSubgroupCount_quaternionTwo :
    characteristicSubgroupCount (QuaternionGroup 2) = 3 :=
  natCard_eq_three_of_cover (a := ⟨⊥, inferInstance⟩) (b := ⟨q8Z, q8Z_characteristic⟩)
    (c := ⟨⊤, inferInstance⟩) (fun ⟨H, hH⟩ => by
      have hnc := q8_not_char_IJK
      rcases q8_subgroups_list H with rfl | rfl | rfl | rfl | rfl | rfl <;> first
        | exact Or.inl (Subtype.ext rfl) | exact Or.inr (Or.inl (Subtype.ext rfl))
        | exact Or.inr (Or.inr (Subtype.ext rfl)) | exact (hnc.left hH).elim
        | exact (hnc.right.left hH).elim | exact (hnc.right.right hH).elim)
    fun i j hij => by
      have h := fun x => congrArg (fun S : {H : Subgroup (QuaternionGroup 2) // H.Characteristic} =>
        x ∈ S.val) hij
      fin_cases i <;> fin_cases j <;> first | rfl | (dsimp only at h; exfalso; revert h; decide)

private abbrev s3Tau0 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
private abbrev s3Tau1 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
private abbrev s3Tau2 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
private abbrev s3Sigma : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
private abbrev s3T0 : Subgroup (Equiv.Perm (Fin 3)) :=
  subgroupOfBool (fun x => x == 1 || x == s3Tau0) (by decide) (by decide) (by decide)
private abbrev s3T1 : Subgroup (Equiv.Perm (Fin 3)) :=
  subgroupOfBool (fun x => x == 1 || x == s3Tau1) (by decide) (by decide) (by decide)
private abbrev s3T2 : Subgroup (Equiv.Perm (Fin 3)) :=
  subgroupOfBool (fun x => x == 1 || x == s3Tau2) (by decide) (by decide) (by decide)
private abbrev s3A3 : Subgroup (Equiv.Perm (Fin 3)) :=
  subgroupOfBool (fun x => x == 1 || x == s3Sigma || x == s3Sigma⁻¹)
    (by decide) (by decide) (by decide)

private theorem s3_eq_of_mem_iff {H K : Subgroup (Equiv.Perm (Fin 3))}
    (h0 : s3Tau0 ∈ H ↔ s3Tau0 ∈ K) (h1 : s3Tau1 ∈ H ↔ s3Tau1 ∈ K)
    (h2 : s3Tau2 ∈ H ↔ s3Tau2 ∈ K) (hs : s3Sigma ∈ H ↔ s3Sigma ∈ K) : H = K := by
  have helem : ∀ x : Equiv.Perm (Fin 3),
      x = 1 ∨ x = s3Tau0 ∨ x = s3Tau1 ∨ x = s3Tau2 ∨ x = s3Sigma ∨ x = s3Sigma⁻¹ := by decide
  ext x; rcases helem x with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact iff_of_true H.one_mem K.one_mem | exact h0 | exact h1 | exact h2 | exact hs
    | (rw [H.inv_mem_iff, K.inv_mem_iff]; exact hs)

private theorem s3_subgroups_list (H : Subgroup (Equiv.Perm (Fin 3))) :
    H = ⊥ ∨ H = s3T0 ∨ H = s3T1 ∨ H = s3T2 ∨ H = s3A3 ∨ H = ⊤ := by
  have hts : s3Tau0 * s3Tau1 = s3Sigma ∧ s3Tau1 * s3Tau2 = s3Sigma ∧ s3Tau2 * s3Tau0 = s3Sigma :=
    by decide
  have hst : s3Sigma * s3Tau0 = s3Tau2 ∧ s3Sigma * s3Tau1 = s3Tau0 ∧ s3Sigma * s3Tau2 = s3Tau1 :=
    by decide
  by_cases h0 : s3Tau0 ∈ H <;> by_cases h1 : s3Tau1 ∈ H <;>
    by_cases h2 : s3Tau2 ∈ H <;> by_cases hs : s3Sigma ∈ H <;> first
    | exact (hs (hts.left ▸ H.mul_mem h0 h1)).elim
    | exact (hs (hts.right.left ▸ H.mul_mem h1 h2)).elim
    | exact (hs (hts.right.right ▸ H.mul_mem h2 h0)).elim
    | exact (h2 (hst.left ▸ H.mul_mem hs h0)).elim
    | exact (h0 (hst.right.left ▸ H.mul_mem hs h1)).elim
    | exact (h1 (hst.right.right ▸ H.mul_mem hs h2)).elim
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (s3_eq_of_mem_iff (iff_of_true h0 trivial)
        (iff_of_true h1 trivial) (iff_of_true h2 trivial) (iff_of_true hs trivial))))))
    | exact Or.inr (Or.inl (s3_eq_of_mem_iff (iff_of_true h0 (by decide))
        (iff_of_false h1 (by decide)) (iff_of_false h2 (by decide)) (iff_of_false hs (by decide))))
    | exact Or.inr (Or.inr (Or.inl (s3_eq_of_mem_iff (iff_of_false h0 (by decide))
        (iff_of_true h1 (by decide)) (iff_of_false h2 (by decide)) (iff_of_false hs (by decide)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inl (s3_eq_of_mem_iff (iff_of_false h0 (by decide))
        (iff_of_false h1 (by decide)) (iff_of_true h2 (by decide)) (iff_of_false hs (by decide))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (s3_eq_of_mem_iff
        (iff_of_false h0 (by decide)) (iff_of_false h1 (by decide))
        (iff_of_false h2 (by decide)) (iff_of_true hs (by decide)))))))
    | exact Or.inl (s3_eq_of_mem_iff (iff_of_false h0 (by decide))
        (iff_of_false h1 (by decide)) (iff_of_false h2 (by decide)) (iff_of_false hs (by decide)))

private theorem s3_card_subgroups :
    Nat.card (⊥ : Subgroup (Equiv.Perm (Fin 3))) = 1 ∧ Nat.card s3T0 = 2 ∧ Nat.card s3T1 = 2 ∧
      Nat.card s3T2 = 2 ∧ Nat.card s3A3 = 3 ∧ Nat.card (⊤ : Subgroup (Equiv.Perm (Fin 3))) = 6 :=
  ⟨by simp, (natCard_subgroupOfBool _ _ _ _).trans (by decide),
    (natCard_subgroupOfBool _ _ _ _).trans (by decide),
    (natCard_subgroupOfBool _ _ _ _).trans (by decide),
    (natCard_subgroupOfBool _ _ _ _).trans (by decide),
    by rw [Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card]; decide⟩
private theorem s3A3_characteristic : s3A3.Characteristic := by
  refine characteristic_of_unique_card fun K hK => ?_
  obtain ⟨hbot, h0, h1, h2, hA3, htop⟩ := s3_card_subgroups
  rcases s3_subgroups_list K with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | rfl | (rw [hA3, hbot] at hK; omega) | (rw [hA3, h0] at hK; omega)
    | (rw [hA3, h1] at hK; omega) | (rw [hA3, h2] at hK; omega) | (rw [hA3, htop] at hK; omega)
private theorem s3_conj_T :
    MulAut.conj s3Sigma • s3T0 = s3T1 ∧ MulAut.conj s3Sigma • s3T1 = s3T2 ∧
      MulAut.conj s3Sigma • s3T2 = s3T0 := by
  have hconj (A B : Subgroup (Equiv.Perm (Fin 3)))
      (h : ∀ x, s3Sigma⁻¹ * x * s3Sigma ∈ A ↔ x ∈ B) : MulAut.conj s3Sigma • A = B := by
    ext x; rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
      MulAut.conj_apply, inv_inv]; exact h x
  exact ⟨hconj s3T0 s3T1 (by decide), hconj s3T1 s3T2 (by decide), hconj s3T2 s3T0 (by decide)⟩
private theorem s3_not_normal_T : ¬ s3T0.Normal ∧ ¬ s3T1.Normal ∧ ¬ s3T2.Normal := by
  have hc := s3_conj_T
  have hnot (A B : Subgroup (Equiv.Perm (Fin 3))) (heq : MulAut.conj s3Sigma • A = B)
      (x : Equiv.Perm (Fin 3)) (hxB : x ∈ B) (hxA : x ∉ A) : ¬ A.Normal := fun h =>
    hxA ((heq.symm.trans (Subgroup.Normal.conj_smul_eq_self s3Sigma A)) ▸ hxB)
  exact ⟨hnot s3T0 s3T1 hc.left s3Tau1 (by decide) (by decide),
    hnot s3T1 s3T2 hc.right.left s3Tau2 (by decide) (by decide),
    hnot s3T2 s3T0 hc.right.right s3Tau0 (by decide) (by decide)⟩
/-- The symmetric group `S₃` has `6` subgroups (`s(S₃) = 6`). -/
theorem subgroupCount_permFinThree : subgroupCount (Equiv.Perm (Fin 3)) = 6 :=
  natCard_eq_six_of_cover s3_subgroups_list fun i j hij => by
    have h := fun x => congrArg (x ∈ ·) hij
    fin_cases i <;> fin_cases j <;> first | rfl | (dsimp only at h; exfalso; revert h; decide)

/-- The symmetric group `S₃` has `4` conjugacy classes of subgroups (`c(S₃) = 4`). -/
theorem subgroupConjClassCount_permFinThree :
    subgroupConjClassCount (Equiv.Perm (Fin 3)) = 4 := by
  let rep : Fin 4 → Subgroup (Equiv.Perm (Fin 3)) := fun | 0 => ⊥ | 1 => s3T0 | 2 => s3A3 | 3 => ⊤
  let f : Fin 4 → SubgroupConjClasses (Equiv.Perm (Fin 3)) := fun i => Quotient.mk'' (rep i)
  have hbij : Function.Bijective f := by
    refine ⟨fun i j hij => ?_, fun C => ?_⟩
    · obtain ⟨g, hg⟩ := subgroupConjClasses_mk_eq_iff.mp hij
      have hcard : Nat.card (rep i) = Nat.card (rep j) := by
        rw [← hg]; exact Nat.card_congr ((MulAut.conj g).subgroupMap (rep i)).toEquiv
      obtain ⟨hbot, h0, _, _, hA3, htop⟩ := s3_card_subgroups
      fin_cases i <;> fin_cases j <;> dsimp only [rep] at hcard <;>
        first | rfl | (rw [hbot, h0] at hcard; omega) | (rw [hbot, hA3] at hcard; omega) |
        (rw [hbot, htop] at hcard; omega) | (rw [h0, hA3] at hcard; omega) |
        (rw [h0, htop] at hcard; omega) | (rw [hA3, htop] at hcard; omega)
    · obtain ⟨H, rfl⟩ := Quotient.exists_rep C; have hc := s3_conj_T
      rcases s3_subgroups_list H with rfl | rfl | rfl | rfl | rfl | rfl <;> first
        | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
        | exact ⟨1, subgroupConjClasses_mk_eq_iff.mpr ⟨s3Sigma, hc.left⟩⟩
        | exact ⟨1, subgroupConjClasses_mk_eq_iff.mpr ⟨s3Sigma * s3Sigma, by
            rw [map_mul, mul_smul, hc.left, hc.right.left]⟩⟩
  rw [subgroupConjClassCount, ← Nat.card_eq_of_bijective f hbij, Nat.card_fin]

/-- The symmetric group `S₃` has `3` normal subgroups (`⊥`, `A₃`, `⊤`), so `n(S₃) = 3`. -/
theorem normalSubgroupCount_permFinThree : normalSubgroupCount (Equiv.Perm (Fin 3)) = 3 :=
  natCard_eq_three_of_cover (a := ⟨⊥, inferInstance⟩)
    (b := ⟨s3A3, @Subgroup.normal_of_characteristic _ _ s3A3 s3A3_characteristic⟩)
    (c := ⟨⊤, inferInstance⟩) (fun ⟨H, hH⟩ => by
      have hnn := s3_not_normal_T
      rcases s3_subgroups_list H with rfl | rfl | rfl | rfl | rfl | rfl <;> first
        | exact Or.inl (Subtype.ext rfl) | exact Or.inr (Or.inl (Subtype.ext rfl))
        | exact Or.inr (Or.inr (Subtype.ext rfl)) | exact (hnn.left hH).elim
        | exact (hnn.right.left hH).elim | exact (hnn.right.right hH).elim)
    fun i j hij => by
      have h := fun x => congrArg (fun S : {H : Subgroup (Equiv.Perm (Fin 3)) // H.Normal} =>
        x ∈ S.val) hij
      fin_cases i <;> fin_cases j <;> first | rfl | (dsimp only at h; exfalso; revert h; decide)

/-- The symmetric group `S₃` has `3` characteristic subgroups (`⊥`, `A₃`, `⊤`), so `ch(S₃) = 3`. -/
theorem characteristicSubgroupCount_permFinThree :
    characteristicSubgroupCount (Equiv.Perm (Fin 3)) = 3 := by
  have hall : ∀ H : Subgroup (Equiv.Perm (Fin 3)), H.Normal → H.Characteristic := fun H hN => by
    have hnn := s3_not_normal_T
    rcases s3_subgroups_list H with rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | infer_instance | exact s3A3_characteristic | exact (hnn.left hN).elim
      | exact (hnn.right.left hN).elim | exact (hnn.right.right hN).elim
  rw [characteristicSubgroupCount_eq_normalSubgroupCount_iff.mpr hall,
    normalSubgroupCount_permFinThree]

end ConcreteChecks

/-! ### Sharpness examples for finiteness hypotheses -/

section Sharpness

private theorem dihedralZero_infinite_normal :
    Infinite {H : Subgroup (DihedralGroup 0) // H.Normal} := by
  have hnorm (k : ℕ) : (Subgroup.zpowers (DihedralGroup.r (k : ZMod 0))).Normal := ⟨fun _ hn g => by
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn; rw [Subgroup.mem_zpowers_iff]
    cases g with
    | r _ => exact ⟨m, by simp [DihedralGroup.r_zpow]⟩
    | sr _ => exact ⟨-m, by simp [DihedralGroup.r_zpow, DihedralGroup.sr_mul_r]⟩⟩
  refine Infinite.of_injective (fun k : ℕ =>
    (⟨Subgroup.zpowers (DihedralGroup.r (k : ZMod 0)), hnorm k⟩ :
      {H : Subgroup (DihedralGroup 0) // H.Normal})) fun a b hab => ?_
  have hval : Subgroup.zpowers (DihedralGroup.r (a : ZMod 0)) =
      Subgroup.zpowers (DihedralGroup.r (b : ZMod 0)) := congrArg Subtype.val hab
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hval ▸ Subgroup.mem_zpowers _)
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hval.symm ▸ Subgroup.mem_zpowers _)
  rw [DihedralGroup.r_zpow] at hm hn
  change DihedralGroup.r ((b : ℤ) * m) = DihedralGroup.r (a : ℤ) at hm
  change DihedralGroup.r ((a : ℤ) * n) = DihedralGroup.r (b : ℤ) at hn
  injection hm with hm'; injection hn with hn'
  exact Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp ⟨n, hn'.symm⟩)
    (Int.natCast_dvd_natCast.mp ⟨m, hm'.symm⟩)

/-- In `D_∞ = DihedralGroup 0`, `n = c = s = 0` yet `⟨sr 0⟩` is not normal, showing finiteness
cannot be dropped from `normalSubgroupCount_eq_tfae`. -/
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
    Subgroup.zpowers (DihedralGroup.sr (0 : ZMod 0)), fun hN => ?_⟩
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp
    (hN.conj_mem _ (Subgroup.mem_zpowers _) (DihedralGroup.r (1 : ZMod 0)))
  have hsq : (DihedralGroup.sr (0 : ZMod 0)) ^ (2 : ℕ) = 1 := by simp [sq, DihedralGroup.sr_mul_sr]
  have hval : DihedralGroup.r (1 : ZMod 0) * DihedralGroup.sr 0 *
      (DihedralGroup.r (1 : ZMod 0))⁻¹ = DihedralGroup.sr (-2 : ZMod 0) := by
    simp [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]; ring_nf
  rw [hval] at hm
  rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, zpow_mul, zpow_ofNat, hsq, one_zpow] at hm; cases hm
  · rw [zpow_add, zpow_mul, zpow_ofNat, hsq, one_zpow, one_mul, zpow_one] at hm; simp at hm

private theorem zmodTwo_exists_addEquiv {x y : ℕ → ZMod 2} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ e : (ℕ → ZMod 2) ≃+ (ℕ → ZMod 2), e x = y := by
  have hadd : ∀ a : ZMod 2, a + a = 0 := by decide
  have hne : ∀ z : ℕ → ZMod 2, z ≠ 0 → ∃ i, z i = 1 := fun z hz => by
    by_contra hall; push Not at hall
    exact hz (funext fun i => (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (z i) |>.resolve_right
      (hall i))
  obtain ⟨i, hi⟩ := hne x hx; obtain ⟨j, hj⟩ := hne y hy
  let swapE : (ℕ → ZMod 2) ≃+ (ℕ → ZMod 2) :=
    { toFun := fun v k => v (Equiv.swap i j k), invFun := fun v k => v (Equiv.swap i j k),
      left_inv := fun _ => funext fun _ => by simp, right_inv := fun _ => funext fun _ => by simp,
      map_add' := fun _ _ => rfl }
  have hx' : swapE x j = 1 := by simp [swapE, hi]
  have hw : (y + swapE x) j = 0 := by rw [Pi.add_apply, hj, hx']; decide
  let transE : (ℕ → ZMod 2) ≃+ (ℕ → ZMod 2) :=
    { toFun := fun v k => v k + v j * (y + swapE x) k
      invFun := fun v k => v k + v j * (y + swapE x) k
      left_inv := fun _ => funext fun _ => by simp only [hw, mul_zero, add_zero, add_assoc, hadd]
      right_inv := fun _ => funext fun _ => by simp only [hw, mul_zero, add_zero, add_assoc, hadd]
      map_add' := fun _ _ => funext fun _ => by simp only [Pi.add_apply]; ring }
  refine ⟨swapE.trans transE, funext fun k => ?_⟩
  simp only [AddEquiv.trans_apply, transE, AddEquiv.coe_mk, Equiv.coe_fn_mk, Pi.add_apply, hx',
    one_mul]
  calc swapE x k + (y k + swapE x k) = y k + (swapE x k + swapE x k) := by ring
    _ = y k := by rw [hadd, add_zero]

/-- In `G = Multiplicative (ℕ → ZMod 2)`, `ch(G) = 2` while `n(G) = 0`, showing
`[Finite {H : Subgroup G // H.Normal}]` is necessary for
`characteristicSubgroupCount_le_normalSubgroupCount`. -/
example :
    characteristicSubgroupCount (Multiplicative (ℕ → ZMod 2)) = 2 ∧
      normalSubgroupCount (Multiplicative (ℕ → ZMod 2)) = 0 := by
  let b : ℕ → ℕ → ZMod 2 := fun n => Pi.single (M := fun _ => ZMod 2) n 1
  have : Infinite {H : Subgroup (Multiplicative (ℕ → ZMod 2)) // H.Normal} :=
    Infinite.of_injective (fun n =>
      (⟨Subgroup.zpowers (Multiplicative.ofAdd (b n)), inferInstance⟩ :
        {H : Subgroup (Multiplicative (ℕ → ZMod 2)) // H.Normal})) fun m n hmn => by
      have hval : Subgroup.zpowers (Multiplicative.ofAdd (b m)) =
          Subgroup.zpowers (Multiplicative.ofAdd (b n)) := by simpa [Subtype.ext_iff] using hmn
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hval ▸ Subgroup.mem_zpowers _)
      have hk' : k • b n = b m := by simpa [← ofAdd_zsmul] using hk
      by_contra hne
      have h0 : (k • b n) m = 0 := by simp [b, Pi.single_eq_of_ne hne]
      rw [hk'] at h0; simp [b] at h0
  refine ⟨?_, by rw [normalSubgroupCount, Nat.card_eq_zero_of_infinite]⟩
  rw [characteristicSubgroupCount, Nat.card_eq_two_iff]
  refine ⟨⟨⊥, inferInstance⟩, ⟨⊤, inferInstance⟩, fun h => ?_, ?_⟩
  · have hval : (⊥ : Subgroup (Multiplicative (ℕ → ZMod 2))) = ⊤ := congrArg Subtype.val h
    have hmem : Multiplicative.ofAdd (fun _ : ℕ => (1 : ZMod 2)) ∈
        (⊥ : Subgroup (Multiplicative (ℕ → ZMod 2))) := hval.symm ▸ Subgroup.mem_top _
    exact one_ne_zero (congrFun (congrArg Multiplicative.toAdd (Subgroup.mem_bot.mp hmem)) 0)
  · ext ⟨H, hH⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true, Subtype.mk.injEq]
    by_cases hbot : H = ⊥
    · exact Or.inl hbot
    · refine Or.inr (eq_top_iff.mpr fun y _ => ?_)
      by_cases hy : y = 1
      · exact hy ▸ H.one_mem
      · obtain ⟨x, hxH, hx1⟩ : ∃ x ∈ H, x ≠ 1 := by
          by_contra hall; push Not at hall
          exact hbot (le_antisymm (fun x hx => Subgroup.mem_bot.mpr (hall x hx)) bot_le)
        obtain ⟨e, he⟩ := zmodTwo_exists_addEquiv (x := Multiplicative.toAdd x)
          (y := Multiplicative.toAdd y) hx1 hy
        rw [← Subgroup.characteristic_iff_map_eq.mp hH e.toMultiplicative]
        exact ⟨x, hxH, congrArg Multiplicative.ofAdd he⟩

end Sharpness

end TauCeti
