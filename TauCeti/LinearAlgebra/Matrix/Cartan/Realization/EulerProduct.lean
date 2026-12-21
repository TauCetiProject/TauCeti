/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Weight
public import TauCeti.LinearAlgebra.Matrix.Cartan.Realization.CharacterRing

import TauCeti.RingTheory.HahnSeries.Multiplication

/-!
# Partition functions and Euler products in the character ring

Let `R` be a realization over a field of characteristic zero, with a finite index set and positive
root cone `Q₊`, and let `w : σ → H*` be a family of nonzero elements of `Q₊` such that only finitely
many `w i` lie below any given weight (`TauCeti.CartanRealization.IsPartitionFamily`). The
family may be infinite. The
positive roots of a Kac–Moody algebra, each repeated as often as its multiplicity, form such a
family, and this file supplies the two characters attached to it, with coefficients in any
commutative ring `S`.

The **partition series** `∑_ν p(ν) e^{-ν}` counts, at `e^{-ν}`, the ways `p(ν)` of writing `ν` as
`∑ᵢ nᵢ wᵢ` (`Finsupp.weight w n`) with natural coefficients. The **Euler product**
`∏ᵢ (1 - e^{-wᵢ})` is an infinite product, defined coefficientwise: its coefficient at `e^{-ν}` is
that of the finite product over the finitely many `i` with `wᵢ ≤ ν`, and any larger finite product
has the same coefficient there (`TauCeti.CartanRealization.coeff_eulerProduct`). The two are
inverse to each other (`TauCeti.CartanRealization.partitionSeries_mul_eulerProduct`), so the Euler
product is a unit of the character ring. For the positive roots of a Kac–Moody algebra this is the
identity `∏_{α > 0} (1 - e^{-α})^{-mult α} = ∑_ν P(ν) e^{-ν}` with Kostant's partition function
`P`, which gives the character of a Verma module.

## Main definitions

* `TauCeti.CartanRealization.IsPartitionFamily R w`: `w` is a locally finite family of nonzero
  elements of `Q₊`.
* `TauCeti.CartanRealization.partitionSeries S hw`: the partition series `∑_ν p(ν) e^{-ν}`.
* `TauCeti.CartanRealization.eulerProduct S hw`: the Euler product `∏ᵢ (1 - e^{-wᵢ})`.

## Main results

* `TauCeti.CartanRealization.IsPartitionFamily.finite_setOf_weight_eq`: in characteristic zero,
  every weight has only finitely many partitions.
* `TauCeti.CartanRealization.coeff_partitionSeries`: the coefficients of the partition series.
* `TauCeti.CartanRealization.coeff_eulerProduct`: the Euler product agrees at `e^{-ν}` with every
  finite product containing the factors of the `wᵢ ≤ ν`.
* `TauCeti.CartanRealization.support_partitionSeries_subset` and
  `TauCeti.CartanRealization.support_eulerProduct_subset`: both series are supported in `-Q₊`.
* `TauCeti.CartanRealization.partitionSeries_mul_eulerProduct`,
  `TauCeti.CartanRealization.isUnit_eulerProduct` and
  `TauCeti.CartanRealization.ringInverse_eulerProduct`: the Euler product is a unit, with inverse
  the partition series.

## Implementation notes

The inversion multiplies the partition series by the factors `1 - e^{-wᵢ}` one at a time; each
factor removes the index `i` from the partitions. This recursion on the set of excluded indices
adapts the recursion `TauCeti.kostantPartitionOn_eq_erase_add_sub_root` for finite root systems,
which recurses on the set of allowed roots instead.

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, §9.7 (the algebra `ℰ` of formal
  characters, and the character of a Verma module as an inverted Euler product).
-/

public section

open Module TauCeti.ConeExponent

namespace TauCeti.CartanRealization

variable {I K H : Type*} [Field K] [AddCommGroup H] [Module K H] {A : Matrix I I K}
  {R : CartanRealization A H}

variable (R) in
/-- A family `w : σ → H*` of weights **whose partitions are counted in the character ring**:
every `w i` is a nonzero element of the positive root cone `Q₊`, and only finitely many `w i` lie
below any given weight. Then, in characteristic zero, every weight has finitely many partitions
`∑ᵢ nᵢ wᵢ` (`TauCeti.CartanRealization.IsPartitionFamily.finite_setOf_weight_eq`). The positive
roots of a Kac–Moody algebra, each repeated as often as its multiplicity, form such a family. -/
structure IsPartitionFamily {σ : Type*} (w : σ → Dual K H) : Prop where
  mem_posRootCone (i : σ) : w i ∈ R.posRootCone
  ne_zero (i : σ) : w i ≠ 0
  finite_setOf_sub_mem (ν : Dual K H) : {i | ν - w i ∈ R.posRootCone}.Finite

variable {σ : Type*} {w : σ → Dual K H}

/-! ### Partitions -/

private theorem weight_mem_posRootCone (hw : R.IsPartitionFamily w) (n : σ →₀ ℕ) :
    Finsupp.weight w n ∈ R.posRootCone :=
  Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hw.mem_posRootCone i)

/-- Removing part of a partition leaves an element of `Q₊`. -/
private theorem weight_sub_weight_mem (hw : R.IsPartitionFamily w) {m n : σ →₀ ℕ} (hmn : m ≤ n) :
    Finsupp.weight w n - Finsupp.weight w m ∈ R.posRootCone := by
  rw [← add_tsub_cancel_of_le hmn, map_add, add_sub_cancel_left]
  exact weight_mem_posRootCone hw _

/-- If `n` is a partition of `ν` using `w i`, then `ν - w i ∈ Q₊`. -/
private theorem sub_mem_of_ne_zero (hw : R.IsPartitionFamily w) {n : σ →₀ ℕ} {ν : Dual K H}
    (hn : Finsupp.weight w n = ν) {i : σ} (hi : n i ≠ 0) : ν - w i ∈ R.posRootCone := by
  rw [← hn, ← Finsupp.weight_sub_single_add hi, add_sub_cancel_right]
  exact weight_mem_posRootCone hw _

open Classical in
/-- A weight `ν` has no partition avoiding every `i` with `w i ≤ ν`, except the empty partition
of `0`. -/
private theorem card_avoiding_of_forall (hw : R.IsPartitionFamily w) {F : Finset σ}
    {ν : Dual K H} (hF : ∀ i, ν - w i ∈ R.posRootCone → i ∈ F) :
    Nat.card {n : σ →₀ ℕ // Disjoint n.support F ∧ Finsupp.weight w n = ν} =
      if ν = 0 then 1 else 0 := by
  have h : ∀ n : σ →₀ ℕ, (Disjoint n.support F ∧ Finsupp.weight w n = ν) ↔ n = 0 ∧ ν = 0 := by
    refine fun n ↦ ⟨fun ⟨hd, hn⟩ ↦ ?_, fun ⟨hn, hν⟩ ↦ by simp [hn, hν]⟩
    obtain rfl : n = 0 := by
      ext i
      by_contra hi
      exact Finset.disjoint_left.mp hd (Finsupp.mem_support_iff.mpr hi)
        (hF i (sub_mem_of_ne_zero hw hn hi))
    exact ⟨rfl, by simpa using hn.symm⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight h)]
  split_ifs with hν <;> simp [hν]

variable [CharZero K]

/-- **Every weight has only finitely many partitions** by a partition family, in characteristic
zero. -/
theorem IsPartitionFamily.finite_setOf_weight_eq (hw : R.IsPartitionFamily w) (ν : Dual K H) :
    {n : σ →₀ ℕ | Finsupp.weight w n = ν}.Finite := by
  set D := {α | α ∈ R.posRootCone ∧ ν - α ∈ R.posRootCone}
  have hD : D.Finite := R.finite_setOf_mem_posRootCone_sub_mem ν
  set F := {i | ν - w i ∈ R.posRootCone}
  have : Finite F := (hw.finite_setOf_sub_mem ν).to_subtype
  -- A partition is determined by its parts `nᵢ wᵢ ∈ D` at the finitely many `i ∈ F`.
  have hpart : ∀ n : σ →₀ ℕ, Finsupp.weight w n = ν → ∀ i, n i • w i ∈ D := by
    intro n hn i
    refine ⟨Submodule.smul_mem _ _ (hw.mem_posRootCone i), ?_⟩
    have h := weight_sub_weight_mem hw (Finsupp.single_le_iff.mpr le_rfl :
      Finsupp.single i (n i) ≤ n)
    rwa [hn, Finsupp.weight_single] at h
  have hfin : ∀ i : F, {k : ℕ | k • w i ∈ D}.Finite := fun i ↦
    hD.preimage fun a _ b _ hab ↦ Nat.cast_injective (R := K) (smul_left_injective K
      (hw.ne_zero i) (by simpa only [Nat.cast_smul_eq_nsmul] using hab))
  refine Set.Finite.of_finite_image (f := fun (n : σ →₀ ℕ) (i : F) ↦ n i)
    ((Set.Finite.pi hfin).subset ?_) ?_
  · rintro _ ⟨n, hn, rfl⟩ i -
    exact hpart n hn i
  · intro n hn m hm h
    ext i
    by_cases hi : i ∈ F
    · exact congrFun h ⟨i, hi⟩
    · rw [not_ne_iff.mp (mt (sub_mem_of_ne_zero hw hn) hi),
        not_ne_iff.mp (mt (sub_mem_of_ne_zero hw hm) hi)]

private theorem finite_avoiding (hw : R.IsPartitionFamily w) (F : Finset σ) (ν : Dual K H) :
    Finite {n : σ →₀ ℕ // Disjoint n.support F ∧ Finsupp.weight w n = ν} :=
  have := (hw.finite_setOf_weight_eq ν).to_subtype
  Finite.of_injective
    (fun n ↦ (⟨n.val, n.property.2⟩ : {n : σ →₀ ℕ | Finsupp.weight w n = ν}))
    fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h :)

/-- Splitting the partitions avoiding `F` according to whether they use `i`: those that do not
avoid `insert i F`, and removing one copy of `w i` from the others is a bijection onto the
partitions of `ν - w i` avoiding `F`. This adapts the recursion
`TauCeti.kostantPartitionOn_eq_erase_add_sub_root` in the set of allowed roots of a finite root
system to the set `F` of excluded indices. -/
private theorem card_avoiding_eq_add [DecidableEq σ] (hw : R.IsPartitionFamily w)
    {F : Finset σ} {i : σ} (hi : i ∉ F) (ν : Dual K H) :
    Nat.card {n : σ →₀ ℕ // Disjoint n.support F ∧ Finsupp.weight w n = ν} =
      Nat.card {n : σ →₀ ℕ // Disjoint n.support (insert i F) ∧ Finsupp.weight w n = ν} +
      Nat.card {n : σ →₀ ℕ // Disjoint n.support F ∧ Finsupp.weight w n = ν - w i} := by
  have := finite_avoiding hw (insert i F) ν
  have := finite_avoiding hw F (ν - w i)
  -- The partitions not using `i` are those avoiding `insert i F`.
  let e₁ : {n : {n : σ →₀ ℕ // Disjoint n.support F ∧ Finsupp.weight w n = ν} // n.val i = 0} ≃
      {n : σ →₀ ℕ // Disjoint n.support (insert i F) ∧ Finsupp.weight w n = ν} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter _ fun n : σ →₀ ℕ ↦ n i = 0).trans
      (Equiv.subtypeEquivRight fun n ↦ by
        rw [Finset.disjoint_insert_right, Finsupp.notMem_support_iff]
        tauto)
  -- Removing one copy of `w i` from the partitions using `i`.
  let e₂ : {n : {n : σ →₀ ℕ // Disjoint n.support F ∧ Finsupp.weight w n = ν} // ¬n.val i = 0} ≃
      {n : σ →₀ ℕ // Disjoint n.support F ∧ Finsupp.weight w n = ν - w i} :=
    { toFun := fun n ↦ ⟨n.val.val - Finsupp.single i 1,
        n.val.property.1.mono_left Finsupp.support_tsub,
        eq_sub_of_add_eq ((Finsupp.weight_sub_single_add n.property).trans n.val.property.2)⟩
      invFun := fun n ↦ ⟨⟨n.val + Finsupp.single i 1, by
          rw [Finsupp.support_add_eq_union, Finset.disjoint_union_left]
          exact ⟨n.property.1, Finset.disjoint_left.mpr fun j hj hjF ↦
            hi (Finset.mem_singleton.mp (Finsupp.support_single_subset hj) ▸ hjF)⟩, by
          rw [map_add, n.property.2, Finsupp.weight_single, one_smul, sub_add_cancel]⟩, by simp⟩
      left_inv := fun n ↦ Subtype.ext (Subtype.ext (Finsupp.sub_add_single_one_cancel n.property))
      right_inv := fun n ↦ Subtype.ext (add_tsub_cancel_right _ _) }
  rw [← Nat.card_sum]
  exact Nat.card_congr ((Equiv.sumCompl _).symm.trans (e₁.sumCongr e₂))

/-! ### Supports in the negative cone -/

section Support

variable {S : Type*}

/-- The exponent of `μ` lies in `Ici 0`, the negative cone `-Q₊`, exactly when `-μ ∈ Q₊`. -/
private theorem toConeExponent_mem_Ici_zero_iff {μ : Dual K H} :
    (toConeExponent μ : R.CharacterExponent) ∈ Set.Ici 0 ↔ -μ ∈ R.posRootCone := by
  rw [mem_Ici_iff, ofConeExponent_zero, ofConeExponent_toConeExponent, zero_sub,
    Submodule.mem_toAddSubmonoid]

private theorem support_one_subset_Ici_zero [Semiring S] :
    (1 : R.CharacterRing S).support ⊆ Set.Ici 0 := by
  rw [← HahnSeries.single_zero_one]
  exact HahnSeries.support_single_subset.trans (by simp)

private theorem support_mul_subset_Ici_zero [Semiring S] {f g : R.CharacterRing S}
    (hf : f.support ⊆ Set.Ici 0) (hg : g.support ⊆ Set.Ici 0) :
    (f * g).support ⊆ Set.Ici 0 := fun k hk ↦ by
  simpa using HahnSeries.add_le_of_mem_support_mul (a := 0) (b := 0) (fun i hi ↦ hf hi)
    (fun j hj ↦ hg hj) k hk

private theorem support_one_sub_formalExp_neg_subset [Ring S] {β : Dual K H}
    (hβ : β ∈ R.posRootCone) :
    (1 - R.formalExp S (.ofAdd (-β))).support ⊆ Set.Ici 0 := by
  refine (HahnSeries.support_sub_subset _ _).trans (Set.union_subset ?_ ?_)
  · exact support_one_subset_Ici_zero
  · rw [formalExp_ofAdd]
    refine HahnSeries.support_single_subset.trans (Set.singleton_subset_iff.mpr ?_)
    exact toConeExponent_mem_Ici_zero_iff.mpr (by simpa using hβ)

variable [CommRing S]

private theorem support_prod_subset (hw : R.IsPartitionFamily w) (s : Finset σ) :
    (∏ i ∈ s, (1 - R.formalExp S (.ofAdd (-w i)))).support ⊆ Set.Ici 0 :=
  Finset.prod_induction _ (fun f : R.CharacterRing S ↦ f.support ⊆ Set.Ici 0)
    (fun _ _ ↦ support_mul_subset_Ici_zero)
    support_one_subset_Ici_zero
    fun i _ ↦ support_one_sub_formalExp_neg_subset (hw.mem_posRootCone i)

/-- Multiplying a series supported in `-Q₊` by factors `1 - e^{-wᵢ}` with `wᵢ ≰ ν` does not change
its coefficient at `e^{-ν}`. -/
private theorem coeff_mul_prod_of_forall (hw : R.IsPartitionFamily w) {f : R.CharacterRing S}
    (hf : f.support ⊆ Set.Ici 0) {ν : Dual K H} {t : Finset σ}
    (ht : ∀ i ∈ t, ν - w i ∉ R.posRootCone) :
    (f * ∏ i ∈ t, (1 - R.formalExp S (.ofAdd (-w i)))).coeff (toConeExponent (-ν)) =
      f.coeff (toConeExponent (-ν)) := by
  classical
  induction t using Finset.induction_on generalizing f with
  | empty => rw [Finset.prod_empty, mul_one]
  | insert i t hit ih =>
    rw [Finset.prod_insert hit, ← mul_assoc,
      ih (support_mul_subset_Ici_zero hf (support_one_sub_formalExp_neg_subset
        (hw.mem_posRootCone i))) fun j hj ↦ ht j (Finset.mem_insert_of_mem hj),
      mul_sub, mul_one, HahnSeries.coeff_sub, formalExp_ofAdd, HahnSeries.coeff_mul_single,
      ← toConeExponent_sub, mul_one]
    have h₀ : f.coeff (toConeExponent (-ν - -w i)) = 0 := by
      by_contra hx
      exact ht i (Finset.mem_insert_self i t) (by
        simpa [neg_add_eq_sub] using
          toConeExponent_mem_Ici_zero_iff.mp (hf ((HahnSeries.mem_support _ _).mpr hx)))
    rw [h₀, sub_zero]

end Support

variable [Finite I] (S : Type*)

/-! ### The partition series -/

section PartitionSeries

variable [Semiring S]

/-- The series of the partitions avoiding the indices in `F`, an auxiliary interpolation between
the partition series (`F = ∅`) and `1` (`F` containing every `i` with `w i ≤ ν`, at `e^{-ν}`). -/
private noncomputable def avoidingSeries (hw : R.IsPartitionFamily w) (F : Finset σ) :
    R.CharacterRing S :=
  HahnSeries.ofConeBounded (hC := R.isPointed_posRootCone)
    (fun μ ↦ (Nat.card {n : σ →₀ ℕ // Disjoint n.support F ∧ Finsupp.weight w n = -μ} : S))
    {0} fun μ hμ ↦ by
    obtain ⟨⟨n, -, hn⟩⟩ := (Nat.card_ne_zero.mp fun h ↦ hμ (by rw [h, Nat.cast_zero])).1
    exact ⟨0, Finset.mem_singleton_self 0, by
      simpa [Submodule.mem_toAddSubmonoid, ← hn] using weight_mem_posRootCone hw n⟩

private theorem coeff_avoidingSeries (hw : R.IsPartitionFamily w) (F : Finset σ)
    (μ : Dual K H) :
    (avoidingSeries S hw F).coeff (toConeExponent μ) =
      Nat.card {n : σ →₀ ℕ // Disjoint n.support F ∧ Finsupp.weight w n = -μ} :=
  HahnSeries.coeff_ofConeBounded _ _ _ μ

/-- The **partition series** `∑_ν p(ν) e^{-ν}` of a family `w` of weights, where `p(ν)` is the
number of ways of writing `ν = ∑ᵢ nᵢ wᵢ` with natural coefficients `n : σ →₀ ℕ`
(`TauCeti.CartanRealization.coeff_partitionSeries`). -/
noncomputable def partitionSeries (hw : R.IsPartitionFamily w) : R.CharacterRing S :=
  avoidingSeries S hw ∅

/-- The coefficient of the partition series at `e^μ` is the number of partitions of `-μ`. -/
@[simp]
theorem coeff_partitionSeries (hw : R.IsPartitionFamily w) (μ : Dual K H) :
    (partitionSeries S hw).coeff (toConeExponent μ) =
      Nat.card {n : σ →₀ ℕ // Finsupp.weight w n = -μ} := by
  simp [partitionSeries, coeff_avoidingSeries]

/-- The partition series is supported in the negative cone `-Q₊`. -/
theorem support_partitionSeries_subset (hw : R.IsPartitionFamily w) :
    (partitionSeries S hw).support ⊆ Set.Ici 0 := by
  intro x hx
  rw [← toConeExponent_ofConeExponent x, toConeExponent_mem_Ici_zero_iff]
  rw [HahnSeries.mem_support, ← toConeExponent_ofConeExponent x, coeff_partitionSeries] at hx
  obtain ⟨⟨n, hn⟩⟩ := (Nat.card_ne_zero.mp fun h ↦ hx (by rw [h, Nat.cast_zero])).1
  exact hn ▸ weight_mem_posRootCone hw n

end PartitionSeries

variable [CommRing S]

/-- Multiplying by `1 - e^{-wᵢ}` removes the index `i` from the partitions. -/
private theorem avoidingSeries_mul_one_sub [DecidableEq σ] (hw : R.IsPartitionFamily w)
    {F : Finset σ} {i : σ} (hi : i ∉ F) :
    avoidingSeries S hw F * (1 - R.formalExp S (.ofAdd (-w i))) =
      avoidingSeries S hw (insert i F) := by
  ext x
  rw [← toConeExponent_ofConeExponent x]
  generalize x.ofConeExponent = μ
  rw [mul_sub, mul_one, HahnSeries.coeff_sub, formalExp_ofAdd, HahnSeries.coeff_mul_single,
    ← toConeExponent_sub, mul_one]
  have e : -(μ - -w i) = -μ - w i := by abel
  simp only [coeff_avoidingSeries]
  rw [card_avoiding_eq_add hw hi (-μ), e, Nat.cast_add, add_sub_cancel_right]

private theorem avoidingSeries_empty_mul_prod (hw : R.IsPartitionFamily w) (s : Finset σ) :
    avoidingSeries S hw ∅ * ∏ i ∈ s, (1 - R.formalExp S (.ofAdd (-w i))) =
      avoidingSeries S hw s := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, mul_one]
  | insert i s his ih =>
    rw [Finset.prod_insert his, mul_comm (1 - _), ← mul_assoc, ih,
      avoidingSeries_mul_one_sub S hw his]

/-! ### The Euler product -/

section EulerProduct

/-- The **Euler product** `∏ᵢ (1 - e^{-wᵢ})` of a family `w` whose partitions are counted. Its
coefficient at `e^{-ν}` is that of the finite product over the finitely many `i` with `wᵢ ≤ ν`;
every finite product containing these factors has the same coefficient there
(`TauCeti.CartanRealization.coeff_eulerProduct`). -/
noncomputable def eulerProduct (hw : R.IsPartitionFamily w) : R.CharacterRing S :=
  HahnSeries.ofConeBounded (hC := R.isPointed_posRootCone)
    (fun μ ↦ (∏ i ∈ (hw.finite_setOf_sub_mem (-μ)).toFinset,
      (1 - R.formalExp S (.ofAdd (-w i)))).coeff (toConeExponent μ)) {0} fun μ hμ ↦
    ⟨0, Finset.mem_singleton_self 0, by
      simpa [Submodule.mem_toAddSubmonoid] using toConeExponent_mem_Ici_zero_iff.mp
        (support_prod_subset hw _ (HahnSeries.mem_support _ _ |>.mpr hμ))⟩

/-- The Euler product is supported in the negative cone `-Q₊`. -/
theorem support_eulerProduct_subset (hw : R.IsPartitionFamily w) :
    (eulerProduct S hw).support ⊆ Set.Ici 0 := by
  intro x hx
  rw [HahnSeries.mem_support, ← toConeExponent_ofConeExponent x, eulerProduct,
    HahnSeries.coeff_ofConeBounded] at hx
  rw [← toConeExponent_ofConeExponent x]
  exact support_prod_subset hw _ ((HahnSeries.mem_support _ _).mpr hx)

omit [Finite I] in
/-- Two finite products containing the factors of all `wᵢ ≤ ν` agree at `e^{-ν}`. -/
private theorem coeff_prod_eq_of_subset (hw : R.IsPartitionFamily w) {ν : Dual K H}
    {s u : Finset σ} (hus : u ⊆ s) (hu : ∀ i, ν - w i ∈ R.posRootCone → i ∈ u) :
    (∏ i ∈ s, (1 - R.formalExp S (.ofAdd (-w i)))).coeff (toConeExponent (-ν)) =
      (∏ i ∈ u, (1 - R.formalExp S (.ofAdd (-w i)))).coeff (toConeExponent (-ν)) := by
  classical
  rw [← Finset.prod_sdiff hus, mul_comm]
  exact coeff_mul_prod_of_forall hw (support_prod_subset hw u)
    fun i hi h ↦ (Finset.mem_sdiff.mp hi).2 (hu i h)

/-- **The Euler product is computed by finite products**: its coefficient at `e^{-ν}` is that of
any finite product `∏_{i ∈ s} (1 - e^{-wᵢ})` whose index set `s` contains every `i` with
`wᵢ ≤ ν`. -/
theorem coeff_eulerProduct (hw : R.IsPartitionFamily w) {ν : Dual K H} {s : Finset σ}
    (hs : ∀ i, ν - w i ∈ R.posRootCone → i ∈ s) :
    (eulerProduct S hw).coeff (toConeExponent (-ν)) =
      (∏ i ∈ s, (1 - R.formalExp S (.ofAdd (-w i)))).coeff (toConeExponent (-ν)) := by
  classical
  have h₀ : ∀ i, ν - w i ∈ R.posRootCone → i ∈ (hw.finite_setOf_sub_mem (-(-ν))).toFinset :=
    fun i hi ↦ by simpa using hi
  rw [eulerProduct, HahnSeries.coeff_ofConeBounded,
    coeff_prod_eq_of_subset S hw Finset.inter_subset_left fun i hi ↦
      Finset.mem_inter.mpr ⟨h₀ i hi, hs i hi⟩,
    coeff_prod_eq_of_subset S hw Finset.inter_subset_right fun i hi ↦
      Finset.mem_inter.mpr ⟨h₀ i hi, hs i hi⟩]

/-- **The partition series inverts the Euler product**:
`(∑_ν p(ν) e^{-ν}) ∏ᵢ (1 - e^{-wᵢ}) = 1`. -/
theorem partitionSeries_mul_eulerProduct (hw : R.IsPartitionFamily w) :
    partitionSeries S hw * eulerProduct S hw = 1 := by
  ext x
  rw [← toConeExponent_ofConeExponent x, ← neg_neg x.ofConeExponent]
  generalize -x.ofConeExponent = ν
  -- At `e^{-ν}` only the factors of the finitely many `wᵢ ≤ ν` matter.
  set s := (hw.finite_setOf_sub_mem ν).toFinset
  have hs : ∀ i, ν - w i ∈ R.posRootCone → i ∈ s := fun i hi ↦ by simpa [s] using hi
  have hagree : ∀ j ≤ (toConeExponent (-ν) : R.CharacterExponent),
      (eulerProduct S hw).coeff j = (∏ i ∈ s, (1 - R.formalExp S (.ofAdd (-w i)))).coeff j := by
    intro j hj
    obtain ⟨γ, rfl⟩ : ∃ γ : Dual K H, j = toConeExponent (-γ) := ⟨-j.ofConeExponent, by simp⟩
    rw [toConeExponent_le_toConeExponent_iff, neg_sub_neg] at hj
    exact coeff_eulerProduct S hw fun i hi ↦ hs i (sub_add_sub_cancel ν γ (w i) ▸ add_mem hj hi)
  rw [HahnSeries.coeff_mul_eq_of_forall_le (fun i hi ↦ support_partitionSeries_subset S hw hi)
      hagree, partitionSeries, avoidingSeries_empty_mul_prod, coeff_avoidingSeries, neg_neg,
    card_avoiding_of_forall hw hs, HahnSeries.coeff_one]
  have h₀ : (toConeExponent ν : R.CharacterExponent) = 0 ↔ ν = 0 := by
    rw [← toConeExponent_zero, ConeExponent.ext_iff, ofConeExponent_toConeExponent,
      ofConeExponent_toConeExponent]
  rcases eq_or_ne ν 0 with rfl | hν
  · simp
  · simp [hν, h₀]

/-- The Euler product is a unit of the character ring. -/
theorem isUnit_eulerProduct (hw : R.IsPartitionFamily w) : IsUnit (eulerProduct S hw) :=
  IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans (partitionSeries_mul_eulerProduct S hw))

/-- The inverse of the Euler product is the partition series:
`∏ᵢ (1 - e^{-wᵢ})⁻¹ = ∑_ν p(ν) e^{-ν}`. -/
theorem ringInverse_eulerProduct (hw : R.IsPartitionFamily w) :
    Ring.inverse (eulerProduct S hw) = partitionSeries S hw := by
  calc Ring.inverse (eulerProduct S hw)
      = Ring.inverse (eulerProduct S hw) * (eulerProduct S hw * partitionSeries S hw) := by
        rw [mul_comm (eulerProduct S hw), partitionSeries_mul_eulerProduct, mul_one]
    _ = partitionSeries S hw := Ring.inverse_mul_cancel_left _ _ (isUnit_eulerProduct S hw)

end EulerProduct

end TauCeti.CartanRealization
