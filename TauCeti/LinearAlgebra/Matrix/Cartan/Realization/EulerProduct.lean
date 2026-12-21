/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Realization.CharacterRing

import TauCeti.RingTheory.HahnSeries.Multiplication

/-!
# Partition functions and Euler products in the character ring

Let `R` be a realization over a field of characteristic zero, with a finite index set and positive
root cone `Q₊`, and let `w : σ → H*` be a family of nonzero elements of `Q₊` such that only finitely
many `w i` lie below any given weight (`TauCeti.CartanRealization.IsPartitionFamily`). The
family may be infinite. The
positive roots of a Kac–Moody algebra, each repeated as often as its multiplicity, form such a
family, and this file supplies the two characters attached to it.

The **partition series** `∑_ν p(ν) e^{-ν}` counts, at `e^{-ν}`, the ways `p(ν)` of writing `ν` as
`∑ᵢ nᵢ wᵢ` with natural coefficients. The **Euler product** `∏ᵢ (1 - e^{-wᵢ})` is an infinite
product, defined coefficientwise: its coefficient at `e^{-ν}` is that of the finite product over
the finitely many `i` with `wᵢ ≤ ν`, and any larger finite product has the same coefficient there
(`TauCeti.CartanRealization.coeff_eulerProduct`). The two are inverse to each other
(`TauCeti.CartanRealization.partitionSeries_mul_eulerProduct`), so the Euler product is a unit of
the character ring. For the positive roots of a Kac–Moody algebra this is the identity
`∏_{α > 0} (1 - e^{-α})^{-mult α} = ∑_ν P(ν) e^{-ν}` with Kostant's partition function `P`, which
gives the character of a Verma module.

## Main definitions

* `TauCeti.CartanRealization.IsPartitionFamily R w`: `w` is a locally finite family of nonzero
  elements of `Q₊`.
* `TauCeti.CartanRealization.partitionSeries hw`: the partition series `∑_ν p(ν) e^{-ν}`.
* `TauCeti.CartanRealization.eulerProduct hw`: the Euler product `∏ᵢ (1 - e^{-wᵢ})`.

## Main results

* `TauCeti.CartanRealization.finite_setOf_mem_posRootCone_sub_mem`: only finitely many elements
  of `Q₊` lie below a given weight.
* `TauCeti.CartanRealization.coeff_partitionSeries`: the coefficients of the partition series.
* `TauCeti.CartanRealization.coeff_eulerProduct`: the Euler product agrees at `e^{-ν}` with every
  finite product containing the factors of the `wᵢ ≤ ν`.
* `TauCeti.CartanRealization.partitionSeries_mul_eulerProduct`,
  `TauCeti.CartanRealization.isUnit_eulerProduct` and
  `TauCeti.CartanRealization.ringInverse_eulerProduct`: the Euler product is a unit, with inverse
  the partition series.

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
below any given weight. Then every weight has finitely many partitions `∑ᵢ nᵢ wᵢ`. The positive
roots of a Kac–Moody algebra, each repeated as often as its multiplicity, form such a family. -/
structure IsPartitionFamily {σ : Type*} (w : σ → Dual K H) : Prop where
  mem_posRootCone (i : σ) : w i ∈ R.posRootCone
  ne_zero (i : σ) : w i ≠ 0
  finite_setOf_sub_mem (ν : Dual K H) : {i | ν - w i ∈ R.posRootCone}.Finite

variable {σ : Type*} {w : σ → Dual K H}

/-! ### Partitions -/


private theorem sum_add_sum (w : σ → Dual K H) (m n : σ →₀ ℕ) :
    ((m + n).sum fun i k ↦ k • w i) = (m.sum fun i k ↦ k • w i) + n.sum fun i k ↦ k • w i :=
  Finsupp.sum_add_index' (fun _ ↦ zero_smul ℕ _) fun _ _ _ ↦ add_smul _ _ _

private theorem sum_mem_posRootCone (hw : R.IsPartitionFamily w) (n : σ →₀ ℕ) :
    (n.sum fun i k ↦ k • w i) ∈ R.posRootCone :=
  Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hw.mem_posRootCone i)

/-- Removing part of a partition leaves an element of `Q₊`. -/
private theorem sum_sub_sum_mem (hw : R.IsPartitionFamily w) {m n : σ →₀ ℕ} (hmn : m ≤ n) :
    (n.sum fun i k ↦ k • w i) - (m.sum fun i k ↦ k • w i) ∈ R.posRootCone := by
  rw [← add_tsub_cancel_of_le hmn, sum_add_sum, add_sub_cancel_left]
  exact sum_mem_posRootCone hw _

/-- If `n` is a partition of `ν` using `w i`, then `ν - w i ∈ Q₊`. -/
private theorem sub_mem_of_ne_zero (hw : R.IsPartitionFamily w) {n : σ →₀ ℕ} {ν : Dual K H}
    (hn : (n.sum fun i k ↦ k • w i) = ν) {i : σ} (hi : n i ≠ 0) : ν - w i ∈ R.posRootCone := by
  have h := sum_sub_sum_mem hw (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
  rwa [hn, Finsupp.sum_single_index (zero_smul ℕ (w i)), one_smul] at h

open Classical in
/-- A weight `ν` has no partition avoiding every `i` with `w i ≤ ν`, except the empty partition
of `0`. -/
private theorem card_avoiding_of_forall (hw : R.IsPartitionFamily w) {F : Finset σ}
    {ν : Dual K H} (hF : ∀ i, ν - w i ∈ R.posRootCone → i ∈ F) :
    Nat.card {n : σ →₀ ℕ // Disjoint n.support F ∧ (n.sum fun j k ↦ k • w j) = ν} =
      if ν = 0 then 1 else 0 := by
  have h : ∀ n : σ →₀ ℕ, (Disjoint n.support F ∧ (n.sum fun j k ↦ k • w j) = ν) ↔
      n = 0 ∧ ν = 0 := by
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

variable (R) in
/-- An element of `Q₊` has only finitely many elements of `Q₊` below it; a weight outside `Q₊`
has none. -/
theorem finite_setOf_mem_posRootCone_sub_mem (ν : Dual K H) :
    {α | α ∈ R.posRootCone ∧ ν - α ∈ R.posRootCone}.Finite := by
  by_cases hν : ν ∈ R.posRootCone
  · refine ((R.linearIndependent_nat_root.finite_natSpan_antidiagonal
      ⟨ν, R.posRootCone_def ▸ hν⟩).image fun p ↦ (p.1 : Dual K H)).subset ?_
    rintro α ⟨hα, hνα⟩
    exact ⟨(⟨α, R.posRootCone_def ▸ hα⟩, ⟨ν - α, R.posRootCone_def ▸ hνα⟩),
      Subtype.ext (add_sub_cancel α ν), rfl⟩
  · refine Set.finite_empty.subset fun α ⟨hα, hνα⟩ ↦ hν ?_
    simpa using add_mem hα hνα

/-- Every weight has only finitely many partitions. -/
private theorem finite_setOf_sum_eq (hw : R.IsPartitionFamily w) (ν : Dual K H) :
    {n : σ →₀ ℕ | (n.sum fun i k ↦ k • w i) = ν}.Finite := by
  set D := {α | α ∈ R.posRootCone ∧ ν - α ∈ R.posRootCone}
  have hD : D.Finite := R.finite_setOf_mem_posRootCone_sub_mem ν
  set F := {i | ν - w i ∈ R.posRootCone}
  have : Finite F := (hw.finite_setOf_sub_mem ν).to_subtype
  -- A partition is determined by its parts `nᵢ wᵢ ∈ D` at the finitely many `i ∈ F`.
  have hpart : ∀ n : σ →₀ ℕ, (n.sum fun i k ↦ k • w i) = ν → ∀ i, n i • w i ∈ D := by
    intro n hn i
    refine ⟨Submodule.smul_mem _ _ (hw.mem_posRootCone i), ?_⟩
    have h := sum_sub_sum_mem hw (Finsupp.single_le_iff.mpr le_rfl : Finsupp.single i (n i) ≤ n)
    rwa [hn, Finsupp.sum_single_index (zero_smul ℕ (w i))] at h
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
    Finite {n : σ →₀ ℕ // Disjoint n.support F ∧ (n.sum fun j k ↦ k • w j) = ν} :=
  have := (finite_setOf_sum_eq hw ν).to_subtype
  Finite.of_injective
    (fun n ↦ (⟨n.val, n.property.2⟩ : {n : σ →₀ ℕ | (n.sum fun j k ↦ k • w j) = ν}))
    fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h :)

/-- Splitting the partitions avoiding `F` according to whether they use `i`: those that do not
avoid `insert i F`, and removing one copy of `w i` from the others is a bijection onto the
partitions of `ν - w i` avoiding `F`. -/
private theorem card_avoiding_eq_add [DecidableEq σ] (hw : R.IsPartitionFamily w)
    {F : Finset σ} {i : σ} (hi : i ∉ F) (ν : Dual K H) :
    Nat.card {n : σ →₀ ℕ // Disjoint n.support F ∧ (n.sum fun j k ↦ k • w j) = ν} =
      Nat.card {n : σ →₀ ℕ // Disjoint n.support (insert i F) ∧
        (n.sum fun j k ↦ k • w j) = ν} +
      Nat.card {n : σ →₀ ℕ // Disjoint n.support F ∧ (n.sum fun j k ↦ k • w j) = ν - w i} := by
  have := finite_avoiding hw (insert i F) ν
  have := finite_avoiding hw F (ν - w i)
  -- The partitions not using `i` are those avoiding `insert i F`.
  let e₁ : {n : {n : σ →₀ ℕ // Disjoint n.support F ∧ (n.sum fun j k ↦ k • w j) = ν} //
      n.val i = 0} ≃
      {n : σ →₀ ℕ // Disjoint n.support (insert i F) ∧ (n.sum fun j k ↦ k • w j) = ν} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter _ fun n : σ →₀ ℕ ↦ n i = 0).trans
      (Equiv.subtypeEquivRight fun n ↦ by
        rw [Finset.disjoint_insert_right, Finsupp.notMem_support_iff]
        tauto)
  -- Removing one copy of `w i` from the partitions using `i`.
  let e₂ : {n : {n : σ →₀ ℕ // Disjoint n.support F ∧ (n.sum fun j k ↦ k • w j) = ν} //
      ¬n.val i = 0} ≃
      {n : σ →₀ ℕ // Disjoint n.support F ∧ (n.sum fun j k ↦ k • w j) = ν - w i} :=
    { toFun := fun n ↦ ⟨n.val.val - Finsupp.single i 1,
        n.val.property.1.mono_left Finsupp.support_tsub, by
        have h := sum_add_sum w (n.val.val - Finsupp.single i 1) (Finsupp.single i 1)
        rw [tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr
            (Nat.one_le_iff_ne_zero.mpr n.property)), n.val.property.2,
          Finsupp.sum_single_index (zero_smul ℕ (w i)), one_smul] at h
        rw [eq_sub_iff_add_eq]
        exact h.symm⟩
      invFun := fun n ↦ ⟨⟨n.val + Finsupp.single i 1, by
          refine Finset.disjoint_left.mpr fun j hj hjF ↦ ?_
          rcases Finset.mem_union.mp (Finsupp.support_add hj) with hj | hj
          · exact Finset.disjoint_left.mp n.property.1 hj hjF
          · exact hi (Finset.mem_singleton.mp (Finsupp.support_single_subset hj) ▸ hjF), by
          rw [sum_add_sum, n.property.2, Finsupp.sum_single_index (zero_smul ℕ (w i)),
            one_smul, sub_add_cancel]⟩, by simp⟩
      left_inv := fun n ↦ Subtype.ext (Subtype.ext (tsub_add_cancel_of_le
        (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr n.property))))
      right_inv := fun n ↦ Subtype.ext (add_tsub_cancel_right _ _) }
  rw [← Nat.card_sum]
  exact Nat.card_congr ((Equiv.sumCompl _).symm.trans (e₁.sumCongr e₂))

/-! ### Supports in the negative cone -/

section Support

/-- The exponent of `μ` lies in `Ici 0`, the negative cone `-Q₊`, exactly when `-μ ∈ Q₊`. -/
private theorem toConeExponent_mem_Ici_zero_iff {μ : Dual K H} :
    (toConeExponent μ : R.CharacterExponent) ∈ Set.Ici 0 ↔ -μ ∈ R.posRootCone := by
  rw [mem_Ici_iff, ofConeExponent_zero, ofConeExponent_toConeExponent, zero_sub,
    Submodule.mem_toAddSubmonoid]

private theorem support_mul_subset_Ici_zero {f g : R.CharacterRing ℤ}
    (hf : f.support ⊆ Set.Ici 0) (hg : g.support ⊆ Set.Ici 0) :
    (f * g).support ⊆ Set.Ici 0 := fun k hk ↦ by
  simpa using HahnSeries.add_le_of_mem_support_mul (a := 0) (b := 0) (fun i hi ↦ hf hi)
    (fun j hj ↦ hg hj) k hk

private theorem support_one_sub_formalExp_neg_subset {β : Dual K H}
    (hβ : β ∈ R.posRootCone) :
    (1 - R.formalExp ℤ (.ofAdd (-β))).support ⊆ Set.Ici 0 := by
  refine (HahnSeries.support_sub_subset _ _).trans (Set.union_subset ?_ ?_)
  · exact HahnSeries.support_one.subset.trans (by simp)
  · rw [formalExp_ofAdd]
    refine HahnSeries.support_single_subset.trans (Set.singleton_subset_iff.mpr ?_)
    exact toConeExponent_mem_Ici_zero_iff.mpr (by simpa using hβ)

private theorem support_prod_subset (hw : R.IsPartitionFamily w) (s : Finset σ) :
    (∏ i ∈ s, (1 - R.formalExp ℤ (.ofAdd (-w i)))).support ⊆ Set.Ici 0 :=
  Finset.prod_induction _ (fun f : R.CharacterRing ℤ ↦ f.support ⊆ Set.Ici 0)
    (fun _ _ ↦ support_mul_subset_Ici_zero)
    (HahnSeries.support_one.subset.trans (by simp))
    fun i _ ↦ support_one_sub_formalExp_neg_subset (hw.mem_posRootCone i)

/-- For `f` supported in `-Q₊`, the coefficient of `f g` at `e^{-ν}` only depends on the
coefficients of `g` at the `e^{-γ}` with `γ ≤ ν`. -/
private theorem coeff_mul_eq_of_forall {f : R.CharacterRing ℤ} (hf : f.support ⊆ Set.Ici 0)
    {g g' : R.CharacterRing ℤ} {ν : Dual K H}
    (h : ∀ γ, ν - γ ∈ R.posRootCone →
      g.coeff (toConeExponent (-γ)) = g'.coeff (toConeExponent (-γ))) :
    (f * g).coeff (toConeExponent (-ν)) = (f * g').coeff (toConeExponent (-ν)) := by
  rw [← sub_eq_zero, ← HahnSeries.coeff_sub, ← mul_sub, HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij ↦ ?_
  obtain ⟨h₁, -, h₃⟩ := Finset.mem_antidiagonal.mp hij
  have h₀ := toConeExponent_mem_Ici_zero_iff.mp (toConeExponent_ofConeExponent ij.1 ▸ hf h₁)
  have hν : ν = -(ij.1.ofConeExponent + ij.2.ofConeExponent) := by
    rw [← ofConeExponent_add, h₃, ofConeExponent_toConeExponent, neg_neg]
  rw [HahnSeries.coeff_sub, ← toConeExponent_ofConeExponent ij.2, ← neg_neg ij.2.ofConeExponent,
    h _ (by rwa [hν, neg_add, sub_neg_eq_add, neg_add_cancel_right]), sub_self, mul_zero]

/-- Multiplying a series supported in `-Q₊` by factors `1 - e^{-wᵢ}` with `wᵢ ≰ ν` does not change
its coefficient at `e^{-ν}`. -/
private theorem coeff_mul_prod_of_forall (hw : R.IsPartitionFamily w) {f : R.CharacterRing ℤ}
    (hf : f.support ⊆ Set.Ici 0) {ν : Dual K H} {t : Finset σ}
    (ht : ∀ i ∈ t, ν - w i ∉ R.posRootCone) :
    (f * ∏ i ∈ t, (1 - R.formalExp ℤ (.ofAdd (-w i)))).coeff (toConeExponent (-ν)) =
      f.coeff (toConeExponent (-ν)) := by
  classical
  induction t using Finset.induction_on generalizing f with
  | empty => rw [Finset.prod_empty, mul_one]
  | insert i t hit ih =>
    rw [Finset.prod_insert hit, ← mul_assoc,
      ih (support_mul_subset_Ici_zero hf (support_one_sub_formalExp_neg_subset
        (hw.mem_posRootCone i))) fun j hj ↦ ht j (Finset.mem_insert_of_mem hj),
      mul_sub, mul_one, HahnSeries.coeff_sub, formalExp_ofAdd]
    have e : (toConeExponent (-ν) : R.CharacterExponent) =
        toConeExponent (w i - ν) + toConeExponent (-w i) := by
      rw [← toConeExponent_add]
      congr 1
      abel
    have h₀ : f.coeff (toConeExponent (w i - ν)) = 0 := by
      by_contra hx
      exact ht i (Finset.mem_insert_self i t) (by
        simpa using toConeExponent_mem_Ici_zero_iff.mp (hf ((HahnSeries.mem_support _ _).mpr hx)))
    rw [e, HahnSeries.coeff_mul_single_add, mul_one, ← e, h₀, sub_zero]

end Support

variable [Finite I]

/-! ### The partition series -/

section PartitionSeries

/-- The series of the partitions avoiding the indices in `F`, an auxiliary interpolation between
the partition series (`F = ∅`) and `1` (`F` containing every `i` with `w i ≤ ν`, at `e^{-ν}`). -/
private noncomputable def avoidingSeries (hw : R.IsPartitionFamily w) (F : Finset σ) :
    R.CharacterRing ℤ :=
  HahnSeries.ofConeBounded (hC := R.isPointed_posRootCone)
    (fun μ ↦ (Nat.card {n : σ →₀ ℕ // Disjoint n.support F ∧
      (n.sum fun i k ↦ k • w i) = -μ} : ℤ)) {0} fun μ hμ ↦ by
    obtain ⟨⟨n, -, hn⟩⟩ := (Nat.card_ne_zero.mp (Nat.cast_ne_zero.mp hμ)).1
    exact ⟨0, Finset.mem_singleton_self 0, by
      simpa [Submodule.mem_toAddSubmonoid, ← hn] using sum_mem_posRootCone hw n⟩

private theorem coeff_avoidingSeries (hw : R.IsPartitionFamily w) (F : Finset σ)
    (μ : Dual K H) :
    (avoidingSeries hw F).coeff (toConeExponent μ) =
      Nat.card {n : σ →₀ ℕ // Disjoint n.support F ∧ (n.sum fun i k ↦ k • w i) = -μ} :=
  HahnSeries.coeff_ofConeBounded _ _ _ μ

/-- Multiplying by `1 - e^{-wᵢ}` removes the index `i` from the partitions. -/
private theorem avoidingSeries_mul_one_sub [DecidableEq σ] (hw : R.IsPartitionFamily w)
    {F : Finset σ} {i : σ} (hi : i ∉ F) :
    avoidingSeries hw F * (1 - R.formalExp ℤ (.ofAdd (-w i))) =
      avoidingSeries hw (insert i F) := by
  ext x
  rw [← toConeExponent_ofConeExponent x]
  generalize x.ofConeExponent = μ
  rw [mul_sub, mul_one, HahnSeries.coeff_sub, formalExp_ofAdd]
  have e : (toConeExponent μ : R.CharacterExponent) =
      toConeExponent (μ + w i) + toConeExponent (-w i) := by
    rw [← toConeExponent_add, add_neg_cancel_right]
  rw [e, HahnSeries.coeff_mul_single_add, mul_one, ← e, coeff_avoidingSeries,
    coeff_avoidingSeries, coeff_avoidingSeries, card_avoiding_eq_add hw hi (-μ), neg_add',
    Nat.cast_add, add_sub_cancel_right]

private theorem avoidingSeries_empty_mul_prod (hw : R.IsPartitionFamily w) (s : Finset σ) :
    avoidingSeries hw ∅ * ∏ i ∈ s, (1 - R.formalExp ℤ (.ofAdd (-w i))) = avoidingSeries hw s := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, mul_one]
  | insert i s his ih =>
    rw [Finset.prod_insert his, mul_comm (1 - _), ← mul_assoc, ih,
      avoidingSeries_mul_one_sub hw his]

/-- The **partition series** `∑_ν p(ν) e^{-ν}` of a family `w` of weights, where `p(ν)` is the
number of ways of writing `ν = ∑ᵢ nᵢ wᵢ` with natural coefficients `n : σ →₀ ℕ`
(`TauCeti.CartanRealization.coeff_partitionSeries`). -/
noncomputable def partitionSeries (hw : R.IsPartitionFamily w) : R.CharacterRing ℤ :=
  HahnSeries.ofConeBounded (hC := R.isPointed_posRootCone)
    (fun μ ↦ (Nat.card {n : σ →₀ ℕ // (n.sum fun i k ↦ k • w i) = -μ} : ℤ)) {0} fun μ hμ ↦ by
    obtain ⟨⟨n, hn⟩⟩ := (Nat.card_ne_zero.mp (Nat.cast_ne_zero.mp hμ)).1
    exact ⟨0, Finset.mem_singleton_self 0, by
      simpa [Submodule.mem_toAddSubmonoid, ← hn] using sum_mem_posRootCone hw n⟩

/-- The coefficient of the partition series at `e^μ` is the number of partitions of `-μ`. -/
@[simp]
theorem coeff_partitionSeries (hw : R.IsPartitionFamily w) (μ : Dual K H) :
    (partitionSeries hw).coeff (toConeExponent μ) =
      Nat.card {n : σ →₀ ℕ // (n.sum fun i k ↦ k • w i) = -μ} :=
  HahnSeries.coeff_ofConeBounded _ _ _ μ

private theorem partitionSeries_eq_avoidingSeries (hw : R.IsPartitionFamily w) :
    partitionSeries hw = avoidingSeries hw ∅ := by
  ext x
  rw [← toConeExponent_ofConeExponent x, coeff_partitionSeries, coeff_avoidingSeries]
  simp

private theorem support_partitionSeries_subset (hw : R.IsPartitionFamily w) :
    (partitionSeries hw).support ⊆ Set.Ici 0 := by
  intro x hx
  rw [← toConeExponent_ofConeExponent x, toConeExponent_mem_Ici_zero_iff]
  rw [HahnSeries.mem_support, ← toConeExponent_ofConeExponent x, coeff_partitionSeries] at hx
  obtain ⟨⟨n, hn⟩⟩ := (Nat.card_ne_zero.mp (Nat.cast_ne_zero.mp hx)).1
  exact hn ▸ sum_mem_posRootCone hw n

end PartitionSeries

/-! ### The Euler product -/

section EulerProduct

/-- The **Euler product** `∏ᵢ (1 - e^{-wᵢ})` of a family `w` whose partitions are counted. Its
coefficient at `e^{-ν}` is that of the finite product over the finitely many `i` with `wᵢ ≤ ν`;
every finite product containing these factors has the same coefficient there
(`TauCeti.CartanRealization.coeff_eulerProduct`). -/
noncomputable def eulerProduct (hw : R.IsPartitionFamily w) : R.CharacterRing ℤ :=
  HahnSeries.ofConeBounded (hC := R.isPointed_posRootCone)
    (fun μ ↦ (∏ i ∈ (hw.finite_setOf_sub_mem (-μ)).toFinset,
      (1 - R.formalExp ℤ (.ofAdd (-w i)))).coeff (toConeExponent μ)) {0} fun μ hμ ↦
    ⟨0, Finset.mem_singleton_self 0, by
      simpa [Submodule.mem_toAddSubmonoid] using toConeExponent_mem_Ici_zero_iff.mp
        (support_prod_subset hw _ (HahnSeries.mem_support _ _ |>.mpr hμ))⟩

omit [Finite I] in
/-- Two finite products containing the factors of all `wᵢ ≤ ν` agree at `e^{-ν}`. -/
private theorem coeff_prod_eq_of_subset (hw : R.IsPartitionFamily w) {ν : Dual K H}
    {s u : Finset σ} (hus : u ⊆ s) (hu : ∀ i, ν - w i ∈ R.posRootCone → i ∈ u) :
    (∏ i ∈ s, (1 - R.formalExp ℤ (.ofAdd (-w i)))).coeff (toConeExponent (-ν)) =
      (∏ i ∈ u, (1 - R.formalExp ℤ (.ofAdd (-w i)))).coeff (toConeExponent (-ν)) := by
  classical
  rw [← Finset.prod_sdiff hus, mul_comm]
  exact coeff_mul_prod_of_forall hw (support_prod_subset hw u)
    fun i hi h ↦ (Finset.mem_sdiff.mp hi).2 (hu i h)

/-- **The Euler product is computed by finite products**: its coefficient at `e^{-ν}` is that of
any finite product `∏_{i ∈ s} (1 - e^{-wᵢ})` whose index set `s` contains every `i` with
`wᵢ ≤ ν`. -/
theorem coeff_eulerProduct (hw : R.IsPartitionFamily w) {ν : Dual K H} {s : Finset σ}
    (hs : ∀ i, ν - w i ∈ R.posRootCone → i ∈ s) :
    (eulerProduct hw).coeff (toConeExponent (-ν)) =
      (∏ i ∈ s, (1 - R.formalExp ℤ (.ofAdd (-w i)))).coeff (toConeExponent (-ν)) := by
  classical
  have h₀ : ∀ i, ν - w i ∈ R.posRootCone → i ∈ (hw.finite_setOf_sub_mem (-(-ν))).toFinset :=
    fun i hi ↦ by simpa using hi
  rw [eulerProduct, HahnSeries.coeff_ofConeBounded,
    coeff_prod_eq_of_subset hw Finset.inter_subset_left fun i hi ↦
      Finset.mem_inter.mpr ⟨h₀ i hi, hs i hi⟩,
    coeff_prod_eq_of_subset hw Finset.inter_subset_right fun i hi ↦
      Finset.mem_inter.mpr ⟨h₀ i hi, hs i hi⟩]

/-- **The partition series inverts the Euler product**:
`(∑_ν p(ν) e^{-ν}) ∏ᵢ (1 - e^{-wᵢ}) = 1`. -/
theorem partitionSeries_mul_eulerProduct (hw : R.IsPartitionFamily w) :
    partitionSeries hw * eulerProduct hw = 1 := by
  ext x
  rw [← toConeExponent_ofConeExponent x, ← neg_neg x.ofConeExponent]
  generalize -x.ofConeExponent = ν
  -- At `e^{-ν}` only the factors of the finitely many `wᵢ ≤ ν` matter.
  set s := (hw.finite_setOf_sub_mem ν).toFinset
  have hs : ∀ i, ν - w i ∈ R.posRootCone → i ∈ s := fun i hi ↦ by simpa [s] using hi
  rw [coeff_mul_eq_of_forall (support_partitionSeries_subset hw)
      (g' := ∏ i ∈ s, (1 - R.formalExp ℤ (.ofAdd (-w i)))) fun γ hγ ↦
      coeff_eulerProduct hw fun i hi ↦ hs i (by simpa using add_mem hγ hi),
    partitionSeries_eq_avoidingSeries, avoidingSeries_empty_mul_prod, coeff_avoidingSeries,
    neg_neg, card_avoiding_of_forall hw hs, HahnSeries.coeff_one]
  have h₀ : (toConeExponent ν : R.CharacterExponent) = 0 ↔ ν = 0 := by
    rw [← toConeExponent_zero, ConeExponent.ext_iff, ofConeExponent_toConeExponent,
      ofConeExponent_toConeExponent]
  rcases eq_or_ne ν 0 with rfl | hν
  · simp
  · simp [hν, h₀]

/-- The Euler product is a unit of the character ring. -/
theorem isUnit_eulerProduct (hw : R.IsPartitionFamily w) : IsUnit (eulerProduct hw) :=
  IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans (partitionSeries_mul_eulerProduct hw))

/-- The inverse of the Euler product is the partition series:
`∏ᵢ (1 - e^{-wᵢ})⁻¹ = ∑_ν p(ν) e^{-ν}`. -/
theorem ringInverse_eulerProduct (hw : R.IsPartitionFamily w) :
    Ring.inverse (eulerProduct hw) = partitionSeries hw := by
  calc Ring.inverse (eulerProduct hw)
      = Ring.inverse (eulerProduct hw) * (eulerProduct hw * partitionSeries hw) := by
        rw [mul_comm (eulerProduct hw), partitionSeries_mul_eulerProduct, mul_one]
    _ = partitionSeries hw := Ring.inverse_mul_cancel_left _ _ (isUnit_eulerProduct hw)

end EulerProduct

end TauCeti.CartanRealization
