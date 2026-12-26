/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Combinatorics.Enumerative.Partition.Multiplicity
import Mathlib.Basic.Finite.Sigma
import TauCeti.Data.Finsupp.MapRange
import TauCeti.Data.Finsupp.Weight

/-!
# Finitely supported families of partitions

Let `α` be a type whose elements carry weights `w a`. A family `Φ` assigning to each `a : α` a
partition, all but finitely many of them empty, is the same as a sequence of multisets in `α`, all
but finitely many of them empty: the `i`-th multiset contains `a` as often as `i` is a part of
`Φ a`. These are the layers of `Φ`. The weighted size `∑ a, |Φ a| * w a` is `∑ i, i * (weight of
the i-th layer)`, so sorting the families by the weights of their layers counts them.

For `α` the set of monic irreducible polynomials over a finite field, weighted by the degree, these
families are the orbit types of matrices.

When `α` is finite, `TauCeti.Partition.coloredPartitionEquiv` gives the exponent vector on `ℕ × α`
of a family of partitions.

## Main declarations

* `TauCeti.partitionFamilyEquivFinsupp`: a finitely supported family of partitions as the finitely
  supported sequence of its layers.
* `TauCeti.finsum_fst_mul_eq_weight_partitionFamilyEquivFinsupp`: the weighted size of a family in
  terms of the weights of its layers.
* `TauCeti.finite_partitionFamily`: there are finitely many families of a given weighted size.
* `TauCeti.natCard_partitionFamily`: their number, as a sum over partitions of a product of numbers
  of multisets of given weight.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  Section 1.10, Proposition 1.10.2.
* The correspondence with layers and the count are adapted from `orbitTypesEquivLayers` and
  `card_orbitLayers` in `EnumerativeCombinatorics/FiniteFieldMatrix/OrbitTypeCount.lean` of
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics)
  (Colin Defant, Apache-2.0), commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, where `α` is the
  set of monic irreducible polynomials.
-/

public section

open Finset

namespace TauCeti

variable {α : Type*}

/-- Families of partitions with finite support, as finitely supported families of multiplicity
vectors. -/
private noncomputable def partitionFamilyEquivMultiplicity :
    {Φ : α → Σ m, Nat.Partition m // {a | (Φ a).1 ≠ 0}.Finite} ≃ (α →₀ ℕ →₀ ℕ) where
  toFun Φ := Finsupp.ofSupportFinite (fun a ↦ sigmaPartitionEquivFinsupp (Φ.val a)) <|
    Φ.property.subset fun a ha ↦ by simpa using ha
  invFun d := ⟨fun a ↦ sigmaPartitionEquivFinsupp.symm (d a),
    d.support.finite_toSet.subset fun a ha ↦ by
      rwa [Set.mem_ofPred_eq, ne_eq, ← sigmaPartitionEquivFinsupp_eq_zero_iff,
        Equiv.apply_symm_apply, ← ne_eq, ← Finsupp.mem_support_iff] at ha⟩
  left_inv Φ := by ext1; funext a; simp [Finsupp.ofSupportFinite_coe]
  right_inv d := by ext1 a; simp [Finsupp.ofSupportFinite_coe]

/-- **The layers of a family of partitions.** A family of partitions indexed by `α`, all but
finitely many of them empty, corresponds to the finitely supported sequence whose value at `i` is
the multiset, written as an exponent vector, that contains `a` as often as `i + 1` is a part of the
partition at `a` (`TauCeti.partitionFamilyEquivFinsupp_apply`). -/
noncomputable def partitionFamilyEquivFinsupp :
    {Φ : α → Σ m, Nat.Partition m // {a | (Φ a).1 ≠ 0}.Finite} ≃ (ℕ →₀ α →₀ ℕ) :=
  partitionFamilyEquivMultiplicity.trans <| Finsupp.curryEquiv.symm.trans <|
    (Finsupp.domCongr (Equiv.prodComm α ℕ)).toEquiv.trans Finsupp.curryEquiv

/-- In the layer of index `i`, the multiplicity of `a` is the number of parts equal to `i + 1` of
the partition at `a`. -/
@[simp]
theorem partitionFamilyEquivFinsupp_apply
    (Φ : {Φ : α → Σ m, Nat.Partition m // {a | (Φ a).1 ≠ 0}.Finite}) (i : ℕ) (a : α) :
    partitionFamilyEquivFinsupp Φ i a = (Φ.val a).2.parts.count (i + 1) := by
  simp [partitionFamilyEquivFinsupp, partitionFamilyEquivMultiplicity, Finsupp.ofSupportFinite_coe]

/-- Exchanging the order of summation in a finitely supported double family. -/
private theorem sum_weight_mul_eq_weight_mapRange {β : Type*} (u : β → ℕ) (w : α → ℕ)
    (d : α →₀ β →₀ ℕ) :
    d.sum (fun a e ↦ Finsupp.weight u e * w a) =
      Finsupp.weight u ((Finsupp.domCongr (Equiv.prodComm α β) d.uncurry).curry.mapRange
        (Finsupp.weight w) (map_zero _)) := by
  rw [Finsupp.weight_apply, Finsupp.sum_mapRange_index (by simp)]
  simp only [Finsupp.weight_apply, Finsupp.sum_mul, smul_eq_mul]
  rw [Finsupp.sum_curry_index _ (fun i a k ↦ k * w a * u i),
    ← Finsupp.sum_uncurry_index' _ (fun a i k ↦ k * u i * w a), Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_eq_mapDomain, Finsupp.sum_mapDomain_index_inj (Equiv.injective _)]
  exact Finsupp.sum_congr fun p _ ↦ mul_right_comm _ _ _

/-- The multiplicity of the part `i + 1` in the partition at `a` of the family with layers `c`. -/
@[simp]
theorem count_partitionFamilyEquivFinsupp_symm (c : ℕ →₀ α →₀ ℕ) (i : ℕ) (a : α) :
    ((partitionFamilyEquivFinsupp.symm c).val a).2.parts.count (i + 1) = c i a := by
  rw [← partitionFamilyEquivFinsupp_apply, Equiv.apply_symm_apply]

/-- The weighted size `∑ a, |Φ a| * w a` of a finitely supported family `Φ` of partitions is the
sum over `i` of `i + 1` times the weight of the layer of index `i`. -/
theorem finsum_fst_mul_eq_weight_partitionFamilyEquivFinsupp (w : α → ℕ)
    (Φ : {Φ : α → Σ m, Nat.Partition m // {a | (Φ a).1 ≠ 0}.Finite}) :
    ∑ᶠ a, (Φ.val a).1 * w a =
      Finsupp.weight (· + 1)
        ((partitionFamilyEquivFinsupp Φ).mapRange (Finsupp.weight w) (map_zero _)) := by
  have hfst (a : α) : (Φ.val a).1 =
      Finsupp.weight (· + 1) (partitionFamilyEquivMultiplicity Φ a) := by
    rw [partitionFamilyEquivMultiplicity, Equiv.coe_fn_mk, Finsupp.ofSupportFinite_coe,
      weight_sigmaPartitionEquivFinsupp]
  have hflip : partitionFamilyEquivFinsupp Φ = (Finsupp.domCongr (Equiv.prodComm α ℕ)
      (partitionFamilyEquivMultiplicity Φ).uncurry).curry := by
    simp [partitionFamilyEquivFinsupp]
  rw [hflip, ← sum_weight_mul_eq_weight_mapRange, Finsupp.sum]
  simp_rw [hfst]
  exact finsum_eq_sum_of_support_subset _ fun a ha ↦ by
    by_contra h
    simp [Finsupp.notMem_support_iff.1 h] at ha

/-- Partitions of `n` as multiplicity vectors of weight `n`. -/
private noncomputable def partitionEquivFinsuppWeight (n : ℕ) :
    n.Partition ≃ {d : ℕ →₀ ℕ // Finsupp.weight (· + 1) d = n} :=
  (Equiv.sigmaSubtype n).symm.trans <| sigmaPartitionEquivFinsupp.subtypeEquiv fun μ ↦ by
    rw [weight_sigmaPartitionEquivFinsupp]

private theorem coe_partitionEquivFinsuppWeight {n : ℕ} (μ : n.Partition) :
    (partitionEquivFinsuppWeight n μ).val = sigmaPartitionEquivFinsupp ⟨n, μ⟩ := by
  rw [partitionEquivFinsuppWeight, Equiv.trans_apply, Equiv.subtypeEquiv_apply]
  exact congrArg sigmaPartitionEquivFinsupp (by simp [Equiv.sigmaSubtype])

section Count

variable {w : α → ℕ}

/-- Families of total weighted size `n`, sorted by the partition of `n` whose multiplicities are
the weights of the layers. -/
private noncomputable def partitionFamilyEquivSigma (w : α → ℕ) (n : ℕ) :
    {Φ : α → Σ m, Nat.Partition m //
        {a | (Φ a).1 ≠ 0}.Finite ∧ ∑ᶠ a, (Φ a).1 * w a = n} ≃
      Σ μ : n.Partition, {c : ℕ →₀ α →₀ ℕ //
        c.mapRange (Finsupp.weight w) (map_zero _) = sigmaPartitionEquivFinsupp ⟨n, μ⟩} :=
  (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun Φ : α → Σ m, Nat.Partition m ↦ {a | (Φ a).1 ≠ 0}.Finite)
      (fun Φ ↦ ∑ᶠ a, (Φ a).1 * w a = n)).symm.trans <|
    ((partitionFamilyEquivFinsupp (α := α)).subtypeEquiv
      (q := fun c ↦ Finsupp.weight (· + 1) (c.mapRange (Finsupp.weight w) (map_zero _)) = n)
      fun Φ ↦ by rw [finsum_fst_mul_eq_weight_partitionFamilyEquivFinsupp]).trans <|
    (Equiv.sigmaSubtypeFiberEquivSubtype
      (fun c : ℕ →₀ α →₀ ℕ ↦ c.mapRange (Finsupp.weight w) (map_zero _))
      fun _ ↦ Iff.rfl).symm.trans <|
    (Equiv.sigmaCongrLeft (partitionEquivFinsuppWeight n)).symm.trans <|
    Equiv.sigmaCongrRight fun μ ↦ Equiv.subtypeEquivRight fun c ↦ by
      rw [coe_partitionEquivFinsuppWeight]

private theorem weight_eq_zero_iff_of_ne_zero (hw : ∀ a, w a ≠ 0) (x : α →₀ ℕ) :
    Finsupp.weight w x = 0 ↔ x = 0 :=
  have := Finsupp.nonTorsionWeight_of ℕ w hw
  Finsupp.weight_eq_zero_iff_eq_zero w

private theorem finite_mapRange_weight_eq (hw : ∀ a, w a ≠ 0) (hfin : ∀ k, {a | w a = k}.Finite)
    (d : ℕ →₀ ℕ) :
    Finite {c : ℕ →₀ α →₀ ℕ // c.mapRange (Finsupp.weight w) (map_zero _) = d} :=
  have (k : ℕ) : Finite {s : α →₀ ℕ // Finsupp.weight w s = k} :=
    (Finsupp.finite_of_nat_weight_eq_of_finite_le w hw k <|
      (Set.finite_Iic k).preimage' fun j _ ↦ hfin j).to_subtype
  Finite.of_equiv _ (Finsupp.mapRangeFiberEquiv (weight_eq_zero_iff_of_ne_zero hw) d).symm

/-- If the weights are nonzero and each weight is taken finitely often, there are finitely many
finitely supported families of partitions of a given weighted size. -/
theorem finite_partitionFamily (hw : ∀ a, w a ≠ 0) (hfin : ∀ k, {a | w a = k}.Finite) (n : ℕ) :
    Finite {Φ : α → Σ m, Nat.Partition m //
      {a | (Φ a).1 ≠ 0}.Finite ∧ ∑ᶠ a, (Φ a).1 * w a = n} :=
  have := finite_mapRange_weight_eq hw hfin
  Finite.of_equiv _ (partitionFamilyEquivSigma w n).symm

/-- **Counting finitely supported families of partitions.** Let the weights `w a` be nonzero, each
taken finitely often, and let `N k` be the number of multisets in `α` of total weight `k`. The
finitely supported families `Φ` of partitions with `∑ a, |Φ a| * w a = n` number
`∑ μ, ∏ i, N (m_i μ)`, where `μ` runs over the partitions of `n` and `i` over the distinct parts of
`μ`, of multiplicity `m_i μ`: the elements `a`, each repeated as often as `i` is a part of `Φ a`,
form a multiset of weight `m_i μ`. -/
theorem natCard_partitionFamily (hw : ∀ a, w a ≠ 0) (hfin : ∀ k, {a | w a = k}.Finite) (n : ℕ) :
    Nat.card {Φ : α → Σ m, Nat.Partition m //
        {a | (Φ a).1 ≠ 0}.Finite ∧ ∑ᶠ a, (Φ a).1 * w a = n} =
      ∑ μ : n.Partition, ∏ i ∈ μ.parts.toFinset,
        Nat.card {s : Multiset α // (s.map w).sum = μ.parts.count i} := by
  classical
  have hcard (k : ℕ) : Nat.card {s : α →₀ ℕ // Finsupp.weight w s = k} =
      Nat.card {s : Multiset α // (s.map w).sum = k} :=
    (Nat.card_congr <| Multiset.toFinsupp.toEquiv.subtypeEquiv fun s ↦ by
      simp [Finsupp.weight_toFinsupp]).symm
  have := finite_mapRange_weight_eq hw hfin
  rw [Nat.card_congr (partitionFamilyEquivSigma w n), Nat.card_sigma]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [Finsupp.natCard_mapRange_eq (weight_eq_zero_iff_of_ne_zero hw), Finsupp.prod]
  simp only [hcard, sigmaPartitionEquivFinsupp_apply]
  -- The index `i` of the multiplicity vector stands for the part `i + 1`.
  refine prod_nbij' (· + 1) (· - 1) (fun i hi ↦ ?_) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
    (fun j hj ↦ ?_) fun _ _ ↦ rfl
  · simpa [Multiset.count_eq_zero] using hi
  · have := μ.parts_pos (Multiset.mem_toFinset.1 hj)
    simpa [Multiset.count_eq_zero, Nat.sub_add_cancel this] using hj
  · exact Nat.sub_add_cancel (μ.parts_pos (Multiset.mem_toFinset.1 hj))

end Count

end TauCeti
