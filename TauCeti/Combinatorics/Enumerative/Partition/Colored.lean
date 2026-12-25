/-
Copyright (c) 2026 jcguu95. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.Multiplicity
public import TauCeti.Data.Finsupp.Weight
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.MvPolynomial.RestrictSupport

/-!
# Colored partitions and weighted monomial bases

An exponent vector on Σ _ : ℕ, I determines a partition for each color in I.
The sum of the partition sizes is its weight for the variable weights j + 1.
Restricting this equivalence to weight n gives a finite set of colored profiles
and a monomial basis of the weighted-homogeneous polynomial submodule.
-/

public section
noncomputable section
namespace TauCeti.Partition
variable {I : Type*} [Fintype I]

/-- Sort exponent coordinates by color while preserving multiplicities. -/
def colorExponentEquiv : ((Σ _ : ℕ, I) →₀ ℕ) ≃+ (I → ℕ →₀ ℕ) :=
  (Finsupp.domCongr ((Equiv.sigmaEquivProd ℕ I).trans
    ((Equiv.prodComm ℕ I).trans (Equiv.sigmaEquivProd I ℕ).symm))).trans
    Finsupp.sigmaFinsuppAddEquivPiFinsupp

/-- The color slice records the multiplicity at each index. -/
@[simp]
theorem colorExponentEquiv_apply (d : (Σ _ : ℕ, I) →₀ ℕ) (i : I) (j : ℕ) :
    colorExponentEquiv d i j = d ⟨j, i⟩ := by
  simp only [colorExponentEquiv, AddEquiv.trans_apply, Finsupp.sigmaFinsuppAddEquivPiFinsupp_apply,
    Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Equiv.symm_trans_apply,
    Equiv.symm_symm, Equiv.sigmaEquivProd_symm_apply,
    Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, Equiv.sigmaEquivProd_apply]

/-- Recover each exponent coordinate from its color slice. -/
@[simp]
theorem colorExponentEquiv_symm_apply (f : I → ℕ →₀ ℕ) (j : ℕ) (i : I) :
    colorExponentEquiv.symm f ⟨j, i⟩ = f i j := by
  simpa only [colorExponentEquiv_apply] using
    congrArg (fun d : I → ℕ →₀ ℕ => d i j) (colorExponentEquiv.apply_symm_apply f)

open Classical in
/-- A single exponent contributes only to its specified color. -/
@[simp]
theorem colorExponentEquiv_single (j : ℕ) (i : I) (v : ℕ) :
    colorExponentEquiv (Finsupp.single ⟨j, i⟩ v) = Pi.single i (Finsupp.single j v) := by
  ext a b
  simp only [colorExponentEquiv_apply, Finsupp.single_apply, Pi.single_apply]
  split_ifs <;> simp_all

/-- The weight of an exponent vector is the sum of its color-slice weights. -/
theorem weight_eq_sum_weight_colorExponentEquiv (d : (Σ _ : ℕ, I) →₀ ℕ) :
    Finsupp.weight (fun p : Σ _ : ℕ, I => p.1 + 1) d =
      ∑ i : I, Finsupp.weight (fun j : ℕ => j + 1) (colorExponentEquiv d i) := by
  classical
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add d e hd he => simp only [map_add, Pi.add_apply, Finset.sum_add_distrib, hd, he]
  | single p v =>
    rcases p with ⟨j, i⟩
    simp only [colorExponentEquiv_single, Finsupp.weight_single]
    simp only [Pi.single_apply]
    simp_rw [apply_ite (Finsupp.weight (fun j : ℕ => j + 1)), map_zero, Finsupp.weight_single]
    simp

/-- Send an exponent vector to the partitions with its per-color multiplicities. -/
def coloredPartitionEquiv : ((Σ _ : ℕ, I) →₀ ℕ) ≃ (I → Σ n : ℕ, Nat.Partition n) :=
  colorExponentEquiv.toEquiv.trans
    (Equiv.piCongrRight fun _ => TauCeti.sigmaPartitionEquivFinsupp.symm)

/-- The partition in a color has that color slice as its multiplicity vector. -/
@[simp]
theorem coloredPartitionEquiv_apply (d : (Σ _ : ℕ, I) →₀ ℕ) (i : I) :
    coloredPartitionEquiv d i = sigmaPartitionEquivFinsupp.symm (colorExponentEquiv d i) := by
  simp only [coloredPartitionEquiv, Equiv.trans_apply, Equiv.piCongrRight_apply,
    Pi.map_apply, AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv]

/-- Recover the multiplicity in each exponent coordinate from the corresponding partition. -/
@[simp]
theorem coloredPartitionEquiv_symm_apply (p : I → Σ n : ℕ, Nat.Partition n) (j : ℕ) (i : I) :
    coloredPartitionEquiv.symm p ⟨j, i⟩ = sigmaPartitionEquivFinsupp (p i) j := by
  simp [coloredPartitionEquiv]


/-- The sum of the partition sizes is the weight of the exponent vector. -/
theorem sum_fst_coloredPartitionEquiv (d : (Σ _ : ℕ, I) →₀ ℕ) :
    (∑ i : I, (coloredPartitionEquiv d i).1) =
      Finsupp.weight (fun p : Σ _ : ℕ, I => p.1 + 1) d :=
by
  simpa only [coloredPartitionEquiv, Equiv.trans_apply, Equiv.piCongrRight_apply,
    Pi.map_apply, TauCeti.fst_sigmaPartitionEquivFinsupp_symm, AddEquiv.toEquiv_eq_coe,
    AddEquiv.coe_toEquiv] using (weight_eq_sum_weight_colorExponentEquiv d).symm

/-- Every degree has a true bijection between monomial exponents and native colored profiles. -/
def coloredFiberEquiv (n : ℕ) :
    {d : (Σ _ : ℕ, I) →₀ ℕ // Finsupp.weight (fun p => p.1 + 1) d = n} ≃
      {p : I → Σ m : ℕ, Nat.Partition m // (∑ i, (p i).1) = n} :=
  coloredPartitionEquiv.subtypeEquiv fun d => by rw [sum_fst_coloredPartitionEquiv]


/-- The degree-restricted equivalence has the same forward map as the full equivalence. -/
@[simp]
theorem coe_coloredFiberEquiv_apply (n : ℕ)
    (d : {d : (Σ _ : ℕ, I) →₀ ℕ // Finsupp.weight (fun p => p.1 + 1) d = n}) :
    (coloredFiberEquiv n d).val = coloredPartitionEquiv d.val := by
  simp only [coloredFiberEquiv, Equiv.subtypeEquiv_apply]

/-- Its inverse recovers the unrestricted exponent vector. -/
@[simp]
theorem coe_coloredFiberEquiv_symm_apply (n : ℕ)
    (p : {p : I → Σ m : ℕ, Nat.Partition m // (∑ i, (p i).1) = n}) :
    ((coloredFiberEquiv n).symm p).val = coloredPartitionEquiv.symm p.val := by
  simp only [coloredFiberEquiv, Equiv.subtypeEquiv_symm, Equiv.subtypeEquiv_apply]

/-- Colored partition profiles of a fixed total size form a finite type. -/
instance instFiniteColoredProfiles (n : ℕ) :
    Finite {p : I → Σ m : ℕ, Nat.Partition m // (∑ i, (p i).1) = n} := by
  classical
  have hs : {p : Σ _ : ℕ, I | p.1 + 1 ≤ n}.Finite :=
    (Set.finite_range fun q : Fin n × I => (⟨q.1.val, q.2⟩ : Σ _ : ℕ, I)).subset
      fun p hp => ⟨(⟨p.1, Nat.lt_of_succ_le hp⟩, p.2), by cases p; rfl⟩
  have : Finite {d : (Σ _ : ℕ, I) →₀ ℕ // Finsupp.weight (fun p => p.1 + 1) d = n} :=
    (Finsupp.finite_of_nat_weight_eq_of_finite_le (fun p : Σ _ : ℕ, I => p.1 + 1)
      (fun p => Nat.succ_ne_zero p.1) n hs).to_subtype
  exact Finite.of_equiv _ (coloredFiberEquiv n)

section PolynomialBasis
variable (R : Type*) [CommSemiring R]

/-- A true monomial basis in every degree, indexed by native colored partitions of that size. -/
def coloredPolynomialBasis (n : ℕ) :
    Module.Basis {p : I → Σ m : ℕ, Nat.Partition m // (∑ i, (p i).1) = n} R
      (MvPolynomial.weightedHomogeneousSubmodule R (fun p : Σ _ : ℕ, I => p.1 + 1) n) :=
  ((MvPolynomial.basisRestrictSupport R {d : (Σ _ : ℕ, I) →₀ ℕ |
      Finsupp.weight (fun p => p.1 + 1) d = n}).map
    (LinearEquiv.ofEq _ _
      (MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported R _ _).symm)).reindex
      (coloredFiberEquiv n)

/-- Each indexed basis vector is the actual monomial recovered from its colored partitions. -/
@[simp]
theorem coloredPolynomialBasis_apply (n : ℕ)
    (p : {p : I → Σ m : ℕ, Nat.Partition m // (∑ i, (p i).1) = n}) :
    (coloredPolynomialBasis R n p : MvPolynomial (Σ _ : ℕ, I) R) =
      MvPolynomial.monomial ((coloredFiberEquiv n).symm p).val 1 := by
  classical
  simp only [coloredPolynomialBasis, Module.Basis.reindex_apply, Module.Basis.map_apply]
  exact (LinearEquiv.coe_ofEq_apply _ _).trans
    (MvPolynomial.basisRestrictSupport_apply_coe _)

end PolynomialBasis
section Counts
variable [DecidableEq I]

/-- Separate the existing colored profiles into their native size tuple and partitions. -/
def coloredProfilesSizeEquiv (n : ℕ) :
    {p : I → Σ m : ℕ, Nat.Partition m // (∑ i, (p i).1) = n} ≃
      Σ s : {s : I → ℕ // s ∈ Finset.piAntidiag Finset.univ n},
        (i : I) → Nat.Partition (s.val i) where
  toFun p := ⟨⟨fun i => (p.val i).1, by simpa using p.property⟩, fun i => (p.val i).2⟩
  invFun p := ⟨fun i => ⟨p.1.val i, p.2 i⟩, (Finset.mem_piAntidiag.mp p.1.property).1⟩
  left_inv p := by
    apply Subtype.ext
    funext i
    exact Sigma.eta (p.val i)
  right_inv p := by
    rcases p with ⟨⟨s, hs⟩, q⟩
    rfl

/-- The size tuple of a profile consists of its partition sizes. -/
@[simp]
theorem coloredProfilesSizeEquiv_fst_apply (n : ℕ)
    (p : {p : I → Σ m : ℕ, Nat.Partition m // (∑ i, (p i).1) = n}) (i : I) :
    (coloredProfilesSizeEquiv n p).1.val i = (p.val i).1 := by
  simp only [coloredProfilesSizeEquiv, Equiv.coe_fn_mk]

/-- The partition component is unchanged by separating the size tuple.
The size projections are opaque, so this characterization uses heterogeneous equality. -/
theorem coloredProfilesSizeEquiv_snd_apply (n : ℕ)
    (p : {p : I → Σ m : ℕ, Nat.Partition m // (∑ i, (p i).1) = n}) (i : I) :
    HEq ((coloredProfilesSizeEquiv n p).2 i) ((p.val i).2) := by
  simp only [coloredProfilesSizeEquiv, Equiv.coe_fn_mk]
  exact HEq.rfl

/-- Recover a profile by pairing each given size with its partition. -/
@[simp]
theorem coloredProfilesSizeEquiv_symm_apply (n : ℕ)
    (p : Σ s : {s : I → ℕ // s ∈ Finset.piAntidiag Finset.univ n},
      (i : I) → Nat.Partition (s.val i)) (i : I) :
    ((coloredProfilesSizeEquiv n).symm p).val i = ⟨p.1.val i, p.2 i⟩ := by
  simp only [coloredProfilesSizeEquiv, Equiv.symm_mk, Equiv.coe_fn_mk]

/-- The number of colored profiles is the convolution of partition counts over color sizes. -/
theorem natCard_coloredProfiles_eq_sum_prod (n : ℕ) :
    Nat.card {p : I → Σ m : ℕ, Nat.Partition m // (∑ i, (p i).1) = n} =
      ∑ s : {s : I → ℕ // s ∈ Finset.piAntidiag Finset.univ n},
        ∏ i : I, Nat.card (Nat.Partition (s.val i)) := by
  rw [Nat.card_congr (coloredProfilesSizeEquiv n), Nat.card_sigma]
  simp_rw [Nat.card_pi]


end Counts

end TauCeti.Partition
