/-
Copyright (c) 2026 jcguu95. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.Oscillator
public import TauCeti.Algebra.Lie.Heisenberg.Fock.Grading
public import Mathlib.Combinatorics.Enumerative.Partition.GenFun
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The all-degree character of the native Heisenberg Fock carrier

Color the actual Sigma oscillator multiplicities by native positive partitions.
The existing weightPieceEquiv gives a true partition-indexed basis in every degree,
and the full dimension series is the corresponding power of the native partition series.
Its convergent inverse Euler product has no finite cutoff. The series and product
formulas need no finite-index assumption; for infinite bases positive pieces have
infinite monomial bases and finrank zero. The coefficient topology needs no separation.
These underlying graded-space
statements use no bilinear form, so include degenerate forms and zero levels.
This supplies the Fock clause of VertexOperatorAlgebrasAndTensorCategories 0.3d
and AffineLieAlgebras A7.1;
no affine PBW independence, lattice shell identity, or conformal structure is claimed.
Contribution by jcguu95@gmail.com, aided by Muse Spark and Codex.
-/
public section
noncomputable section
namespace TauCeti.HeisenbergFockSpace
open Nat.Partition
variable {I : Type*} [Fintype I]

/-- Sort the existing Sigma creation coordinates by color, preserving multiplicities. -/
def colorExponentEquiv : ((Σ _ : ℕ, I) →₀ ℕ) ≃+ (I → ℕ →₀ ℕ) :=
  (Finsupp.domCongr ((Equiv.sigmaEquivProd ℕ I).trans
    ((Equiv.prodComm ℕ I).trans (Equiv.sigmaEquivProd I ℕ).symm))).trans
    Finsupp.sigmaFinsuppAddEquivPiFinsupp

/-- The color slice records the actual original oscillator multiplicity. -/
theorem colorExponentEquiv_apply (d : (Σ _ : ℕ, I) →₀ ℕ) (i : I) (j : ℕ) :
    colorExponentEquiv d i j = d ⟨j, i⟩ := by
  simp only [colorExponentEquiv, AddEquiv.trans_apply, Finsupp.sigmaFinsuppAddEquivPiFinsupp_apply,
    Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
  rfl

open Classical in
/-- A single oscillator has its original multiplicity in exactly its own color. -/
theorem colorExponentEquiv_single (j : ℕ) (i : I) (v : ℕ) :
    colorExponentEquiv (Finsupp.single ⟨j, i⟩ v) = Pi.single i (Finsupp.single j v) := by
  ext a b
  simp only [colorExponentEquiv_apply, Finsupp.single_apply, Pi.single_apply]
  split_ifs <;> simp_all

/-- Total creation weight is the sum of the actual color-slice weights. -/
theorem weight_eq_sum_color_weight (d : (Σ _ : ℕ, I) →₀ ℕ) :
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

/-- Native positive partitions for every color, with their actual individual sizes. -/
def coloredPartitionEquiv : ((Σ _ : ℕ, I) →₀ ℕ) ≃ (I → Σ n : ℕ, Nat.Partition n) :=
  colorExponentEquiv.toEquiv.trans (Equiv.piCongrRight fun _ => oscillatorEquiv)

/-- The profile's total size is the original monomial's positive creation weight. -/
theorem coloredPartitionEquiv_size (d : (Σ _ : ℕ, I) →₀ ℕ) :
    (∑ i : I, (coloredPartitionEquiv d i).1) =
      Finsupp.weight (fun p : Σ _ : ℕ, I => p.1 + 1) d :=
by
  simpa only [coloredPartitionEquiv, Equiv.trans_apply, Equiv.piCongrRight_apply,
    Pi.map_apply, oscillatorEquiv_size, AddEquiv.toEquiv_eq_coe,
    AddEquiv.coe_toEquiv] using (weight_eq_sum_color_weight d).symm

/-- Every degree has a true bijection between monomial exponents and native colored profiles. -/
def coloredFiberEquiv (n : ℕ) :
    {d : (Σ _ : ℕ, I) →₀ ℕ // Finsupp.weight (fun p => p.1 + 1) d = n} ≃
      {p : I → Σ m : ℕ, Nat.Partition m // (∑ i, (p i).1) = n} :=
  coloredPartitionEquiv.subtypeEquiv fun d => by rw [coloredPartitionEquiv_size]


/-- All-degree colored profiles have a finite index set in every creation weight. -/
theorem finite_colored_profiles (n : ℕ) :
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
theorem coloredPolynomialBasis_apply (n : ℕ)
    (p : {p : I → Σ m : ℕ, Nat.Partition m // (∑ i, (p i).1) = n}) :
    (coloredPolynomialBasis R n p : MvPolynomial (Σ _ : ℕ, I) R) =
      MvPolynomial.monomial ((coloredFiberEquiv n).symm p).val 1 := by
  classical
  simp only [coloredPolynomialBasis, Module.Basis.reindex_apply, Module.Basis.map_apply]
  change ((AddMonoidAlgebra.supportedEquivFinsupp (R := R) (S := R)
    {d : (Σ _ : ℕ, I) →₀ ℕ | Finsupp.weight (fun p => p.1 + 1) d = n}).symm
    (Finsupp.single ((coloredFiberEquiv n).symm p) (1 : R))).val = _
  simp only [AddMonoidAlgebra.supportedEquivFinsupp, LinearEquiv.symm_trans_apply]
  change AddMonoidAlgebra.ofCoeff
    ((Finsupp.supportedEquivFinsupp (R := R)
      {d : (Σ _ : ℕ, I) →₀ ℕ | Finsupp.weight (fun p => p.1 + 1) d = n}).symm
        (Finsupp.single ((coloredFiberEquiv n).symm p) (1 : R))).val = _
  rw [Finsupp.supportedEquivFinsupp_symm_single]
  rfl

end PolynomialBasis
section FockBasis
variable (R : Type*) [CommRing R]

/-- Every degree of the actual Fock carrier has the corresponding native colored partition basis. -/
def coloredFockBasis {H : Type*} [AddCommGroup H] [Module R H]
    (b : Module.Basis I R H) (n : ℕ) :
    Module.Basis {p : I → Σ m : ℕ, Nat.Partition m // (∑ i, (p i).1) = n} R
      (TauCeti.HeisenbergFockSpace.weightPiece b n) :=
  (coloredPolynomialBasis R n).map (TauCeti.HeisenbergFockSpace.weightPieceEquiv b n).symm

/-- The actual Fock coordinates of a profile basis vector are its recovered oscillator monomial. -/
theorem coloredFockBasis_coordinates {H : Type*} [AddCommGroup H] [Module R H]
    (b : Module.Basis I R H) (n : ℕ)
    (p : {p : I → Σ m : ℕ, Nat.Partition m // (∑ i, (p i).1) = n}) :
    SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ => b)
      (coloredFockBasis R b n p : TauCeti.HeisenbergFockSpace R H) =
        MvPolynomial.monomial ((coloredFiberEquiv n).symm p).val 1 := by
  rw [← TauCeti.HeisenbergFockSpace.coe_weightPieceEquiv_apply b n]
  simp only [coloredFockBasis, Module.Basis.map_apply, LinearEquiv.apply_symm_apply]
  exact coloredPolynomialBasis_apply R n p

/-- For every n, the Fock weight-piece dimension is the exact native colored profile count. -/
theorem finrank_weightPiece_eq_colored_profiles [Nontrivial R]
    {H : Type*} [AddCommGroup H] [Module R H] (b : Module.Basis I R H) (n : ℕ) :
    Module.finrank R (TauCeti.HeisenbergFockSpace.weightPiece b n) =
      Nat.card {p : I → Σ m : ℕ, Nat.Partition m // (∑ i, (p i).1) = n} :=
  Module.finrank_eq_nat_card_basis (coloredFockBasis R b n)

end FockBasis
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

/-- Every coefficient is the finite convolution of the native partition counts by color size. -/
theorem colored_profiles_count (n : ℕ) :
    Nat.card {p : I → Σ m : ℕ, Nat.Partition m // (∑ i, (p i).1) = n} =
      ∑ s : {s : I → ℕ // s ∈ Finset.piAntidiag Finset.univ n},
        ∏ i : I, Nat.card (Nat.Partition (s.val i)) := by
  rw [Nat.card_congr (coloredProfilesSizeEquiv n), Nat.card_sigma]
  simp_rw [Nat.card_pi]

/-- The actual Fock piece has the finite native partition-convolution dimension in every degree. -/
theorem finrank_weightPiece_partition_convolution (R : Type*) [CommRing R] [Nontrivial R]
    {H : Type*} [AddCommGroup H] [Module R H] (b : Module.Basis I R H) (n : ℕ) :
    Module.finrank R (TauCeti.HeisenbergFockSpace.weightPiece b n) =
      ∑ s : {s : I → ℕ // s ∈ Finset.piAntidiag Finset.univ n},
        ∏ i : I, Nat.card (Nat.Partition (s.val i)) := by
  rw [finrank_weightPiece_eq_colored_profiles, colored_profiles_count]

end Counts
section Series
variable {H : Type*} (R : Type*) [CommRing R] [AddCommGroup H] [Module R H]

omit [Fintype I] in
/-- The dimension series of the actual native Fock creation-weight pieces. -/
def dimensionSeries (b : Module.Basis I R H) : PowerSeries ℕ :=
  PowerSeries.mk fun n => Module.finrank R (TauCeti.HeisenbergFockSpace.weightPiece b n)

omit [Fintype I] in
/-- Every coefficient is the exact dimension of its actual Fock weight piece. -/
theorem coeff_dimensionSeries (b : Module.Basis I R H) (n : ℕ) :
    PowerSeries.coeff n (dimensionSeries R b) =
      Module.finrank R (TauCeti.HeisenbergFockSpace.weightPiece b n) := by
  simp only [dimensionSeries, PowerSeries.coeff_mk]

variable [Nontrivial R]

omit [Fintype I] [Nontrivial R] in
/-- The zero piece has genuine finrank one for every basis index type. -/
private theorem finrank_piece_zero (b : Module.Basis I R H) :
    Module.finrank R (weightPiece b 0) = 1 := by
  rcases subsingleton_or_nontrivial R with h | h
  · let _ := h
    exact Module.finrank_subsingleton
  · let _ := h
    classical
    let _ := Finsupp.nonTorsionWeight_of ℕ (fun p : Σ _ : ℕ, I => p.1 + 1)
      (fun p => Nat.succ_ne_zero p.1)
    rw [finrank_weightPiece]
    apply Nat.card_eq_one_iff_unique.mpr
    refine ⟨⟨fun d e => Subtype.ext ?_⟩, ⟨⟨0, by simp⟩⟩⟩
    exact (Finsupp.weight_eq_zero_iff_eq_zero _).mp d.property |>.trans
      ((Finsupp.weight_eq_zero_iff_eq_zero _).mp e.property).symm
omit [Fintype I] in
/-- Every positive piece contains an infinite family of distinct creation monomials. -/
private theorem infinite_positive_exponents [Infinite I] (n : ℕ) (hn : n ≠ 0) :
    Infinite {d : (Σ _ : ℕ, I) →₀ ℕ // Finsupp.weight (fun p => p.1 + 1) d = n} := by
  classical
  let f (i : I) : {d : (Σ _ : ℕ, I) →₀ ℕ // Finsupp.weight (fun p => p.1 + 1) d = n} :=
    ⟨Finsupp.single ⟨0, i⟩ n, by simp [Finsupp.weight_single]⟩
  apply Infinite.of_injective f
  intro i j h
  exact congrArg (fun p : Σ _ : ℕ, I => p.2)
    (Finsupp.single_left_injective hn (congrArg Subtype.val h))
omit [Fintype I] in
/-- Its finrank is zero because its actual monomial basis has infinite index. -/
private theorem finrank_piece_positive (b : Module.Basis I R H) [Infinite I] (n : ℕ) (hn : n ≠ 0) :
    Module.finrank R (weightPiece b n) = 0 := by
  let _ := infinite_positive_exponents (I := I) n hn
  rw [finrank_weightPiece]
  exact Nat.card_eq_zero_of_infinite
omit [Fintype I] in
/-- The finrank series of an infinite-basis carrier is the vacuum series. -/
private theorem dimensionSeries_of_infinite (b : Module.Basis I R H) [Infinite I] :
    dimensionSeries R b = 1 := by
  ext n
  rw [coeff_dimensionSeries]
  by_cases hn : n = 0
  · subst n
    simp [finrank_piece_zero]
  · simp [finrank_piece_positive R b n hn, hn]

omit [Fintype I] in
/-- The all-degree dimension series maps to the power of the given native partition series. -/
theorem map_dimensionSeries_eq_partition_power
    (b : Module.Basis I R H) {A : Type*} [CommSemiring A] :
    (dimensionSeries R b).map (Nat.castRingHom A) =
      Nat.Partition.genFun (fun _ _ => (1 : A)) ^ Module.finrank R H := by
  rcases finite_or_infinite I with h | h
  · let _ := h
    let _ := Fintype.ofFinite I
    classical
    rw [Module.finrank_eq_card_basis b]
    let P := Nat.Partition.genFun (fun _ _ => (1 : A))
    have hP : ∀ n, PowerSeries.coeff n P = (Nat.card (Nat.Partition n) : A) := by
      intro n
      simp [P, Nat.Partition.coeff_genFun, Nat.card_eq_fintype_card]
    ext n
    simp only [PowerSeries.coeff_map, coeff_dimensionSeries]
    change (Module.finrank R (TauCeti.HeisenbergFockSpace.weightPiece b n) : A) = _
    rw [finrank_weightPiece_partition_convolution]
    simp only [Nat.cast_sum, Nat.cast_prod]
    calc
      _ = PowerSeries.coeff n (∏ _i : I, P) := by
        rw [PowerSeries.coeff_prod]
        simp_rw [hP]
        simp only [Finset.finsuppAntidiag, Finset.sum_map, Finset.attach_eq_univ]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.prod_congr rfl
        intro i _
        rfl
      _ = PowerSeries.coeff n (P ^ Fintype.card I) := by simp
  · let _ := h
    simp [dimensionSeries_of_infinite, b.linearIndependent.finrank_eq_zero_of_infinite]

end Series
section Euler
open scoped PowerSeries.WithPiTopology
variable {A : Type*} [CommRing A] [TopologicalSpace A]
omit [Fintype I] in
/-- An integer-coefficient supplier in the fixed discrete coefficient topology. -/
private theorem hasProd_dimensionSeries_int {H : Type*} (R : Type*)
    [CommRing R] [Nontrivial R] [AddCommGroup H] [Module R H]
    (b : Module.Basis I R H) :
    let _ : TopologicalSpace ℤ := ⊥;
    HasProd (fun m : ℕ => ((1 - PowerSeries.X ^ (m + 1) : PowerSeries ℤ).invOfUnit 1) ^
        Module.finrank R H) ((dimensionSeries R b).map (Nat.castRingHom ℤ)) := by
  let : TopologicalSpace ℤ := ⊥
  let : DiscreteTopology ℤ := ⟨rfl⟩
  rw [map_dimensionSeries_eq_partition_power R b]
  have h := (Nat.Partition.hasProd_genFun (fun _ _ => (1 : ℤ))).pow (Module.finrank R H)
  have hFactor (m : ℕ) :
      (1 : PowerSeries ℤ) + ∑' j : ℕ, PowerSeries.X ^ ((m + 1) * (j + 1)) =
        (1 - PowerSeries.X ^ (m + 1) : PowerSeries ℤ).invOfUnit 1 := by
    have h0 : (PowerSeries.X ^ (m + 1) : PowerSeries ℤ).constantCoeff = 0 := by simp
    have hs := PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero h0
    have hsplit := hs.sum_add_tsum_nat_add 1
    have hg : (1 : PowerSeries ℤ) + ∑' j : ℕ, PowerSeries.X ^ ((m + 1) * (j + 1)) =
        ∑' j : ℕ, (PowerSeries.X ^ (m + 1) : PowerSeries ℤ) ^ j := by
      simpa [pow_mul] using hsplit
    rw [hg]
    have hc : (1 - PowerSeries.X ^ (m + 1) : PowerSeries ℤ).constantCoeff = (1 : ℤˣ) := by
      simp
    calc
      _ = (∑' j : ℕ, (PowerSeries.X ^ (m + 1) : PowerSeries ℤ) ^ j) * 1 := (mul_one _).symm
      _ = (∑' j : ℕ, (PowerSeries.X ^ (m + 1) : PowerSeries ℤ) ^ j) *
          ((1 - PowerSeries.X ^ (m + 1)) *
            (1 - PowerSeries.X ^ (m + 1) : PowerSeries ℤ).invOfUnit 1) :=
        congrArg _ (PowerSeries.mul_invOfUnit _ 1 hc).symm
      _ = ((∑' j : ℕ, (PowerSeries.X ^ (m + 1) : PowerSeries ℤ) ^ j) *
          (1 - PowerSeries.X ^ (m + 1))) *
            (1 - PowerSeries.X ^ (m + 1) : PowerSeries ℤ).invOfUnit 1 :=
        (mul_assoc _ _ _).symm
      _ = _ := by
        rw [PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero h0, one_mul]
  convert h using 1
  funext m
  apply congrArg (fun p : PowerSeries ℤ => p ^ Module.finrank R H)
  rw [← hFactor]
  apply congrArg (fun p : PowerSeries ℤ => 1 + p)
  apply tsum_congr
  intro j
  exact (one_smul ℤ _).symm

omit [Fintype I] in
/-- The actual all-degree Fock dimensions are the convergent full inverse Euler product. -/
theorem hasProd_dimensionSeries {H : Type*} (R : Type*)
    [CommRing R] [Nontrivial R] [AddCommGroup H] [Module R H]
    (b : Module.Basis I R H) :
    HasProd (fun m : ℕ => ((1 - PowerSeries.X ^ (m + 1) : PowerSeries A).invOfUnit 1) ^
        Module.finrank R H) ((dimensionSeries R b).map (Nat.castRingHom A)) := by
  let : TopologicalSpace ℤ := ⊥
  let : DiscreteTopology ℤ := ⟨rfl⟩
  let f : PowerSeries ℤ →+* PowerSeries A := PowerSeries.map (Int.castRingHom A)
  have hc : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro p
    rw [ContinuousAt, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
    intro n
    simpa only [f, PowerSeries.coeff_map, Function.comp_def] using
      ((continuous_of_discreteTopology : Continuous (Int.castRingHom A)).comp
        (PowerSeries.WithPiTopology.continuous_coeff ℤ n)).tendsto p
  have hi (m : ℕ) :
      f ((1 - PowerSeries.X ^ (m + 1) : PowerSeries ℤ).invOfUnit 1) =
      (1 - PowerSeries.X ^ (m + 1) : PowerSeries A).invOfUnit 1 := by
    have hm : f (1 - PowerSeries.X ^ (m + 1)) =
        (1 - PowerSeries.X ^ (m + 1) : PowerSeries A) := by simp [f]
    have hleft : (1 - PowerSeries.X ^ (m + 1) : PowerSeries A) *
        f ((1 - PowerSeries.X ^ (m + 1) : PowerSeries ℤ).invOfUnit 1) = 1 := by
      rw [← hm, ← map_mul]
      rw [PowerSeries.mul_invOfUnit _ 1 (by simp), map_one]
    have hright := PowerSeries.invOfUnit_mul
      (1 - PowerSeries.X ^ (m + 1) : PowerSeries A) 1 (by simp)
    calc
      _ = 1 * f ((1 - PowerSeries.X ^ (m + 1) : PowerSeries ℤ).invOfUnit 1) := by rw [one_mul]
      _ = ((1 - PowerSeries.X ^ (m + 1) : PowerSeries A).invOfUnit 1 *
          (1 - PowerSeries.X ^ (m + 1))) *
          f ((1 - PowerSeries.X ^ (m + 1) : PowerSeries ℤ).invOfUnit 1) := by rw [hright]
      _ = _ := by rw [mul_assoc, hleft, mul_one]
  have hp := (hasProd_dimensionSeries_int R b).map f hc
  convert hp using 1
  · ext m
    simp only [Function.comp_apply, map_pow, hi]
  · ext n
    simp [f, PowerSeries.coeff_map]

end Euler

end TauCeti.HeisenbergFockSpace
