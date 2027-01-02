/-
Copyright (c) 2026 jcguu95. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.Colored.Basic
public import TauCeti.Algebra.Order.Antidiag.Finsupp.Equiv
public import TauCeti.Algebra.Lie.Heisenberg.Fock.Grading
public import Mathlib.Combinatorics.Enumerative.Partition.GenFun
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.RingTheory.MvPowerSeries.Inverse
public import TauCeti.RingTheory.PowerSeries.PiTopology
public import Mathlib.Topology.Instances.Int

/-!
# The character of the Heisenberg Fock grading

The colored partitions of a fixed total size index a basis of each Fock weight piece.
Its monomial coordinates are recovered by the existing symmetric-algebra equivalence.
The finrank series is a power of the partition generating series and a convergent
inverse Euler product. No bilinear form on `H` is involved; these results depend only
on the basis `b`.

For a nontrivial coefficient ring and an infinite basis index, positive pieces have finrank zero
by Mathlib's
convention, so the finrank series is `1`. The coefficient target of the Euler product
needs only a commutative ring and a topology.

## Main definitions

* `TauCeti.HeisenbergFockSpace.coloredFockBasis`: the partition-indexed weight-piece basis.
* `TauCeti.HeisenbergFockSpace.dimensionSeries`: the series of weight-piece finranks.

## Main results

* `TauCeti.HeisenbergFockSpace.equivMvPolynomial_coloredFockBasis`: monomial coordinates.
* `TauCeti.HeisenbergFockSpace.finrank_weightPiece_eq_sum_prod_card_partition`: dimensions.
* `TauCeti.HeisenbergFockSpace.map_dimensionSeries_eq_genFun_pow`: the partition-series power.
* `TauCeti.HeisenbergFockSpace.hasProd_dimensionSeries`: the full inverse Euler product.
## References

* E. Frenkel, *Vertex algebras and algebraic curves*, arXiv:math/0007054, §2.1 and §2.3,
  for graded vertex algebras and the creation-mode weight convention of the Heisenberg
  Fock representation.

-/
public section
noncomputable section
namespace TauCeti.HeisenbergFockSpace
open _root_.Nat.Partition TauCeti.Partition
variable {I : Type*} [Fintype I]

section FockBasis
variable (R : Type*) [CommRing R]

/-- Every degree of the actual Fock carrier has the corresponding native colored partition basis. -/
def coloredFockBasis {H : Type*} [AddCommGroup H] [Module R H]
    (b : Module.Basis I R H) (n : ℕ) :
    Module.Basis {p : I → Σ m : ℕ, Nat.Partition m // (∑ i, (p i).1) = n} R
      (TauCeti.HeisenbergFockSpace.weightPiece b n) :=
  (coloredPolynomialBasis R n).map (TauCeti.HeisenbergFockSpace.weightPieceEquiv b n).symm

/-- The monomial coordinates of a Fock basis vector are recovered from its colored partitions. -/
@[simp]
theorem equivMvPolynomial_coloredFockBasis {H : Type*} [AddCommGroup H] [Module R H]
    (b : Module.Basis I R H) (n : ℕ)
    (p : {p : I → Σ m : ℕ, Nat.Partition m // (∑ i, (p i).1) = n}) :
    SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ => b)
      (coloredFockBasis R b n p : TauCeti.HeisenbergFockSpace R H) =
        MvPolynomial.monomial ((coloredFiberEquiv n).symm p).val 1 := by
  rw [← TauCeti.HeisenbergFockSpace.coe_weightPieceEquiv_apply b n]
  simp only [coloredFockBasis, Module.Basis.map_apply, LinearEquiv.apply_symm_apply]
  exact coloredPolynomialBasis_apply R n p

/-- For every n, the Fock weight-piece dimension is the exact native colored profile count. -/
theorem finrank_weightPiece_eq_natCard [Nontrivial R]
    {H : Type*} [AddCommGroup H] [Module R H] (b : Module.Basis I R H) (n : ℕ) :
    Module.finrank R (TauCeti.HeisenbergFockSpace.weightPiece b n) =
      Nat.card {p : I → Σ m : ℕ, Nat.Partition m // (∑ i, (p i).1) = n} :=
  Module.finrank_eq_nat_card_basis (coloredFockBasis R b n)

end FockBasis
section Counts
variable [DecidableEq I]

/-- The actual Fock piece has the finite native partition-convolution dimension in every degree. -/
theorem finrank_weightPiece_eq_sum_prod_card_partition (R : Type*) [CommRing R] [Nontrivial R]
    {H : Type*} [AddCommGroup H] [Module R H] (b : Module.Basis I R H) (n : ℕ) :
    Module.finrank R (TauCeti.HeisenbergFockSpace.weightPiece b n) =
      ∑ s : {s : I → ℕ // s ∈ Finset.piAntidiag Finset.univ n},
        ∏ i : I, Nat.card (Nat.Partition (s.val i)) := by
  rw [finrank_weightPiece_eq_natCard, natCard_coloredProfiles_eq_sum_prod]

end Counts
section Series
variable {H : Type*} (R : Type*) [CommRing R] [AddCommGroup H] [Module R H]

omit [Fintype I] in
/-- The finrank series of the Fock creation-weight pieces.
For nontrivial `R` and infinite `I`, positive pieces
have finrank zero by Mathlib's convention, so this series is `1`. -/
def dimensionSeries (b : Module.Basis I R H) : PowerSeries ℕ :=
  PowerSeries.mk fun n => Module.finrank R (TauCeti.HeisenbergFockSpace.weightPiece b n)

omit [Fintype I] in
/-- Every coefficient is the finrank of its Fock weight piece. -/
@[simp]
theorem coeff_dimensionSeries (b : Module.Basis I R H) (n : ℕ) :
    PowerSeries.coeff n (dimensionSeries R b) =
      Module.finrank R (TauCeti.HeisenbergFockSpace.weightPiece b n) := by
  simp only [dimensionSeries, PowerSeries.coeff_mk]

variable [Nontrivial R]

omit [Fintype I] in
/-- The finrank series of an infinite-basis carrier is the vacuum series. -/
@[simp]
theorem dimensionSeries_eq_one_of_infinite (b : Module.Basis I R H) [Infinite I] :
    dimensionSeries R b = 1 := by
  ext n
  rw [coeff_dimensionSeries]
  by_cases hn : n = 0
  · subst n
    simp [finrank_weightPiece_zero]
  · simp [finrank_weightPiece_of_infinite b n hn, hn]

omit [Fintype I] in
/-- The all-degree dimension series maps to the power of the given native partition series. -/
theorem map_dimensionSeries_eq_genFun_pow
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
    simp only [PowerSeries.coeff_map, coeff_dimensionSeries, Nat.coe_castRingHom]
    rw [finrank_weightPiece_eq_sum_prod_card_partition]
    simp only [Nat.cast_sum, Nat.cast_prod]
    calc
      _ = PowerSeries.coeff n (∏ _i : I, P) := by
        rw [PowerSeries.coeff_prod]
        simp_rw [hP]
        have hsum := Finset.sum_piAntidiag_eq_sum_finsuppAntidiag Finset.univ n
          (fun s => ∏ i : I, (Nat.card (Nat.Partition (s i)) : A))
        rw [← Finset.sum_attach] at hsum
        simpa only [Finset.attach_eq_univ] using hsum
      _ = PowerSeries.coeff n (P ^ Fintype.card I) := by simp
  · let _ := h
    simp [dimensionSeries_eq_one_of_infinite, b.linearIndependent.finrank_eq_zero_of_infinite]

end Series
section Euler
open scoped PowerSeries.WithPiTopology
variable {A : Type*} [CommRing A] [TopologicalSpace A]
omit [Fintype I] in
/-- An integer-coefficient supplier in the fixed discrete coefficient topology. -/
private theorem hasProd_dimensionSeries_int {H : Type*} (R : Type*)
    [CommRing R] [Nontrivial R] [AddCommGroup H] [Module R H]
    (b : Module.Basis I R H) :
    HasProd (fun m : ℕ => ((1 - PowerSeries.X ^ (m + 1) : PowerSeries ℤ).invOfUnit 1) ^
        Module.finrank R H) ((dimensionSeries R b).map (Nat.castRingHom ℤ)) := by
  rw [map_dimensionSeries_eq_genFun_pow R b]
  have h := (Nat.Partition.hasProd_genFun (fun _ _ => (1 : ℤ))).pow (Module.finrank R H)
  have hFactor (m : ℕ) :
      (1 : PowerSeries ℤ) + ∑' j : ℕ, PowerSeries.X ^ ((m + 1) * (j + 1)) =
        (1 - PowerSeries.X ^ (m + 1) : PowerSeries ℤ).invOfUnit 1 := by
    have h0 : (PowerSeries.X ^ (m + 1) : PowerSeries ℤ).constantCoeff = 0 := by simp
    simp_rw [pow_mul]
    have hs := PowerSeries.WithPiTopology.hasSum_pow_succ_invOfUnit_one_sub h0
    simpa only [add_comm] using (eq_sub_iff_add_eq.mp hs.tsum_eq)
  convert h using 1
  funext m
  apply congrArg (fun p : PowerSeries ℤ => p ^ Module.finrank R H)
  rw [← hFactor]
  apply congrArg (fun p : PowerSeries ℤ => 1 + p)
  rw [← (Nat.Partition.hasSum_genFunTerm _ (Nat.succ_ne_zero m)).tsum_eq]
  exact tsum_congr fun j => (one_smul ℤ _).symm

omit [Fintype I] in
/-- The actual all-degree Fock dimensions are the convergent full inverse Euler product. -/
theorem hasProd_dimensionSeries {H : Type*} (R : Type*)
    [CommRing R] [Nontrivial R] [AddCommGroup H] [Module R H]
    (b : Module.Basis I R H) :
    HasProd (fun m : ℕ => ((1 - PowerSeries.X ^ (m + 1) : PowerSeries A).invOfUnit 1) ^
        Module.finrank R H) ((dimensionSeries R b).map (Nat.castRingHom A)) := by
  let f : PowerSeries ℤ →+* PowerSeries A := PowerSeries.map (Int.castRingHom A)
  have hc : Continuous f :=
    PowerSeries.WithPiTopology.continuous_map continuous_of_discreteTopology
  have hi (m : ℕ) :
      f ((1 - PowerSeries.X ^ (m + 1) : PowerSeries ℤ).invOfUnit 1) =
      (1 - PowerSeries.X ^ (m + 1) : PowerSeries A).invOfUnit 1 := by
    simp [f]
  have hp := (hasProd_dimensionSeries_int R b).map f hc
  convert hp using 1
  · ext m
    simp only [Function.comp_apply, map_pow, hi]
  · ext n
    simp [f, PowerSeries.coeff_map]

end Euler

end TauCeti.HeisenbergFockSpace
