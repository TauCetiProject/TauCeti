/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.HighestWeight.Vector
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.Top
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Basis
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Dual
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.ExteriorPower
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Faithful
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.TwoWeylCocharacter
import TauCeti.Algebra.BigOperators.Finset.LayerCake
import TauCeti.Algebra.Group.Hom.Rational
import TauCeti.Algebra.Group.Subgroup.Closure
import TauCeti.LinearAlgebra.RootSystem.Dominance.TraceForm

/-!
# Highest weights detect the dominance order of rational cocharacters

Let `G = Spec H` be an affine group of finite type over a field `k` of any characteristic, and let
`D(X) → G` be a closed diagonalizable subgroup, given by a surjective morphism `π : H →ₐc[k] k[X]`.
Let `P` be a finite root datum with weight lattice `X` and base `b` whose simple reflections are
induced by elements of the Weyl group of `D(X)` in `G`, as for a split maximal torus in a connected
reductive group. A rational cocharacter of `D(X)` is an additive map `ν : X →+ ℚ`.

This file proves that `ν' - ν` is a nonnegative rational combination of simple coroots as soon as
`ν x ≤ ν' x` for every highest weight `x` of a finite-dimensional representation of `G`. Neither `ν`
nor `ν'` needs to be dominant. The point of the criterion is that it involves the value of `ν` at
one weight only, and this value is additive in `ν`, unlike the tuple of the slopes of `ν` in a
representation.

## The proof

The proof uses neither Weyl modules nor complete reducibility, so it does not produce a
representation with a given highest weight. The first three steps hold for every homomorphism
`D(X) → G`.

* Let `U` be a representation with a basis of weight vectors of weights `xᵢ`, and let `ψ` be a
  cocharacter. For an integer `a` the wedge product of the basis vectors with `⟨xᵢ, ψ⟩ ≥ a` is a
  highest weight vector in an exterior power of `U`. Hence `∑ ν xᵢ ≤ ∑ ν' xᵢ`, the sums over
  these `i`.
* For small `a` this compares the sums over all `i`. The dual of `U` has the weights `-xᵢ`, so
  these two sums are equal.
* Summation over `a` gives `∑ᵢ ψ xᵢ (ν' - ν) xᵢ ≥ 0`: the trace form of `U` pairs `ν' - ν`
  nonnegatively with `ψ`.
* If `U` is faithful, its weights generate `X` and are permuted by the simple reflections. For such
  a trace form, `RootPairing.exists_nonneg_eq_sum_coroot'_iff` recognizes the nonnegative
  combinations of the simple coroots by the pairings with the strictly dominant `ψ`.

## Main results

* `BialgHom.exists_nonneg_eq_add_sum_coroot'_of_forall_isHighestWeight`: highest weights detect
  dominance.
* `BialgHom.sum_mul_sub_nonneg_of_forall_isHighestWeight`: the inequality for the trace form.

## References

* M. Rapoport and M. Richartz, *On the classification and specialization of F-isocrystals with
  additional structure*, Compositio Math. 103 (1996), Lemma 2.2.
-/

public section

open TauCeti TauCeti.DiagonalizableGroup Module

namespace BialgHom

universe u

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  {π : H →ₐc[k] MonoidAlgebra k (Multiplicative X)}

/-- Suppose that `ν x ≤ ν' x` for every highest weight `x` of a finite-dimensional representation,
for the cocharacter `ψ`. In a representation with a basis of weight vectors, the sum of the values
of `ν` over the basis vectors whose weight has pairing at least `a` with `ψ` is at most that of
`ν'`: the wedge product of these vectors is a highest weight vector of an exterior power. -/
private theorem sum_filter_le_sum_filter_of_forall_isHighestWeight
    {ψ : Multiplicative X →* Multiplicative ℤ} {ν ν' : X →+ ℚ}
    (h : ∀ (V : Type u) [AddCommGroup V] [Module k V] [Comodule k H V] [FiniteDimensional k V]
      (x : X), π.IsHighestWeight ψ V (.ofAdd x) → ν x ≤ ν' x)
    {U : Type u} [AddCommGroup U] [Module k U] [Comodule k H U] {ι : Type*} [Fintype ι]
    (b : Basis ι k U) {wt : ι → X}
    (hb : ∀ i, b i ∈ weightSpace U π.toCoalgHom (.ofAdd (wt i))) (a : ℤ) :
    ∑ i with a ≤ pairing (.ofAdd (wt i)) ψ, ν (wt i) ≤
      ∑ i with a ≤ pairing (.ofAdd (wt i)) ψ, ν' (wt i) := by
  classical
  let : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Equiv.injective _)
  let s : Finset ι := {i | a ≤ pairing (.ofAdd (wt i)) ψ}
  let : Comodule k H (⋀[k]^s.card U) := Comodule.exteriorPower k H U s.card
  have : FiniteDimensional k U := .of_basis b
  have htop := b.isTopWeightVector_exteriorPower (π.cocharacter ψ)
    (fun i ↦ π.weightSpace_le_cocharacterWeightSpace_cocharacter U ψ _ (hb i))
    (s := ⟨s, rfl⟩) (a := a) (fun i ↦ by simp [s])
  have hwt := b.exteriorPower_mem_diagonalizableGroupWeightSpace π hb ⟨s, rfl⟩
  have hv := isHighestWeightVector_of_forall_cocharacterWeightSpace_eq_bot htop.ne_zero hwt
    (ψ := ψ) fun m hm ↦ htop.cocharacterWeightSpace_eq_bot m <| by
      simpa only [pairing_def, map_prod, toAdd_prod] using hm
  rw [← ofAdd_sum] at hv
  simpa only [map_sum] using h _ _ hv.isHighestWeight

/-- Suppose that `ν x ≤ ν' x` for every highest weight `x` of a finite-dimensional representation,
for the cocharacter `ψ`. Then the sums of the values of `ν` and of `ν'` over the weights of a
representation, with multiplicities, are equal: the highest weights of the determinant and of its
dual are opposite to each other. -/
private theorem sum_eq_sum_of_forall_isHighestWeight
    {ψ : Multiplicative X →* Multiplicative ℤ} {ν ν' : X →+ ℚ}
    (h : ∀ (V : Type u) [AddCommGroup V] [Module k V] [Comodule k H V] [FiniteDimensional k V]
      (x : X), π.IsHighestWeight ψ V (.ofAdd x) → ν x ≤ ν' x)
    {U : Type u} [AddCommGroup U] [Module k U] [Comodule k H U] {ι : Type*} [Fintype ι]
    (b : Basis ι k U) {wt : ι → X}
    (hb : ∀ i, b i ∈ weightSpace U π.toCoalgHom (.ofAdd (wt i))) :
    ∑ i, ν (wt i) = ∑ i, ν' (wt i) := by
  classical
  -- Below all weights, the sums over the weights of slope at least `a` are the total sums.
  have hle {U : Type u} [AddCommGroup U] [Module k U] [Comodule k H U] (b : Basis ι k U)
      {wt : ι → X} (hb : ∀ i, b i ∈ weightSpace U π.toCoalgHom (.ofAdd (wt i))) :
      ∑ i, ν (wt i) ≤ ∑ i, ν' (wt i) := by
    obtain ⟨a, ha⟩ := (Set.finite_range fun i ↦ pairing (.ofAdd (wt i)) ψ).bddBelow
    have := sum_filter_le_sum_filter_of_forall_isHighestWeight h b hb a
    rwa [Finset.filter_true_of_mem fun i _ ↦ ha ⟨i, rfl⟩] at this
  have : FiniteDimensional k U := .of_basis b
  let : Comodule k H (Dual k U) := Comodule.dual k H U
  -- The weights of the dual are the negatives of the weights of `U`.
  have hdual := hle b.dualBasis (wt := fun i ↦ -wt i)
    fun i ↦ by simpa only [ofAdd_neg] using b.dualBasis_mem_diagonalizableGroupWeightSpace π hb i
  simp only [map_neg, Finset.sum_neg_distrib, neg_le_neg_iff] at hdual
  exact (hle b hb).antisymm hdual

/-- **The trace form of a representation pairs `ν' - ν` nonnegatively** with a rational cocharacter
`μ`, if `ν x ≤ ν' x` for every highest weight `x` of a finite-dimensional representation, for the
cocharacters `ψ` that are positive wherever `μ` is positive. -/
theorem sum_mul_sub_nonneg_of_forall_isHighestWeight
    [IsAddFG X] {ν ν' μ : X →+ ℚ}
    (h : ∀ ψ : Multiplicative X →* Multiplicative ℤ,
      (∀ x : X, 0 < μ x → 0 < pairing (.ofAdd x) ψ) →
      ∀ (V : Type u) [AddCommGroup V] [Module k V] [Comodule k H V] [FiniteDimensional k V]
        (x : X), π.IsHighestWeight ψ V (.ofAdd x) → ν x ≤ ν' x)
    {U : Type u} [AddCommGroup U] [Module k U] [Comodule k H U] {ι : Type*} [Fintype ι]
    (b : Basis ι k U) {wt : ι → X}
    (hb : ∀ i, b i ∈ weightSpace U π.toCoalgHom (.ofAdd (wt i))) :
    0 ≤ ∑ i, μ (wt i) * (ν' - ν) (wt i) := by
  obtain ⟨m, μ', hm, hμ'⟩ := μ.exists_pos_nat_mul_eq_intCast
  have hm' : (0 : ℚ) < m := Nat.cast_pos.mpr hm
  have hpair (x : X) : pairing (.ofAdd x) (AddMonoidHom.toMultiplicative μ') = μ' x := by
    rw [pairing_def, AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd, toAdd_ofAdd]
  replace h := h (AddMonoidHom.toMultiplicative μ') fun x hx ↦ by
    rw [hpair, ← Int.cast_pos (R := ℚ), ← hμ']
    exact mul_pos hm' hx
  let w (i : ι) : ℤ := μ' (wt i)
  let d (i : ι) : ℚ := (ν' - ν) (wt i)
  -- The partial sums of `d` over the sets `{i | a ≤ w i}` are nonnegative, and the total vanishes.
  have hd (a : ℤ) : 0 ≤ ∑ i with a ≤ w i, d i := by
    simpa [d, w, hpair] using sum_filter_le_sum_filter_of_forall_isHighestWeight h b hb a
  have hd₀ : ∑ i, d i = 0 := by
    simpa [d, sub_eq_zero] using (sum_eq_sum_of_forall_isHighestWeight h b hb).symm
  obtain ⟨a, ha⟩ := (Set.finite_range w).bddBelow
  obtain ⟨c, hc⟩ := (Set.finite_range w).bddAbove
  have hcake := Finset.univ.sum_Ioc_sum_filter_le d (w := w) (a := a) (b := c)
    (fun i _ ↦ ha ⟨i, rfl⟩) fun i _ ↦ hc ⟨i, rfl⟩
  simp only [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hd₀, smul_zero, sub_zero] at hcake
  refine nonneg_of_mul_nonneg_right
    ((Finset.sum_nonneg fun a _ ↦ hd a).trans_eq (hcake.trans ?_)) hm'
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, hμ', zsmul_eq_mul]

/-- **Highest weights detect dominance.** Let `G` be an affine group of finite type over a field
`k`, and let `D(X)` be a closed diagonalizable subgroup. Let `P` be a finite root datum with weight
lattice `X`, the simple reflections of which are induced by the Weyl group of `D(X)` in `G`. If
`ν x ≤ ν' x` for every highest weight `x` of a finite-dimensional representation of `G`, for the
cocharacters `ψ` that are positive on the simple roots, then `ν' - ν` is a nonnegative combination
of the simple coroots. -/
theorem exists_nonneg_eq_add_sum_coroot'_of_forall_isHighestWeight
    [Algebra.FiniteType k H] (hπ : Function.Surjective π) {ι Y : Type*} [Finite ι] [AddCommGroup Y]
    {P : RootPairing ι ℤ X Y} (b : P.Base)
    (hW : ∀ i ∈ b.support, ∃ σ ∈ weylGroup π hπ,
      ∀ x : X, σ (.ofAdd x) = .ofAdd (P.reflection i x))
    {ν ν' : X →+ ℚ}
    (h : ∀ ψ : Multiplicative X →* Multiplicative ℤ,
      (∀ i ∈ b.support, 0 < pairing (.ofAdd (P.root i)) ψ) →
      ∀ (V : Type u) [AddCommGroup V] [Module k V] [Comodule k H V] [FiniteDimensional k V]
        (x : X), π.IsHighestWeight ψ V (.ofAdd x) → ν x ≤ ν' x) :
    ∃ c : ι → ℚ, (∀ i ∈ b.support, 0 ≤ c i) ∧
      ∀ x, ν' x = ν x + ∑ i ∈ b.support, P.coroot' i x • c i := by
  have := Algebra.FiniteType.of_surjective π.toAlgHom hπ
  have : IsAddFG X := AddGroup.fg_iff_mul_fg.mpr (MonoidAlgebra.fg_of_finiteType (R := k))
  obtain ⟨U, hU⟩ := Comodule.exists_isFaithful (k := k) (H := H)
  let : AddCommGroup U := Module.addCommMonoidToAddCommGroup k
  have : FiniteDimensional k U := hU.finite
  obtain ⟨J, _, bU, wt, hwt⟩ := exists_basis_mem_weightSpace (V := U) π.toCoalgHom
  have hclosure : AddSubgroup.closure (Set.range fun j ↦ (wt j).toAdd) = ⊤ :=
    (Subgroup.closure_range_ofAdd_comp_eq_top_iff _).mp <| by
      simpa [Function.comp_def] using hU.closure_range_eq_top hπ bU hwt
  have hperm (i) (hi : i ∈ b.support) :
      ∃ e : Equiv.Perm J, ∀ j, (wt (e j)).toAdd = P.reflection i (wt j).toAdd := by
    obtain ⟨σ, hσ, hσx⟩ := hW i hi
    obtain ⟨e, he⟩ :=
      bU.exists_perm_diagonalizableGroupWeight_eq_of_mem_weylGroup π hπ hwt hσ
    exact ⟨e, fun j ↦ by rw [he, ← toAdd_ofAdd (P.reflection i _), ← hσx, ofAdd_toAdd]⟩
  have hstrict : ∃ μ : X →+ ℚ, ∀ i ∈ b.support, 0 < μ (P.root i) := by
    refine ⟨(Int.castAddHom ℚ).comp (AddMonoidHom.toMultiplicative.symm (P.twoWeylCocharacter b)),
      fun i hi ↦ ?_⟩
    have h1 := P.pairing_ofAdd_root_twoWeylCocharacter_pos b (support_subset_posRoots P b hi)
    rw [pairing_def] at h1
    simpa using h1
  obtain ⟨c, hc, hsum⟩ := (P.exists_nonneg_eq_sum_coroot'_iff hclosure hperm hstrict
    (δ := ν' - ν)).mpr fun μ hμ ↦ sum_mul_sub_nonneg_of_forall_isHighestWeight
      (fun ψ hψ ↦ h ψ fun i hi ↦ hψ _ (hμ i hi)) bU hwt
  exact ⟨c, hc, fun x ↦ by rw [← hsum]; simp⟩

end BialgHom
