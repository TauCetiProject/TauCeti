/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.HighestWeight.Vector
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.TwoWeylCocharacter
import TauCeti.Algebra.AlgebraicGroup.Dynamic.HighestWeight.Existence
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# Weights killed by every coroot extend to characters

Let `G = Spec H` be a smooth connected affine group over a field `k` of any characteristic,
`D(M) → G` a closed diagonalizable subgroup, and `P` a finite root datum with weight lattice `M` and
base `b`. As in `TauCeti.Algebra.AlgebraicGroup.Dynamic.HighestWeight.Existence`, suppose that the
nontrivial weights of `D(M)` on `Lie G` are roots of `P`, that `D(M)` contains the centralizer of
the cocharacter `2ρ^∨`, and that the simple reflections are induced by the Weyl group of `D(M)` in
`G`. For a split reductive group and a split maximal torus these are the usual data.

A weight `ν` which every coroot kills is then the restriction of a character of `G`. It is dominant,
so it is the highest weight of a simple representation `L`. For every weight `y` of `L` some
conjugate `w y` is dominant, hence `⟨w y, 2ρ^∨⟩ ≥ 0 = ⟨ν, 2ρ^∨⟩`. All weights of `L` other than `ν`
have a smaller pairing with `2ρ^∨` than `ν`, so `w y = ν`, and then `y = ν` because the Weyl group
fixes `ν`. The weight space of `ν` is a line, so `L` is one-dimensional, and `G` acts on it through
a character that restricts to `ν`.

In characteristic zero this is usually deduced from the decomposition of `Lie G` into its center and
its derived algebra, which fails in positive characteristic.

## Main results

* `BialgHom.IsHighestWeight.eq_of_mem_corootKer`: a simple representation whose highest weight is
  killed by every coroot has no other weight.
* `BialgHom.exists_groupLike_eq_single_of_mem_corootKer`: a weight killed by every coroot is the
  restriction of a character of `G`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), Part II, 1.18 and 2.4–2.7.
* J. S. Milne, *Algebraic Groups* (2017), §22.
-/

public section

open TauCeti TauCeti.DiagonalizableGroup RootPairing
open scoped TensorProduct

namespace BialgHom

universe u

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  [ConnectedSpace (PrimeSpectrum H)] {M : Type u} {ι N : Type*} [Finite ι] [AddCommGroup M]
  [AddCommGroup N] {π : H →ₐc[k] MonoidAlgebra k (Multiplicative M)} {P : RootDatum ι M N}
  {b : P.Base} {ν : M} (hν : ν ∈ P.corootKer) (hπ : Function.Surjective π)
  (hlevi : ∀ h, π h = 0 →
    h ∈ Cocharacter.leviDefiningHopfIdeal (π.cocharacter (P.twoWeylCocharacter b)))
  (hW : ∀ i ∈ b.support, ∃ σ ∈ weylGroup π hπ, ∀ x : M, σ (.ofAdd x) = .ofAdd (P.reflection i x))

include hν hlevi hW

/-- **A simple representation whose highest weight `ν` is killed by every coroot has only the weight
`ν`.** Here `G` is smooth and connected over a field, the closed subgroup `D(M)` contains the
centralizer of the cocharacter `2ρ^∨`, and its Weyl group in `G` induces the simple reflections. -/
theorem IsHighestWeight.eq_of_mem_corootKer {L : Type*} [AddCommGroup L] [Module k L]
    [Comodule k H L] [IsSimpleOrder (Subcomodule k H L)]
    (hL : π.IsHighestWeight (P.twoWeylCocharacter b) L (.ofAdd ν)) {y : M}
    (hy : weightSpace L π.toCoalgHom (.ofAdd y) ≠ ⊥) : y = ν := by
  have := b.isReduced
  have hν₀ : pairing (.ofAdd ν) (P.twoWeylCocharacter b) = 0 := by
    rw [pairing_ofAdd_twoWeylCocharacter_eq_posCorootSum, posCorootSum_def]
    exact Finset.sum_eq_zero fun i _ ↦ mem_corootKer.mp hν i
  obtain ⟨x, ⟨⟨w, rfl⟩, hx⟩, -⟩ := existsUnique_mem_orbit_inter_dominantChamber P b y
  have hwy : w • y = ν := by
    by_contra hne
    have := hL.pairing_lt hlevi (y := .ofAdd (w • y)) (Multiplicative.ofAdd.injective.ne hne)
      ((weightSpace_ofAdd_smul_eq_bot_iff π hπ b hW w y).not.mpr hy)
    exact (P.pairing_ofAdd_twoWeylCocharacter_nonneg b hx).not_gt (hν₀ ▸ this)
  rw [← inv_smul_smul w y, hwy, weylGroup_smul_eq_self_of_mem_corootKer hν]

/-- **A weight which every coroot kills is the restriction of a character of `G`**, over a field of
any characteristic. Here `G` is smooth and connected, the nontrivial adjoint weights of the closed
subgroup `D(M)` are roots, `D(M)` contains the centralizer of the cocharacter `2ρ^∨`, and its Weyl
group in `G` induces the simple reflections. -/
theorem exists_groupLike_eq_single_of_mem_corootKer
    (hroot : ∀ α ∈ Derivation.nontrivialAdjointWeights π, ∃ i, α = .ofAdd (P.root i)) :
    ∃ χ : GroupLike k H, π χ = MonoidAlgebra.single (.ofAdd ν) 1 := by
  classical
  have := b.isReduced
  have hψ (i) (hi : i ∈ b.support) :
      0 < pairing (.ofAdd (P.root i)) (P.twoWeylCocharacter b) :=
    P.pairing_ofAdd_root_twoWeylCocharacter_pos b (support_subset_posRoots P b hi)
  obtain ⟨L, hL, hLν⟩ := (exists_isAtom_isHighestWeight_iff_mem_dominantChamber hroot hψ hπ hlevi
    hW).mpr ((mem_dominantChamber P b ν).mpr fun i _ ↦ (mem_corootKer.mp hν i).ge)
  have : IsSimpleOrder (Subcomodule k H L) := Subcomodule.isSimpleOrder_of_isAtom hL
  have htop : weightSpace L π.toCoalgHom (.ofAdd ν) = ⊤ := by
    rw [eq_top_iff, ← (isInternal_weightSpace L π.toCoalgHom).submodule_iSup_eq_top]
    refine iSup_le fun y ↦ ?_
    obtain hy | hy := eq_or_ne (weightSpace L π.toCoalgHom y) ⊥
    · exact hy.le.trans bot_le
    · rw [← hLν.eq_of_mem_corootKer (y := y.toAdd) hν hπ hlevi hW hy, ofAdd_toAdd]
  -- The highest weight space is a line, so `G` acts on `L` through a character `χ`.
  have hdim := hLν.finrank_weightSpace hlevi
  rw [htop, finrank_top] at hdim
  obtain ⟨χ, hχ, -⟩ := L.existsUnique_le_groupLikeWeightSpace_of_finrank_eq_one hdim
  have : Module.Finite k L := Module.finite_of_finrank_pos (hdim ▸ one_pos)
  obtain ⟨v, hv₀⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (hdim ▸ one_pos)
  have hv := (weightSpace_subcomodule L π.toCoalgHom _).le (htop.ge (Submodule.mem_top (x := v)))
  rw [Submodule.mem_comap, SMulMemClass.subtype_apply, mem_weightSpace,
    GroupLike.mem_weightSpace.mp (hχ v.property), TensorProduct.map_tmul] at hv
  refine ⟨χ, sub_eq_zero.mp <| by_contra fun hne ↦ tmul_ne_zero (R := k)
    (m := (v : H)) (by simpa using hv₀) hne ?_⟩
  rw [TensorProduct.tmul_sub, sub_eq_zero]
  exact hv

end BialgHom
