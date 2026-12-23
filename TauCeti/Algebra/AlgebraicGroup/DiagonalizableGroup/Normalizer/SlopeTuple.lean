/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.FormalCharacter
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.SlopeTuple
public import TauCeti.LinearAlgebra.RootSystem.Chamber
import TauCeti.LinearAlgebra.RootSystem.Inversions.Length
import TauCeti.LinearAlgebra.RootSystem.Weyl.DominantIntegral

/-!
# Dominance of cocharacters and slope tuples of representations

Let `G = Spec H` be an affine group scheme over a field `k` and let `D(X) → G` be a closed
diagonalizable subgroup, given by a surjective morphism `π : H →ₐc[k] k[X]`. Suppose that `X` is
the weight lattice of a root datum `P` whose Weyl group acts on `X` through the Weyl group of
`D(X)` in `G`. This is the situation of a split maximal torus in a reductive group.

A rational cocharacter of `D(X)` is a homomorphism `ν : X →+ ℚ`. If `ν` is dominant and `ν' - ν` is
a nonnegative rational combination of positive coroots, then in every finite-dimensional
representation of `G` the decreasing slope tuple of `ν` lies below that of `ν'` in the dominance
order. The values may lie in any linearly ordered additive group in place of `ℚ`.

## Main results

* `BialgHom.dominates_slopeTuple_of_eq_add_sum_coroot'`: the comparison of slope tuples in every
  representation.

## References

* M. Rapoport and M. Richartz, *On the classification and specialization of `F`-isocrystals with
  additional structure*, Compositio Math. 103 (1996), 153–181, Lemma 2.2.
-/

public section

open TauCeti Module

namespace BialgHom

universe u v w x

variable {k : Type u} {H : Type v} {X : Type w} [Field k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X]
variable (π : H →ₐc[k] MonoidAlgebra k (Multiplicative X)) (hπ : Function.Surjective π)

/-- **Dominance of cocharacters gives dominance of the slope tuples in every representation.** Let
`P` be a root datum with weight lattice `X`, whose Weyl group acts on `X` by elements of the Weyl
group of the closed subgroup `D(X)` of `G`. Let `ν` be nonnegative on the simple roots, and let
`ν' = ν + ∑ cᵢ αᵢ^∨` with `cᵢ ≥ 0`, the sum over the simple coroots. Then the slope tuple of `ν` in
a finite-dimensional representation `V` of `G` lies below that of `ν'`. -/
theorem dominates_slopeTuple_of_eq_add_sum_coroot' {ι Y : Type*} [Finite ι] [AddCommGroup Y]
    {P : RootPairing ι ℤ X Y} [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base)
    (hW : ∀ w : P.weylGroup, ∃ σ ∈ weylGroup π hπ,
      ∀ x : X, σ (Multiplicative.ofAdd x) = Multiplicative.ofAdd (w • x))
    (V : Type x) [AddCommGroup V] [Module k V] [Comodule k H V] [FiniteDimensional k V]
    {M : Type*} [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M] {ν ν' : X →+ M}
    (hν : ∀ i ∈ b.support, 0 ≤ ν (P.root i)) {c : ι → M} (hc : ∀ i ∈ b.support, 0 ≤ c i)
    (h : ∀ x, ν' x = ν x + ∑ i ∈ b.support, P.coroot' i x • c i) :
    letI : Comodule k (MonoidAlgebra k (Multiplicative X)) V :=
      Comodule.Corestrict (M := V) π.toCoalgHom
    Dominates (Comodule.slopeTuple k (Multiplicative X) V (AddMonoidHom.toMultiplicative ν))
      (Comodule.slopeTuple k (Multiplicative X) V (AddMonoidHom.toMultiplicative ν')) := by
  let : Comodule k (MonoidAlgebra k (Multiplicative X)) V :=
    Comodule.Corestrict (M := V) π.toCoalgHom
  refine Comodule.dominates_slopeTuple_of_forall_exists_mulEquiv fun g ↦ ?_
  have : Finite P.weylGroup := P.finite_weylGroup_of_base b
  -- Move the weight `x` to a dominant weight `w • x`.
  obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective g
  obtain ⟨w, hw⟩ := P.exists_mem_dominantChamber_of_finite_weylGroup b x
  rw [RootPairing.mem_dominantChamber] at hw
  obtain ⟨σ, hσ, hσx⟩ := hW w
  refine ⟨σ, mapDomain_formalCharacter_of_mem_weylGroup π hπ V hσ, ?_⟩
  rw [hσx, AddMonoidHom.toMultiplicative_apply_apply, AddMonoidHom.toMultiplicative_apply_apply,
    toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd]
  -- `w • x - x` is a sum of positive roots, on which `ν` is nonnegative.
  have hcone : w • x - x ∈ posRootCone P b := by
    simpa only [inv_smul_smul] using sub_weylGroup_smul_mem_posRootCone_of_dominantIntegral
      (fun i hi ↦ ⟨_, (Int.toNat_of_nonneg (hw i hi)).symm⟩) w⁻¹
  have h₁ : ν x ≤ ν (w • x) := by
    obtain ⟨f, hf⟩ := (mem_posRootCone P b).mp hcone
    have h₀ : 0 ≤ ν (w • x - x) := by
      rw [hf, map_sum]
      exact Finset.sum_nonneg fun i hi ↦ by
        rw [map_nsmul]
        exact nsmul_nonneg (hν i hi) _
    rwa [map_sub, sub_nonneg] at h₀
  -- The coroots are nonnegative on the dominant weight `w • x`.
  rw [h]
  exact h₁.trans (le_add_of_nonneg_right
    (Finset.sum_nonneg fun i hi ↦ zsmul_nonneg (hc i hi) (hw i hi)))

end BialgHom
