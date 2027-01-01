/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Smooth
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent.BaseChange
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.RationalPoints
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.WeightSpace
import TauCeti.Algebra.AlgebraicGroup.Torus.SmoothConnected

/-!
# Centralizers of regular cocharacters in a group with root groups

Let `G` be an affine group of finite type over a commutative ring `R` with projective cotangent
space, with a split maximal torus `T` and a system of root groups, and let `k` be a field over `R`
such that `G_k` is connected. This file shows that `T_k` is the centralizer in `G_k` of every
cocharacter of `T` which pairs to a nonzero integer with every root.

The fibre `G_k` is smooth (`TauCeti.SplitMaximalTorus.RootGroups.algebraSmooth_baseChange`), so the
centralizer can be compared with `T_k` on Lie algebras. There the weights of `T_k` are `1`, with
weight space `Lie T_k`, and roots
(`TauCeti.SplitMaximalTorus.RootGroups.nontrivialAdjointWeights_baseChange_subset_range_root`).

If `G` is itself a connected group of finite type over a field, then it is smooth, and `T` is the
centralizer in `G` of its regular cocharacters. There is no condition on the characteristic.

## Main results

* `leviDefiningHopfIdeal_cocharacter_baseChange_eq_definingIdeal`, in the namespace
  `TauCeti.SplitMaximalTorus.RootGroups`: in a connected fibre `G_k` the torus is the centralizer of
  its regular cocharacters.
* `TauCeti.SplitMaximalTorus.RootGroups.leviDefiningHopfIdeal_cocharacter_eq_definingIdeal`: the
  same for a connected group over a field.

## References

* J. S. Milne, *Algebraic Groups* (2017), §13.d and §21.d.
-/

public section

open TauCeti.HopfIdeal
open scoped TensorProduct

universe u v w

namespace TauCeti.SplitMaximalTorus.RootGroups

section BaseChange

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]
  [Module.Projective R (Bialgebra.CotangentSpace R H)] {r : ℕ} {T : SplitMaximalTorus R H r}
  {ι Y : Type*} [AddCommGroup Y] {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  (D : T.RootGroups P)
  (k : Type u) [Field k] [Algebra R k] [ConnectedSpace (PrimeSpectrum (k ⊗[R] H))]

include D

/-- **The torus is the centralizer of its regular cocharacters** in every connected fibre of a group
with root groups. Let `G` be of finite type over `R` with projective cotangent space, `k` a field
over `R` with `G_k` connected, and `ψ` a cocharacter of `T` with `⟨α, ψ⟩ ≠ 0` for every root `α`.
Then the centralizer of `ψ` in `G_k` is `T_k`. The characteristic of `k` is arbitrary. -/
theorem leviDefiningHopfIdeal_cocharacter_baseChange_eq_definingIdeal
    {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}
    (hψ : ∀ i, DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ ≠ 0) :
    Cocharacter.leviDefiningHopfIdeal ((T.baseChange k).coordinateMap.hom.cocharacter ψ) =
      (T.baseChange k).definingIdeal := by
  have := D.algebraSmooth_baseChange k
  have : Algebra.Smooth k (k ⊗[R] H ⧸
      (HopfIdeal.kerOfSurjective _ (T.baseChange k).surjective).toIdeal) := by
    rw [← (T.baseChange k).definingIdeal_eq_kerOfSurjective]
    exact (smoothCommHopfAlgProperty_iff _).mp
      ((T.baseChange k).splitTorus_quotient.torus k _).smooth
  rw [(T.baseChange k).definingIdeal_eq_kerOfSurjective]
  refine BialgHom.leviDefiningHopfIdeal_cocharacter_eq_kerOfSurjective (T.baseChange k).surjective
    (fun x hx ↦ ?_) fun χ hχ ↦ ?_
  · -- `Lie T_k` is the scalar extension of `Lie T`, the weight space of weight `1`.
    suffices h : Derivation.adjointWeightSpace (T.baseChange k).coordinateMap.hom 1 ≤
        ((T.baseChange k).definingIdeal.lieSubalgebra (B := k)).toSubmodule.comap
          (Derivation.cotangentLinearEquiv (R := k) (A := k ⊗[R] H) (B := k)).toLinearMap by
      rw [← (T.baseChange k).definingIdeal_eq_kerOfSurjective]
      exact h hx
    rw [SplitMaximalTorus.adjointWeightSpace_baseChange, Submodule.map_le_iff_le_comap,
      Submodule.baseChange_le_iff_le_comap, D.adjointWeightSpace_one, definingIdeal_baseChange]
    rintro _ ⟨y, rfl⟩
    refine CommHopfAlgCat.cotangentDualBaseChangeEquiv_tmul_mem_lieSubalgebra_baseChangeHopfIdeal
      ?_ 1
    rw [Derivation.cotangentLinearEquiv_dualCotangentMap, T.definingIdeal_eq_kerOfSurjective,
      BialgHom.lieSubalgebra_kerOfSurjective]
    exact ⟨_, derivationCompLieHom_apply _ _⟩
  · obtain ⟨i, rfl⟩ := D.nontrivialAdjointWeights_baseChange_subset_range_root k hχ
    exact hψ i

end BaseChange

section Field

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {r : ℕ} {ι : Type v} {Y : Type w} [AddCommGroup Y]
  {T : SplitMaximalTorus k H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} (D : T.RootGroups P)
  {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}

include D

/-- **The centralizer of a regular cocharacter is the torus.** Let `G` be connected of finite type
over a field, with a system of root groups for the split maximal torus `T`. If the cocharacter `ψ`
of `T` pairs to a nonzero integer with every root, then its centralizer in `G` is `T`. -/
theorem leviDefiningHopfIdeal_cocharacter_eq_definingIdeal
    (hψ : ∀ i, DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ ≠ 0) :
    Cocharacter.leviDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ) = T.definingIdeal := by
  have := D.algebraSmooth
  refine T.leviDefiningHopfIdeal_cocharacter_eq_definingIdeal_of_forall_mem
    (fun _ ↦ D.mem_adjointWeightSpace_one_iff.mp) fun χ hχ ↦ ?_
  obtain ⟨i, rfl⟩ := D.nontrivialAdjointWeights_subset_range_root hχ
  exact hψ i

end Field

end TauCeti.SplitMaximalTorus.RootGroups
