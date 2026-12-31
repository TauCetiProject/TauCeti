/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Smooth
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.RationalPoints
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.WeightSpace
import TauCeti.Algebra.AlgebraicGroup.Torus.SmoothConnected

/-!
# Centralizers of regular cocharacters in a group with root groups

Let `G = Spec H` be a connected affine group of finite type over a field `k`, with a split maximal
torus `T` and a system of root groups for a root datum `P`. A cocharacter of `T` is regular if it
pairs to a nonzero integer with every root. The Lie algebra of its centralizer is then the weight
space of the trivial character, which is `Lie T`, so the centralizer is `T`. There is no condition
on the characteristic of `k`.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.leviDefiningHopfIdeal_cocharacter_eq_definingIdeal`: the
  centralizer of a regular cocharacter of `T` is `T`.
-/

public section

open TauCeti.Cocharacter TauCeti.DiagonalizableGroup

universe u v w

namespace TauCeti.SplitMaximalTorus.RootGroups

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {r : ℕ} {ι : Type v} {Y : Type w} [AddCommGroup Y]
  {T : SplitMaximalTorus k H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} (D : T.RootGroups P)
  {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}

include D

/-- **The centralizer of a regular cocharacter is the torus.** Let `G` be connected of finite type
over a field, with a system of root groups for the split maximal torus `T`. If the cocharacter `ψ`
of `T` pairs to a nonzero integer with every root, then its centralizer in `G` is `T`. -/
theorem leviDefiningHopfIdeal_cocharacter_eq_definingIdeal
    (hψ : ∀ i, pairing (.ofAdd (P.root i)) ψ ≠ 0) :
    leviDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ) = T.definingIdeal := by
  have := D.algebraSmooth
  have : Algebra.Smooth k (H ⧸ (HopfIdeal.kerOfSurjective _ T.surjective).toIdeal) := by
    rw [← T.definingIdeal_eq_kerOfSurjective]
    exact (smoothCommHopfAlgProperty_iff _).mp (T.splitTorus_quotient.torus k _).smooth
  rw [T.definingIdeal_eq_kerOfSurjective]
  refine BialgHom.leviDefiningHopfIdeal_cocharacter_eq_kerOfSurjective T.surjective
    (fun x hx ↦ ?_) fun χ hχ ↦ ?_
  · rw [D.adjointWeightSpace_one] at hx
    obtain ⟨y, rfl⟩ := hx
    rw [BialgHom.lieSubalgebra_kerOfSurjective, Derivation.cotangentLinearEquiv_dualCotangentMap]
    exact ⟨_, derivationCompLieHom_apply _ _⟩
  · obtain ⟨i, rfl⟩ := D.nontrivialAdjointWeights_subset_range_root hχ
    exact hψ i

end TauCeti.SplitMaximalTorus.RootGroups
