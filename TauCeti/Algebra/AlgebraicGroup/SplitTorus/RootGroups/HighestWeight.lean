/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.HighestWeight.Induced
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.HighestWeight.Existence
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Smooth
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.RationalPoints
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.WeightSpace
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Weyl
import TauCeti.Algebra.AlgebraicGroup.Torus.SmoothConnected

/-!
# Dual Weyl modules of a group with root groups

Let `G = Spec H` be a connected affine group of finite type over a field `k`, with a split maximal
torus `T` and a system of root groups for a root datum `P` with base `b`. Let `ψ` be a cocharacter
of `T` which is positive on the simple roots, for instance `2ρ^∨`. Then the dynamic subgroup `P(-ψ)`
is the opposite Borel subgroup. The results of
`TauCeti.Algebra.AlgebraicGroup.Dynamic.HighestWeight.Existence` on dual Weyl modules assume that
`G` is smooth, that the nontrivial adjoint weights are roots, that `T` contains the centralizer of
`ψ`, and that the Weyl group of `T` induces the simple reflections. This file derives these
hypotheses from the root groups. So for every weight `ν` the character `ν` of `T` extends to a
unique character of `P(-ψ)`, and the dual Weyl module `∇(ν)`, the representation induced from it, is
nonzero exactly when `ν` is dominant.

There is no condition on the characteristic of `k`.

## Main results

All names are in the namespace `TauCeti.SplitMaximalTorus.RootGroups`.

* `leviDefiningHopfIdeal_cocharacter_eq_definingIdeal`: the centralizer of a regular cocharacter of
  `T` is `T`.
* `existsUnique_groupLike_liftBialgHom_eq_single`: the characters of `T` extend uniquely to the
  opposite Borel subgroup.
* `oppositeParabolicInduced_ne_bot_iff_mem_dominantChamber`: `∇(ν) ≠ 0` exactly when `ν` is
  dominant.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), Part II, 1.7, 1.8 and 2.6.
-/

public section

open RootPairing TauCeti.Cocharacter TauCeti.DiagonalizableGroup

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

variable {b : P.Base} (hψ : ∀ i ∈ b.support, 0 < pairing (.ofAdd (P.root i)) ψ)

include hψ

/-- The torus contains the centralizer of `ψ`, if `ψ` is positive on the simple roots. -/
private theorem mem_leviDefiningHopfIdeal_of_coordinateMap_eq_zero {h : H}
    (hh : T.coordinateMap.hom h = 0) :
    h ∈ leviDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ) := by
  rw [D.leviDefiningHopfIdeal_cocharacter_eq_definingIdeal fun i ↦ by
    simpa [pairing_def] using P.map_root_ne_zero_of_forall_mem_support b
      (f := AddMonoidHom.toMultiplicative.symm ψ) (by simpa [pairing_def] using hψ) i]
  exact (T.mem_definingIdeal h).mpr hh

/-- **The characters of `T` extend to the opposite Borel subgroup.** Let `ψ` be positive on the
simple roots. Then every character of `T` is the restriction of a unique character of `P(-ψ)`. -/
theorem existsUnique_groupLike_liftBialgHom_eq_single
    (x : Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) :
    ∃! χ : GroupLike k
        (H ⧸ (parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ⁻¹)).toIdeal),
      Bialgebra.Quotient.liftBialgHom _ T.coordinateMap.hom
        (T.coordinateMap.hom.parabolicDefiningHopfIdeal_cocharacter_le_ker ψ⁻¹) χ.val =
          MonoidAlgebra.single x 1 :=
  BialgHom.existsUnique_groupLike_liftBialgHom_eq_single T.surjective (fun h hh ↦ by
    rw [BialgHom.cocharacter_inv, leviDefiningHopfIdeal_oppositeCocharacter]
    exact D.mem_leviDefiningHopfIdeal_of_coordinateMap_eq_zero hψ hh) x

/-- **A dual Weyl module is nonzero exactly when its weight is dominant**, for a connected group of
finite type over a field with a system of root groups. Let `ψ` be positive on the simple roots, and
let `χ` be a character of the opposite Borel subgroup `P(-ψ)` with restriction `ν` to `T`. Then the
representation `∇(ν)` induced from `χ` is nonzero if and only if `ν` is dominant. This is
`BialgHom.oppositeParabolicInduced_ne_bot_iff_mem_dominantChamber`, whose hypotheses on `G` follow
from the root groups. -/
theorem oppositeParabolicInduced_ne_bot_iff_mem_dominantChamber {ν : ULift.{u} (Fin r) →₀ ℤ}
    {χ : GroupLike k
      (H ⧸ (parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ⁻¹)).toIdeal)}
    (hχ : Bialgebra.Quotient.liftBialgHom _ T.coordinateMap.hom
      (T.coordinateMap.hom.parabolicDefiningHopfIdeal_cocharacter_le_ker ψ⁻¹) χ.val =
        MonoidAlgebra.single (.ofAdd ν) 1) :
    T.coordinateMap.hom.oppositeParabolicInduced ψ χ ≠ ⊥ ↔ ν ∈ dominantChamber P b := by
  have := D.algebraSmooth
  exact BialgHom.oppositeParabolicInduced_ne_bot_iff_mem_dominantChamber
    (M := ULift.{u} (Fin r) →₀ ℤ)
    (fun _ hα ↦ (D.nontrivialAdjointWeights_subset_range_root hα).imp fun _ ↦ Eq.symm) hψ
    T.surjective (fun _ ↦ D.mem_leviDefiningHopfIdeal_of_coordinateMap_eq_zero hψ)
    (fun i _ ↦ D.exists_mem_weylGroup_forall_apply_ofAdd_eq i) hχ

end TauCeti.SplitMaximalTorus.RootGroups
