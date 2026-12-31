/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.HighestWeight.Induced
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.HighestWeight.Existence
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.CoweightCocharacter
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Centralizer
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.RationalPoints
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.WeightSpace
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Weyl

/-!
# Dual Weyl modules of a group with root groups

Let `G = Spec H` be a connected affine group of finite type over a field `k`, with a split maximal
torus `T` and a system of root groups for a root datum `P` with base `b`. Let `ψ` be a cocharacter
of `T` which is positive on the simple roots, for instance `2ρ^∨`. Then the dynamic subgroup `P(-ψ)`
is the opposite Borel subgroup. The results of
`TauCeti.Algebra.AlgebraicGroup.Dynamic.HighestWeight.Existence` on dual Weyl modules assume that
`G` is smooth, that the nontrivial adjoint weights are roots, that `T` contains the centralizer of
`ψ`, and that the Weyl group of `T` induces the simple reflections. This file derives these
hypotheses from the root groups. The centralizer of `ψ` is `T` by
`TauCeti.SplitMaximalTorus.RootGroups.leviDefiningHopfIdeal_cocharacter_eq_definingIdeal`. So for
every weight `ν` the character `ν` of `T` extends to a unique character of `P(-ψ)`, and the dual
Weyl module `∇(ν)`, the representation induced from it, is nonzero exactly when `ν` is dominant.

There is no condition on the characteristic of `k`.

## Main results

All names are in the namespace `TauCeti.SplitMaximalTorus.RootGroups`.

* `existsUnique_groupLike_liftBialgHom_eq_single`: the characters of `T` extend uniquely to the
  Borel subgroup `P(ψ)` of a regular cocharacter `ψ`, for instance to the opposite Borel subgroup.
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

/-- The torus contains the centralizer of a regular cocharacter `ψ`. -/
private theorem mem_leviDefiningHopfIdeal_of_coordinateMap_eq_zero
    (hψ : ∀ i, pairing (.ofAdd (P.root i)) ψ ≠ 0) {h : H} (hh : T.coordinateMap.hom h = 0) :
    h ∈ leviDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ) := by
  rw [D.leviDefiningHopfIdeal_cocharacter_eq_definingIdeal hψ]
  exact (T.mem_definingIdeal h).mpr hh

/-- **The characters of `T` extend to the Borel subgroups.** Let `ψ` be a regular cocharacter, that
is, `⟨α, ψ⟩ ≠ 0` for every root `α`. Then every character of `T` is the restriction of a unique
character of `P(ψ)`. For `ψ⁻¹` in place of `ψ` this is the opposite Borel subgroup `P(-ψ)`. -/
theorem existsUnique_groupLike_liftBialgHom_eq_single
    (hψ : ∀ i, pairing (.ofAdd (P.root i)) ψ ≠ 0) (x : Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) :
    ∃! χ : GroupLike k
        (H ⧸ (parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ)).toIdeal),
      Bialgebra.Quotient.liftBialgHom _ T.coordinateMap.hom
        (T.coordinateMap.hom.parabolicDefiningHopfIdeal_cocharacter_le_ker ψ) χ.val =
          MonoidAlgebra.single x 1 :=
  BialgHom.existsUnique_groupLike_liftBialgHom_eq_single T.surjective
    (fun _ ↦ D.mem_leviDefiningHopfIdeal_of_coordinateMap_eq_zero hψ) x

/-- **A dual Weyl module is nonzero exactly when its weight is dominant**, for a connected group of
finite type over a field with a system of root groups. Let `ψ` be positive on the simple roots, and
let `χ` be a character of the opposite Borel subgroup `P(-ψ)` with restriction `ν` to `T`. Then the
representation `∇(ν)` induced from `χ` is nonzero if and only if `ν` is dominant. This is
`BialgHom.oppositeParabolicInduced_ne_bot_iff_mem_dominantChamber`, whose hypotheses on `G` follow
from the root groups. -/
theorem oppositeParabolicInduced_ne_bot_iff_mem_dominantChamber {b : P.Base}
    (hψ : ∀ i ∈ b.support, 0 < pairing (.ofAdd (P.root i)) ψ) {ν : ULift.{u} (Fin r) →₀ ℤ}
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
    T.surjective (fun _ ↦ D.mem_leviDefiningHopfIdeal_of_coordinateMap_eq_zero
      (P.pairing_ofAdd_root_ne_zero_of_forall_mem_support hψ))
    (fun i _ ↦ D.exists_mem_weylGroup_forall_apply_ofAdd_eq i) hχ

end TauCeti.SplitMaximalTorus.RootGroups
