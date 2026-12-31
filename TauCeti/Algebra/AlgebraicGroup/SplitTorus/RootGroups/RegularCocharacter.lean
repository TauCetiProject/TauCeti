/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Smooth
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Fiberwise
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Reductive.Over
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.BaseChange
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.WeightSpace

/-!
# The centralizer of a regular cocharacter

Let `G` be a smooth affine group over a commutative ring `R` with connected geometric fibres, with a
split maximal torus `T` and a system of root groups for a root datum `P`. A cocharacter `ψ` of `T`
is *regular* if `⟨α_i, ψ⟩ ≠ 0` for every root `α_i`. This file proves that the centralizer of a
regular cocharacter is `T`.

Over a field this follows from the computation of the Lie algebra of the centralizer: its only
weight is the trivial one, whose weight space is `Lie T`. Over `R` the torus `T` is a flat closed
subgroup of the centralizer, and the two have the same fibres.

The group is not assumed to be reductive.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.leviDefiningHopfIdeal_cocharacter_eq_definingIdeal`: the
  centralizer of a regular cocharacter of `T` is `T`.

## References

* B. Conrad, *Reductive group schemes*, Theorem 4.1.7 and §5.1.
* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, §4.1.
-/

public section

open TauCeti.Cocharacter
open scoped TensorProduct

universe u v w

namespace TauCeti.SplitMaximalTorus.RootGroups

variable {r : ℕ} {ι : Type v} {Y : Type w} [AddCommGroup Y]
  {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}

/-- **The centralizer of a regular cocharacter over a field.** For a smooth connected group over a
field with root groups for a split maximal torus `T`, the centralizer of a cocharacter of `T` that
pairs to a nonzero integer with every root is `T`. -/
theorem leviDefiningHopfIdeal_cocharacter_eq_definingIdeal_of_field {k : Type u} [Field k]
    {H : CommHopfAlgCat.{u} k} [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)]
    {T : SplitMaximalTorus k H r} (D : T.RootGroups P)
    (hψ : ∀ i, DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ ≠ 0) :
    leviDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ) = T.definingIdeal := by
  refine T.leviDefiningHopfIdeal_cocharacter_eq_definingIdeal_of_forall_mem
    (fun x ↦ D.mem_adjointWeightSpace_one_iff.mp) fun α hα ↦ ?_
  obtain ⟨i, rfl⟩ := D.nontrivialAdjointWeights_subset_range_root hα
  exact hψ i

/-- **The centralizer of a regular cocharacter is the torus**, over every commutative ring `R`. Let
`G` be a smooth affine group over `R` with connected geometric fibres, with root groups for a split
maximal torus `T`. The centralizer of a cocharacter of `T` that pairs to a nonzero integer with
every root is `T`. -/
theorem leviDefiningHopfIdeal_cocharacter_eq_definingIdeal {R : Type u} [CommRing R]
    {H : CommHopfAlgCat.{u} R} [Algebra.Smooth R H] {T : SplitMaximalTorus R H r}
    (D : T.RootGroups P)
    (hconn : ∀ (E : Type u) [Field E] [IsAlgClosed E] [Algebra R E],
      ConnectedSpace (PrimeSpectrum (E ⊗[R] H)))
    (hψ : ∀ i, DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ ≠ 0) :
    leviDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ) = T.definingIdeal := by
  let X := DiagonalizableGroup.coordinateRing R (SplitTorus.characterGroup (ULift.{u} (Fin r)))
  have : Algebra.Smooth R X := SplitTorus.algebraSmooth_coordinateRing R _
  let e : (H ⧸ T.definingIdeal.toIdeal) ≃ₐ[R] X :=
    (Ideal.quotientEquivAlgOfEq R (by
      rw [T.definingIdeal_eq_kerOfSurjective, HopfIdeal.kerOfSurjective_toIdeal])).trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := T.coordinateMap.hom.toAlgHom) T.surjective)
  have : Algebra.Smooth R (H ⧸ T.definingIdeal.toIdeal) := .of_equiv e.symm
  refine HopfIdeal.eq_of_le_of_forall_residueField
    (T.leviDefiningHopfIdeal_cocharacter_le_definingIdeal ψ) fun p ↦ ?_
  -- The fibre of `G` at `p` is connected, because its geometric fibre is.
  have : ConnectedSpace (PrimeSpectrum (p.asIdeal.ResidueField ⊗[R] H)) := by
    have := hconn (AlgebraicClosure p.asIdeal.ResidueField)
    refine (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R p.asIdeal.ResidueField
      (AlgebraicClosure p.asIdeal.ResidueField))
        (AlgHom.id R H)).toRingHom.connectedSpace_primeSpectrum_of_injective ?_
    exact Module.Flat.rTensor_preserves_injective_linearMap (M := H) _ (RingHom.injective _)
  have key := (D.baseChange
    p.asIdeal.ResidueField).leviDefiningHopfIdeal_cocharacter_eq_definingIdeal_of_field hψ
  rw [definingIdeal_baseChange, hom_baseChange_coordinateMap,
    BialgHom.cocharacter_monoidAlgebraBaseChange] at key
  exact (baseChangeHopfIdeal_leviDefiningHopfIdeal _).trans key

end TauCeti.SplitMaximalTorus.RootGroups
