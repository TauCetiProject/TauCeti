/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Presentation
import TauCeti.RingTheory.Valuation.Center

/-!
# Specialization of presented matrix points along a valuation ring

A homomorphism from a ring `B` to a field `L` specializes, along a valuation ring of `L`, to the
residue field of `B` at every prime containing the kernel. This file states the consequence for the
matrix points over `B` cut out by an integral Hopf ideal. A property of matrix points that passes
from `L` to valuation rings of `L` with fraction field `L`, and from those to their residue fields,
can so be transferred from the image of a point over `L` to its image over the residue field of a
prime of `B`, up to an extension of that field.

## Main results

* `GeneralLinear.IntegralPointsPresentation.exists_valuationSubring_map_eq`: the specialization of a
  presented point along a valuation ring.
-/

public section

namespace TauCeti.GeneralLinear.IntegralPointsPresentation

universe v w

variable {n : ℕ} {I : HopfIdeal ℤ (coordinateHopfAlgebra ℤ n)}

/-- **Specialization of a presented point along a valuation ring**: let `j : B →+* L` be a ring map
to a field and `p` a prime of `B` containing its kernel. For some valuation subring `V` of `L`, the
image over `L` of a point `u` over `B` comes from a point `x` over `V`, whose reduction to the
residue field of `V` comes from the image of `u` over the residue field of `p`. The ring `B` and the
field `L` can lie in different universes, so each has its own family of presentations. -/
theorem exists_valuationSubring_map_eq
    (P : ∀ (A : Type v) [CommRing A], IntegralPointsPresentation n I A)
    (Q : ∀ (A : Type w) [CommRing A], IntegralPointsPresentation n I A) {B : Type v} {L : Type w}
    [CommRing B] [Field L] (j : B →+* L) (p : Ideal B) [p.IsPrime] (hp : RingHom.ker j ≤ p)
    (u : (P B).val) :
    ∃ (V : ValuationSubring L) (ψ : p.ResidueField →+* IsLocalRing.ResidueField V) (x : (Q V).val),
      (Q V).map (Q L) (algebraMap V L) x = (P B).map (Q L) j u ∧
        (Q V).map (Q (IsLocalRing.ResidueField V)) (IsLocalRing.residue V) x =
          (P p.ResidueField).map (Q (IsLocalRing.ResidueField V)) ψ
            ((P B).map (P p.ResidueField) (algebraMap B p.ResidueField) u) := by
  obtain ⟨V, φ, ψ, hφ, hψ⟩ := j.exists_valuationSubring_comp_algebraMap_residueField_eq p hp
  exact ⟨V, ψ, (P B).map (Q V) φ u, (P B).map_map_of_comp_eq _ _ hφ u,
    ((P B).map_map_of_comp_eq _ _ rfl u).trans ((P B).map_map_of_comp_eq _ _ hψ u).symm⟩

end TauCeti.GeneralLinear.IntegralPointsPresentation
