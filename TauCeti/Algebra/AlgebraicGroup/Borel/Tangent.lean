/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Existence
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter.Tangent
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Representation.Differential
public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Containment
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent.Hull.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.Kernel
import TauCeti.Algebra.AlgebraicGroup.Solvable.Tangent
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Tangent
import TauCeti.Algebra.Lie.LowerCentralSeries
import TauCeti.Algebra.Lie.Solvable.Derived

/-!
# Solvable Lie subalgebras and Borel subgroups

Let `G` be an affine group of finite type over an algebraically closed field of characteristic zero.
This file proves that every solvable Lie subalgebra `𝔲` of `Lie G` is contained in the Lie algebra
of a Borel subgroup of `G`.

The smallest closed subgroup whose Lie algebra contains `𝔲` is connected, and it is solvable,
because it stabilizes every subspace stable under `𝔲` of a faithful representation of `G`. So it
lies in a Borel subgroup `B`.

If the elements of `𝔲` act nilpotently on a faithful representation `V` of `G`, then `𝔲` is
solvable. Since `Lie B` is solvable, `𝔲` is then orthogonal to `Lie B` for the trace form `tr (x y)`
of `V`, and in particular to the Lie algebra of each maximal torus of `B`.

## Main results

* `LieSubalgebra.exists_isBorelOverAlgClosed_le_lieSubalgebra`: a solvable subalgebra lies in
  the Lie algebra of a Borel subgroup.
* `TauCeti.Comodule.IsFaithful.exists_splitMaximalTorus_trace_differential_mul_eq_zero`: a
  nilpotently acting subalgebra is orthogonal to the derivatives of the cocharacters of some split
  maximal torus.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §§7.1 and 11.
-/

public section

open LieAlgebra LieModule Module

namespace TauCeti

open HopfIdeal

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- The Lie algebra of an affine group. -/
local notation "𝔤" => Derivation k H (Bialgebra.CounitAlgebra k H k)

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Comodule.differentialLieRingModule Comodule.differentialLieModule

/-- **Solvable subalgebras lie in Borel subalgebras.** Over an algebraically closed field of
characteristic zero, every solvable Lie subalgebra of the Lie algebra of an affine group of finite
type is contained in the Lie algebra of a Borel subgroup. -/
theorem _root_.LieSubalgebra.exists_isBorelOverAlgClosed_le_lieSubalgebra
    (U : LieSubalgebra k 𝔤) [IsSolvable U] :
    ∃ B : HopfIdeal k H, IsBorelOverAlgClosed k H B ∧ U ≤ B.lieSubalgebra (B := k) := by
  obtain ⟨V, hV⟩ := Comodule.exists_isFaithful (k := k) (H := H)
  have := hV.finite
  have := hV.isFaithful_differentialLieModule
  let I : HopfIdeal k H := (U : Set 𝔤).algebraicHullHopfIdeal
  have hconn : geometricallyConnectedCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient H I).obj :=
    Set.geometricallyConnected_quotient_algebraicHullHopfIdeal _
  have hsolv : IsSolvable (I.lieSubalgebra (B := k)) := by
    -- The hull of `U` stabilizes every subspace of `V` which `U` stabilizes.
    refine isSolvable_of_forall_lie_mem (K := k) (U := U) (V := V) fun W d w hw ↦ ?_
    rw [LieSubalgebra.coe_bracket_of_module, Comodule.lie_eq_differential]
    refine (Submodule.mem_lieSubalgebra_stabilizerHopfIdeal_iff W.toSubmodule d.val).mp
      (lieSubalgebra_antitone
        (Submodule.stabilizerHopfIdeal_le_algebraicHullHopfIdeal_iff.mpr fun u hu w hw ↦ ?_)
        d.property) w hw
    rw [← Comodule.lie_eq_differential, ← LieSubalgebra.coe_bracket_of_module U ⟨u, hu⟩]
    exact W.lie_mem hw
  have hI : IsBorelCandidate k H I :=
    .mk (smoothCommHopfAlgProperty_of_charZero k _) hconn
      ((geometricallySolvablePointsCommHopfAlgProperty_iff_isSolvable_lieAlgebra hconn).mpr
        ((quotientLieEquiv (B := k) I).injective.lieAlgebra_isSolvable))
  obtain ⟨B, hBI, hB⟩ := exists_minimal_isBorelCandidate_le H hI
  exact ⟨B, (isBorelOverAlgClosed_iff k H B).mpr ⟨inferInstance, hB⟩,
    (Set.subset_lieSubalgebra_algebraicHullHopfIdeal _).trans (lieSubalgebra_antitone hBI)⟩

/-- **Nilpotently acting subalgebras are orthogonal to a maximal torus.** Over an algebraically
closed field of characteristic zero, a Lie subalgebra acting nilpotently on a faithful
representation is orthogonal, for the trace form `tr (x y)`, to the derivatives of the cocharacters
of some split maximal torus. -/
theorem Comodule.IsFaithful.exists_splitMaximalTorus_trace_differential_mul_eq_zero {V : Type u}
    [AddCommGroup V] [Module k V] [Comodule k H V]
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V))
    {U : LieSubalgebra k 𝔤}
    (hU : ∀ x ∈ U, IsNilpotent (Comodule.differential (R := k) (H := H) (M := V) x)) :
    ∃ (r : ℕ) (T : SplitMaximalTorus k H.obj r), ∀ u ∈ U, ∀ y,
      LinearMap.trace k V (Comodule.differential (R := k) (H := H) (M := V) u *
        Comodule.differential (R := k) (H := H) (M := V) (BialgHom.cocharacterTangent
          (X := ULift.{u} (Fin r) →₀ ℤ) T.coordinateMap.hom y)) = 0 := by
  have := hV.finite
  have := hV.isFaithful_differentialLieModule
  have : LieModule.IsNilpotent U V :=
    (isNilpotent_iff_forall' (R := k)).mpr fun u ↦ by
      rw [LieSubalgebra.toEnd_eq, Comodule.toEnd_eq_differential]
      exact hU u u.property
  have := LieModule.lieRing_isNilpotent_of_isFaithful k U V
  obtain ⟨B, hB, hUB⟩ := U.exists_isBorelOverAlgClosed_le_lieSubalgebra
  obtain ⟨I, hBI, hI⟩ := hB.exists_isMaximalTorus_ge
  obtain ⟨T, hT⟩ := hI.exists_splitMaximalTorus
  refine ⟨_, T, fun u hu y ↦ ?_⟩
  have hcand := ((isBorelOverAlgClosed_iff k H B).mp hB).2.prop
  have := (geometricallySolvablePointsCommHopfAlgProperty_iff_isSolvable_lieAlgebra
    hcand.geometricallyConnected).mp hcand.geometricallySolvable
  have : IsSolvable (B.lieSubalgebra (B := k)) :=
    (quotientLieEquiv (B := k) B).surjective.lieAlgebra_isSolvable
  have hy : BialgHom.cocharacterTangent (X := ULift.{u} (Fin _) →₀ ℤ) T.coordinateMap.hom y ∈
      B.lieSubalgebra (B := k) := by
    have hle : T.definingIdeal.lieSubalgebra (B := k) ≤ B.lieSubalgebra (B := k) :=
      lieSubalgebra_antitone (hBI.trans_eq hT.symm)
    refine hle ?_
    rw [T.lieSubalgebra_definingIdeal, BialgHom.cocharacterTangent_apply,
      BialgHom.cotangentLinearEquiv_tangentVector, LieHom.mem_range]
    exact ⟨_, derivationCompLieHom_apply _ _⟩
  -- Restrict the representation of `Lie G` on `V` to the solvable Lie algebra `Lie B`.
  have hρ (x : B.lieSubalgebra (B := k)) : toEnd k (B.lieSubalgebra (B := k)) V x =
      Comodule.differential (R := k) (H := H) (M := V) (x : 𝔤) := by
    rw [LieSubalgebra.toEnd_eq, Comodule.toEnd_eq_differential]
  have h := IsNilpotent.traceForm_eq_zero_of_isSolvable (K := k) (M := V)
    (x := (⟨u, hUB hu⟩ : B.lieSubalgebra (B := k))) (by rw [hρ]; exact hU u hu) ⟨_, hy⟩
  rwa [traceForm_apply_apply, hρ, hρ, ← End.mul_eq_comp] at h

end TauCeti
