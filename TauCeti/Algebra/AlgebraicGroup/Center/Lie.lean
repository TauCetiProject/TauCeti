/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Center.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.BasePoints
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Fixed
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.Tangent
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Connected
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Reductive.Basic
import TauCeti.Algebra.Lie.Basic

/-!
# The Lie algebra of the center in characteristic zero

For a connected affine group of finite type over an algebraically closed field of
characteristic zero, the Lie algebra of its scheme-theoretic center is the center of its
Lie algebra. Connectedness ensures that a Lie-central vector is fixed by the whole adjoint
representation. This identifies the kernel of the differential of the center quotient.

The two descriptions of adjoint invariants are those of `Center.Tangent` and
`Tangent.Lie.Adjoint.Fixed`.

Two consequences are recorded. A tangent vector is fixed by the adjoint action of every rational
point exactly when it is central. And a unipotent closed subgroup of a reductive group is trivial if
its Lie algebra is central: it is connected in characteristic zero, so it lies in the centre of the
group.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 10.
* J. E. Humphreys, *Linear Algebraic Groups*, §13.
-/

public section

open _root_.CommHopfAlgCat

universe u

namespace TauCeti.FiniteTypeCommHopfAlgCat

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
variable (H : FiniteTypeCommHopfAlgCat.{u, u} k) [ConnectedSpace (PrimeSpectrum H)]

attribute [local instance] Derivation.adjointComodule

/-- The Lie algebra of the scheme-theoretic center of a connected affine group over an
algebraically closed field of characteristic zero is the center of the tangent Lie algebra. -/
@[simp]
theorem lieSubalgebra_centerDefiningIdeal_eq_center :
    (CommHopfAlgCat.centerDefiningIdeal H.obj).lieSubalgebra (B := k) =
      (LieAlgebra.center k (Derivation k H (Bialgebra.CounitAlgebra k H k))).toLieSubalgebra := by
  apply le_antisymm (CommHopfAlgCat.isCentral_centerDefiningIdeal H.obj).lieSubalgebra_le_center
  intro d hd
  rw [LieIdeal.mem_toLieSubalgebra, LieModule.mem_maxTrivSubmodule] at hd
  let e : Module.Dual k (Bialgebra.CotangentSpace k H) ≃ₗ⁅k⁆
      Derivation k H (Bialgebra.CounitAlgebra k H k) := Derivation.cotangentDualLieEquiv
  have hx : e.symm d ∈ LieAlgebra.center k (Module.Dual k (Bialgebra.CotangentSpace k H)) := by
    rw [LieModule.mem_maxTrivSubmodule]
    intro x
    apply e.injective
    simp only [LieHom.map_lie, LieEquiv.coe_toLieHom, LieEquiv.apply_symm_apply, map_zero]
    exact hd (e x)
  have hfixed := (coact_adjointComodule_eq_tmul_one_iff_mem_center H (e.symm d)).mpr hx
  have hmem :=
    (coact_adjointComodule_eq_tmul_one_iff_mem_lieSubalgebra_centerDefiningIdeal
      H.obj (e.symm d)).mp hfixed
  rw [← Derivation.cotangentDualLieEquiv_apply] at hmem
  simpa only [e, LieEquiv.apply_symm_apply] using hmem

/-- For a connected affine group over an algebraically closed field of characteristic zero, the
adjoint action of every rational point fixes a tangent vector exactly when the vector is central in
the tangent Lie algebra. -/
theorem forall_adjointRepresentation_eq_iff_mem_center
    {d : Derivation k H (Bialgebra.CounitAlgebra k H k)} :
    (∀ g, Derivation.adjointRepresentation k H k g d = d) ↔
      d ∈ LieAlgebra.center k (Derivation k H (Bialgebra.CounitAlgebra k H k)) := by
  have : IsReduced H := HopfAlgebra.isReduced_of_charZero k H
  obtain ⟨x, rfl⟩ := (Derivation.cotangentDualLieEquiv (R := k) (H := H)).surjective d
  rw [LieEquiv.coe_toLieHom, LieEquiv.apply_mem_center_iff,
    ← coact_adjointComodule_eq_tmul_one_iff_mem_center H,
    Comodule.coact_eq_tmul_one_iff_forall_basePointsRepresentation_eq]
  refine forall_congr' fun g ↦ ?_
  rw [Derivation.cotangentDualLieEquiv_apply,
    ← Derivation.cotangentLinearEquiv_basePointsRepresentation, EmbeddingLike.apply_eq_iff_eq]

end TauCeti.FiniteTypeCommHopfAlgCat

/-- Over an algebraically closed field of characteristic zero, a unipotent closed subgroup of a
reductive group whose Lie algebra is central in the ambient Lie algebra is trivial. -/
theorem TauCeti.reductiveCommHopfAlgProperty.eq_augmentation_of_lieSubalgebra_le_center {k : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hH : reductiveCommHopfAlgProperty k H) {U : HopfIdeal k H}
    (hU : smoothUnipotentCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H U))
    (hle : U.lieSubalgebra (B := k) ≤
      (LieAlgebra.center k (Derivation k H (Bialgebra.CounitAlgebra k H k))).toLieSubalgebra) :
    U = HopfIdeal.augmentation k H := by
  have : ConnectedSpace (PrimeSpectrum H) := hH.geometricallyConnected.connectedSpace
  rw [← FiniteTypeCommHopfAlgCat.lieSubalgebra_centerDefiningIdeal_eq_center H] at hle
  have hcentral : U.IsCentral := (CommHopfAlgCat.isCentral_centerDefiningIdeal H.obj).mono
    (HopfIdeal.le_of_lieSubalgebra_le_of_geometricallyConnected hU.geometricallyConnected hle)
  exact (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal_eq_augmentation_iff H).mp
    hH.unipotentRadicalDefiningIdeal_eq_augmentation U
      (.mk hcentral.isNormal hU.geometricallyConnected hU)
