/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.Algebra.TensorProduct.Galois

/-!
# Continuity of the absolute-Galois action on geometric characters

For a commutative Hopf algebra `H` over a field `k`, the geometric character group
`X*(H)` carries the discrete topology. Its absolute-Galois action is continuous for the Krull
topology. Indeed, every element of the scalar extension `k̄ ⊗[k] H` has open stabilizer by
`ScalarAut.stabilizer_isOpen_of_isIntegral`. The stabilizer of a group-like element inherits
openness from the stabilizer of its underlying tensor.

For tori, this makes the finite free character lattice constructed in
`TauCeti.Algebra.AlgebraicGroup.Torus.CharacterLattice.Basic` a continuous discrete Galois module.

## Main declarations

* `TauCeti.CommHopfAlgCat.instTopologicalSpaceGeometricCharacterGroup`: the discrete topology on
  geometric characters.
* `TauCeti.CommHopfAlgCat.stabilizer_groupLike_isOpen`: every scalar-extended group-like
  stabilizer is open.
* `TauCeti.CommHopfAlgCat.instContinuousSMulGeometricCharacterGroup`: continuity of the
  absolute-Galois action.
* `TauCeti.CommHopfAlgCat.stabilizer_additiveGroupLike_isOpen`: every additive group-like
  stabilizer is open.
* `TauCeti.CommHopfAlgCat.instContinuousSMulAdditiveCharacterGroup`: continuity of the additive
  character-lattice action.

## References

See J. S. Milne, *Algebraic Groups* (2017), Definitions 12.14 and 12.17, for the character
lattice of a torus as a continuous Galois module.
-/

public section

open TensorProduct

namespace TauCeti

universe u v

namespace CommHopfAlgCat

variable {k : Type u} [Field k]

variable (H : _root_.CommHopfAlgCat.{u} k)

/-- The geometric character group carries its natural discrete topology. -/
noncomputable instance instTopologicalSpaceGeometricCharacterGroup :
    TopologicalSpace (geometricCharacterGroup H) := ⊥

/-- The topology on the geometric character group is discrete. -/
instance instDiscreteTopologyGeometricCharacterGroup :
    DiscreteTopology (geometricCharacterGroup H) := ⟨rfl⟩

private theorem isOpen_comap_toAlgEquiv_tensorStabilizer {A : Type v} [AddCommMonoid A]
    [Module k A] (x : AlgebraicClosure k ⊗[k] A) :
    IsOpen ((MulAction.stabilizer (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) x).comap
      Field.absoluteGaloisGroup.toAlgEquiv.toMonoidHom : Set (Field.absoluteGaloisGroup k)) := by
  -- The absolute Galois group inherits the Krull topology of these automorphisms.
  have hcont : Continuous (Field.absoluteGaloisGroup.toAlgEquiv (k := k)) := continuous_id
  exact (ScalarAut.stabilizer_isOpen_of_isIntegral x).preimage hcont

/-- The stabilizer of every group-like element after scalar extension is open. -/
theorem stabilizer_groupLike_isOpen {A : Type v} [Semiring A] [Bialgebra k A]
    (x : _root_.GroupLike (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] A)) :
    IsOpen (MulAction.stabilizer (Field.absoluteGaloisGroup k) x :
      Set (Field.absoluteGaloisGroup k)) := by
  apply Subgroup.isOpen_mono
    ?_ (isOpen_comap_toAlgEquiv_tensorStabilizer x.val)
  intro σ hσ
  rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAction.mem_stabilizer_iff] at hσ
  rw [MulAction.mem_stabilizer_iff]
  apply _root_.GroupLike.val_injective
  rw [← Field.absoluteGaloisGroup.toAlgEquiv.symm_apply_apply σ,
    AlgEquiv.absoluteGaloisGroup_toAlgEquiv_symm_smul_groupLike, ScalarAut.val_smul, hσ]

/-- The absolute-Galois action on scalar-extended group-like elements is continuous whenever
they carry the discrete topology. -/
theorem continuousSMul_groupLike {A : Type v} [Semiring A] [Bialgebra k A]
    [TopologicalSpace (_root_.GroupLike (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] A))]
    [DiscreteTopology (_root_.GroupLike (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] A))] :
    ContinuousSMul (Field.absoluteGaloisGroup k)
      (_root_.GroupLike (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] A)) :=
  continuousSMul_iff_stabilizer_isOpen.mpr stabilizer_groupLike_isOpen

/-- The absolute-Galois action on geometric characters is continuous for the Krull topology and
the discrete topology on the character group. -/
noncomputable instance instContinuousSMulGeometricCharacterGroup :
    ContinuousSMul (Field.absoluteGaloisGroup k) (geometricCharacterGroup H) :=
  continuousSMul_groupLike

/-- The stabilizer of every additive group-like element after scalar extension is open. -/
theorem stabilizer_additiveGroupLike_isOpen {A : Type v} [Semiring A] [Bialgebra k A]
    (x : Additive (_root_.GroupLike (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] A))) :
    IsOpen (MulAction.stabilizer (Field.absoluteGaloisGroup k) x :
      Set (Field.absoluteGaloisGroup k)) := by
  apply Subgroup.isOpen_mono
    (H₁ := MulAction.stabilizer (Field.absoluteGaloisGroup k) x.toMul)
    (H₂ := MulAction.stabilizer (Field.absoluteGaloisGroup k) x)
    ?_ (stabilizer_groupLike_isOpen x.toMul)
  intro σ hσ
  rw [MulAction.mem_stabilizer_iff] at hσ ⊢
  apply Additive.toMul.injective
  rw [toMul_smul]
  exact hσ

/-- The absolute-Galois action on additive scalar-extended group-like elements is continuous
whenever they carry the discrete topology. -/
theorem continuousSMul_additiveGroupLike {A : Type v} [Semiring A] [Bialgebra k A]
    [TopologicalSpace (Additive (_root_.GroupLike (AlgebraicClosure k)
      (AlgebraicClosure k ⊗[k] A)))]
    [DiscreteTopology (Additive (_root_.GroupLike (AlgebraicClosure k)
      (AlgebraicClosure k ⊗[k] A)))] :
    ContinuousSMul (Field.absoluteGaloisGroup k)
      (Additive (_root_.GroupLike (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] A))) :=
  continuousSMul_iff_stabilizer_isOpen.mpr stabilizer_additiveGroupLike_isOpen

/-- The additive character group carries the continuous action transported from geometric
characters. -/
noncomputable instance instContinuousSMulAdditiveCharacterGroup :
    ContinuousSMul (Field.absoluteGaloisGroup k) (additiveCharacterGroup H) :=
  continuousSMul_additiveGroupLike

end CommHopfAlgCat

end TauCeti
