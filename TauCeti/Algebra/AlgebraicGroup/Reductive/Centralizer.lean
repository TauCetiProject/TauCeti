/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.UnipotentRadical
public import TauCeti.Algebra.AlgebraicGroup.Representation.Differential
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Cotangent
public import Mathlib.Algebra.Lie.TraceForm
import TauCeti.Algebra.AlgebraicGroup.Center.Lie
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Smooth
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Tangent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.LieAlgebra
import TauCeti.Algebra.AlgebraicGroup.Reductive.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Reductive.Lie
import TauCeti.Algebra.AlgebraicGroup.Reductive.Unipotent
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Differential
import TauCeti.Algebra.AlgebraicGroup.Representation.Tangent
import TauCeti.Algebra.AlgebraicGroup.Representation.Kernel
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Embedding
import TauCeti.Algebra.Lie.Reductive.Basic
import TauCeti.Algebra.Lie.TraceForm
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.Algebra.Lie.Engel

/-!
# Centralizers of diagonalizable subgroups of reductive groups

Let `G` be a reductive group over an algebraically closed field of characteristic zero and `D` a
diagonalizable subgroup. The identity component of the centralizer of `D` is again reductive.

The proof compares Lie algebras. The Lie algebra of the unipotent radical `U` of a closed subgroup
`C` acts nilpotently on the Lie algebra of `G`, and it is an ideal of the Lie algebra of `C`, so it
is orthogonal to the Lie algebra of `C` for the Killing form of `G`. If `C` is the identity
component of the centralizer of `D`, then its Lie algebra is the zero weight space of `D`, which is
orthogonal to the other weight spaces. The Lie algebra of `U` therefore lies in the radical of the
Killing form, which is the center because `G` is reductive. So `U` is a central, hence normal,
unipotent subgroup of `G`, and it is trivial.

## Main results

* `TauCeti.HopfIdeal.isNilpotent_differential_of_mem_lieSubalgebra`: the Lie algebra of a unipotent
  closed subgroup acts nilpotently on the representations of the ambient group.
* `TauCeti.HopfIdeal.killingForm_eq_zero_of_mem_lieSubalgebra_unipotentRadical`: the Lie algebra of
  the unipotent radical of a closed subgroup is orthogonal to the Lie algebra of that subgroup.
* `TauCeti.reductiveCommHopfAlgProperty.identityComponent_centralizerHopfIdeal`: the identity
  component of the centralizer of a diagonalizable subgroup of a reductive group is reductive.

## References

* J. S. Milne, *Algebraic Groups* (2017), Corollary 17.59 and Section 21.
* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapter I, §6.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

namespace HopfIdeal

/-- **The Lie algebra of a unipotent closed subgroup acts nilpotently** on every
finite-dimensional representation of the ambient group. -/
theorem isNilpotent_differential_of_mem_lieSubalgebra {J : HopfIdeal k H}
    (hJ : smoothUnipotentCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J))
    {V : Type*} [AddCommGroup V] [Module k V] [Comodule k H V] [FiniteDimensional k V]
    {d : Derivation k H (Bialgebra.CounitAlgebra k H k)} (hd : d ∈ J.lieSubalgebra (B := k)) :
    IsNilpotent (Comodule.differential (R := k) (H := H) (M := V) d) := by
  rw [lieSubalgebra_eq_range] at hd
  obtain ⟨e, rfl⟩ := hd
  let _ : Comodule k (H ⧸ J.toIdeal) V :=
    Comodule.Corestrict (Bialgebra.Quotient.mkBialgHom (R := k) J.toIdeal).toCoalgHom
  obtain ⟨hsmooth, hunipotent⟩ := (smoothUnipotentCommHopfAlgProperty_iff k _).mp hJ
  have : IsReduced (H ⧸ J.toIdeal) :=
    isReduced_of_smooth k (FiniteTypeCommHopfAlgCat.quotient H J)
  obtain ⟨n, b, hb⟩ :=
    Comodule.exists_basis_coefficientMatrix_isUpperUnitriangular_of_forall_isUnipotentPoint
      (H := H ⧸ J.toIdeal) (M := V)
      (geometricallyUnipotentPointsCommHopfAlgProperty.forall_isUnipotentPoint
        ((geometricallyUnipotentPointsCommHopfAlgProperty_iff k _).mpr hunipotent))
  have hnil :=
    e.isNilpotent_tangentMatrix_derivationComp_coordinateBialgHom_of_isUpperUnitriangular b hb
  rw [Derivation.tangentMatrix_comp_coordinateBialgHom] at hnil
  have heq : Comodule.differential (R := k) (H := H) (M := V) (J.quotientLieHom e) =
      Comodule.differential (R := k) (H := H ⧸ J.toIdeal) (M := V) e := by
    ext v
    rw [Comodule.differential_corestrict, quotientLieHom_apply]
  rw [LieHom.coe_toLinearMap, heq]
  exact (IsNilpotent.map_iff (f := LinearMap.toMatrixAlgEquiv b)
    (LinearMap.toMatrixAlgEquiv b).injective).mp hnil

/-- **The unipotent radical of a closed subgroup is orthogonal to that subgroup for the Killing
form** of the Lie algebra of the ambient group. The Lie algebra of the unipotent radical is an
ideal of the Lie algebra of the subgroup that acts nilpotently. -/
theorem killingForm_eq_zero_of_mem_lieSubalgebra_unipotentRadical (C : HopfIdeal k H)
    {x y : Module.Dual k (Bialgebra.CotangentSpace k H)}
    (hx : Derivation.cotangentDualLieEquiv x ∈ C.unipotentRadical.lieSubalgebra (B := k))
    (hy : Derivation.cotangentDualLieEquiv y ∈ C.lieSubalgebra (B := k)) :
    killingForm k (Module.Dual k (Bialgebra.CotangentSpace k H)) x y = 0 := by
  let Q := FiniteTypeCommHopfAlgCat.quotient H C
  have hU : (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal Q).IsNormal :=
    FiniteTypeCommHopfAlgCat.isNormal_unipotentRadicalDefiningIdeal Q
  let φ : Derivation k Q (Bialgebra.CounitAlgebra k Q k) →ₗ⁅k⁆
      Module.Dual k (Bialgebra.CotangentSpace k H) :=
    (Derivation.cotangentDualLieEquiv (R := k) (H := H)).symm.toLieHom.comp
      (C.quotientLieHom (B := k))
  let _ : LieRingModule (Derivation k Q (Bialgebra.CounitAlgebra k Q k))
      (Module.Dual k (Bialgebra.CotangentSpace k H)) := LieRingModule.compLieHom _ φ
  let _ : LieModule k (Derivation k Q (Bialgebra.CounitAlgebra k Q k))
      (Module.Dual k (Bialgebra.CotangentSpace k H)) := LieModule.compLieHom _ φ
  have hφ (z) : Derivation.cotangentDualLieEquiv (φ z) = C.quotientLieHom (B := k) z :=
    LieEquiv.apply_symm_apply _ _
  have hmem (z : Derivation k Q (Bialgebra.CounitAlgebra k Q k)) :
      C.quotientLieHom (B := k) z ∈ C.unipotentRadical.lieSubalgebra (B := k) ↔
        z ∈ hU.lieIdeal (B := k) := by
    have hC : C.unipotentRadical =
        (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal Q).comapOfSurjective
          (CommHopfAlgCat.mkQuotient H.obj C).hom (CommHopfAlgCat.mkQuotient_surjective _ _) := by
      ext a
      rw [mem_unipotentRadical, mem_comapOfSurjective]
    rw [quotientLieHom_apply, hC, hU.mem_lieIdeal_iff, ← mem_lieSubalgebra_iff]
    exact derivationComp_mem_lieSubalgebra_comapOfSurjective_iff
      (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal Q)
      (CommHopfAlgCat.mkQuotient H.obj C).hom (CommHopfAlgCat.mkQuotient_surjective _ _) z
  have : LieModule.IsNilpotent (hU.lieIdeal (B := k))
      (Module.Dual k (Bialgebra.CotangentSpace k H)) := by
    rw [LieModule.isNilpotent_iff_forall (R := k)]
    rintro ⟨z, hz⟩
    let _ : Comodule k H (Module.Dual k (Bialgebra.CotangentSpace k H)) :=
      Derivation.adjointComodule
    have hnil := isNilpotent_differential_of_mem_lieSubalgebra C.smoothUnipotent_unipotentRadical
      (V := Module.Dual k (Bialgebra.CotangentSpace k H)) ((hmem z).mpr hz)
    convert hnil using 1
    ext1 v
    rw [Derivation.differential_adjointComodule]
    rfl
  have hxC : Derivation.cotangentDualLieEquiv x ∈ C.lieSubalgebra (B := k) :=
    lieSubalgebra_antitone (B := k) C.le_unipotentRadical hx
  rw [lieSubalgebra_eq_range] at hy hxC
  obtain ⟨y', hy'⟩ := hy
  obtain ⟨x', hx'⟩ := hxC
  obtain rfl : φ x' = x := (LieEquiv.symm_apply_eq _).mpr hx'
  obtain rfl : φ y' = y := (LieEquiv.symm_apply_eq _).mpr hy'
  rw [hφ, hmem] at hx
  exact traceForm_eq_zero_of_mem_of_isNilpotent (hU.lieIdeal (B := k)) hx y'

end HopfIdeal

namespace reductiveCommHopfAlgProperty

variable [CharZero k] {X : Type u} [CommGroup X]

/-- The Lie algebra of the unipotent radical of the identity component of the centralizer of a
diagonalizable subgroup of a reductive group is central: it is orthogonal, for the Killing form,
to the Lie algebra of the centralizer and to all nontrivial weight spaces. -/
private theorem mem_center_of_mem_lieSubalgebra_unipotentRadical
    (hH : reductiveCommHopfAlgProperty k H) (π : H →ₐc[k] MonoidAlgebra k X)
    {x : Module.Dual k (Bialgebra.CotangentSpace k H)}
    (hx : Derivation.cotangentDualLieEquiv x ∈
      (BialgHom.centralizerHopfIdeal π).identityComponent.unipotentRadical.lieSubalgebra
        (B := k)) :
    x ∈ LieAlgebra.center k (Module.Dual k (Bialgebra.CotangentSpace k H)) := by
  classical
  have := hH.hasCentralRadical_dual_cotangentSpace
  have hx1 : x ∈ Derivation.adjointWeightSpace π 1 := by
    rw [← BialgHom.cotangentLinearEquiv_mem_lieSubalgebra_centralizerHopfIdeal_iff,
      ← HopfIdeal.lieSubalgebra_identityComponent, ← Derivation.cotangentDualLieEquiv_apply]
    exact HopfIdeal.lieSubalgebra_antitone (B := k) (HopfIdeal.le_unipotentRadical _) hx
  rw [← killingCompl_top_eq_center, LieIdeal.mem_killingCompl]
  rintro y -
  rw [LieModule.traceForm_comm]
  have hy : y ∈ ⨆ χ, Derivation.adjointWeightSpace π χ := by
    rw [(Derivation.isInternal_adjointWeightSpace π).submodule_iSup_eq_top]
    exact Submodule.mem_top
  induction hy using Submodule.iSup_induction' with
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
  | mem χ y hy =>
    by_cases hχ : χ = 1
    · subst hχ
      refine HopfIdeal.killingForm_eq_zero_of_mem_lieSubalgebra_unipotentRadical _ hx ?_
      rw [HopfIdeal.lieSubalgebra_identityComponent, Derivation.cotangentDualLieEquiv_apply]
      exact (BialgHom.cotangentLinearEquiv_mem_lieSubalgebra_centralizerHopfIdeal_iff π y).mpr hy
    · rw [LieModule.traceForm_apply_apply]
      refine LinearMap.trace_eq_zero_of_mapsTo_ne (Derivation.isInternal_adjointWeightSpace π)
        (fun μ ↦ 1 * (χ * μ)) (fun μ ↦ by simpa using hχ) fun μ z hz ↦ ?_
      exact Derivation.lie_mem_adjointWeightSpace_mul hx1
        (Derivation.lie_mem_adjointWeightSpace_mul hy hz)

/-- **The identity component of the centralizer of a diagonalizable subgroup of a reductive group is
reductive.** The subgroup is the image of the morphism of the diagonalizable group of `X` given by
`π`, which need not be a closed immersion. -/
theorem identityComponent_centralizerHopfIdeal (hH : reductiveCommHopfAlgProperty k H)
    (π : H →ₐc[k] MonoidAlgebra k X) :
    reductiveCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient H
        (BialgHom.centralizerHopfIdeal π).identityComponent) := by
  have hHsmooth := hH.smooth
  have hHconnected := hH.geometricallyConnected.connectedSpace
  set C := (BialgHom.centralizerHopfIdeal π).identityComponent
  have hCsmooth : Algebra.Smooth k (FiniteTypeCommHopfAlgCat.quotient H
      (BialgHom.centralizerHopfIdeal π)) :=
    (smoothCommHopfAlgProperty_iff _).mp
      (BialgHom.smoothCommHopfAlgProperty_quotient_centralizerHopfIdeal π)
  have hle : CommHopfAlgCat.centerDefiningIdeal H.obj ≤ C.unipotentRadical := by
    refine HopfIdeal.le_of_lieSubalgebra_le_of_geometricallyConnected
      C.geometricallyConnected_unipotentRadical ?_
    intro d hd
    rw [FiniteTypeCommHopfAlgCat.lieSubalgebra_centerDefiningIdeal_eq_center]
    obtain ⟨x, rfl⟩ := Derivation.cotangentDualLieEquiv.surjective d
    have hx := hH.mem_center_of_mem_lieSubalgebra_unipotentRadical π hd
    rw [LieIdeal.mem_toLieSubalgebra, LieModule.mem_maxTrivSubmodule]
    intro d'
    obtain ⟨y, rfl⟩ := Derivation.cotangentDualLieEquiv.surjective d'
    exact (LieHom.map_lie _ y x).symm.trans <| by
      rw [(LieModule.mem_maxTrivSubmodule _ _ _ _).mp hx y, map_zero]
  have hJ : C.unipotentRadical = HopfIdeal.augmentation k H :=
    hH.eq_augmentation_of_isNormal_of_smoothUnipotent _
      ((CommHopfAlgCat.isCentral_centerDefiningIdeal H.obj).mono hle).isNormal
      C.smoothUnipotent_unipotentRadical
  rw [reductiveCommHopfAlgProperty_iff_unipotentRadicalDefiningIdeal_eq_augmentation]
  refine ⟨HopfIdeal.smooth_identityComponent _,
    HopfIdeal.geometricallyConnected_identityComponent _, ?_⟩
  refine le_antisymm (HopfIdeal.le_augmentation _ _ _) fun q hq ↦ ?_
  obtain ⟨h, rfl⟩ := CommHopfAlgCat.mkQuotient_surjective H.obj C q
  rw [← HopfIdeal.mem_unipotentRadical, hJ, HopfIdeal.mem_augmentation]
  rw [HopfIdeal.mem_augmentation] at hq
  exact (CoalgHomClass.counit_comp_apply (CommHopfAlgCat.mkQuotient H.obj C).hom h).symm.trans hq

end reductiveCommHopfAlgProperty

end TauCeti
