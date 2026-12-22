/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
import TauCeti.Algebra.AlgebraicGroup.Center.Lie
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Smooth
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Tangent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.LieAlgebra
import TauCeti.Algebra.AlgebraicGroup.Reductive.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Reductive.Lie
import TauCeti.Algebra.AlgebraicGroup.Reductive.Unipotent
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.LieAlgebra
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.Reductive.Basic
import Mathlib.Algebra.DirectSum.LinearMap

/-!
# Centralizers of diagonalizable subgroups of reductive groups

Let `G` be a reductive group over an algebraically closed field of characteristic zero and `D` a
diagonalizable subgroup. The identity component of the centralizer of `D` is again reductive.

The proof compares Lie algebras. The Lie algebra of the unipotent radical `U` of a closed subgroup
`C` acts nilpotently on the Lie algebra of `G`, and it is an ideal of the Lie algebra of `C`, so it
is orthogonal to the Lie algebra of `C` for the Killing form of `G`
(`TauCeti.HopfIdeal.killingForm_eq_zero_of_mem_lieSubalgebra_unipotentRadical`). If `C` is the
identity component of the centralizer of `D`, then its Lie algebra is the zero weight space of `D`,
which is orthogonal to the other weight spaces. The Lie algebra of `U` therefore lies in the radical
of the Killing form, which is the center because `G` is reductive. So `U` is a central, hence
normal, unipotent subgroup of `G`, and it is trivial.

## Main results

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
    rw [LieIdeal.mem_toLieSubalgebra]
    exact Derivation.cotangentDualLieEquiv.apply_mem_center_iff.mpr hx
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
