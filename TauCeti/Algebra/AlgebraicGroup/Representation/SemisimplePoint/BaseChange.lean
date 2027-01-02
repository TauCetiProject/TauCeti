/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.SemisimplePoint.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.BaseChange
import TauCeti.Algebra.Coalgebra.Comodule.Cofree.BaseChange
import TauCeti.LinearAlgebra.Semisimple

/-!
# Semisimple points under base change

For an affine group over `k`, an extension field `K` of `k` and an extension field `F` of `K`, the
base-change adjunction on points with values in `F` preserves and reflects semisimplicity.
Reflection tests the base-changed original comodules. For preservation, a comodule over `K ⊗ H`
embeds through its coaction into a cofree comodule, and this is the base change of a cofree comodule
over `H`, on which a semisimple point acts semisimply. This identifies the geometric-point predicate
with semisimplicity of points on the geometric fibre. The fields need not be perfect, and the group
need not be of finite type.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.3.
* T. A. Springer, *Linear Algebraic Groups*, §2.4.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.HopfAlgebra

universe u v w x

variable {k : Type u} {H : Type v} {K : Type w} {F : Type x}
variable [CommSemiring k] [Semiring H] [_root_.HopfAlgebra k H] [Module.Projective k H]
variable [Field K] [Algebra k K] [Field F] [Algebra k F] [Algebra K F] [IsScalarTower k K F]

attribute [local instance] Comodule.cofree in
/-- Semisimplicity of points with values in a field `F` is invariant under the base-change
adjunction to a subfield `K` of `F`. No perfectness of the fields is needed, and the group need be
neither reduced nor of finite type. -/
@[simp]
theorem isSemisimplePoint_baseChangePointsMulEquiv_iff (g : WithConv (H →ₐ[k] F)) :
    IsSemisimplePoint (AlgHom.baseChangePointsMulEquiv (K := K) g) ↔ IsSemisimplePoint g := by
  refine ⟨fun hg ↦ (isSemisimplePoint_iff_forall_isSemisimple_endOfPoint g).mpr fun M ↦ ?_,
    fun hg ↦ (isSemisimplePoint_iff_forall_isSemisimple_endOfPoint _).mpr fun N ↦ ?_⟩
  · let _ := Comodule.baseChange (R := k) (H := H) (M := M) K
    have h := hg.isSemisimple_endOfPoint_of_finite (K ⊗[k] M)
    rwa [AlgHom.baseChangePointsMulEquiv_apply_ofConv,
      Comodule.isSemisimple_endOfPoint_liftEquiv_iff] at h
  · -- A basis identifies `N` with the base change of a free module `V` over `k`.
    let V := Module.Free.ChooseBasisIndex K N →₀ k
    let e : (N : Type _) ≃ₗ[K] K ⊗[k] V :=
      (Module.Free.chooseBasis K N).repr ≪≫ₗ (TensorProduct.finsuppScalarRight k K K _).symm
    let _ := Comodule.baseChange (R := k) (H := H) (M := V ⊗[k] H) K
    have hV := (Comodule.isSemisimple_endOfPoint_liftEquiv_iff (K := K) g.ofConv).mpr
      (hg.isSemisimple_endOfPoint (V ⊗[k] H))
    rw [← AlgHom.baseChangePointsMulEquiv_apply_ofConv] at hV
    -- The cofree comodule on `K ⊗ V` is the base change of the cofree comodule on `V`.
    let c := Comodule.cofreeBaseChangeHom (R := k) (C := H) (M := V) K
    have hc : Function.Surjective (c.toLinearMap.baseChange F) :=
      LinearMap.lTensor_surjective F <| by
        rw [Comodule.cofreeBaseChangeHom_toLinearMap]
        exact LinearEquiv.surjective _
    -- The comodule `N` embeds into the cofree comodule on `K ⊗ V` through its coaction.
    let i := Comodule.Hom.cofreeLift (C := K ⊗[k] H) e.toLinearMap
    have hi : Function.Injective (i.toLinearMap.baseChange F) :=
      Module.Flat.lTensor_preserves_injective_linearMap _ <| by
        rw [Comodule.Hom.cofreeLift_toLinearMap, LinearMap.coe_comp]
        exact (e.rTensor (K ⊗[k] H)).injective.comp Comodule.coact_injective
    exact (hV.of_surjective _ hc (Comodule.baseChange_comp_endOfPoint c _)).of_injective _ hi
      (Comodule.baseChange_comp_endOfPoint i _)

end TauCeti.HopfAlgebra
