/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.SemisimplePoint.Faithful
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Representation.Embedding
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Semisimple
import TauCeti.LinearAlgebra.Eigenspace.Semisimple

/-!
# Semisimple points under base change

For a finite-type affine group and a perfect extension field, the base-change adjunction on
points preserves and reflects semisimplicity. Reflection tests the base-changed original
comodules; preservation uses a faithful finite-dimensional comodule, whose base change is
faithful. This identifies the geometric-point predicate with semisimplicity of points on the
geometric fibre without requiring the original field to be perfect.

Semisimplicity of a point descends along every extension of value fields, and it is preserved by
such an extension if the smaller field is perfect.

## References

* T. A. Springer, *Linear Algebraic Groups*, §2.4.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.HopfAlgebra

section ValueField

universe u v w w'

variable {k : Type u} {H : Type v} {K : Type w} {L : Type w'} [CommSemiring k] [Semiring H]
  [_root_.HopfAlgebra k H] [Field K] [Algebra k K] [Field L] [Algebra k L]

/-- **Semisimplicity descends along an extension of value fields**: a point with values in `K` is
semisimple if it is semisimple as a point with values in an extension `L` of `K`. -/
theorem IsSemisimplePoint.of_mapValue {g : WithConv (H →ₐ[k] K)} (f : K →ₐ[k] L)
    (hg : IsSemisimplePoint (AlgHom.mapValue f g)) : IsSemisimplePoint g := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k K L := .of_algebraMap_eq' f.comp_algebraMap.symm
  rw [isSemisimplePoint_iff_forall_isSemisimple_endOfPoint] at hg ⊢
  intro M
  refine Module.End.IsSemisimple.of_baseChange L ?_
  refine (LinearEquiv.isSemisimple_iff _ (Comodule.endOfPoint M (AlgHom.mapValue f g).ofConv)
    (TensorProduct.AlgebraTensorModule.cancelBaseChange k K L L M) ?_).mpr (hg M)
  -- The structure map of the algebra structure given by `f` is `f`.
  have hf : IsScalarTower.toAlgHom k K L = f := AlgHom.ext fun _ ↦ rfl
  exact LinearMap.ext fun z ↦ by
    simpa [hf] using Comodule.cancelBaseChange_baseChange_endOfPoint (A' := L) (V := M) g.ofConv z

/-- Over a perfect value field, a point is semisimple exactly when it is semisimple as a point with
values in an extension field. -/
-- Not `@[simp]`: `AlgHom.mapValue_apply` rewrites the left-hand side. The simp form is
-- `isSemisimplePoint_toConv_comp_iff`.
theorem isSemisimplePoint_mapValue_iff [PerfectField K] (f : K →ₐ[k] L)
    (g : WithConv (H →ₐ[k] K)) :
    IsSemisimplePoint (AlgHom.mapValue f g) ↔ IsSemisimplePoint g :=
  ⟨.of_mapValue f, fun hg ↦ hg.mapValue f⟩

/-- The simp form of `isSemisimplePoint_mapValue_iff`: over a perfect value field, composition with
a homomorphism to an extension field preserves and reflects semisimplicity of a point. -/
@[simp]
theorem isSemisimplePoint_toConv_comp_iff [PerfectField K] (f : K →ₐ[k] L) (g : H →ₐ[k] K) :
    IsSemisimplePoint (toConv (f.comp g)) ↔ IsSemisimplePoint (toConv g) := by
  rw [← isSemisimplePoint_mapValue_iff f, AlgHom.mapValue_apply, ofConv_toConv]

end ValueField

universe u

variable {k H K : Type u} [Field k] [CommRing H] [_root_.HopfAlgebra k H]
variable [Algebra.FiniteType k H] [Field K] [Algebra k K] [PerfectField K]

/-- Semisimplicity of points is invariant under the base-change adjunction to a perfect
extension field. No perfectness of the original field or reducedness of the group is needed. -/
@[simp]
theorem isSemisimplePoint_baseChangePointsMulEquiv_iff
    (g : WithConv (H →ₐ[k] K)) :
    IsSemisimplePoint (AlgHom.baseChangePointsMulEquiv (K := K) g) ↔
      IsSemisimplePoint g := by
  constructor
  · intro hg
    rw [isSemisimplePoint_iff_forall_isSemisimple_endOfPoint]
    intro M
    let _ := Comodule.baseChange (R := k) (H := H) (M := M) K
    rw [← Comodule.basePointsRepresentation_baseChangePointsMulEquiv (M := M) g]
    exact hg.isSemisimple_basePointsRepresentation (M := K ⊗[k] M)
  · intro hg
    obtain ⟨M, d, b, hb⟩ := Comodule.exists_isClosedImmersion_coordinateGroupSchemeHom
      (k := k) (H := H)
    let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
    let _ : Module.Free k M := Module.Free.of_basis b
    let _ : Module.Finite k M := Module.Finite.of_basis b
    have hM : Comodule.IsFaithful (k := k) (H := H) (V := M) :=
      (Comodule.isFaithful_iff_isClosedImmersion_coordinateGroupSchemeHom b).2 hb
    let _ := Comodule.baseChange (R := k) (H := H) (M := M) K
    let MK := FGComoduleCat.of (R := K) (C := K ⊗[k] H) (K ⊗[k] M)
    apply (isSemisimplePoint_iff_isSemisimple_pointsAction_of_isFaithful
      MK (Comodule.IsFaithful.baseChange (K := K) hM) _).mpr
    rw [isSemisimple_pointsAction_iff_basePointsRepresentation,
      Comodule.basePointsRepresentation_baseChangePointsMulEquiv]
    exact (isSemisimple_fgComoduleCatOf_iff (C := K ⊗[k] H) _).mpr <|
      (isSemisimplePoint_iff_forall_isSemisimple_endOfPoint g).mp hg
        (FGComoduleCat.of (R := k) (C := H) M)

end TauCeti.HopfAlgebra
