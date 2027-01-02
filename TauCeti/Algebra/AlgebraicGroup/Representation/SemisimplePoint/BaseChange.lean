/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.SemisimplePoint.Faithful
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.BaseChange
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Representation.Embedding
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Semisimple

/-!
# Semisimple points under base change

For a finite-type affine group over `k`, an extension field `K` of `k` and a perfect extension field
`F` of `K`, the base-change adjunction on points with values in `F` preserves and reflects
semisimplicity. First let `F = K`. Reflection tests the base-changed original
comodules; preservation uses a faithful finite-dimensional comodule, whose base change is
faithful. The general case follows by comparing the base changes in the tower `k → K → F`. This
identifies the geometric-point predicate with semisimplicity of points on the
geometric fibre without requiring the original field to be perfect.

## References

* T. A. Springer, *Linear Algebraic Groups*, §2.4.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.HopfAlgebra

universe u

variable {k H K : Type u} [Field k] [CommRing H] [_root_.HopfAlgebra k H]
variable [Algebra.FiniteType k H] [Field K] [Algebra k K]

/-- The special case of `isSemisimplePoint_baseChangePointsMulEquiv_iff` for points with values in
the field to which the group is extended. -/
private theorem isSemisimplePoint_baseChangePointsMulEquiv_base_iff [PerfectField K]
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

/-- Semisimplicity of points with values in a perfect field `F` is invariant under the base-change
adjunction to a subfield `K` of `F`. No perfectness of `k` or `K` and no reducedness of the group is
needed. -/
@[simp]
theorem isSemisimplePoint_baseChangePointsMulEquiv_iff {F : Type u} [Field F] [PerfectField F]
    [Algebra k F] [Algebra K F] [IsScalarTower k K F] (g : WithConv (H →ₐ[k] F)) :
    IsSemisimplePoint (AlgHom.baseChangePointsMulEquiv (K := K) g) ↔ IsSemisimplePoint g := by
  have h := CommHopfAlgCat.mapDomain_baseChangeTowerIso_hom_baseChangePointsMulEquiv (E := K)
    (K := F) (H := .of k H) g
  rw [CommHopfAlgCat.hom_baseChangeTowerIso_hom] at h
  -- Both sides can be tested after base change to `F`, where the tower isomorphism compares them.
  rw [← isSemisimplePoint_baseChangePointsMulEquiv_base_iff (k := K),
    ← isSemisimplePoint_baseChangePointsMulEquiv_base_iff (k := k) g,
    ← isSemisimplePoint_mapDomain_iff (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k K H F)]
  exact iff_of_eq (congrArg _ h.symm)

end TauCeti.HopfAlgebra
