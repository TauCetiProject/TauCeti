/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.BaseChange
public import TauCeti.Topology.Algebra.PointTopology.Group
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Topology

/-!
# The topology on the matrix points of a Chevalley group

Let `D` be a Chevalley datum with group scheme `G_D` over `ℤ`, and let `B` be a topological algebra
over a commutative ring `K`. The group `D.points B` has the topology of matrices, and the group of
`B`-points of the base change of `G_D` to `K` has the topology of points. The identification of
these groups in `TauCeti.Algebra.AlgebraicGroup.Chevalley.BaseChange` is an isomorphism of
topological groups.

## Main definitions

* `TauCeti.DynkinType.ChevalleyDatum.baseChangePointsContinuousMulEquiv`: the matrix points as
  points of the base change of `G_D` to `K`, as an isomorphism of topological groups.
-/

public section

open scoped TensorProduct

-- Use the `ℤ`-module structure of the coordinate algebra in its tensor products.
attribute [local instance high] Algebra.toModule

namespace TauCeti.DynkinType.ChevalleyDatum

open PointTopology

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
  {K B : Type*} [CommRing K] [CommRing B] [Algebra K B] [TopologicalSpace B] [IsTopologicalRing B]

variable (K B) in
/-- Over a topological `K`-algebra `B`, the identification `baseChangePointsMulEquiv` of the matrix
points, with the topology of matrices, and the points of the base change, with the topology of
points, as an isomorphism of topological groups. -/
noncomputable def baseChangePointsContinuousMulEquiv :
    D.points B ≃ₜ* WithConv (K ⊗[ℤ] D.coordinateHopfAlgebra →ₐ[K] B) :=
  (((D.pointsPresentation B).mulEquiv (A := CommAlgCat.of ℤ B)).toContinuousMulEquiv fun _ ↦
    (D.pointsPresentation B).isHomeomorph_mulEquiv.isQuotientMap.isOpen_preimage).symm.trans
      PointTopology.baseChangePointsContinuousMulEquiv

-- The simp lemmas below are tagged `simp↓` for the reason given in `Chevalley.BaseChange`.

@[simp↓]
theorem baseChangePointsContinuousMulEquiv_apply (g : D.points B) :
    D.baseChangePointsContinuousMulEquiv K B g = D.baseChangePointsMulEquiv K B g := by
  refine WithConv.ofConv_injective (Algebra.TensorProduct.ext' fun s h ↦ ?_)
  rw [baseChangePointsContinuousMulEquiv, ContinuousMulEquiv.trans_apply,
    PointTopology.baseChangePointsContinuousMulEquiv_apply, MulEquiv.symm_toContinuousMulEquiv,
    MulEquiv.toContinuousMulEquiv_apply, AlgHom.baseChangePointsMulEquiv_apply_tmul,
    baseChangePointsMulEquiv_apply_tmul]

@[simp↓]
theorem baseChangePointsContinuousMulEquiv_symm_apply
    (q : WithConv (K ⊗[ℤ] D.coordinateHopfAlgebra →ₐ[K] B)) :
    (D.baseChangePointsContinuousMulEquiv K B).symm q = (D.baseChangePointsMulEquiv K B).symm q :=
  (D.baseChangePointsContinuousMulEquiv K B).symm_apply_eq.mpr <| by
    rw [baseChangePointsContinuousMulEquiv_apply, MulEquiv.apply_symm_apply]

/-- Forgetting the topology gives `baseChangePointsMulEquiv`. -/
@[simp↓]
theorem toMulEquiv_baseChangePointsContinuousMulEquiv :
    (D.baseChangePointsContinuousMulEquiv K B :
      D.points B ≃* WithConv (K ⊗[ℤ] D.coordinateHopfAlgebra →ₐ[K] B)) =
      D.baseChangePointsMulEquiv K B :=
  MulEquiv.ext D.baseChangePointsContinuousMulEquiv_apply

end TauCeti.DynkinType.ChevalleyDatum
