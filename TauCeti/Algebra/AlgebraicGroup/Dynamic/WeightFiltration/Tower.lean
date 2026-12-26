/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.Tower
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Comparison
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# The weight filtration of a conjugate cocharacter in a tower of scalar extensions

Let `G = Spec H` be an affine group over `E`, let `K / L / E` be a tower of commutative rings, let
`l` be a cocharacter of `G` over `K` and let `V` be a representation of `G`. This file describes the
filtration of `K ⊗[L] (L ⊗[E] V)` by the weights (`BialgHom.towerWeightFiltration`) of the
conjugates of `l`.

## Main results

* `BialgHom.towerWeightFiltration_conjCocharacter`: the filtration of the conjugate of `l` by a
  point of `G` over `L` is the image of that of `l`.
* `BialgHom.towerWeightFiltration_conjCocharacter_of_mem_parabolic`: conjugating `l` by a point of
  its parabolic subgroup `P(l)` does not change the filtration.
-/

public section

open TauCeti WithConv
open scoped TensorProduct

attribute [local instance] Comodule.baseChange

namespace BialgHom

variable {E L K H : Type*} [CommSemiring E] [CommSemiring L] [Algebra E L] [CommSemiring K]
  [Algebra E K] [Algebra L K] [IsScalarTower E L K]

variable {V : Type*} [CommSemiring H] [HopfAlgebra E H]
  (l : K ⊗[E] H →ₐc[K] LaurentPolynomial K) [AddCommMonoid V] [Module E V] [Comodule E H V]

/-- **The filtration of a conjugate cocharacter.** For `g ∈ G(L)`, step `i` of the filtration of the
conjugate of `l` by `g` is the image under `g` of step `i` of the filtration of `l`. It is written
here as the preimage under the inverse of `g`. -/
theorem towerWeightFiltration_conjCocharacter (g : WithConv (H →ₐ[E] L)) (i : ℤ) :
    (l.conjCocharacter (AlgHom.baseChangePointsMulEquiv (K := K)
        (AlgHom.mapValue (IsScalarTower.toAlgHom E L K) g))).towerWeightFiltration L V i =
      (l.towerWeightFiltration L V i).comap
        ((Comodule.pointsAction V g).symm.baseChange L K _ _).toLinearMap := by
  let c := TensorProduct.AlgebraTensorModule.cancelBaseChange E L K K V
  let g' := AlgHom.mapValue (H := H) (IsScalarTower.toAlgHom E L K) g
  -- Cancelling the base change carries the action of `g` to that of its image in `G(K)`.
  have hc (y : K ⊗[L] (L ⊗[E] V)) :
      c ((Comodule.endOfPoint V g.ofConv).baseChange K y) =
        Comodule.endOfPoint V g'.ofConv (c y) := by
    have h : c.toLinearMap ∘ₗ (Comodule.endOfPoint V g.ofConv).baseChange K =
        Comodule.endOfPoint V g'.ofConv ∘ₗ c.toLinearMap := by
      ext v
      have := LinearMap.congr_fun (Comodule.rTensor_comp_endOfPoint V
        (IsScalarTower.toAlgHom E L K) g.ofConv) (1 ⊗ₜ v)
      simpa [c, g', TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul_eq_smul_rTensor]
        using this
    exact LinearMap.congr_fun h y
  ext x
  obtain ⟨y, rfl⟩ := ((Comodule.pointsAction V g).baseChange L K _ _).surjective x
  have hy : (Comodule.pointsAction V g).baseChange L K _ _ y =
      (Comodule.endOfPoint V g.ofConv).baseChange K y := by
    rw [← Comodule.pointsAction_toLinearMap, ← LinearEquiv.coe_baseChange,
      LinearEquiv.coe_toLinearMap]
  have hinj := (Representation.apply_bijective (Comodule.basePointsRepresentation
    (H := K ⊗[E] H) (K ⊗[E] V)) (AlgHom.baseChangePointsMulEquiv (K := K) g')).injective
  have hsymm : (Comodule.pointsAction V g).symm.baseChange L K _ _
      ((Comodule.pointsAction V g).baseChange L K _ _ y) = y :=
    ((Comodule.pointsAction V g).baseChange L K _ _).symm_apply_apply y
  rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, hsymm, hy, mem_towerWeightFiltration,
    mem_towerWeightFiltration, hc, ← map_weightFiltration_basePointsRepresentation,
    ← Comodule.basePointsRepresentation_baseChangePointsMulEquiv]
  exact ⟨fun ⟨_, hz, h⟩ ↦ hinj h ▸ hz, fun hz ↦ ⟨_, hz, rfl⟩⟩

/-- Conjugating `l` by a point of its parabolic subgroup `P(l)` does not change the filtration. -/
@[simp]
theorem towerWeightFiltration_conjCocharacter_of_mem_parabolic
    {p : WithConv (K ⊗[E] H →ₐ[K] K)} (hp : p ∈ Cocharacter.parabolic K l) (i : ℤ) :
    (l.conjCocharacter p).towerWeightFiltration L V i = l.towerWeightFiltration L V i := by
  ext x
  rw [mem_towerWeightFiltration, mem_towerWeightFiltration,
    l.weightFiltration_conjCocharacter_of_mem_parabolic hp]

end BialgHom
