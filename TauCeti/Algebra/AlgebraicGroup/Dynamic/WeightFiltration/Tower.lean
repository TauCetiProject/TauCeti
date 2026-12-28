/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.Tower
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Comparison
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.BaseChange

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
* `BialgHom.hasFiltrationType_towerWeightFiltration_conjCocharacter`: the type of the filtration of
  a conjugate of a cocharacter over `E`.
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
  let g' := AlgHom.mapValue (H := H) (IsScalarTower.toAlgHom E L K) g
  have hg' : g'.ofConv = (IsScalarTower.toAlgHom E L K).comp g.ofConv := by
    simp only [g', AlgHom.mapValue_apply, ofConv_toConv]
  ext x
  obtain ⟨y, rfl⟩ := ((Comodule.pointsAction V g).baseChange L K _ _).surjective x
  have hy : (Comodule.pointsAction V g).baseChange L K _ _ y =
      (Comodule.endOfPoint V g.ofConv).baseChange K y := by
    rw [← Comodule.pointsAction_toLinearMap, ← LinearEquiv.coe_baseChange,
      LinearEquiv.coe_toLinearMap]
  have hinj := (Representation.apply_bijective (Comodule.basePointsRepresentation
    (H := K ⊗[E] H) (K ⊗[E] V)) (AlgHom.baseChangePointsMulEquiv (K := K) g')).injective
  have hsymm : (Comodule.pointsAction V g).symm.baseChange L K _ _
      ((Comodule.pointsAction V g).baseChange L K _ _ y) = y := by
    rw [LinearEquiv.baseChange_symm, LinearEquiv.symm_apply_apply]
  rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, hsymm, hy, mem_towerWeightFiltration,
    mem_towerWeightFiltration, Comodule.cancelBaseChange_baseChange_endOfPoint, ← hg',
    ← map_weightFiltration_basePointsRepresentation,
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

/-- **The type of the filtration of a conjugate of a cocharacter over `E`.** If `V` has a finite
basis of vectors of weights `w j` for the cocharacter `l` of `G` over `E`, then the filtration of
`K ⊗[L] (L ⊗[E] V)` defined by a conjugate of `l` under `G(K)` has type `w`. -/
theorem hasFiltrationType_towerWeightFiltration_conjCocharacter {E L K H V ι : Type*} [CommRing E]
    [CommRing L] [Algebra E L] [Field K] [Algebra E K] [Algebra L K] [IsScalarTower E L K]
    [CommSemiring H] [HopfAlgebra E H] [AddCommGroup V] [Module E V] [Comodule E H V] [Fintype ι]
    (l : H →ₐc[E] LaurentPolynomial E) (g : WithConv (K ⊗[E] H →ₐ[K] K)) (e : Module.Basis ι E V)
    {w : ι → ℤ} (he : ∀ j, e j ∈ l.cocharacterWeightSpace V (w j)) :
    HasFiltrationType (((l.baseChangeCocharacter K).conjCocharacter g).towerWeightFiltration L V)
      w := by
  let g' := LinearEquiv.ofBijective _
    (Representation.apply_bijective (Comodule.basePointsRepresentation (K ⊗[E] V)) g)
  refine hasFiltrationType_towerWeightFiltration _ ((e.baseChange K).map g') fun j ↦ ?_
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply]
  refine basePointsRepresentation_mem_cocharacterWeightSpace_conjCocharacter _ g ?_
  rw [cocharacterWeightSpace_baseChange]
  exact Submodule.tmul_mem_baseChange_of_mem _ (he j)

end BialgHom
