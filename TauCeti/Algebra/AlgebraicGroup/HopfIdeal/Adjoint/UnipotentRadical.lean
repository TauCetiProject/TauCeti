/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Adjoint.Stabilizer
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.UnipotentRadical
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Reduced

/-!
# The determinant of the adjoint action on the Lie algebra of the unipotent radical

Let `B` be a closed subgroup of an affine group `G` of finite type over a field `k`, for instance a
parabolic subgroup of a reductive group. The rational points of `B` normalize the unipotent radical
`R_u(B)`, so they act on its Lie algebra through the adjoint representation. The determinant of this
action is a character `B(k) →* kˣ`, trivial on the rational points of `R_u(B)`. It can be computed
in `G` or in `B`.

Over a nonarchimedean local field its absolute value is the factor by which conjugation scales Haar
measure on the rational points of `R_u(B)`; see
`TauCeti.HopfIdeal.conjModulus_unipotentRadicalPoints`.

## Main definitions

* `TauCeti.HopfIdeal.unipotentRadicalAdjointDet`: the character `b ↦ det (Ad b | Lie R_u(B))`.

## Main results

* `TauCeti.HopfIdeal.val_unipotentRadicalAdjointDet_eq_det`: the determinant can be computed with
  the adjoint representation of `B`.
* `TauCeti.HopfIdeal.unipotentRadicalAdjointDet_eq_one_of_mem`: it is trivial on `R_u(B)(k)`.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §§3.13 and 21.11.
-/

public section

open WithConv

universe u

namespace TauCeti.HopfIdeal

variable {k : Type u} [Field k] {G : FiniteTypeCommHopfAlgCat.{u, u} k} (B : HopfIdeal k G)

/-- The determinant of the adjoint action of the rational points of a closed subgroup `B` on the Lie
algebra of its unipotent radical `R_u(B)`. -/
noncomputable def unipotentRadicalAdjointDet :
    CommHopfAlgCat.quotientPointsSubgroup G.obj B (CommAlgCat.of k k) →* kˣ :=
  B.unipotentRadical.stabilizerAdjointDet.comp
    (Subgroup.inclusion B.quotientPointsSubgroup_le_stabilizer_unipotentRadical)

/-- `unipotentRadicalAdjointDet` is the character `TauCeti.HopfIdeal.stabilizerAdjointDet` of the
closed subgroup `R_u(B)`, at the rational points of `B`. -/
theorem unipotentRadicalAdjointDet_apply
    (b : CommHopfAlgCat.quotientPointsSubgroup G.obj B (CommAlgCat.of k k)) :
    B.unipotentRadicalAdjointDet b = B.unipotentRadical.stabilizerAdjointDet
      ⟨b, B.quotientPointsSubgroup_le_stabilizer_unipotentRadical b.property⟩ :=
  (rfl)

/-- The determinant of the action of a rational point `x` of `B` on `Lie R_u(B)` can be computed in
`B`, without reference to the ambient group. -/
theorem val_unipotentRadicalAdjointDet_eq_det
    {b : CommHopfAlgCat.quotientPointsSubgroup G.obj B (CommAlgCat.of k k)}
    (x : WithConv (FiniteTypeCommHopfAlgCat.quotient G B →ₐ[k] k))
    (hx : BialgHom.mapDomain (CommHopfAlgCat.mkQuotient G.obj B).hom x = b) :
    (B.unipotentRadicalAdjointDet b : k) =
      LinearMap.det ((FiniteTypeCommHopfAlgCat.isNormal_unipotentRadicalDefiningIdeal
        (FiniteTypeCommHopfAlgCat.quotient G B)).adjointRepresentation k x) := by
  rw [unipotentRadicalAdjointDet_apply, ← LinearMap.projectiveDet_eq_det]
  exact val_stabilizerAdjointDet_of_eq_comapOfSurjective _ _ _ B.unipotentRadical_def x hx

/-- The rational points of `R_u(B)` act on the Lie algebra of `R_u(B)` with determinant `1`. -/
theorem unipotentRadicalAdjointDet_eq_one_of_mem
    {b : CommHopfAlgCat.quotientPointsSubgroup G.obj B (CommAlgCat.of k k)}
    (hb : (b : WithConv (G →ₐ[k] k)) ∈ B.unipotentRadicalPoints) :
    B.unipotentRadicalAdjointDet b = 1 := by
  obtain ⟨x, hx⟩ := (mem_range_mapDomain_mkBialgHom_iff _).2
    ((CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).1 hb)
  rw [unipotentRadicalAdjointDet_apply]
  exact stabilizerAdjointDet_eq_one_of_isUnipotentPoint _ hx
    (B.smoothUnipotent_unipotentRadical.isUnipotentPoint x)

end TauCeti.HopfIdeal
