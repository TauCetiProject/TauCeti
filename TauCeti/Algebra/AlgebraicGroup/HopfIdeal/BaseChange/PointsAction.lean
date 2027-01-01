/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.Equiv
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Point.Conjugation
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.GroupAction.DiagonalOrbits

/-!
# The action of `G(L)` on the closed subgroups of `G_L`

Let `G` be an affine group over a commutative ring `k` with coordinate Hopf algebra `H`, and let `L`
be a commutative `k`-algebra. The group `G(L)` acts on the closed subgroups of the extended group
`G_L` by conjugation. In coordinates these are the Hopf ideals of `L ⊗[k] H`, and a point
`g : H →ₐ[k] L` acts through the point of `G_L` that it defines.

An automorphism `σ` of `L` over `k` carries a closed subgroup `P` of `G_L` to a closed subgroup
`σ(P)`, whose Hopf ideal is `TauCeti.CommHopfAlgCat.mapBaseChangeHopfIdeal σ` of the one of `P`. It
satisfies `σ(g P g⁻¹) = σ(g) σ(P) σ(g)⁻¹`, so `P ↦ σ(P)` is equivariant along the action of `σ` on
`G(L)`. This is the input that describes the subgroups of `G_L` that are stable under an operator
`P ↦ b σ(P) b⁻¹`.

## Main definitions

* `TauCeti.CommHopfAlgCat.instMulActionPointsHopfIdealBaseChange`: the action of `G(L)` on the
  closed subgroups of `G_L`.
* `AlgEquiv.mapBaseChangeHopfIdealHom`: the equivariant map `P ↦ σ(P)`.

## Main results

* `TauCeti.CommHopfAlgCat.baseChangeHopfIdeal_conjugate_eq_smul`: for `g ∈ G(k)`, the extension of
  `g P g⁻¹` to `L` is the image of `P_L` under the action of `g`.
* `TauCeti.CommHopfAlgCat.quotientPointsSubgroup_eq_stabilizer_prod`: if `M ⊆ P` and every point of
  `G(L)` normalizing `P_L` and `M_L` lies in `M(L)`, then `M(L)` is the stabilizer of `(P_L, M_L)`.
* `AlgEquiv.mapBaseChangeHopfIdeal_smul`: `σ(g P g⁻¹) = σ(g) σ(P) σ(g)⁻¹`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§1.d, 2.a.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.CommHopfAlgCat

section Action

variable {k L H : Type*} [CommRing k] [CommRing L] [Algebra k L] [CommRing H] [HopfAlgebra k H]

/-- The group `G(L)` acts on the closed subgroups of `G_L` by conjugation. -/
noncomputable instance instMulActionPointsHopfIdealBaseChange :
    MulAction (WithConv (H →ₐ[k] L)) (HopfIdeal L (baseChange (K := L) (.of k H))) :=
  MulAction.compHom _
    (AlgHom.baseChangePointsMulEquiv (k := k) (K := L) (A := H) (R := L)).toMonoidHom

/-- A point `g ∈ G(L)` acts on the closed subgroups of `G_L` as conjugation by the point of `G_L`
that it defines. -/
@[simp]
theorem _root_.WithConv.smul_hopfIdeal_def (g : WithConv (H →ₐ[k] L))
    (I : HopfIdeal L (baseChange (K := L) (.of k H))) :
    g • I = I.conjugate (AlgHom.baseChangePointsMulEquiv (k := k) (K := L) g) :=
  (rfl)

end Action

section Rational

universe u v w

variable {k : Type u} {L : Type w} {H : Type v} [CommRing k] [CommRing L] [Algebra k L]
  [CommRing H] [HopfAlgebra k H]

/-- **Extension of scalars commutes with conjugation**: for a closed subgroup `P` of `G` and a point
`g ∈ G(k)`, the extension of `g P g⁻¹` to `L` is the image of `P_L` under the action of the image of
`g` in `G(L)`. -/
theorem baseChangeHopfIdeal_conjugate_eq_smul (P : HopfIdeal k H) (g : WithConv (H →ₐ[k] k)) :
    baseChangeHopfIdeal (K := L) (H := .of k H) (P.conjugate g) =
      AlgHom.mapValue (Algebra.ofId k L) g • baseChangeHopfIdeal (K := L) (H := .of k H) P := by
  let c : _root_.CommHopfAlgCat.of k H ⟶ _root_.CommHopfAlgCat.of k H :=
    _root_.CommHopfAlgCat.ofHom (HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom
  have hc : (baseChangeMap (K := L) c).hom.toAlgHom =
      HopfAlgebra.pointConjugationAlgHom (AlgHom.pointsBaseChange L g) := by
    rw [HopfAlgebra.pointConjugationAlgHom_pointsBaseChange, hom_baseChangeMap,
      _root_.CommHopfAlgCat.hom_ofHom, ← HopfAlgebra.pointConjugationBialgEquiv_toAlgHom,
      Bialgebra.TensorProduct.map_toAlgHom, BialgHom.id_toAlgHom]
  rw [HopfIdeal.conjugate_eq_comapOfSurjective, smul_hopfIdeal_def]
  refine (baseChangeHopfIdeal_comapOfSurjective (K := L) P c
    (HopfAlgebra.pointConjugationBialgEquiv_surjective g)).trans ?_
  ext x
  have hx := DFunLike.congr_fun hc x
  rw [BialgHom.coe_toAlgHom, AlgHom.pointsBaseChange_def, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom] at hx
  rw [HopfIdeal.mem_comapOfSurjective, HopfIdeal.mem_conjugate, hx]

/-- The points of a closed subgroup `M` of `G` normalize the extension to `L` of every closed
subgroup that contains `M`. -/
theorem quotientPointsSubgroup_le_stabilizer {P M : HopfIdeal k H} (hPM : P ≤ M) :
    quotientPointsSubgroup (.of k H) M (CommAlgCat.of k L) ≤
      MulAction.stabilizer (WithConv (H →ₐ[k] L))
        (baseChangeHopfIdeal (K := L) (H := .of k H) P) := fun g hg ↦ by
  rw [MulAction.mem_stabilizer_iff, smul_hopfIdeal_def]
  exact HopfIdeal.conjugate_eq_self_of_mem_quotientPointsSubgroup _
    ((mem_quotientPointsSubgroup_iff_baseChangePointsMulEquiv_mem (H := .of k H) (R := L) P g).mp
      (quotientPointsSubgroup_le_of_le _ hPM _ hg))

/-- The points of a closed subgroup `M ⊆ P` of `G` normalize `P_L` and `M_L`. -/
theorem quotientPointsSubgroup_le_stabilizer_prod {P M : HopfIdeal k H} (hPM : P ≤ M) :
    quotientPointsSubgroup (.of k H) M (CommAlgCat.of k L) ≤
      MulAction.stabilizer (WithConv (H →ₐ[k] L))
        (baseChangeHopfIdeal (K := L) (H := .of k H) P,
          baseChangeHopfIdeal (K := L) (H := .of k H) M) := by
  rw [TauCeti.MulAction.stabilizer_prod]
  exact le_inf (quotientPointsSubgroup_le_stabilizer hPM)
    (quotientPointsSubgroup_le_stabilizer le_rfl)

/-- Let `M ⊆ P` be closed subgroups of `G` such that every point of `G(L)` normalizing `P_L` and
`M_L` lies in `M(L)`. Then `M(L)` is the stabilizer of the pair `(P_L, M_L)` in `G(L)`. -/
theorem quotientPointsSubgroup_eq_stabilizer_prod {P M : HopfIdeal k H} (hPM : P ≤ M)
    (hstab : MulAction.stabilizer (WithConv (H →ₐ[k] L))
      (baseChangeHopfIdeal (K := L) (H := .of k H) P,
        baseChangeHopfIdeal (K := L) (H := .of k H) M) ≤
      quotientPointsSubgroup (.of k H) M (CommAlgCat.of k L)) :
    quotientPointsSubgroup (.of k H) M (CommAlgCat.of k L) =
      MulAction.stabilizer (WithConv (H →ₐ[k] L))
        (baseChangeHopfIdeal (K := L) (H := .of k H) P,
          baseChangeHopfIdeal (K := L) (H := .of k H) M) :=
  (quotientPointsSubgroup_le_stabilizer_prod hPM).antisymm hstab

end Rational

section Automorphism

universe u

variable {k L H : Type u} [CommRing k] [CommRing L] [Algebra k L] [CommRing H] [HopfAlgebra k H]

/-- A function on `G_L` vanishes on `g P g⁻¹` exactly when its pullback under the inner automorphism
`Ad(g)` of `G_L` vanishes on `P`. -/
theorem mem_smul_hopfIdeal_iff {g : WithConv (H →ₐ[k] L)}
    {I : HopfIdeal L (baseChange (K := L) (.of k H))} {x : L ⊗[k] H} :
    x ∈ g • I ↔
      (GaloisPoints.conjIso
        (GaloisPoints.equiv k (_root_.CommHopfAlgCat.of k H) L g)).hom.hom x ∈ I := by
  rw [smul_hopfIdeal_def, HopfIdeal.mem_conjugate, GaloisPoints.conjIso_def,
    _root_.CommHopfAlgCat.innerConjugationIso_hom_hom, GaloisPoints.baseChangeEquiv_apply,
    MulEquiv.symm_apply_apply, ← HopfAlgebra.pointConjugationBialgEquiv_toAlgHom,
    BialgHom.coe_toAlgHom]

/-- **Scalar automorphisms and conjugation**: `σ(g P g⁻¹) = σ(g) σ(P) σ(g)⁻¹` for a closed subgroup
`P` of `G_L` and `g ∈ G(L)`. -/
theorem _root_.AlgEquiv.mapBaseChangeHopfIdeal_smul (σ : L ≃ₐ[k] L) (g : WithConv (H →ₐ[k] L))
    (I : HopfIdeal L (baseChange (K := L) (.of k H))) :
    mapBaseChangeHopfIdeal σ (g • I) =
      AlgHom.mapValue (σ : L →ₐ[k] L) g • mapBaseChangeHopfIdeal σ I := by
  ext x
  -- The coordinate map of `Ad(σ(g))` is the conjugate by `σ` of the coordinate map of `Ad(g)`.
  rw [mem_mapBaseChangeHopfIdeal_iff, mem_smul_hopfIdeal_iff, mem_smul_hopfIdeal_iff,
    ← GaloisPoints.smul_equiv, ← GaloisPoints.scalarConj_conjIso, BialgHom.scalarConj_apply,
    mem_mapBaseChangeHopfIdeal_iff]
  simp only [ScalarAut.tensorProductMap_eq_smul, ← AlgEquiv.aut_inv, ScalarAut.inv_smul_smul_tensor]

/-- An automorphism `σ` of `L` over `k` acts on the closed subgroups of `G_L` by `P ↦ σ(P)`,
compatibly with its action on `G(L)`. -/
noncomputable def _root_.AlgEquiv.mapBaseChangeHopfIdealHom (σ : L ≃ₐ[k] L) :
    HopfIdeal L (baseChange (K := L) (.of k H)) →ₑ[AlgHom.mapValue (H := H) (σ : L →ₐ[k] L)]
      HopfIdeal L (baseChange (K := L) (.of k H)) where
  toFun := mapBaseChangeHopfIdeal σ
  map_smul' := σ.mapBaseChangeHopfIdeal_smul

/-- The equivariant map `σ.mapBaseChangeHopfIdealHom` sends `P` to `σ(P)`. -/
@[simp]
theorem _root_.AlgEquiv.mapBaseChangeHopfIdealHom_apply (σ : L ≃ₐ[k] L)
    (I : HopfIdeal L (baseChange (K := L) (.of k H))) :
    σ.mapBaseChangeHopfIdealHom I = mapBaseChangeHopfIdeal σ I :=
  (rfl)

end Automorphism

end TauCeti.CommHopfAlgCat
