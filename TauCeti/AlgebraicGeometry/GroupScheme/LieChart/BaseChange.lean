/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.LieChart
public import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp
public import TauCeti.CategoryTheory.Preadditive.Endomorphism
public import TauCeti.AlgebraicGeometry.GroupScheme.Infinitesimal.BaseChange

/-!
# Base change of Lie charts

Let `G` be a commutative group scheme over `S` with an action `ρ` of a semiring `O`, `s : T ⟶ S`
and `t : Spec B ⟶ T`. A Lie chart `(U, z, m)` of `G` over `t ≫ s`
(`TauCeti.GroupScheme.IsLieChart`) gives a Lie chart of the base change `G ×_S T` over `t`: the
preimage of `U` under the first projection, with the pulled-back coordinates, the same matrices
and the base-changed action. This is how a Lie chart of a family over a point `x : Spec B ⟶ S`
becomes a Lie chart of the fibre `G ×_S Spec B`, on which a uniformization of that fibre can be
read.

Points of the base change over `Spec C ⟶ T` are points of `G` over `Spec C ⟶ S`
(`TauCeti.GroupScheme.baseChangePointMulEquiv`), compatibly with the group law, with infinitesimal
points (`TauCeti.GroupScheme.baseChangePointMulEquiv_mem_infinitesimalPoints_iff`), with the
coordinates relative to the unit (`TauCeti.GroupScheme.unitCoordinates_baseChange`) and with the
action; étale coordinates pull back by
`AlgebraicGeometry.Scheme.Hom.IsEtaleCoordinates.baseChange`.

## Main definitions

* `TauCeti.GroupScheme.endBaseChange`: base change as a ring homomorphism of endomorphism rings
  of commutative group schemes.

## Main results

* `TauCeti.GroupScheme.IsLieChart.baseChange`: a Lie chart of `G` over `t ≫ s` gives a Lie chart
  of the base change of `G` along `s` over `t`.

## Provenance

The proof of `New.Variety.exists_torusModel` in `src/Lib/Shimura/Uniformisation/ModelExists.lean`
of https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean) uses a Lie chart directly on the abelian
variety being uniformized; here it is obtained by base change from a family.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj Matrix

universe u

namespace TauCeti.GroupScheme

variable {S T : Scheme.{u}} (s : T ⟶ S) {G : Over S} [GrpObj G] [IsCommMonObj G]
  {O : Type*} [Semiring O] {ρ : O →+* End (CommGrp.mk G)} {n : Type u} [Fintype n]
  {B : CommRingCat.{u}} {t : Spec B ⟶ T} {U : G.left.Opens} {z : n → Γ(G.left, U)}
  {m : O → Matrix n n B}

variable (G) in
/-- Base change along `s : T ⟶ S` as a ring homomorphism from the endomorphism ring of a
commutative group scheme `G` over `S` to that of `(Over.pullback s).obj G`: the ring homomorphism
`Functor.mapEndRingHom` of `(Over.pullback s).mapCommGrp`, whose target
`End ((Over.pullback s).mapCommGrp.obj (CommGrp.mk G))` is `End (CommGrp.mk ((Over.pullback s).obj
G))` by definition. Stating the target in the second form fixes the group structure on
`(Over.pullback s).obj G` to the one found by instance search, which `IsLieChart` uses. -/
noncomputable def endBaseChange :
    End (CommGrp.mk G) →+* End (CommGrp.mk ((Over.pullback s).obj G)) :=
  (Over.pullback s).mapCommGrp.mapEndRingHom (CommGrp.mk G)

/-- The base change of an endomorphism `e` of `G` is the pullback of its underlying morphism. -/
@[simp]
theorem endBaseChange_apply_asHom_hom_hom_hom (e : End (CommGrp.mk G)) :
    (endBaseChange s G e).asHom.hom.hom.hom = (Over.pullback s).map e.asHom.hom.hom.hom :=
  -- `mapCommGrp` applies the functor to the underlying morphism of a homomorphism
  congrArg (fun h ↦ h.hom.hom.hom)
    (Functor.mapEndRingHom_apply_asHom (Over.pullback s).mapCommGrp _ e)

omit [IsCommMonObj G] in
/-- The point-group identification of a base change intertwines the pullback of an endomorphism
`f` of `G` with `f`: right naturality of `Over.mapPullbackAdj`. -/
private theorem baseChangePointMulEquiv_comp_pullback_map {T₁ : Scheme.{u}} {t₁ : T₁ ⟶ T}
    (y : Over.mk t₁ ⟶ (Over.pullback s).obj G) (f : G ⟶ G) :
    baseChangePointMulEquiv s (Grp.mk G) (Over.mk t₁) (y ≫ (Over.pullback s).map f) =
      baseChangePointMulEquiv s (Grp.mk G) (Over.mk t₁) y ≫ f :=
  (baseChangePointMulEquiv_apply s (Grp.mk G) _ _).trans
    (((Over.mapPullbackAdj s).homEquiv_naturality_right_symm y f).trans
      (congrArg (· ≫ f) (baseChangePointMulEquiv_apply s (Grp.mk G) _ y).symm))

/-- **Base change of Lie charts.** Let `s : T ⟶ S` and `t : Spec B ⟶ T`. A Lie chart `(U, z, m)`
of `G` over `t ≫ s` gives a Lie chart of the base change of `G` along `s` over `t`, with the
base-changed action, on the preimage of `U` under the first projection, with the pulled-back
coordinates and the same matrices. -/
theorem IsLieChart.baseChange (h : IsLieChart G ρ (t ≫ s) U z m) :
    IsLieChart ((Over.pullback s).obj G)
      ((endBaseChange s G).comp ρ) t
      (pullback.fst G.hom s ⁻¹ᵁ U) (fun i ↦ (pullback.fst G.hom s).app U (z i)) m where
  isEtaleCoordinates := h.isEtaleCoordinates.baseChange s
  preimage_one_eq_top C φ := by
    have key := h.preimage_one_eq_top φ
    rw [← Category.assoc] at key
    rw [← Scheme.Hom.comp_preimage, baseChange_one_left_fst, key]
  unitCoordinates_mul C C' φ ψ hψ hker y hy x hx := by
    have key := h.unitCoordinates_mul φ ψ hψ hker
    rw [← Category.assoc] at key
    rw [unitCoordinates_baseChange, unitCoordinates_baseChange, unitCoordinates_baseChange]
    -- `rw [map_mul]` fails: the product on the base change carries the image group structure,
    -- which is the one of `(Over.pullback s).mapGrp.obj (Grp.mk G)` only up to unfolding
    exact (congrArg (unitCoordinates z)
      (map_mul (baseChangePointMulEquiv s (Grp.mk G) (Over.mk (Spec.map φ ≫ t))) y x)).trans
      (key _ ((baseChangePointMulEquiv_mem_infinitesimalPoints_iff s).2 hy) _
        ((baseChangePointMulEquiv_mem_infinitesimalPoints_iff s).2 hx))
  unitCoordinates_comp_asHom C C' φ ψ hψ hker y hy a := by
    have key := h.unitCoordinates_comp_asHom φ ψ hψ hker
    rw [← Category.assoc] at key
    rw [unitCoordinates_baseChange, unitCoordinates_baseChange, RingHom.comp_apply,
      endBaseChange_apply_asHom_hom_hom_hom]
    exact (congrArg (unitCoordinates z) (baseChangePointMulEquiv_comp_pullback_map s y _)).trans
      (key _ ((baseChangePointMulEquiv_mem_infinitesimalPoints_iff s).2 hy) a)

end TauCeti.GroupScheme
