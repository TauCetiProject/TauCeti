/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.Pullback
public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Isogeny
import TauCeti.AlgebraicGeometry.Pullback.Over

/-!
# Picard-zero classes killed by pullback along an isogeny

A rigidified line bundle on any test scheme belongs to Picard zero if pullback along
an isogeny of proper geometrically integral group schemes kills its class. The Mumford
criterion on the geometric fibres gives the Picard-zero membership used in kernel
character descent, in the setting of Milne, *Abelian Varieties*, I, Theorem 9.1.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj Opposite
open TauCeti.AlgebraicGeometry

namespace TauCeti.GroupScheme

universe u

variable {S : Scheme.{u}} {G H : Over S} [GrpObj G] [GrpObj H]
  [IsProper G.hom] [GeometricallyIntegral G.hom] [IsProper H.hom] [GeometricallyIntegral H.hom]
  {f : G ⟶ H} [IsMonHom f]

/-- On an arbitrary test scheme, a rigidified class killed by isogeny pullback belongs to
the Picard-zero functor. -/
theorem mem_rigidifiedPicardZeroSubgroup_of_isIsogeny_of_pullback_eq_one
    (hf : IsIsogeny (Grp.homMk (A := Grp.mk G) (B := Grp.mk H) f))
    {T : Over S} {a : RigidifiedLineBundleClass
      (baseChangeSection H.hom η[H].left (η[H].w.trans Over.tensorUnit_hom) T)}
    (ha : LineBundleClass.pullback (Over.pullbackLeftMap T.hom f) a.toLineBundleClass = 1) :
    a ∈ rigidifiedPicardZeroSubgroup H T := by
  refine (mem_rigidifiedPicardZeroSubgroup_iff H).2 fun Ω _ _ t ↦ ?_
  apply mumfordClass_eq_one_of_isIsogeny_of_pullback_eq_one hf (t ≫ T.hom)
  have h : Over.pullbackLeftMap (t ≫ T.hom) f ≫ fiberToBaseChange H.hom t =
      fiberToBaseChange G.hom t ≫ Over.pullbackLeftMap T.hom f := by
    apply pullback.hom_ext <;> simp [fiberToBaseChange]
  rw [LineBundleClass.pullback_comp, h, ← LineBundleClass.pullback_comp,
    ha, LineBundleClass.pullback_one]

end TauCeti.GroupScheme
