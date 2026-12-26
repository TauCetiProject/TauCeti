/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Translation.Invariant

/-!
# `Pic⁰` of a monoid scheme by translation invariance

Over an arbitrary base `S`, the translation-invariant rigidified Picard functor `Pic⁰` of a proper
monoid scheme `G` with geometrically integral fibres is defined by triviality of the Mumford class
on the geometric fibres. Over a field, the Mumford class of a class `c` is trivial exactly when `c`
is invariant under translation by every geometric point
(`TauCeti.GroupScheme.mumfordClass_eq_one_iff_forall_geometricPoint_pullback_mul_eq`). Applied to
the geometric fibres, this says that a rigidified class lies in `Pic⁰(T)` exactly when its
restriction to every geometric fibre is invariant under translation by all geometric points of that
fibre. For an abelian scheme this is the description of `Pic⁰` by translation invariance on
geometric fibres.

## Main results

* `TauCeti.GroupScheme.mem_rigidifiedPicardZeroSubgroup_iff_forall_geometricPoint_pullback_mul_eq`:
  over any base, `Pic⁰` consists of the rigidified classes invariant under geometric translations
  on every geometric fibre.

## References

* D. Mumford, *Abelian Varieties*, §8, the definition of `Pic⁰` by translation invariance.
* J. S. Milne, *Abelian Varieties* (2008), I, §8, the definition of `Pic⁰` and Remark 8.2.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.GroupScheme

attribute [local instance] baseChangeMonObj

variable {S : Scheme.{u}} {G : Over S} [MonObj G] [IsProper G.hom] [GeometricallyIntegral G.hom]

/-- **`Pic⁰` is invariance under geometric translations.** Let `G` be a proper monoid scheme over
`S` with geometrically integral fibres, for instance an abelian scheme. A rigidified class `ξ` on
`G_T` lies in `Pic⁰(T)` exactly when, for every geometric point `t : Spec Ω ⟶ T`, the restriction
`ξ_t` of `ξ` to the geometric fibre `G_t = Spec Ω ×_S G` is invariant under translation by every
geometric point of `G_t`: for every algebraically closed field `Ω'` over `Ω` and every `Ω'`-point
`b` of `G_t`, the translation `(ω, x) ↦ (ω, b(ω) x)` of `Spec Ω' ×_Ω G_t` fixes the pullback of
`ξ_t`. -/
theorem mem_rigidifiedPicardZeroSubgroup_iff_forall_geometricPoint_pullback_mul_eq {T : Over S}
    {ξ : RigidifiedLineBundleClass
      (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T)} :
    ξ ∈ rigidifiedPicardZeroSubgroup G T ↔
      ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (t : Spec (.of Ω) ⟶ T.left)
        (Ω' : Type u) [Field Ω'] [IsAlgClosed Ω'] (t' : Spec (.of Ω') ⟶ Spec (.of Ω))
        (b : Over.mk t' ⟶ Over.mk (pullback.fst (t ≫ T.hom) G.hom)),
        LineBundleClass.pullback ((fst (Over.mk t') _ ≫ b) * snd (Over.mk t') _).left
            (LineBundleClass.pullback (fiberToBaseChange G.hom t)
              (RigidifiedLineBundleClass.toLineBundleClass ξ)) =
          LineBundleClass.pullback (snd (Over.mk t') _).left
            (LineBundleClass.pullback (fiberToBaseChange G.hom t)
              (RigidifiedLineBundleClass.toLineBundleClass ξ)) := by
  rw [mem_rigidifiedPicardZeroSubgroup_iff]
  refine forall_congr' fun Ω ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun t ↦ ?_
  -- The geometric fibre is proper and geometrically integral over `Spec Ω`.
  have : IsProper (Over.mk (pullback.fst (t ≫ T.hom) G.hom)).hom :=
    inferInstanceAs (IsProper (pullback.fst (t ≫ T.hom) G.hom))
  have : GeometricallyIntegral (Over.mk (pullback.fst (t ≫ T.hom) G.hom)).hom :=
    inferInstanceAs (GeometricallyIntegral (pullback.fst (t ≫ T.hom) G.hom))
  exact mumfordClass_eq_one_iff_forall_geometricPoint_pullback_mul_eq

end TauCeti.GroupScheme
