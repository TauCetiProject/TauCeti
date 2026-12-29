/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.LocallyConstantCocycles
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Points.BaseChange

/-!
# Base change of the functor of crossed cocycles

Let a monoid `Γ` act on an affine group `Spec H` over `k`, and let `K` be a `k`-algebra. The points
of the base change of `Spec H` to `K` with values in a `K`-algebra `A` are the points of `Spec H`
with values in `A`, regarded as a `k`-algebra. So the functor of crossed cocycles of `Γ` with values
in the base change is the functor of crossed cocycles with values in `Spec H`, restricted to
`K`-algebras. If `Γ` has a topology, then the locally constant crossed cocycles correspond.

In particular, a scheme over `k` that represents the crossed cocycles of `Γ` with values in `Spec H`
represents, after base change to `K`, those with values in the base change of `Spec H`.

## Main definitions

* `TauCeti.CommHopfAlgCat.cocycleFunctorBaseChangeIso`: the comparison for all crossed cocycles.
* `TauCeti.CommHopfAlgCat.locallyConstantCocyclesBaseChangeIso`: the comparison for the locally
  constant crossed cocycles.
-/

public section

open CategoryTheory

universe u v w w' x

namespace TauCeti.CommHopfAlgCat

variable {k : Type u} [CommRing k] (K : Type x) [CommRing K] [Algebra k K]
  {H : _root_.CommHopfAlgCat.{max x v} k} {Γ : Type w} [Monoid Γ] (ρ : Γ →* Aut H)

/-- **Base change of the functor of crossed cocycles.** The crossed cocycles with values in the base
change of an affine group to `K`, on `K`-algebras, are those with values in the group itself, on the
same algebras regarded as `k`-algebras. For one algebra and a monoid acting through `Γ`, this is the
inverse of `TauCeti.CommHopfAlgCat.baseChangeCocycleEquiv`. -/
noncomputable def cocycleFunctorBaseChangeIso :
    cocycleFunctor.{x, max x v, w, w'} (baseChangeAction K ρ) ≅
      _root_.CommAlgCat.restrictScalars (algebraMap k K) ⋙ cocycleFunctor ρ :=
  NatIso.ofComponents
    (fun A ↦ (CrossedCocycle.mapEquiv (α := pointsAction (baseChangeAction K ρ) A)
      (α' := pointsAction ρ (_root_.CommAlgCat.restrictScalarsObj (algebraMap k K) A))
      (baseChangePointsMulEquiv A H) (baseChangePointsMulEquiv_pointsAction ρ)).toIso)
    fun {A B} f ↦ ConcreteCategory.hom_ext _ _
      fun (c : CrossedCocycle (pointsAction (baseChangeAction K ρ) A)) ↦
        CrossedCocycle.ext (α := pointsAction ρ (_root_.CommAlgCat.restrictScalarsObj _ B)) fun γ ↦
          (CrossedCocycle.mapEquiv_apply _ _ _ γ).trans <|
            (congrArg _ (CrossedCocycle.map_apply _ _ c γ)).trans <|
              (baseChangePointsMulEquiv_mapValue H f (c γ)).trans <|
                ((CrossedCocycle.map_apply _ _ _ γ).trans
                  (congrArg _ (CrossedCocycle.mapEquiv_apply _ _ c γ))).symm

/-- The comparison restricts the values of a crossed cocycle along `h ↦ 1 ⊗ h`. -/
theorem cocycleFunctorBaseChangeIso_hom_app_apply {A : CommAlgCat.{w'} K}
    (c : CrossedCocycle (pointsAction (baseChangeAction K ρ) A)) :
    (cocycleFunctorBaseChangeIso K ρ).hom.app A c =
      CrossedCocycle.mapEquiv
        (α' := pointsAction ρ (_root_.CommAlgCat.restrictScalarsObj (algebraMap k K) A))
        (baseChangePointsMulEquiv A H) (baseChangePointsMulEquiv_pointsAction ρ) c :=
  (rfl)

variable [TopologicalSpace Γ]

/-- **Base change of the functor of locally constant crossed cocycles.** This is
`TauCeti.CommHopfAlgCat.cocycleFunctorBaseChangeIso` on the locally constant crossed cocycles. -/
noncomputable def locallyConstantCocyclesBaseChangeIso :
    (locallyConstantCocycles.{x, max x v, w, w'} (baseChangeAction K ρ)).toFunctor ≅
      _root_.CommAlgCat.restrictScalars (algebraMap k K) ⋙
        (locallyConstantCocycles ρ).toFunctor :=
  NatIso.ofComponents
    (fun A ↦ (((cocycleFunctorBaseChangeIso K ρ).app A).toEquiv.subtypeEquiv
      fun (c : CrossedCocycle (pointsAction (baseChangeAction K ρ) A)) ↦ by
        -- The values of the two cocycles correspond under a bijection of the groups of points.
        have hc : ⇑(CrossedCocycle.mapEquiv
            (α' := pointsAction ρ (_root_.CommAlgCat.restrictScalarsObj (algebraMap k K) A))
            (baseChangePointsMulEquiv A H) (baseChangePointsMulEquiv_pointsAction ρ) c) =
              baseChangePointsMulEquiv A H ∘ c :=
          funext fun γ ↦ CrossedCocycle.mapEquiv_apply _ _ c γ
        refine mem_locallyConstantCocycles_iff.trans <| Iff.trans ?_
          mem_locallyConstantCocycles_iff.symm
        exact ⟨fun h ↦ hc ▸ h.comp _, fun h ↦ .desc _ _ (hc ▸ h)
          (baseChangePointsMulEquiv A H).injective⟩).toIso)
    fun {A B} f ↦ ConcreteCategory.hom_ext _ _ fun c ↦ Subtype.ext <|
      ConcreteCategory.congr_hom ((cocycleFunctorBaseChangeIso K ρ).hom.naturality f) c.val

/-- On underlying crossed cocycles, the comparison of the locally constant crossed cocycles is that
of all crossed cocycles. -/
theorem coe_locallyConstantCocyclesBaseChangeIso_hom_app_apply {A : CommAlgCat.{w'} K}
    (c : (locallyConstantCocycles (baseChangeAction K ρ)).toFunctor.obj A) :
    ((locallyConstantCocyclesBaseChangeIso K ρ).hom.app A c).val =
      (cocycleFunctorBaseChangeIso K ρ).hom.app A c.val :=
  (rfl)

end TauCeti.CommHopfAlgCat
