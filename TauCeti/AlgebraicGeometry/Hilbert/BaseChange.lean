/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Hilbert.RelativeDivisor
public import TauCeti.AlgebraicGeometry.Hilbert.UniversalFamily
public import TauCeti.AlgebraicGeometry.IdealSheaf.Functor.BaseChange
import TauCeti.CategoryTheory.Adjunction.Representable
import TauCeti.CategoryTheory.Subfunctor.Iso

/-!
# Base change of Hilbert functors of points

The Hilbert functor of a base-changed morphism is the restriction of the original Hilbert
functor to test schemes over the new base. The comparison pulls back the defining ideal sheaf
along the canonical isomorphism between the two ambient pullbacks.

Base change of a representing scheme represents the base-changed Hilbert functor. The new
universal ideal is the pullback of the original, and the classifying equivalence is computed
by the slice adjunction and pullback of ideals.

## References

* The Stacks Project, [Hilbert families and pullback](https://stacks.math.columbia.edu/tag/0B94)
  and [representability](https://stacks.math.columbia.edu/tag/0B9A).
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

universe u

variable {X S S' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S) (d : ℕ)

private theorem mem_hilbertSubfunctor_baseChange_iff (T : Over S')
    (I : (baseChangeIdealSheafFunctor (pullback.fst g f)).obj (op T)) :
    I ∈ (hilbertSubfunctor (pullback.fst g f) d).obj (op T) ↔
      (baseChangeIdealSheafFunctorIso f g).hom.app (op T) I ∈
        (hilbertSubfunctor f d).obj (op ((Over.map g).obj T)) := by
  rw [baseChangeIdealSheafFunctorIso_hom_app, mem_hilbertSubfunctor_obj_iff,
    mem_hilbertSubfunctor_obj_iff]
  constructor
  · intro hI
    have hPull : IsPullback (pullbackRightPullbackFstIso g f T.hom).inv
        (pullback.fst ((Over.map g).obj T).hom f)
        (pullback.fst T.hom (pullback.fst g f)) (𝟙 T.left) :=
      IsPullback.of_horiz_isIso (g := 𝟙 T.left) ⟨by simp [Over.map_obj_hom]⟩
    exact hI.comap_of_isPullback hPull
  · intro hI
    have hPull := hI.comap_of_isPullback (h := 𝟙 T.left)
      (IsPullback.of_horiz_isIso (fst := (pullbackRightPullbackFstIso g f T.hom).hom)
        (snd := pullback.fst T.hom (pullback.fst g f)) ⟨by simp [Over.map_obj_hom]⟩)
    simpa only [← Scheme.IdealSheafData.comap_comp, Iso.hom_inv_id, Scheme.IdealSheafData.comap_id]
      using hPull

/-- The Hilbert functor of the base change is the original functor restricted to test schemes
over the new base. -/
def hilbertFunctorBaseChangeIso :
    hilbertFunctor (pullback.fst g f) d ≅ (Over.map g).op ⋙ hilbertFunctor f d :=
  Subfunctor.compIso (baseChangeIdealSheafFunctorIso f g) (hilbertSubfunctor (pullback.fst g f) d)
    (hilbertSubfunctor f d) (fun T ↦ mem_hilbertSubfunctor_baseChange_iff f g d T.unop)

/-- The forward comparison pulls the ideal back along `T ×_S X ≅ T ×_{S'} X'`. -/
@[simp↓]
theorem hilbertFunctorBaseChangeIso_hom_app_val (T : Over S')
    (I : (hilbertFunctor (pullback.fst g f) d).obj (op T)) :
    ((hilbertFunctorBaseChangeIso f g d).hom.app (op T) I).val =
      I.val.comap (pullbackRightPullbackFstIso g f T.hom).inv := by
  rw [hilbertFunctorBaseChangeIso, Subfunctor.compIso_hom_app_val,
    baseChangeIdealSheafFunctorIso_hom_app]

/-- The inverse comparison pulls the ideal back along `T ×_{S'} X' ≅ T ×_S X`. -/
@[simp↓]
theorem hilbertFunctorBaseChangeIso_inv_app_val (T : Over S')
    (I : (hilbertFunctor f d).obj (op ((Over.map g).obj T))) :
    ((hilbertFunctorBaseChangeIso f g d).inv.app (op T) I).val =
      I.val.comap (pullbackRightPullbackFstIso g f T.hom).hom := by
  rw [hilbertFunctorBaseChangeIso, Subfunctor.compIso_inv_app_val,
    baseChangeIdealSheafFunctorIso_inv_app]

section RelativeDivisor

variable [IsProper f] [SmoothOfRelativeDimension 1 f]

/-- Base change of the degree-`d` relative effective Cartier divisor functor of a proper
smooth relative curve. -/
def divisorBaseChangeIso :
    (relativeEffectiveCartierDegreeSubfunctor (pullback.fst g f) d).toFunctor ≅
      (Over.map g).op ⋙ (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor :=
  (hilbertFunctorIsoRelativeEffectiveCartierDegreeSubfunctor (pullback.fst g f) d).symm ≪≫
    hilbertFunctorBaseChangeIso f g d ≪≫
    Functor.isoWhiskerLeft (Over.map g).op
      (hilbertFunctorIsoRelativeEffectiveCartierDegreeSubfunctor f d)

/-- The base change comparison acts by comap on the underlying divisor ideal. -/
theorem divisorBaseChangeIso_hom_app_val (T : Over S')
    (D : (relativeEffectiveCartierDegreeSubfunctor (pullback.fst g f) d).toFunctor.obj (op T)) :
    ((divisorBaseChangeIso f g d).hom.app (op T) D).val.val =
      D.val.val.comap (pullbackRightPullbackFstIso g f T.hom).inv := by
  let I := (hilbertFunctorIsoRelativeEffectiveCartierDegreeSubfunctor (pullback.fst g f) d).inv.app
    (op T) D
  exact (hilbertFunctorIsoRelativeEffectiveCartierDegreeSubfunctor_hom_app_val f d
    (T := op ((Over.map g).obj T)) ((hilbertFunctorBaseChangeIso f g d).hom.app (op T) I)).trans
      ((hilbertFunctorBaseChangeIso_hom_app_val f g d T I).trans
        (congrArg (fun J ↦ J.comap (pullbackRightPullbackFstIso g f T.hom).inv)
          (hilbertFunctorIsoRelativeEffectiveCartierDegreeSubfunctor_inv_app_val
            (pullback.fst g f) d D)))

end RelativeDivisor

end TauCeti.AlgebraicGeometry

open TauCeti.AlgebraicGeometry

namespace CategoryTheory.Functor.RepresentableBy

universe u

variable {X S S' : Scheme.{u}} {f : X ⟶ S} {d : ℕ} {H : Over S}
  (e : (hilbertFunctor f d).RepresentableBy H) (g : S' ⟶ S)

/-- Base changing a representing scheme gives a representation of the base-changed Hilbert
functor. -/
def hilbertBaseChange :
    (hilbertFunctor (pullback.fst g f) d).RepresentableBy ((Over.pullback g).obj H) :=
  (Over.mapPullbackAdj g).representableByCompOfTypeIso (hilbertFunctorBaseChangeIso f g d) e

/-- The ideal classified after base change is the ideal classified by the adjoint morphism,
pulled back along the comparison of the two ambient schemes. -/
@[simp↓]
theorem hilbertBaseChange_homEquiv_val {T : Over S'} (t : T ⟶ (Over.pullback g).obj H) :
    ((e.hilbertBaseChange g).homEquiv t).val =
      (e.homEquiv (((Over.mapPullbackAdj g).homEquiv T H).symm t)).val.comap
        (pullbackRightPullbackFstIso g f T.hom).hom := by
  rw [hilbertBaseChange, Adjunction.representableByCompOfTypeIso_homEquiv_apply]
  exact hilbertFunctorBaseChangeIso_inv_app_val f g d T _

/-- The universal ideal of the base-changed representation is the pullback of the original
universal ideal along the induced map of ambient schemes. -/
theorem universalIdeal_hilbertBaseChange :
    (e.hilbertBaseChange g).universalIdeal (hilbertSubfunctor (pullback.fst g f) d).ι =
      (e.universalIdeal (hilbertSubfunctor f d).ι).comap
      ((pullbackRightPullbackFstIso g f ((Over.pullback g).obj H).hom).hom ≫
        ((Over.pullback f).map ((Over.mapPullbackAdj g).counit.app H)).left) := by
  rw [(e.hilbertBaseChange g).universalIdeal_ι, hilbertBaseChange_homEquiv_val,
    Adjunction.homEquiv_symm_id, Scheme.IdealSheafData.comap_comp, universalIdeal_comap_ι]

end CategoryTheory.Functor.RepresentableBy
