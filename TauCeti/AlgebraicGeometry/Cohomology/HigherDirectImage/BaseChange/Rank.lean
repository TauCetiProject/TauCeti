/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Fiber.BaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Spec

/-!
# Rank of a higher direct image under base change

The rank of a finite locally free higher direct image at a point equals the dimension of
fibre cohomology when the residue-field comparison is an isomorphism.
Without local freeness, the pullback to the residue field still has the finrank of fibre cohomology.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

noncomputable section

/-- If the residue-field comparison at `s` is an isomorphism, the global sections of the pullback of
the higher direct image to `Spec κ(s)` have the same finrank over `κ(s)` as fibre cohomology. -/
theorem finrank_pullback_higherDirectImage_eq_fiberCohomologyFinrank {X₀ S₀ : Scheme.{u}}
    (f₀ : X₀ ⟶ S₀) (M₀ : X₀.Modules) (q : ℕ) (s : S₀) (hBC : IsIso ((higherDirectImageBaseChange
      (IsPullback.of_hasPullback f₀ (S₀.fromSpecResidueField s)).w q).app M₀)) :
    Module.finrank (S₀.residueField s) (moduleSpecΓFunctor.obj
      ((Scheme.Modules.pullback (S₀.fromSpecResidueField s)).obj
        ((f₀.higherDirectImage q).obj M₀))) = fiberCohomologyFinrank M₀ f₀ q s := by
  let := f₀.fiberOverSpecResidueField s
  let N := (Scheme.Modules.pullback (f₀.fiberι s)).obj M₀
  rw [fiberCohomologyFinrank_def]
  exact (moduleSpecΓFunctor.mapIso (@asIso _ _ _ _ _ hBC)).toLinearEquiv.finrank_eq.trans
    (N.cohomologyHigherDirectImageSpecΓLinearEquivOfUnique (S₀.residueField s) q).finrank_eq.symm

/-- If the residue-field comparison is an isomorphism, the rank of a finite locally free
higher direct image at the point equals the dimension of fibre cohomology. -/
theorem rank_higherDirectImage_eq_fiberCohomologyFinrank
    {X₀ S₀ : Scheme.{u}} (f₀ : X₀ ⟶ S₀) (M₀ : X₀.Modules) (q : ℕ) (s : S₀)
    (hE : isFiniteLocallyFree S₀ ((f₀.higherDirectImage q).obj M₀))
    (hBC : IsIso ((higherDirectImageBaseChange
      (IsPullback.of_hasPullback f₀ (S₀.fromSpecResidueField s)).w q).app M₀)) :
    FiniteLocallyFreeSheaf.rank ⟨(f₀.higherDirectImage q).obj M₀, hE⟩ s =
      fiberCohomologyFinrank M₀ f₀ q s := by
  let K := S₀.residueField s
  let g := S₀.fromSpecResidueField s
  let E : FiniteLocallyFreeSheaf S₀ := ⟨_, hE⟩
  let E' := (FiniteLocallyFreeSheaf.pullback g).obj E
  let z : Spec K := default
  calc
    E.rank s = E'.rank z := by
      rw [FiniteLocallyFreeSheaf.rank_pullback_apply, Scheme.fromSpecResidueField_apply]
    _ = Module.finrank K (moduleSpecΓFunctor.obj E'.obj) :=
      (E'.finrank_moduleSpecΓ z).symm
    _ = fiberCohomologyFinrank M₀ f₀ q s := by
      have hE' : E'.obj = (f₀.higherDirectImage q ⋙ Scheme.Modules.pullback g).obj M₀ :=
        FiniteLocallyFreeSheaf.pullback_obj_obj g E
      rw [hE']
      exact f₀.finrank_pullback_higherDirectImage_eq_fiberCohomologyFinrank M₀ q s hBC

end

end AlgebraicGeometry.Scheme.Hom
