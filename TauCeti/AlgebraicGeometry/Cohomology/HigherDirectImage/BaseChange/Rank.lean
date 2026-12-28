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
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

noncomputable section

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
  let H := IsPullback.of_hasPullback f₀ g
  let E : FiniteLocallyFreeSheaf S₀ := ⟨_, hE⟩
  let E' := (FiniteLocallyFreeSheaf.pullback g).obj E
  let z : Spec K := default
  let N := (Scheme.Modules.pullback (f₀.fiberι s)).obj M₀
  let := f₀.fiberOverSpecResidueField s
  have : IsIso ((higherDirectImageBaseChange H.w q).app M₀) := hBC
  let e := (moduleSpecΓFunctor (R := K)).mapIso
    (asIso ((higherDirectImageBaseChange H.w q).app M₀))
  let eΓ := e.toLinearEquiv
  calc
    E.rank s = E'.rank z := by
      rw [FiniteLocallyFreeSheaf.rank_pullback_apply, Scheme.fromSpecResidueField_apply]
    _ = Module.finrank K (moduleSpecΓFunctor.obj E'.obj) :=
      (E'.finrank_moduleSpecΓ z).symm
    _ = Module.finrank K (Cohomology N q) := by
      have hE' : E'.obj = (f₀.higherDirectImage q ⋙ Scheme.Modules.pullback g).obj M₀ :=
        FiniteLocallyFreeSheaf.pullback_obj_obj g E
      rw [hE']
      exact eΓ.finrank_eq.trans
        (N.cohomologyHigherDirectImageSpecΓLinearEquivOfUnique K q).finrank_eq.symm
    _ = fiberCohomologyFinrank M₀ f₀ q s := (fiberCohomologyFinrank_def M₀ f₀ q s).symm

end

end AlgebraicGeometry.Scheme.Hom
