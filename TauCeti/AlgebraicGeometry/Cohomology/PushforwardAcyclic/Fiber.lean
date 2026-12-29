/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Rank
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.FirstCohomology

/-!
# The first cohomology of the structure sheaf of fibres along a composite

Let `c : C ⟶ D` be an isomorphism on functions over every open of `D` with `R¹ c_* 𝒪_C = 0`, and
`p : D ⟶ S` a morphism. If the formation of `R¹ p_* 𝒪_D` and of `R¹ (c ≫ p)_* 𝒪_C` commutes with
the base change to `Spec κ(s)`, then `H¹(𝒪)` has the same finrank over `κ(s)` on the fibres of
`c ≫ p` and `p` at `s` (`AlgebraicGeometry.Scheme.Hom.fiberCohomologyFinrank_one_trivial_comp`).
-/

public section

open CategoryTheory Limits AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- Let `c : C ⟶ D` be an isomorphism on functions over every open of `D` with `R¹ c_* 𝒪_C = 0`. If
the base change maps of `R¹ p_* 𝒪_D` and `R¹ (c ≫ p)_* 𝒪_C` to `Spec κ(s)` are isomorphisms, `H¹(𝒪)`
has the same finrank over `κ(s)` on the fibres of `c ≫ p` and `p : D ⟶ S` at `s`. -/
theorem fiberCohomologyFinrank_one_trivial_comp {C D S : Scheme.{u}} (c : C ⟶ D)
    (hf : ∀ U, IsIso (c.app U))
    (hc : IsZero ((c.higherDirectImage 1).obj (InvertibleSheaf.trivial C).obj)) (p : D ⟶ S) (s : S)
    (hBC : IsIso ((higherDirectImageBaseChange (IsPullback.of_hasPullback p
      (S.fromSpecResidueField s)).w 1).app (InvertibleSheaf.trivial D).obj))
    (hBC' : IsIso ((higherDirectImageBaseChange (IsPullback.of_hasPullback (c ≫ p)
      (S.fromSpecResidueField s)).w 1).app (InvertibleSheaf.trivial C).obj)) :
    fiberCohomologyFinrank (InvertibleSheaf.trivial C).obj (c ≫ p) 1 s =
      fiberCohomologyFinrank (InvertibleSheaf.trivial D).obj p 1 s := by
  rw [← (c ≫ p).finrank_pullback_higherDirectImage_eq_fiberCohomologyFinrank _ 1 s hBC',
    ← p.finrank_pullback_higherDirectImage_eq_fiberCohomologyFinrank _ 1 s hBC]
  exact (moduleSpecΓFunctor.mapIso ((Scheme.Modules.pullback (S.fromSpecResidueField s)).mapIso
    (c.higherDirectImageOneTrivialCompIso hf hc p))).toLinearEquiv.finrank_eq

end AlgebraicGeometry.Scheme.Hom
