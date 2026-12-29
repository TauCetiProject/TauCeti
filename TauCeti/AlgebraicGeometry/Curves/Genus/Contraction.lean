/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Genus.Family
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Fiber

/-!
# Contractions with vanishing first direct image preserve the genus of a family of curves

Let `c : C ⟶ D` be a contraction with `R¹ c_* 𝒪_C = 0`, and let `p : D ⟶ S` and `c ≫ p` be
families of curves over a locally Noetherian scheme. Then `c ≫ p` has genus `g` exactly when `p`
does (`hasGenus_comp_iff_of_familyOfCurves`), and `H¹(𝒪)` has the same finrank on their fibres at
each point (`fiberCohomologyFinrank_one_trivial_comp_of_familyOfCurves`).
-/

public section

open CategoryTheory Limits AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {C D S : Scheme.{u}} (c : C ⟶ D) (hf : ∀ U, IsIso (c.app U))
  (hc : IsZero ((c.higherDirectImage 1).obj (InvertibleSheaf.trivial C).obj)) (p : D ⟶ S)

include hf hc
variable [IsLocallyNoetherian S] [FamilyOfCurves p] [FamilyOfCurves (c ≫ p)]

/-- Let `c : C ⟶ D` be an isomorphism on functions over every open of `D` with `R¹ c_* 𝒪_C = 0`. If
`p : D ⟶ S` and `c ≫ p` are families of curves over a locally Noetherian scheme, `H¹(𝒪)` has the
same finrank over `κ(s)` on their fibres at each point `s` of `S`. -/
theorem fiberCohomologyFinrank_one_trivial_comp_of_familyOfCurves (s : S) :
    fiberCohomologyFinrank (InvertibleSheaf.trivial C).obj (c ≫ p) 1 s =
      fiberCohomologyFinrank (InvertibleSheaf.trivial D).obj p 1 s :=
  c.fiberCohomologyFinrank_one_trivial_comp hf hc p s
    (p.higherDirectImageCommutesWithBaseChange_one_trivial_of_familyOfCurves.isIso
      (.of_hasPullback _ _))
    ((c ≫ p).higherDirectImageCommutesWithBaseChange_one_trivial_of_familyOfCurves.isIso
      (.of_hasPullback _ _))

/-- Let `c : C ⟶ D` be an isomorphism on functions over every open of `D` with `R¹ c_* 𝒪_C = 0`. If
`p : D ⟶ S` and `c ≫ p` are families of curves over a locally Noetherian scheme, then `c ≫ p` has
genus `g` exactly when `p` does. -/
theorem hasGenus_comp_iff_of_familyOfCurves (g : ℕ) : (c ≫ p).HasGenus g ↔ p.HasGenus g :=
  c.hasGenus_comp_iff hf hc p
    p.higherDirectImageCommutesWithBaseChange_one_trivial_of_familyOfCurves
    (c ≫ p).higherDirectImageCommutesWithBaseChange_one_trivial_of_familyOfCurves g

end AlgebraicGeometry.Scheme.Hom
