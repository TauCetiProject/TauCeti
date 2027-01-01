/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Hypercohomology.Milnor
import TauCeti.CategoryTheory.Sites.SheafCohomology.Hypercohomology.CohomologySheaf

/-!
# Local injectivity for derived limits on a ringed site

For `K` in `D(O)`, `Hᵐ(K)` is the cohomology sheaf and `Hᵐ(W, K)` the derived sections over `W`.
`CategoryTheory.Sheaf.rlim_cohomology_injective` gives, for a tower `Kₙ` in `D(O)`, a criterion on
the members of cofinal covers of `V` for `Hᵐ(Rlim Kₙ)(V) ⟶ Hᵐ(K_N)(V)` to be injective.

## References

* The Stacks Project, *Cohomology on Sites*, Lemma 21.23.6 (Tag 0D6L).
-/

public section

open CategoryTheory Limits Opposite Pretriangulated DerivedCategory SheafOfModules

universe w v u

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{v}) [HasSheafify J AddCommGrpCat.{v}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{v}] [HasDerivedCategory.{w} (SheafOfModules.{v} R)]
  (K : ℕᵒᵖ ⥤ DerivedCategory (SheafOfModules.{v} R))
  [HasProduct fun n : ℕ ↦ K.obj (op n)] {L : DerivedCategory (SheafOfModules.{v} R)}
  (i : L ⟶ ∏ᶜ fun n : ℕ ↦ K.obj (op n))
  (p : (∏ᶜ fun n : ℕ ↦ K.obj (op n)) ⟶ L⟦(1 : ℤ)⟧)
  (hT : Triangle.mk i K.towerDifference p ∈ distTriang _) (m : ℤ)

include hT in
/-- **Local injectivity for derived limits.** Let `L = Rlim Kₙ` be the derived limit of a tower in
`D(O)`, given by its defining triangle `L ⟶ ∏ Kₙ ⟶ ∏ Kₙ ⟶ L⟦1⟧`. Suppose every cover of `V` is
refined by a cover whose members `W` satisfy `lim¹ Hᵐ⁻¹(W, Kₙ) = 0` and have injective transitions
`Hᵐ(W, Kₙ) ⟶ Hᵐ(W, K_N)` for `n ≥ N`. Then `Hᵐ(L)(V) ⟶ Hᵐ(K_N)(V)` is injective. -/
@[stacks 0D6L]
theorem rlim_cohomology_injective (N : ℕ) {V : C}
    (hV : ∀ T ∈ J V, ∃ G : Presieve V, Sieve.generate G ∈ J V ∧ G ≤ T.arrows ∧
      ∀ ⦃W : C⦄ (f : W ⟶ V), G f →
        IsZero (K ⋙ (derivedSectionsFunctor R W).shift (m - 1)).towerLimOne ∧
        ∀ n : ℕ, ∀ h : N ≤ n, Function.Injective
          ((K ⋙ (derivedSectionsFunctor R W).shift m).map (homOfLE h).op)) :
    Function.Injective
      (((homologyFunctor (SheafOfModules.{v} R) m).map (i ≫ Pi.π _ N)).val.app (op V)) :=
  injective_homologyFunctor_map_app R _ m fun T hT' ↦
    let ⟨G, hG, hGT, h⟩ := hV T hT'
    ⟨G, hG, hGT, fun W f hf ↦
      injective_map_projection_of_isZero_towerLimOne R W K i p hT m N (h f hf).1 (h f hf).2⟩

end CategoryTheory.Sheaf
