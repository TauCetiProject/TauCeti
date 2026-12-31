/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFree
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.OfDim
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank

/-!
# Relative differentials on a smooth open subscheme

Let `f : U ⟶ X` be an open immersion over `Spec R` with `U` smooth over `Spec R`; the scheme `X`
need not be smooth. The cotangent map `f^* Ω_{X/R} ⟶ Ω_{U/R}` is an isomorphism, so `f^* Ω_{X/R}`
is finite locally free, of the same rank as `Ω_{U/R}` at every point. In particular, the
restriction of `Ω_{X/R}` to the smooth locus of dimension `d` has rank `d`.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

variable (R : Type u) [CommRing R] {U X : Scheme.{u}} [U.Over (Spec (.of R))]
  [X.Over (Spec (.of R))] (f : U ⟶ X) [IsOpenImmersion f] [f.IsOver (Spec (.of R))]
  [Smooth (U ↘ Spec (.of R))]

/-- The pullback of `Ω_{X/R}` to an open subscheme smooth over `Spec R` is finite locally free. -/
theorem isFiniteLocallyFree_pullback_relativeDifferentials :
    Scheme.Modules.isFiniteLocallyFree U
      ((Scheme.Modules.pullback f).obj (X.relativeDifferentials R)) :=
  (Scheme.Modules.isFiniteLocallyFree U).prop_of_iso (asIso (cotangentMap R f)).symm
    (isFiniteLocallyFree_relativeDifferentials R U)

/-- The rank of the pullback of `Ω_{X/R}` to an open subscheme `U` smooth over `Spec R` is the rank
of `Ω_{U/R}`. -/
@[simp]
theorem FiniteLocallyFreeSheaf.rank_mk_pullback_relativeDifferentials
    (h : Scheme.Modules.isFiniteLocallyFree U
      ((Scheme.Modules.pullback f).obj (X.relativeDifferentials R))) (u : U) :
    FiniteLocallyFreeSheaf.rank ⟨_, h⟩ u =
      (FiniteLocallyFreeSheaf.relativeDifferentials R U).rank u := by
  rw [FiniteLocallyFreeSheaf.rank_eq_of_iso (E := ⟨_, h⟩)
    (F := FiniteLocallyFreeSheaf.relativeDifferentials R U)
    (asIso (cotangentMap R f) ≪≫
      eqToIso (FiniteLocallyFreeSheaf.relativeDifferentials_obj R U).symm)]

/-- The restriction of `Ω_{X/R}` to the smooth locus of dimension `d` has rank `d`. -/
theorem rank_mk_pullback_relativeDifferentials_smoothLocusOfDim (X : Scheme.{u})
    [X.Over (Spec (.of R))] [LocallyOfFinitePresentation (X ↘ Spec (.of R))] (d : ℕ)
    (h : Scheme.Modules.isFiniteLocallyFree (smoothLocusOfDim R X d)
      ((Scheme.Modules.pullback (smoothLocusOfDim R X d).ι).obj (X.relativeDifferentials R)))
    (x : (smoothLocusOfDim R X d).toScheme) : FiniteLocallyFreeSheaf.rank ⟨_, h⟩ x = d := by
  rw [FiniteLocallyFreeSheaf.rank_mk_pullback_relativeDifferentials]
  exact rank_relativeDifferentials_smoothLocusOfDim R X d x

end TauCeti.AlgebraicGeometry
