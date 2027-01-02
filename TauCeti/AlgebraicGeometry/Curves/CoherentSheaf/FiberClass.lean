/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Curves.CoherentSheaf.Degree
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.DimensionOne
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.Semicontinuity
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat.FiberRank

/-!
# The class of a coherent sheaf on the fibres of a family of curves

Let `f : X ⟶ S` be a proper flat morphism to a locally Noetherian scheme whose fibres are integral
of dimension at most one, and let `M` be a finitely presented `𝒪_X`-module which is flat over `S`.
The restrictions of `M` to the fibres of `f` have a rank and a degree, where the fibre over `s` is a
scheme over the residue field of `s`. Both are locally constant in `s`
(`AlgebraicGeometry.Scheme.Hom.isLocallyConstant_curveSheafClass_fiber`).

For the rank this is `AlgebraicGeometry.Scheme.Hom.isLocallyConstant_genericRank_fiber`. The degree
is `χ(M_s) - rk(M_s) χ(𝒪_s)`, and Euler characteristics are locally constant in flat proper
families.

## References

* [The Stacks Project, Lemma 0B9T](https://stacks.math.columbia.edu/tag/0B9T).
-/

public section

open CategoryTheory TauCeti TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}}

/-- **The class is locally constant in flat families.** Let `f : X ⟶ S` be proper and flat with
integral fibres of dimension at most one over a locally Noetherian scheme `S`, and let `M` be a
finitely presented `𝒪_X`-module which is flat over `S`. Then the class `(rank, degree)` of the
restriction of `M` to the fibre over `s` is locally constant in `s`. -/
theorem isLocallyConstant_curveSheafClass_fiber (f : X ⟶ S) [IsLocallyNoetherian S] [IsProper f]
    [Flat f] [RelativeDimensionLE 1 f] [∀ s, IsIntegral (f.fiber s)] (M : X.Modules)
    [M.IsFinitePresentation] (hM : M.IsFlatOver f) :
    IsLocallyConstant fun s ↦
      letI := f.fiberOverSpecResidueField s
      ((Modules.pullback (f.fiberι s)).obj M).curveSheafClass (S.residueField s) := by
  have hrank := f.isLocallyConstant_genericRank_fiber M hM
  have hχ (N : X.Modules) [N.IsFinitePresentation] (hN : N.IsFlatOver f) :=
    f.isLocallyConstant_eulerCharBelow_fiber N (fun x ↦ Modules.isFlatOver_iff.1 hN x) 2 fun s ↦
      f.subsingleton_cohomology_fiber_of_two_le_of_relativeDimensionLE_one s _
  have h1 := hχ (InvertibleSheaf.trivial X).obj (.of_flat f)
  have key := hrank.prodMk ((hχ M hM).prodMk h1)
  convert key.comp (fun p : ℕ × ℤ × ℤ ↦ (⟨p.1, p.2.1 - p.1 * p.2.2⟩ : CurveSheafClass)) using 1
  funext s
  let := f.fiberOverSpecResidueField s
  refine CurveSheafClass.ext (Modules.rank_curveSheafClass _ _) ?_
  simp only [Modules.degree_curveSheafClass, Modules.eulerDegree_def, Function.comp_apply]
  rw [Modules.eulerCharBelow_congr _ (InvertibleSheaf.pullbackTrivialObjIso (f.fiberι s)) 2]

end AlgebraicGeometry.Scheme.Hom
