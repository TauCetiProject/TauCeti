/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Fiber.BaseChange
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import Mathlib.Topology.Semicontinuity.Defs
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.Loci
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.Semicontinuity
import TauCeti.AlgebraicGeometry.Modules.BaseStalk
import TauCeti.AlgebraicGeometry.VectorBundle.Limit.Noetherian
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk

/-!
# Fibre cohomology of vector bundles in proper flat families

Let `f : X ⟶ S` be proper, flat and locally of finite presentation, and let `E` be a finite locally
free sheaf on `X`. This file proves that the dimension of `Hⁿ(X_s, E_s)` over the residue field of
`s` is an upper semicontinuous function of `s`, and in particular that the points `s` with
`Hⁿ(X_s, E_s) = 0` form an open subset of `S`. No Noetherian hypothesis is made on `S`.

Semicontinuity over a Noetherian affine base is
`AlgebraicGeometry.Scheme.Hom.upperSemicontinuous_fiberCohomologyFinrank`. The general case is
reduced to it by Noetherian approximation: over an affine base, `f` and `E` are pulled back together
from a proper flat morphism and a finite locally free sheaf over an affine Noetherian scheme
(`AlgebraicGeometry.Scheme.Hom.exists_isPullback_over_noetherian_of_finiteLocallyFreeSheaf`), and
the dimension of the cohomology of a fibre does not change under extension of the residue field.

## Main results

* `AlgebraicGeometry.Scheme.Hom.upperSemicontinuous_fiberCohomologyFinrank_of_finiteLocallyFreeSheaf`:
  semicontinuity over an arbitrary base.
* `AlgebraicGeometry.Scheme.Hom.isOpen_setOf_subsingleton_cohomology_fiber_of_finiteLocallyFreeSheaf`:
  the vanishing of the cohomology of the fibres in a given degree is an open condition.

## References

* [Stacks Project, Lemma 0BDN](https://stacks.math.columbia.edu/tag/0BDN)
-/

public section

open CategoryTheory Limits Topology
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
  (E : FiniteLocallyFreeSheaf X)

/-- **Semicontinuity.** The dimension of the `n`-th cohomology of the restriction of a finite
locally free sheaf to the fibres of a proper flat morphism locally of finite presentation is an
upper semicontinuous function on the base, which can be any scheme. -/
theorem upperSemicontinuous_fiberCohomologyFinrank_of_finiteLocallyFreeSheaf (n : ℕ) :
    UpperSemicontinuous (Scheme.Modules.fiberCohomologyFinrank E.obj f n) := by
  refine (upperSemicontinuous_fiberCohomologyFinrank_iff_openCover f E.obj S.affineCover
    n).mpr fun i ↦ ?_
  have : IsAffine (S.affineCover.X i) := inferInstanceAs (IsAffine (Spec _))
  obtain ⟨S₀, _, _, X₀, f₀, _, _, E₀, a, b, H, ⟨φ⟩⟩ :=
    (pullback.snd f (S.affineCover.f i)).exists_isPullback_over_noetherian_of_finiteLocallyFreeSheaf
      ((FiniteLocallyFreeSheaf.pullback (pullback.fst f (S.affineCover.f i))).obj E)
  have e : ((FiniteLocallyFreeSheaf.pullback a).obj E₀).obj ≅
      ((FiniteLocallyFreeSheaf.pullback (pullback.fst f (S.affineCover.f i))).obj E).obj :=
    (ObjectProperty.ι _).mapIso φ
  simp only [FiniteLocallyFreeSheaf.pullback_obj_obj] at e
  rw [← Scheme.Modules.fiberCohomologyFinrank_congr e]
  exact H.upperSemicontinuous_fiberCohomologyFinrank_baseChange E₀.obj n
    (f₀.upperSemicontinuous_fiberCohomologyFinrank E₀.obj
      (fun x ↦ Scheme.Modules.flat_stalk_over_target f₀ E₀.obj x) n)

/-- For a finite locally free sheaf `E` on the source of a proper flat morphism locally of finite
presentation, the points `s` of the base with `Hⁿ(X_s, E_s) = 0` form an open subset. -/
theorem isOpen_setOf_subsingleton_cohomology_fiber_of_finiteLocallyFreeSheaf (n : ℕ) :
    IsOpen {s : S | Subsingleton
      (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj E.obj) n)} := by
  simp only [← f.fiberCohomologyFinrank_eq_zero_iff, ← Nat.lt_one_iff]
  exact (f.upperSemicontinuous_fiberCohomologyFinrank_of_finiteLocallyFreeSheaf E n).isOpen_preimage
    1

end AlgebraicGeometry.Scheme.Hom
