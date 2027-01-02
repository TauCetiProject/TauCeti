/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Stalk
import TauCeti.RingTheory.Kaehler.LocalRing

/-!
# Generation of the differentials at a point

Let `X` be a scheme over a ring `R` and `y` a point of `X` such that `Ω[𝒪_{X,y}⁄R]` is finitely
generated and `κ(y)` is formally unramified over `R`, that is, `Ω[κ(y)⁄R] = 0`. If a function `f`
generates the maximal ideal at `y`, then `df` generates the stalk of `Ω_{X/R}` at `y`: every
differential on a neighbourhood of `y` is of the form `b df` on a smaller one, which depends on the
differential.

This applies to a scheme locally of finite type over a field `K`, at the points `y` with `κ(y)`
separable over `K`.

## Main results

* `exists_map_eq_smul_d`: if `f` generates the maximal ideal at `y`, every differential on a
  neighbourhood of `y` becomes a multiple of `df` after shrinking the neighbourhood.

## References

* The Stacks Project, [Tag 00RU](https://stacks.math.columbia.edu/tag/00RU), for the conormal
  sequence of `𝒪_{X,y} → κ(y)`, on which the statement for the local ring at `y` rests.
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace IsLocalRing Opposite

namespace TauCeti.AlgebraicGeometry

universe u

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

/-- **A local coordinate generates the differentials at a point.** Let `X` be a scheme over a
commutative ring `R` and `y` a point such that `Ω[𝒪_{X,y}⁄R]` is finitely generated and `κ(y)` is
formally unramified over `R`; for instance `X` is locally of finite type over a field and `κ(y)` is
separable over it. If a function `f` on a neighbourhood `N` of `y` generates the maximal ideal at
`y`, then every differential `η` on a neighbourhood `W` of `y` is of the form `b df` on some open
neighbourhood `N' ⊆ N ∩ W` of `y`, which depends on `η`. -/
theorem exists_map_eq_smul_d {N W : X.Opens} {y : X} (hy : y ∈ N) (hyW : y ∈ W)
    [Module.Finite (X.presheaf.stalk y) Ω[X.presheaf.stalk y⁄R]]
    [Algebra.FormallyUnramified R (X.residueField y)] {f : Γ(X, N)}
    (hf : Ideal.span {X.presheaf.germ N y hy f} = maximalIdeal (X.presheaf.stalk y))
    (η : Γ(X.relativeDifferentials R, W)) :
    ∃ (N' : X.Opens) (hN : N' ≤ N) (hW : N' ≤ W) (_ : y ∈ N') (b : Γ(X, N')),
      (X.relativeDifferentials R).presheaf.map (homOfLE hW).op η =
        b • (X.universalDerivation R).d (X.presheaf.map (homOfLE hN).op f) := by
  -- `X.residueField y` is by definition the residue field of the stalk.
  have : Subsingleton Ω[ResidueField (X.presheaf.stalk y)⁄R] :=
    inferInstanceAs (Subsingleton Ω[X.residueField y⁄R])
  have hgen := KaehlerDifferential.span_image_D_eq_top_of_span_eq_maximalIdeal R hf
  rw [Set.image_singleton] at hgen
  obtain ⟨a, ha⟩ := (Submodule.span_singleton_eq_top_iff _ _).mp hgen
    (X.relativeDifferentialsStalkEquiv R y ((X.relativeDifferentials R).presheaf.germ W y hyW η))
  -- The germ of `η` at `y` is `a` times the germ of `d f`.
  have hg : a • (X.relativeDifferentials R).presheaf.germ N y hy ((X.universalDerivation R).d f) =
      (X.relativeDifferentials R).presheaf.germ W y hyW η := by
    apply (X.relativeDifferentialsStalkEquiv R y).injective
    rw [map_smul, X.relativeDifferentialsStalkEquiv_germ_d R, ha]
  obtain ⟨N', hN, hW, hy', b, hb⟩ :=
    (X.relativeDifferentials R).exists_smul_map_eq_map_of_smul_germ_eq hy hyW hg
  exact ⟨N', hN, hW, hy', b,
    hb.symm.trans (congrArg _ ((X.universalDerivation R).d_map (homOfLE hN).op f).symm)⟩

end TauCeti.AlgebraicGeometry
