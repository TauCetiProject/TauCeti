/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
public import TauCeti.RingTheory.Node.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.SourceDescent
import TauCeti.RingTheory.Node.SmoothLocus

/-!
# Node charts and the smooth locus

Let `X` be a scheme locally of finite presentation over a scheme `S`, let `R` be a commutative ring
with an étale morphism `Spec R ⟶ S`, and let `a ∈ R`. Suppose that `U ⟶ X` is a smooth morphism, for
instance an étale neighbourhood, and that `U` is also smooth over the local model
`Spec R[x, y] ⧸ (xy - a)` of a node, compatibly with the morphisms to `S`. The image in `X` of a
point `u` of `U` is then a smooth point of `X` over `S` exactly when one of the two coordinates does
not vanish at the image of `u` in the local model. So a chart which sends `u` to the origin of a
fibre of the local model over `Spec R` shows that the image of `u` in `X` is not a smooth point.

## Main results

* `TauCeti.NodeAlgebra.mem_smoothLocus_iff`: the smooth locus of `Spec R[x, y] ⧸ (xy - a)`.
* `TauCeti.NodeAlgebra.mem_smoothLocus_iff_of_smooth`: the smooth points of a scheme in terms of a
  smooth node chart over an étale extension of the base.

## References

* The Stacks Project, Section 53.20, *Families of nodal curves*,
  [Tag 0C58](https://stacks.math.columbia.edu/tag/0C58).
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.NodeAlgebra

universe u

variable {R : Type u} [CommRing R] (a : R)

/-- A point of the local model `Spec R[x, y] ⧸ (xy - a)` of a node is a smooth point over `R`
exactly when one of the two coordinates does not vanish at it. -/
theorem mem_smoothLocus_iff (x : Spec (.of (NodeAlgebra R a))) :
    x ∈ (Spec.algebraMap R (NodeAlgebra R a)).smoothLocus ↔ ∃ k, coord a k ∉ x.asIdeal := by
  have := PrimeSpectrum.isPrime x
  exact (Scheme.Hom.mem_smoothLocus_specMap_algebraMap_iff R _ x).trans (isSmoothAt_iff a _)

/-- Let `f : X ⟶ S` be locally of finite presentation, let `b : Spec R ⟶ S` be étale, and let
`e : U ⟶ X` and `c : U ⟶ Spec R[x, y] ⧸ (xy - a)` be smooth and compatible with the morphisms to
`S`. The image `e u` of a point `u` of `U` is a smooth point of `f` exactly when one of the two
coordinates does not vanish at `c u`. -/
theorem mem_smoothLocus_iff_of_smooth {X U S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFinitePresentation f] (b : Spec (.of R) ⟶ S) [Etale b] (e : U ⟶ X) [Smooth e]
    (c : U ⟶ Spec (.of (NodeAlgebra R a))) [Smooth c]
    (h : c ≫ Spec.algebraMap R (NodeAlgebra R a) ≫ b = e ≫ f) (u : U) :
    e u ∈ f.smoothLocus ↔ ∃ k, coord a k ∉ (c u).asIdeal := by
  rw [← mem_smoothLocus_iff, ← Scheme.Hom.smoothLocus_comp_of_etale _ b,
    ← Scheme.Hom.mem_preimage, ← Scheme.Hom.mem_preimage,
    Scheme.Hom.preimage_smoothLocus_eq_smoothLocus_comp,
    Scheme.Hom.preimage_smoothLocus_eq_smoothLocus_comp]
  simp only [h]

end TauCeti.NodeAlgebra
