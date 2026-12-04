/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Cohomology
public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Pullback

/-!
# The surface intersection pairing under pullback along a point blowup

The surface intersection number `L · M = χ(𝒪) − χ(L⁻¹) − χ(M⁻¹) + χ(L⁻¹ ⊗ M⁻¹)` is built from
the truncated Euler characteristics `χ = Σ_{i<3} (−1)ⁱ dim_k Hⁱ` of line bundles, that is
`Scheme.Modules.eulerCharBelow k _ _ 3`. These are defined on arbitrary schemes over a field; they
agree with the ordinary Euler characteristics only when the cohomology groups are
finite-dimensional and vanish in degrees `≥ 3`, for instance on a proper scheme of dimension at most
two. A morphism `f : X ⟶ Y` over a field with `𝒪_Y ≅ f_* 𝒪_X` and vanishing positive higher direct
images of `𝒪_X` preserves these truncated Euler characteristics, so pulling back along `f`
preserves the intersection pairing: `f^*L · f^*M = L · M`. No finiteness hypothesis is needed.

The blowup `π : X' ⟶ X` of a locally Noetherian scheme at a closed point whose local ring is
regular of dimension two is such a morphism. Hence the pullback `π^*` along the blowup of a
regular surface at a closed point is an isometry from the Picard group of the surface into that of
its blowup. This is the pullback half of the description of the intersection form of a blowup,
`Pic X' = π^* Pic X ⊕ ℤ E` with `E² = −1` and `E` orthogonal to `π^* Pic X`.

## Main results

* `TauCeti.AlgebraicGeometry.Chow.classIntersectionNumber_pullback_of_isIso_app`: pullback along a
  morphism with trivial direct images of the structure sheaf preserves the intersection pairing.
* `TauCeti.AlgebraicGeometry.Chow.classIntersectionNumber_pullback_blowupToBase`: pullback along
  the blowup of a regular closed point of local dimension two preserves the intersection pairing.

## References

* R. Hartshorne, *Algebraic Geometry*, V, Proposition 3.2 (`π^*C · π^*D = C · D` for the blowup of
  a nonsingular surface at a point).
* The Stacks Project, [Tag 0AGS](https://stacks.math.columbia.edu/tag/0AGS), the structure sheaf
  of the blowup of a two-dimensional regular local ring.
* Adapted from [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0),
  `QPainleve/AlgebraicGeometry/Blowup/Intersection.lean`.
-/

public section

open CategoryTheory Limits MonoidalCategory TopologicalSpace AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.Chow

universe u

variable {k : Type u} [Field k]

/-- **Pullback along a morphism with trivial direct images preserves the intersection pairing.**
Let `f : X ⟶ Y` be a morphism over a field which induces isomorphisms on functions over every open
of `Y` and has no positive higher direct images of the structure sheaf. Then
`f^*a · f^*b = a · b` for all line-bundle classes `a`, `b` on `Y`. -/
theorem classIntersectionNumber_pullback_of_isIso_app {X Y : Scheme.{u}} [X.Over (Spec (.of k))]
    [Y.Over (Spec (.of k))] (f : X ⟶ Y) [f.IsOver (Spec (.of k))] (hf : ∀ U, IsIso (f.app U))
    (hR : ∀ q, IsZero ((f.higherDirectImage (q + 1)).obj (𝟙_ X.Modules)))
    (a b : LineBundleClass Y) :
    classIntersectionNumber k X (LineBundleClass.pullback f a) (LineBundleClass.pullback f b) =
      classIntersectionNumber k Y a b := by
  rw [classIntersectionNumber_eq, classIntersectionNumber_eq,
    ← LineBundleClass.pullback_one f, ← LineBundleClass.pullback_inv,
    ← LineBundleClass.pullback_inv, ← LineBundleClass.pullback_mul]
  simp only [LineBundleClass.eulerCharBelow_pullback_of_isIso_app k f hf hR]

/-- **The pullback along a point blowup is an isometry.** Let `p` be a closed point of a locally
Noetherian scheme `X` over a field `k` whose local ring is regular of dimension two, and let
`π : X' ⟶ X` be the blowup of `X` at `p` with its reduced structure, viewed over `k` through `X`.
Then `π^*a · π^*b = a · b` for all line-bundle classes `a`, `b` on `X`. -/
theorem classIntersectionNumber_pullback_blowupToBase {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsLocallyNoetherian X] {p : X} (hp : IsClosed ({p} : Set X))
    [IsRegularLocalRing (X.presheaf.stalk p)] (hdim : ringKrullDim (X.presheaf.stalk p) = 2)
    [(Scheme.IdealSheafData.vanishingIdeal ⟨closure {p}, isClosed_closure⟩).blowup.Over
      (Spec (.of k))]
    [(Scheme.IdealSheafData.vanishingIdeal ⟨closure {p}, isClosed_closure⟩).blowupToBase.IsOver
      (Spec (.of k))]
    (a b : LineBundleClass X) :
    classIntersectionNumber k
        (Scheme.IdealSheafData.vanishingIdeal ⟨closure {p}, isClosed_closure⟩).blowup
        (LineBundleClass.pullback
          (Scheme.IdealSheafData.vanishingIdeal ⟨closure {p}, isClosed_closure⟩).blowupToBase a)
        (LineBundleClass.pullback
          (Scheme.IdealSheafData.vanishingIdeal ⟨closure {p}, isClosed_closure⟩).blowupToBase b) =
      classIntersectionNumber k X a b :=
  classIntersectionNumber_pullback_of_isIso_app _
    (Scheme.IdealSheafData.isIso_app_blowupToBase_vanishingIdeal_closure_singleton hp hdim)
    (Scheme.IdealSheafData.isZero_higherDirectImage_blowupToBase_vanishingIdeal_closure_singleton
      hp hdim) a b

end TauCeti.AlgebraicGeometry.Chow
