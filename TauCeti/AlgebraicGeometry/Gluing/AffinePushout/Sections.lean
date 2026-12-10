/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.RingTheory.LocalRing.Pullback

import TauCeti.Algebra.Category.Ring.Pullback
import TauCeti.AlgebraicGeometry.Gluing.AffinePushout.Basic
import TauCeti.AlgebraicGeometry.Limits.GeometricPushout
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.RingTheory.Localization.Pullback

/-!
# Sections of the affine Ferrand square

The two public results describe the actual section maps induced by the projections from a
ring fiber product and the maps to their common target:

* `RingHom.isPullback_SpecMap_pullback_sections_basicOpen` gives the pullback square on each
  principal open, using `Scheme.Hom.appLE` for its four section maps.
* `RingHom.isPullback_SpecMap_pullback_sections` gives the pullback square on every open and
  its inverse images. Its right overlap map uses `Scheme.Hom.appLE` to identify the two
  equal inverse-image opens over the common ring.

Both statements apply to arbitrary ring maps. The principal-open result describes sections
on the standard affine basis. The arbitrary-open result identifies sections over any open
with pairs of sections whose restrictions agree on its inverse image in `Spec C`.

See [Ferrand, *Conducteur, descente et pincement*][ferrand], Theorem 5.1, and the
localization argument in the Stacks Project, [Lemma 15.5.3][stacks-01Z8].

[ferrand]: https://www.numdam.org/articles/10.24033/bsmf.2455/
[stacks-01Z8]: https://stacks.math.columbia.edu/tag/01Z8
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace RingHom

variable {B C D : Type u} [CommRing B] [CommRing C] [CommRing D]
variable (p : B →+* C) (q : D →+* C)

/-- On a principal open of the spectrum of a ring fiber product, the actual section-ring
maps form a pullback square. -/
theorem isPullback_SpecMap_pullback_sections_basicOpen (r : p.pullback q) :
    IsPullback
      ((Spec.map (CommRingCat.ofHom (p.pullbackFst q))).appLE
        (PrimeSpectrum.basicOpen r) (PrimeSpectrum.basicOpen (p.pullbackFst q r))
        (by rw [SpecMap_preimage_basicOpen]; exact le_rfl))
      ((Spec.map (CommRingCat.ofHom (p.pullbackSnd q))).appLE
        (PrimeSpectrum.basicOpen r) (PrimeSpectrum.basicOpen (p.pullbackSnd q r))
        (by rw [SpecMap_preimage_basicOpen]; exact le_rfl))
      ((Spec.map (CommRingCat.ofHom p)).appLE
        (PrimeSpectrum.basicOpen (p.pullbackFst q r))
        (PrimeSpectrum.basicOpen (p (p.pullbackFst q r)))
        (by rw [SpecMap_preimage_basicOpen]; exact le_rfl))
      ((Spec.map (CommRingCat.ofHom q)).appLE
        (PrimeSpectrum.basicOpen (p.pullbackSnd q r))
        (PrimeSpectrum.basicOpen (p (p.pullbackFst q r))) (by
          rw [SpecMap_preimage_basicOpen]
          exact le_of_eq (congrArg PrimeSpectrum.basicOpen r.property))) := by
  -- Present the section rings as structure-sheaf objects so their canonical instances match.
  refine (isPullback_pullback p q).localizationAway
    (A' := (Spec.structureSheaf (p.pullback q)).obj.obj (Opposite.op (PrimeSpectrum.basicOpen r)))
    (B' := (Spec.structureSheaf B).obj.obj
      (Opposite.op (PrimeSpectrum.basicOpen (p.pullbackFst q r))))
    (C' := (Spec.structureSheaf D).obj.obj
      (Opposite.op (PrimeSpectrum.basicOpen (p.pullbackSnd q r))))
    (D' := (Spec.structureSheaf C).obj.obj
      (Opposite.op (PrimeSpectrum.basicOpen (p (p.pullbackFst q r)))))
    r ?_ ?_ ?_ ?_
  · exact Spec.map_appLE_basicOpen_algebraMap _ _ _ rfl _
  · exact Spec.map_appLE_basicOpen_algebraMap _ _ _ rfl _
  · exact Spec.map_appLE_basicOpen_algebraMap _ _ _ rfl _
  · exact Spec.map_appLE_basicOpen_algebraMap (CommRingCat.ofHom q) _ _ r.property.symm _

private theorem isPullback_sections_basicOpen_preimage (x : p.pullback q) :
    let V : (Spec (CommRingCat.of (p.pullback q))).Opens := PrimeSpectrum.basicOpen x
    let f := Spec.map (CommRingCat.ofHom (p.pullbackFst q))
    let g := Spec.map (CommRingCat.ofHom (p.pullbackSnd q))
    let i := Spec.map (CommRingCat.ofHom p)
    let j := Spec.map (CommRingCat.ofHom q)
    IsPullback (f.app V) (g.app V) (i.app (f ⁻¹ᵁ V))
      (j.appLE (g ⁻¹ᵁ V) (i ⁻¹ᵁ (f ⁻¹ᵁ V))
        ((p.commSq_SpecMap_pullback q).preimage_preimage_eq V).le) := by
  intro V f g i j
  -- Quantify the inclusions so rewriting opens transports every dependent section map.
  let P (U : (Spec (CommRingCat.of B)).Opens) (W : (Spec (CommRingCat.of D)).Opens)
      (T : (Spec (CommRingCat.of C)).Opens) :=
    ∀ (hf : U ≤ f ⁻¹ᵁ V) (hg : W ≤ g ⁻¹ᵁ V) (hi : T ≤ i ⁻¹ᵁ U) (hj : T ≤ j ⁻¹ᵁ W),
      IsPullback (f.appLE V U hf) (g.appLE V W hg) (i.appLE U T hi) (j.appLE W T hj)
  have hB : f ⁻¹ᵁ V = PrimeSpectrum.basicOpen (p.pullbackFst q x) :=
    SpecMap_preimage_basicOpen _ _
  have hD : g ⁻¹ᵁ V = PrimeSpectrum.basicOpen (p.pullbackSnd q x) :=
    SpecMap_preimage_basicOpen _ _
  have hC : i ⁻¹ᵁ (f ⁻¹ᵁ V) = PrimeSpectrum.basicOpen (p (p.pullbackFst q x)) :=
    (congrArg (fun W ↦ i ⁻¹ᵁ W) hB).trans (SpecMap_preimage_basicOpen _ _)
  have h : P (f ⁻¹ᵁ V) (g ⁻¹ᵁ V) (i ⁻¹ᵁ (f ⁻¹ᵁ V)) := by
    rw [hC, hB, hD]
    intro _ _ _ _
    exact p.isPullback_SpecMap_pullback_sections_basicOpen q x
  rw [Scheme.Hom.app_eq_appLE f, Scheme.Hom.app_eq_appLE g, Scheme.Hom.app_eq_appLE i]
  exact h le_rfl le_rfl le_rfl ((p.commSq_SpecMap_pullback q).preimage_preimage_eq V).le

/-- For every open `U` of `Spec (B ×_C D)`, the section square on `U` and its inverse
images in `Spec B`, `Spec D`, and `Spec C` is a pullback. No surjectivity assumption is needed. -/
theorem isPullback_SpecMap_pullback_sections
    (U : (Spec (CommRingCat.of (p.pullback q))).Opens) :
    IsPullback
      ((Spec.map (CommRingCat.ofHom (p.pullbackFst q))).app U)
      ((Spec.map (CommRingCat.ofHom (p.pullbackSnd q))).app U)
      ((Spec.map (CommRingCat.ofHom p)).app
        (Spec.map (CommRingCat.ofHom (p.pullbackFst q)) ⁻¹ᵁ U))
      ((Spec.map (CommRingCat.ofHom q)).appLE
        (Spec.map (CommRingCat.ofHom (p.pullbackSnd q)) ⁻¹ᵁ U)
        (Spec.map (CommRingCat.ofHom p) ⁻¹ᵁ
          (Spec.map (CommRingCat.ofHom (p.pullbackFst q)) ⁻¹ᵁ U))
        (by exact ((p.commSq_SpecMap_pullback q).preimage_preimage_eq U).le)) :=
  (p.commSq_SpecMap_pullback q).isPullback_app_of_isBasis PrimeSpectrum.isBasis_basic_opens
    (p.isPullback_sections_basicOpen_preimage q) U

end RingHom
