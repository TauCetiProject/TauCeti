/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.OfDim

import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.BaseChange
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Dense
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.SourceDescent
import TauCeti.AlgebraicGeometry.Noetherian

/-!
# The smooth locus of dimension `d` under étale morphisms and base change

Let `X` be a scheme locally of finite presentation over `Spec R`, and `X_sm^{(d)}` its smooth locus
of dimension `d` (`TauCeti.AlgebraicGeometry.smoothLocusOfDim`).

Along an étale morphism `f : X' ⟶ X` over `Spec R`, the inverse image of `X_sm^{(d)}` is
`X'_sm^{(d)}`: one inclusion holds because étale morphisms are smooth of relative dimension `0`, the
other because smoothness descends along the étale surjection onto the open image.

Along the projection `g : X' ⟶ X` of a base change `X' = X ×_{Spec R} Spec S`, the inverse image of
`X_sm^{(d)}` lies in `X'_sm^{(d)}`, and equals it if `S` is flat over `R`. For flat `S` and
Noetherian `R`, density of `X_sm^{(d)}` in `X` therefore gives density of `X'_sm^{(d)}` in `X'`. In
particular, for an extension `k'/k` of fields, if `X` is reduced and pure of dimension `d` with
dense smooth locus, then so is `X_{k'}`. Density of the smooth locus is needed for the reducedness:
for an inseparable extension `K/k` of degree `p` the base change of `Spec K` to `K` is not reduced.

## Main results

* `TauCeti.AlgebraicGeometry.preimage_smoothLocusOfDim_eq_of_etale`: compatibility with étale
  morphisms.
* `TauCeti.AlgebraicGeometry.preimage_smoothLocusOfDim_le_of_isPullback` and
  `TauCeti.AlgebraicGeometry.preimage_smoothLocusOfDim_eq_of_isPullback`: base change, and flat base
  change.
* `TauCeti.AlgebraicGeometry.dense_smoothLocusOfDim_of_isPullback`: density passes to flat base
  changes.
* `TauCeti.AlgebraicGeometry.isReduced_of_isPullback_of_dense_smoothLocusOfDim`: a reduced scheme
  over a field with dense smooth locus of dimension `d` stays reduced under extension of the field.
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace TauCeti.AlgebraicGeometry

universe u

section Etale

variable (R : Type u) [CommRing R] {X' X : Scheme.{u}} [X'.Over (Spec (.of R))]
  [X.Over (Spec (.of R))] [LocallyOfFinitePresentation (X' ↘ Spec (.of R))]
  [LocallyOfFinitePresentation (X ↘ Spec (.of R))]

/-- **Compatibility of the smooth locus of dimension `d` with étale morphisms.** For an étale
morphism `f : X' ⟶ X` over `Spec R`, the smooth locus of dimension `d` of `X'` is the inverse image
of that of `X`. -/
theorem preimage_smoothLocusOfDim_eq_of_etale (f : X' ⟶ X) [Etale f] [f.IsOver (Spec (.of R))]
    (d : ℕ) : f ⁻¹ᵁ smoothLocusOfDim R X d = smoothLocusOfDim R X' d := by
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rw [← smoothOfRelativeDimension_iff_le_smoothLocusOfDim]
    have h : f ∣_ smoothLocusOfDim R X d ≫ (smoothLocusOfDim R X d).toScheme ↘ Spec (.of R) =
        (f ⁻¹ᵁ smoothLocusOfDim R X d).toScheme ↘ Spec (.of R) := by
      rw [← Scheme.Opens.ι_comp_over, ← Scheme.Opens.ι_comp_over, morphismRestrict_ι_assoc,
        HomIsOver.comp_over]
    rw [← h]
    simpa using (inferInstance : SmoothOfRelativeDimension (0 + d)
      (f ∣_ smoothLocusOfDim R X d ≫ (smoothLocusOfDim R X d).toScheme ↘ Spec (.of R)))
  · -- The image `W` of `X'_sm^{(d)}` is open, and `X'_sm^{(d)} ⟶ W` is an étale surjection.
    let V' := smoothLocusOfDim R X' d
    let W : X.Opens := ⟨f '' V', f.isOpenMap _ V'.isOpen⟩
    have hW : V' ≤ f ⁻¹ᵁ W := fun y hy ↦ ⟨y, hy, rfl⟩
    let u : V'.toScheme ⟶ W := f.resLE W V' hW
    have hu : u ≫ W.ι = V'.ι ≫ f := f.resLE_comp_ι hW
    have : Etale (u ≫ W.ι) := hu ▸ inferInstance
    have : Etale u := .of_comp u W.ι
    have : Surjective u := ⟨by
      rintro ⟨_, y, hy, rfl⟩
      refine ⟨⟨y, hy⟩, Subtype.ext ?_⟩
      exact congr($hu ⟨y, hy⟩)⟩
    have h : u ≫ W.toScheme ↘ Spec (.of R) = V'.toScheme ↘ Spec (.of R) := by
      rw [← Scheme.Opens.ι_comp_over, ← Scheme.Opens.ι_comp_over, reassoc_of% hu,
        HomIsOver.comp_over]
    have : SmoothOfRelativeDimension d (u ≫ W.toScheme ↘ Spec (.of R)) := h ▸ inferInstance
    exact smoothOfRelativeDimension_iff_le_smoothLocusOfDim.mp
      (SmoothOfRelativeDimension.of_comp_locallyQuasiFinite_flat_surjective u _) ⟨x, hx, rfl⟩

end Etale

section BaseChange

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {X' X : Scheme.{u}}
  [X.Over (Spec (.of R))] [X'.Over (Spec (.of S))]
  [LocallyOfFinitePresentation (X ↘ Spec (.of R))]
  [LocallyOfFinitePresentation (X' ↘ Spec (.of S))] {g : X' ⟶ X}
  (H : IsPullback g (X' ↘ Spec (.of S)) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R S)))) (d : ℕ)

include H

/-- **The smooth locus of dimension `d` under base change.** For `X' = X ×_{Spec R} Spec S`, the
inverse image in `X'` of the smooth locus of dimension `d` of `X` over `Spec R` lies in the smooth
locus of dimension `d` of `X'` over `Spec S`. -/
theorem preimage_smoothLocusOfDim_le_of_isPullback :
    g ⁻¹ᵁ smoothLocusOfDim R X d ≤ smoothLocusOfDim S X' d := by
  rw [← smoothOfRelativeDimension_iff_le_smoothLocusOfDim, ← Scheme.Opens.ι_comp_over]
  have := smoothOfRelativeDimension_isStableUnderBaseChange d
  refine MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension d)
    ((isPullback_morphismRestrict g (smoothLocusOfDim R X d)).paste_vert H) ?_
  rw [Scheme.Opens.ι_comp_over]
  infer_instance

variable [Module.Flat R S]

/-- **The smooth locus of dimension `d` under flat base change.** For `X' = X ×_{Spec R} Spec S`
with `S` flat over `R`, the smooth locus of dimension `d` of `X'` over `Spec S` is the inverse image
of that of `X` over `Spec R`. -/
theorem preimage_smoothLocusOfDim_eq_of_isPullback :
    g ⁻¹ᵁ smoothLocusOfDim R X d = smoothLocusOfDim S X' d := by
  refine le_antisymm (preimage_smoothLocusOfDim_le_of_isPullback H d) fun x hx ↦ ?_
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr ‹_›)
  -- The image of `x` is a smooth point of `X`, of some dimension `e`, and then `e = d`.
  have hgx : g x ∈ (X ↘ Spec (.of R)).smoothLocus := by
    rw [← Scheme.Hom.mem_preimage, Scheme.Hom.preimage_smoothLocus_eq_of_isPullback_of_flat H]
    exact smoothLocusOfDim_le_smoothLocus S X' d hx
  rw [← iSup_smoothLocusOfDim_eq_smoothLocus, Opens.mem_iSup] at hgx
  obtain ⟨e, he⟩ := hgx
  obtain rfl : d = e := by
    by_contra hde
    exact (disjoint_smoothLocusOfDim S X' hde).le_bot
      ⟨hx, preimage_smoothLocusOfDim_le_of_isPullback H e he⟩
  exact he

/-- **Density of the smooth locus of dimension `d` passes to flat base changes** of a Noetherian
ring. -/
theorem dense_smoothLocusOfDim_of_isPullback [IsNoetherianRing R] {d}
    (hX : Dense (smoothLocusOfDim R X d : Set X)) : Dense (smoothLocusOfDim S X' d : Set X') := by
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of R))
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr ‹_›)
  have : Flat g := MorphismProperty.of_isPullback H.flip this
  rw [← preimage_smoothLocusOfDim_eq_of_isPullback H d]
  exact g.dense_preimage_of_flat hX

end BaseChange

/-- **Reducedness under extension of the ground field.** A reduced scheme `X` locally of finite type
over a field `k`, with dense smooth locus of dimension `d`, stays reduced after base change to any
extension of `k`. -/
theorem isReduced_of_isPullback_of_dense_smoothLocusOfDim {k K : Type u} [Field k] [Field K]
    [Algebra k K] {X' X : Scheme.{u}} [X.Over (Spec (.of k))] [X'.Over (Spec (.of K))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] {g : X' ⟶ X}
    (H : IsPullback g (X' ↘ Spec (.of K)) (X ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k K)))) [IsReduced X] {d : ℕ}
    (hX : Dense (smoothLocusOfDim k X d : Set X)) : IsReduced X' :=
  have := (X ↘ Spec (.of k)).geometricallyReduced_of_dense_smoothLocus
    (hX.mono (smoothLocusOfDim_le_smoothLocus k X d))
  GeometricallyReduced.geometrically_isReduced (f := X ↘ Spec (.of k)) _ _ _ H

end TauCeti.AlgebraicGeometry
