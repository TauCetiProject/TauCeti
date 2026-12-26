/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.HomogeneousCoordinates

/-!
# Nonvanishing loci from homogeneous coordinates at a dense family of points

A section of a line bundle whose homogeneous coordinate vanishes at every point of a family of
points with dense images vanishes everywhere, and two sections whose homogeneous coordinates agree
at every such point have the same nonvanishing locus. Applied to products of pulled back
sections, an identity between products of evaluations along a dense family of points gives an
identity between intersections of preimages of nonvanishing loci.

## Main results

* `AlgebraicGeometry.Scheme.Modules.nonvanishingLocus_eq_bot_of_isHomogeneousCoordinates`: a
  section whose coordinate vanishes at a family of points with dense images vanishes everywhere.
* `AlgebraicGeometry.Scheme.Modules.nonvanishingLocus_eq_of_isHomogeneousCoordinates`: sections
  with equal homogeneous coordinates at a family of points with dense images have the same
  nonvanishing locus.
* `AlgebraicGeometry.Scheme.Modules.preimage_inf_preimage_nonvanishingLocus_eq`: for morphisms
  `a : Y ⟶ X₁` and `b : Y ⟶ X₂` and evaluations `ev₁`, `ev₂` of the sections of line bundles on
  `X₁` and `X₂` at the images of a dense family of points of `Y`, an identity
  `ev₁ x * ev₂ y = ev₁ x' * ev₂ y'` gives
  `a⁻¹ X_x ∩ b⁻¹ X_y = a⁻¹ X_x' ∩ b⁻¹ X_y'`.

## References

* Compare `New.IsSeparatingFamily.pointFn_ext` in `src/Lib/General/Geometry/DenseComplexPoints.lean`
  of https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`
  (Apache 2.0), cited for the extension of identities from a dense family of complex points.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} {V ι : Type*} {T : V → Scheme.{u}} {P : ∀ z, T z ⟶ Y}

/-- **Vanishing coordinates at a dense family of points.** Let `P z` be a family of points of `Y`,
with values in schemes `T z`, whose images together are dense, and let `v z` be homogeneous
coordinates of `P z` for sections `s` of a line bundle `M`. If the coordinate of `s i` vanishes at
every `P z`, then `s i` vanishes everywhere: its nonvanishing locus is open and misses the image of
every `P z`. -/
theorem nonvanishingLocus_eq_bot_of_isHomogeneousCoordinates {M : Y.Modules}
    [SheafOfModules.isInvertible Y M] (hP : Dense (⋃ z, Set.range (P z))) {s : ι → Γ(M, ⊤)}
    {v : ∀ z, ι → Γ(T z, ⊤)} (h : ∀ z, (P z).IsHomogeneousCoordinates M s (v z)) {i : ι}
    (hv : ∀ z, v z i = 0) : M.nonvanishingLocus (s i) = ⊥ := by
  by_contra hne
  obtain ⟨_, hx, hmem⟩ := hP.inter_open_nonempty _ (M.nonvanishingLocus (s i)).isOpen
    ((M.nonvanishingLocus (s i)).ne_bot_iff_nonempty.1 hne)
  obtain ⟨z, y, rfl⟩ := Set.mem_iUnion.1 hmem
  have hz := (h z).preimage_nonvanishingLocus i
  rw [hv z, Scheme.basicOpen_zero] at hz
  exact (congrArg (y ∈ ·) hz).mp hx

/-- **Equal coordinates at a dense family of points give equal nonvanishing loci.** Let `P z` be a
family of points of `Y`, with values in schemes `T z`, whose images together are dense, and let
`v z` be homogeneous coordinates of `P z` for sections `s` of a line bundle `M`. If the coordinates
of `s i` and `s j` agree at every `P z`, then `s i` and `s j` have the same nonvanishing locus:
their difference vanishes on the image of every `P z`, hence everywhere, as its nonvanishing locus
is open. -/
theorem nonvanishingLocus_eq_of_isHomogeneousCoordinates {M : Y.Modules}
    [SheafOfModules.isInvertible Y M] (hP : Dense (⋃ z, Set.range (P z))) {s : ι → Γ(M, ⊤)}
    {v : ∀ z, ι → Γ(T z, ⊤)} (h : ∀ z, (P z).IsHomogeneousCoordinates M s (v z))
    {i j : ι} (hv : ∀ z, v z i = v z j) :
    M.nonvanishingLocus (s i) = M.nonvanishingLocus (s j) := by
  -- the difference `s i - s j` vanishes on the image of every `P z`, hence everywhere
  have h0 (i j : ι) (hv : ∀ z, v z i = v z j) : M.nonvanishingLocus (s i - s j) = ⊥ :=
    nonvanishingLocus_eq_bot_of_isHomogeneousCoordinates hP
      (fun z ↦ (h z).isHomogeneousCoordinates_eval fun _ : Unit ↦ s i - s j) (i := ()) fun z ↦ by
        have hsub := (h z).eval_add (s j) (s i - s j)
        rwa [add_sub_cancel, Scheme.Hom.IsHomogeneousCoordinates.eval_section,
          Scheme.Hom.IsHomogeneousCoordinates.eval_section, hv z, left_eq_add] at hsub
  -- each locus lies in the other, up to the locus of the difference
  have key (i j : ι) (hv : ∀ z, v z i = v z j) :
      M.nonvanishingLocus (s i) ≤ M.nonvanishingLocus (s j) := by
    simpa [h0 i j hv] using M.nonvanishingLocus_add_le (s j) (s i - s j)
  exact (key i j hv).antisymm (key j i fun z ↦ (hv z).symm)

variable {X₁ X₂ : Scheme.{u}} {Q₁ : X₁.Modules} {Q₂ : X₂.Modules}
  [SheafOfModules.isInvertible X₁ Q₁] [SheafOfModules.isInvertible X₂ Q₂]

/-- **Products of evaluations along a dense family of points.** Let `P z` be a family of points of
`Y`, with values in schemes `T z`, whose images together are dense, let `a : Y ⟶ X₁` and
`b : Y ⟶ X₂` be morphisms, and `Q₁`, `Q₂` line bundles on `X₁` and `X₂`. Let `ev₁ z` and `ev₂ z`
be homogeneous coordinates of the points `P z ≫ a` and `P z ≫ b` for all global sections of `Q₁`
and `Q₂`. If `ev₁ z x * ev₂ z y = ev₁ z x' * ev₂ z y'` for every `z`, then the loci where `x ∘ a`
and `y ∘ b` both do not vanish and where `x' ∘ a` and `y' ∘ b` both do not vanish are the same. -/
theorem preimage_inf_preimage_nonvanishingLocus_eq (hP : Dense (⋃ z, Set.range (P z)))
    (a : Y ⟶ X₁) (b : Y ⟶ X₂) {ev₁ : ∀ z, Γ(Q₁, ⊤) → Γ(T z, ⊤)} {ev₂ : ∀ z, Γ(Q₂, ⊤) → Γ(T z, ⊤)}
    (h₁ : ∀ z, (P z ≫ a).IsHomogeneousCoordinates Q₁ id (ev₁ z))
    (h₂ : ∀ z, (P z ≫ b).IsHomogeneousCoordinates Q₂ id (ev₂ z))
    {x x' : Γ(Q₁, ⊤)} {y y' : Γ(Q₂, ⊤)} (h : ∀ z, ev₁ z x * ev₂ z y = ev₁ z x' * ev₂ z y') :
    a ⁻¹ᵁ Q₁.nonvanishingLocus x ⊓ b ⁻¹ᵁ Q₂.nonvanishingLocus y =
      a ⁻¹ᵁ Q₁.nonvanishingLocus x' ⊓ b ⁻¹ᵁ Q₂.nonvanishingLocus y' := by
  have ha := Scheme.Hom.isSectionLift_of_iso a (Iso.refl ((Scheme.Modules.pullback a).obj Q₁))
  have hb := Scheme.Hom.isSectionLift_of_iso b (Iso.refl ((Scheme.Modules.pullback b).obj Q₂))
  -- coordinates of the products of the pulled back sections at the points `P z`
  have hc (z : V) := ((h₁ z).comp_isSectionLift ha).tensorObj ((h₂ z).comp_isSectionLift hb)
  have := nonvanishingLocus_eq_of_isHomogeneousCoordinates hP hc (i := (x, y)) (j := (x', y')) h
  simpa only [Function.comp_apply, id, nonvanishingLocus_tmulRight, ha.nonvanishingLocus_apply,
    hb.nonvanishingLocus_apply, inf_comm] using this

end AlgebraicGeometry.Scheme.Modules
