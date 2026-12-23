/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.DenseComplexPoints
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.HomogeneousCoordinates

/-!
# The ideal of a chart of a reduced scheme with dense complex points

Let `L` be an invertible sheaf on a scheme `Y` with global sections `s j`, and `c : R →+* Γ(Y, ⊤)`.
On the chart where `s i` does not vanish, `L.coordinateRingHom s c i` evaluates a polynomial over
`R` at the ratios `s j / s i`. At a complex point `y` of the chart with homogeneous coordinates `v`,
the value of the ratio `s j / s i` is `v j / v i`, so the value of the image of `f` is `f`, with
coefficients mapped to `ℂ` through `y`, evaluated at `v / v i`. If `Y` is reduced and the complex
points `y w` are dense, a polynomial lies in the kernel of `L.coordinateRingHom s c i` exactly when
these values vanish at all the `y w` in the chart.

## Main results

* `AlgebraicGeometry.Scheme.stalkClosedPointTo_germ`: the image of a germ under
  `stalkClosedPointTo` is the value of the section at the point.
* `AlgebraicGeometry.Scheme.eq_zero_of_appLE_eq_zero`: on a reduced scheme a section that vanishes
  at a dense family of complex points is zero.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.ΓSpecIso_appLE_sectionRatio`: the value of
  `s j / s i` at a complex point with homogeneous coordinates `v` is `v j / v i`.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.mem_ker_coordinateRingHom_iff`: the kernel of the
  chart map of a reduced scheme with dense complex points.

## Attribution

Adapted from leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), file
`src/Lib/Shimura/ThetaModuli/FlatClosure.lean` (`New.Variety.ThetaNull.IsChartPresentation`,
`IsChartPresentation.mem_ker_iff_forall_lift`, `IsChartPresentation.mem_ker_stalk_iff`). There the
chart map is part of a presentation of a chart; here it is `InvertibleSheaf.coordinateRingHom`.
-/

@[expose] public section

open CategoryTheory TopologicalSpace IsLocalRing MvPolynomial

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{0}} {W : Type*}

/-- The image under `stalkClosedPointTo` of the germ of a section `g` at a complex point `y` is
the value of `g` at `y`. -/
theorem stalkClosedPointTo_germ (y : Spec (.of ℂ) ⟶ X) {V : X.Opens}
    (hV : y (closedPoint ℂ) ∈ V) (g : Γ(X, V)) :
    stalkClosedPointTo y (X.presheaf.germ V _ hV g) =
      (ΓSpecIso (.of ℂ)).hom (y.appLE V ⊤ (preimage_eq_top_of_closedPoint_mem y hV).ge g) := by
  rw [← CommRingCat.comp_apply, germ_stalkClosedPointTo, Hom.appLE]
  -- both sides restrict `y.app V g` along a morphism `⊤ ⟶ y ⁻¹ᵁ V` of a preorder
  rfl

/-- **A section is determined by its values at dense complex points.** On a reduced scheme `X`,
let `φ w` be complex points whose images are dense. A section `g` over an open `V` whose value is
`0` at every `φ w` lying in `V` is zero. -/
theorem eq_zero_of_appLE_eq_zero [IsReduced X] {φ : W → (Spec (.of ℂ) ⟶ X)}
    (hφ : Dense (Set.range fun w ↦ φ w (closedPoint ℂ))) {V : X.Opens} (g : Γ(X, V))
    (hg : ∀ (w : W) (hw : ⊤ ≤ φ w ⁻¹ᵁ V), (φ w).appLE V ⊤ hw g = 0) :
    g = 0 :=
  eq_zero_of_stalkClosedPointTo_germ_eq_zero hφ g fun w hw ↦ by
    rw [stalkClosedPointTo_germ, hg, map_zero]

end AlgebraicGeometry.Scheme

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open _root_.AlgebraicGeometry Scheme

variable {Y : Scheme.{0}} (L : InvertibleSheaf Y) {J : Type} (s : J → Γ(L.obj, ⊤)) {W : Type*}

/-- At a complex point `y` with homogeneous coordinates `v` that lies where `s i` does not vanish,
the ratio `s j / s i` takes the value `v j / v i`. -/
theorem ΓSpecIso_appLE_sectionRatio {y : Spec (.of ℂ) ⟶ Y} {v : J → ℂ}
    (hv : y.IsHomogeneousCoordinates L.obj s fun j ↦ (ΓSpecIso (.of ℂ)).inv (v j)) {i : J}
    (hU : ⊤ ≤ y ⁻¹ᵁ L.obj.nonvanishingLocus (s i)) (j : J) :
    (ΓSpecIso (.of ℂ)).hom (y.appLE _ ⊤ hU (L.sectionRatio s i j)) = v j / v i := by
  have hvi : v i ≠ 0 := (hv.preimage_nonvanishingLocus_eq_top_iff i).1 (top_le_iff.1 hU)
  have h := hv.apply_eq_appLE_mul hU (r := L.sectionRatio s i j) (i := i) (j := j) (by
    -- `homOfLE le_top` and `leTop` are equal morphisms of a preorder
    have := (L.sectionRatio_smul s i j).symm
    rw [sectionOnNonvanishing_def, sectionOnNonvanishing_def] at this
    exact this)
  have h' := congrArg (ΓSpecIso (.of ℂ)).hom h
  rw [Iso.inv_hom_id_apply, map_mul, Iso.inv_hom_id_apply] at h'
  rw [eq_div_iff hvi, ← h']

variable {R : Type} [CommRing R] (c : R →+* Γ(Y, ⊤))

/-- The map from `R` to `ℂ` given by a complex point `y` of `Y` and `c : R →+* Γ(Y, ⊤)`. -/
noncomputable def pointRingHom (y : Spec (.of ℂ) ⟶ Y) : R →+* ℂ :=
  (ΓSpecIso (.of ℂ)).hom.hom.comp (y.appTop.hom.comp c)

/-- At a complex point `y` with homogeneous coordinates `v` in the chart of `s i`, the image of a
polynomial `f` under the chart map takes the value `f` evaluated at `v / v i`, with coefficients
mapped to `ℂ` through `y`. -/
theorem ΓSpecIso_appLE_coordinateRingHom {y : Spec (.of ℂ) ⟶ Y} {v : J → ℂ}
    (hv : y.IsHomogeneousCoordinates L.obj s fun j ↦ (ΓSpecIso (.of ℂ)).inv (v j)) {i : J}
    (hU : ⊤ ≤ y ⁻¹ᵁ L.obj.nonvanishingLocus (s i)) (f : MvPolynomial J R) :
    (ΓSpecIso (.of ℂ)).hom (y.appLE _ ⊤ hU
        ((L.obj.nonvanishingLocus (s i)).topIso.hom (L.coordinateRingHom s c i f))) =
      eval (fun j ↦ v j / v i) (map (pointRingHom c y) f) := by
  let ev : Γ(Y, L.obj.nonvanishingLocus (s i)) →+* ℂ :=
    (ΓSpecIso (.of ℂ)).hom.hom.comp (y.appLE _ ⊤ hU).hom
  change (ev.comp ((L.obj.nonvanishingLocus (s i)).topIso.hom.hom.comp
      (L.coordinateRingHom s c i))) f = (eval (fun j ↦ v j / v i)).comp (map (pointRingHom c y)) f
  congr 1
  refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun j ↦ ?_
  · simp only [RingHom.comp_apply, coordinateRingHom_C, map_C, eval_C, ev, pointRingHom]
    rw [Iso.inv_hom_id_apply, ← CommRingCat.comp_apply (Y.presheaf.map _), Hom.map_appLE]
    -- `appLE ⊤ ⊤` is `appTop` followed by the restriction along `⊤ ≤ y ⁻¹ᵁ ⊤`, an identity
    rfl
  · simp only [RingHom.comp_apply, coordinateRingHom_X, map_X, eval_X, ev]
    rw [Iso.inv_hom_id_apply]
    exact L.ΓSpecIso_appLE_sectionRatio s hv hU j

/-- **The ideal of a chart.** Let `Y` be reduced, with complex points `y w` whose images are dense
and homogeneous coordinates `v w` for the sections `s`. A polynomial `f` over `R` lies in the
kernel of the chart map of `s i` exactly when, at every `y w` with `v w i ≠ 0`, the polynomial `f`
with coefficients mapped to `ℂ` through `y w` vanishes at `v w / v w i`. -/
theorem mem_ker_coordinateRingHom_iff [IsReduced Y] {y : W → (Spec (.of ℂ) ⟶ Y)}
    (hy : Dense (Set.range fun w ↦ y w (closedPoint ℂ))) {v : W → J → ℂ}
    (hv : ∀ w, (y w).IsHomogeneousCoordinates L.obj s fun j ↦ (ΓSpecIso (.of ℂ)).inv (v w j))
    (i : J) (f : MvPolynomial J R) :
    f ∈ RingHom.ker (L.coordinateRingHom s c i) ↔
      ∀ w, v w i ≠ 0 → eval (fun j ↦ v w j / v w i) (map (pointRingHom c (y w)) f) = 0 := by
  have hU (w : W) (hw : v w i ≠ 0) : ⊤ ≤ y w ⁻¹ᵁ L.obj.nonvanishingLocus (s i) :=
    ((hv w).preimage_nonvanishingLocus_eq_top_iff i).2 hw |>.ge
  rw [RingHom.mem_ker]
  constructor
  · intro hf w hw
    rw [← L.ΓSpecIso_appLE_coordinateRingHom s c (hv w) (hU w hw), hf, map_zero, map_zero,
      map_zero]
  · intro hf
    -- the image of `f` vanishes at every `y w` in the chart, so it is zero
    have hg : (L.obj.nonvanishingLocus (s i)).topIso.hom (L.coordinateRingHom s c i f) = 0 := by
      refine eq_zero_of_appLE_eq_zero hy _ fun w hw ↦ ?_
      have hw' : v w i ≠ 0 := ((hv w).preimage_nonvanishingLocus_eq_top_iff i).1 (top_le_iff.1 hw)
      have := L.ΓSpecIso_appLE_coordinateRingHom s c (hv w) hw f
      rw [hf w hw'] at this
      exact ((ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv.map_eq_zero_iff).1 this
    have := congrArg (L.obj.nonvanishingLocus (s i)).topIso.inv hg
    rwa [Iso.hom_inv_id_apply, map_zero] at this

end TauCeti.AlgebraicGeometry.InvertibleSheaf
