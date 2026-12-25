/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.DenseFieldPoints
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.HomogeneousCoordinates
public import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

/-!
# The ideal of a chart of a reduced scheme with dense points

Let `L` be an invertible sheaf on a scheme `Y` over `Spec R` along `f`, with global sections `s j`.
On the chart where `s i` does not vanish, `L.coordinateRingHom s f.specHomRingHom i` evaluates a
polynomial over `R` at the ratios `s j / s i`. At a point `y` of the chart with values in a field
`K` and homogeneous coordinates `v`, the value (`AlgebraicGeometry.Scheme.Hom.sectionValue`) of the
ratio `s j / s i` is `v j / v i`, so the value of the image of `p` is `p`, with coefficients mapped
to `K` through `y ≫ f`, evaluated at `v / v i`. If `Y` is reduced and the `K`-points `y w` are
dense, a polynomial lies in the kernel of the chart map exactly when these values vanish at all
the `y w` in the chart. The case of interest is `K = ℂ`.

## Main results

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.sectionValue_sectionRatio`: the value of `s j / s i`
  at a point with homogeneous coordinates `v` is `v j / v i`.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.sectionValue_coordinateRingHom`: the value of the
  image of a polynomial under the chart map.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.mem_ker_coordinateRingHom_iff`: the kernel of the
  chart map of a reduced scheme with dense points with values in a field.

## Attribution

Adapted from leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), file
`src/Lib/Shimura/ThetaModuli/FlatClosure.lean` (`New.Variety.ThetaNull.IsChartPresentation`,
`IsChartPresentation.mem_ker_iff_forall_lift`, `IsChartPresentation.mem_ker_stalk_iff`). There the
chart map is part of a presentation of a chart; here it is `InvertibleSheaf.coordinateRingHom`.
-/

@[expose] public section

open CategoryTheory TopologicalSpace IsLocalRing MvPolynomial

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open _root_.AlgebraicGeometry Scheme

universe u

variable {Y : Scheme.{u}} (L : InvertibleSheaf Y) {J : Type u} (s : J → Γ(L.obj, ⊤)) {W : Type*}
  {K : Type u} [Field K]

/-- At a `K`-point `y` with homogeneous coordinates `v`, the ratio `s j / s i` takes the value
`v j / v i`. When `v i = 0` both sides are `0`. -/
theorem sectionValue_sectionRatio {y : Spec (.of K) ⟶ Y} {v : J → K}
    (hv : y.IsHomogeneousCoordinates L.obj s fun j ↦ (ΓSpecIso (.of K)).inv (v j)) (i j : J) :
    y.sectionValue (L.sectionRatio s i j) = v j / v i := by
  by_cases hvi : v i = 0
  · -- `y` lies outside the chart of `s i`, where the value is `0` by convention
    rw [hvi, div_zero]
    exact Hom.sectionValue_of_preimage_ne_top _
      (fun h ↦ (hv.preimage_nonvanishingLocus_eq_top_iff i).1 h hvi) _
  have hpre := (hv.preimage_nonvanishingLocus_eq_top_iff i).2 hvi
  have h := hv.apply_eq_appLE_mul hpre.ge (r := L.sectionRatio s i j) (i := i) (j := j) (by
    -- `homOfLE le_top` and `leTop` are equal morphisms of a preorder
    have := (L.sectionRatio_smul s i j).symm
    rw [sectionOnNonvanishing_def, sectionOnNonvanishing_def] at this
    exact this)
  have h' := congrArg (ΓSpecIso (.of K)).hom h
  rw [Iso.inv_hom_id_apply, map_mul, Iso.inv_hom_id_apply] at h'
  rw [Hom.sectionValue_of_preimage_eq_top y hpre, CommRingCat.comp_apply, eq_div_iff hvi, ← h']

variable {R : Type u} [CommRing R] (f : Y ⟶ Spec (.of R))

/-- At a `K`-point `y` with homogeneous coordinates `v` such that `v i ≠ 0`, the image of a
polynomial `p` under the chart map takes the value `p` evaluated at `v / v i`, with coefficients
mapped to `K` through `y ≫ f`. -/
theorem sectionValue_coordinateRingHom {y : Spec (.of K) ⟶ Y} {v : J → K}
    (hv : y.IsHomogeneousCoordinates L.obj s fun j ↦ (ΓSpecIso (.of K)).inv (v j)) {i : J}
    (hvi : v i ≠ 0) (p : MvPolynomial J R) :
    y.sectionValue ((L.obj.nonvanishingLocus (s i)).topIso.hom
        (L.coordinateRingHom s f.specHomRingHom i p)) =
      eval (fun j ↦ v j / v i) (map (Spec.preimage (y ≫ f)).hom p) := by
  have hpre := (hv.preimage_nonvanishingLocus_eq_top_iff i).2 hvi
  let ev : Γ(Y, L.obj.nonvanishingLocus (s i)) →+* K :=
    (y.appLE _ ⊤ hpre.ge ≫ (ΓSpecIso (.of K)).hom).hom
  have hev (g : Γ(Y, L.obj.nonvanishingLocus (s i))) : y.sectionValue g = ev g :=
    Hom.sectionValue_of_preimage_eq_top y hpre g
  rw [hev]
  have key : ev.comp ((L.obj.nonvanishingLocus (s i)).topIso.hom.hom.comp
      (L.coordinateRingHom s f.specHomRingHom i)) =
      (eval fun j ↦ v j / v i).comp (map (Spec.preimage (y ≫ f)).hom) := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun j ↦ ?_
    · simp only [RingHom.comp_apply, coordinateRingHom_C, map_C, eval_C]
      rw [Iso.inv_hom_id_apply, ← hev, Hom.sectionValue_res y _ hpre, Hom.specHomRingHom_def,
        CommRingCat.comp_apply]
      exact Hom.sectionValue_app_ΓSpecIso_inv y f r
    · simp only [RingHom.comp_apply, coordinateRingHom_X, map_X, eval_X]
      rw [Iso.inv_hom_id_apply, ← hev]
      exact L.sectionValue_sectionRatio s hv i j
  exact RingHom.congr_fun key p

/-- **The ideal of a chart.** Let `Y` be reduced, with `K`-points `y w` whose images are dense and
homogeneous coordinates `v w` for the sections `s`. A polynomial `p` over `R` lies in the
kernel of the chart map of `s i` exactly when, at every `y w` with `v w i ≠ 0`, the polynomial `p`
with coefficients mapped to `K` through `y w ≫ f` vanishes at `v w / v w i`. -/
theorem mem_ker_coordinateRingHom_iff [IsReduced Y] {y : W → (Spec (.of K) ⟶ Y)}
    (hy : Dense (Set.range fun w ↦ y w (closedPoint K))) {v : W → J → K}
    (hv : ∀ w, (y w).IsHomogeneousCoordinates L.obj s fun j ↦ (ΓSpecIso (.of K)).inv (v w j))
    (i : J) (p : MvPolynomial J R) :
    p ∈ RingHom.ker (L.coordinateRingHom s f.specHomRingHom i) ↔
      ∀ w, v w i ≠ 0 → eval (fun j ↦ v w j / v w i) (map (Spec.preimage (y w ≫ f)).hom p) = 0 := by
  rw [RingHom.mem_ker]
  constructor
  · intro hp w hw
    rw [← L.sectionValue_coordinateRingHom s f (hv w) hw, hp, map_zero, Hom.sectionValue_zero]
  · intro hp
    -- the image of `p` vanishes at every `y w`, so it is zero
    have hg : (L.obj.nonvanishingLocus (s i)).topIso.hom
        (L.coordinateRingHom s f.specHomRingHom i p) = 0 := by
      refine Scheme.eq_zero_of_sectionValue_eq_zero hy _ fun w ↦ ?_
      by_cases hw : v w i = 0
      · -- `y w` lies outside the chart, where the value is `0` by convention
        exact Hom.sectionValue_of_preimage_ne_top _
          (fun h ↦ ((hv w).preimage_nonvanishingLocus_eq_top_iff i).1 h hw) _
      · rw [L.sectionValue_coordinateRingHom s f (hv w) hw, hp w hw]
    have := congrArg (L.obj.nonvanishingLocus (s i)).topIso.inv hg
    rwa [Iso.hom_inv_id_apply, map_zero] at this

end TauCeti.AlgebraicGeometry.InvertibleSheaf
