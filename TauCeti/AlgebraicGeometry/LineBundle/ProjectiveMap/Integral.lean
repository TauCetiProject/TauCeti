/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.HomogeneousCoordinates
import TauCeti.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic

/-!
# Section ratios on universally closed schemes are integral

Let `X` be universally closed over `Spec R`, for instance proper, and let `s i` be global sections
without common zero of a line bundle `L` on `X`. The functions on the locus where `s i` does not
vanish are integral over the polynomials over `R` in the ratios `s l / s i`
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.isIntegral_coordinateRingHom`): the morphism to
projective space defined by the `s i` is universally closed, and global functions on a scheme that
is universally closed over an affine scheme are integral.

So for any further section `t` of `L` the ratio `t / s i` is a root of a monic polynomial whose
coefficients are polynomials in the ratios `s l / s i`. Evaluated in homogeneous coordinates this is
one equation for all points of the chart, with values in any ring
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_monic_eval₂_eq_zero`).
At each absolute value it bounds the coordinate for `t` by the coordinates for the `s i`, up to a
constant that does not depend on the point, and so it compares the heights for two finite families
of sections without common zero.

## References

* A. J. de Jong, *Notes on Heights*, §14,
  <https://www.math.columbia.edu/~dejong/courses/heights.pdf>.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {X : Scheme.{u}} (L : InvertibleSheaf X) {R I : Type u} [CommRing R]

/-- **Functions on a chart are integral over the section ratios.** Let `X` be universally closed
over `Spec R` via `f`, for instance proper, and let the sections `s i` of `L` have no common zero.
Then every function on the locus where `s i` does not vanish is integral over the polynomials over
`R` in the ratios `s l / s i`. -/
theorem isIntegral_coordinateRingHom (s : I → Γ(L.obj, ⊤))
    (hcover : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) (f : X ⟶ Spec (.of R))
    [UniversallyClosed f] (i : I) :
    (L.coordinateRingHom s ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom i).IsIntegral := by
  set c := ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom
  have : UniversallyClosed (L.projectiveMap s c hcover ≫
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule I R)) := by
    rw [L.projectiveMap_appTop_toSpecCoeff]
    infer_instance
  have : UniversallyClosed (L.projectiveMap s c hcover) :=
    .of_comp_of_isSeparated _ (Proj.toSpecCoeff _)
  -- Pull-back of functions from the chart of projective space is integral.
  have happ : ((L.projectiveMap s c hcover).appLE _ (L.obj.nonvanishingLocus (s i))
      (L.projectiveMap_preimage_basicOpen s c hcover i).ge).hom.IsIntegral := by
    refine ((L.projectiveMap s c hcover).appLE_congr le_rfl rfl
      (L.projectiveMap_preimage_basicOpen s c hcover i) fun g ↦ g.hom.IsIntegral).1 ?_
    rw [Scheme.Hom.appLE_eq_app]
    exact (L.projectiveMap s c hcover).isIntegral_app_of_universallyClosed
      (Proj.isAffineOpen_basicOpen_X R i)
  obtain ⟨σ, hσ, h⟩ := L.exists_surjective_coordinateRingHom_eq_comp s c hcover i
  rw [h]
  exact (RingHom.isIntegral_of_surjective _ hσ).trans _ _
    (happ.trans _ _ (RingHom.isIntegral_of_surjective _
      (ConcreteCategory.bijective_of_isIso
        (L.obj.nonvanishingLocus (s i)).topIso.inv).surjective))

/-- **One integral equation for all points.** Let `X` be universally closed over `Spec R` via `f`,
for instance proper, let `s i` be sections of `L` without common zero, and let `t j` be further
sections of `L`. For each `i` and `j` there is one monic polynomial `P` in the ratio `t j / s i`,
whose coefficients are polynomials over `R` in the ratios `s l / s i`, that vanishes at every point
`x` with values in any scheme `T` that maps into the locus where `s i` does not vanish: if `v`, `w`
are homogeneous coordinates of `x` for the two families together, `v l = v i * a l` and
`w j = v i * b`, then `P` vanishes at `(a, b)`. -/
theorem exists_monic_eval₂_eq_zero {J : Type u}
    (s : I → Γ(L.obj, ⊤)) (hcover : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤)
    (t : J → Γ(L.obj, ⊤)) (f : X ⟶ Spec (.of R)) [UniversallyClosed f] (i : I) (j : J) :
    ∃ P : Polynomial (MvPolynomial I R), P.Monic ∧
      ∀ {T : Scheme.{u}} (x : T ⟶ X) {v : I → Γ(T, ⊤)} {w : J → Γ(T, ⊤)},
        x.IsHomogeneousCoordinates L.obj (Sum.elim s t) (Sum.elim v w) → IsUnit (v i) →
        ∀ {a : I → Γ(T, ⊤)} {b : Γ(T, ⊤)}, (∀ l, v l = v i * a l) → w j = v i * b →
          P.eval₂ (MvPolynomial.eval₂Hom
            (((Scheme.ΓSpecIso (.of R)).inv ≫ (x ≫ f).appTop).hom) a) b = 0 := by
  set c := ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom
  let U := L.obj.nonvanishingLocus (s i)
  -- The ratio `t j / s i`, a function on `U`.
  let r : Γ(X, U) := L.sectionRatio (Sum.elim s t) (.inl i) (.inr j)
  obtain ⟨P, hP, hr⟩ := L.isIntegral_coordinateRingHom s hcover f i (U.topIso.inv r)
  refine ⟨P, hP, fun {T} x {v w} h hv {a b} ha hb ↦ ?_⟩
  have hs : x.IsHomogeneousCoordinates L.obj s v := h.comp_sections Sum.inl
  have hU : ⊤ ≤ x ⁻¹ᵁ U := by
    rw [hs.preimage_nonvanishingLocus i, T.basicOpen_of_isUnit hv]
  have hw : w j = x.appLE U ⊤ hU r * v i :=
    h.apply_eq_appLE_sectionRatio_mul (i := .inl i) hU (.inr j)
  -- Pull-back along `x` of functions on `U` maps the ratios to `a` and `b`.
  let ψ : Γ(U.toScheme, ⊤) →+* Γ(T, ⊤) := (x.appLE U ⊤ hU).hom.comp U.topIso.hom.hom
  have hψ (y : Γ(X, U)) : ψ (U.topIso.inv y) = x.appLE U ⊤ hU y :=
    congrArg (x.appLE U ⊤ hU) (Iso.inv_hom_id_apply U.topIso y)
  have hb' : ψ (U.topIso.inv r) = b := by
    rw [hψ]
    refine hv.mul_left_cancel ?_
    rw [← hb, mul_comm, hw]
  have ha' : ψ.comp (L.coordinateRingHom s c i) = MvPolynomial.eval₂Hom
      (((Scheme.ΓSpecIso (.of R)).inv ≫ (x ≫ f).appTop).hom) a := by
    refine MvPolynomial.ringHom_ext (fun q ↦ ?_) fun l ↦ ?_
    · have htop : ∀ e, x.appLE ⊤ ⊤ e = x.appTop := fun _ ↦ Scheme.Hom.appLE_eq_app _
      rw [RingHom.comp_apply, L.coordinateRingHom_C, hψ, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_C, ← ConcreteCategory.comp_apply, Scheme.Hom.map_appLE,
        htop, Scheme.Hom.comp_appTop]
      simp only [c, CommRingCat.hom_comp, RingHom.comp_apply]
    · rw [RingHom.comp_apply, L.coordinateRingHom_X, hψ, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_X]
      refine hv.mul_left_cancel ?_
      rw [← ha, mul_comm]
      exact (hs.apply_eq_appLE_sectionRatio_mul hU l).symm
  rw [← ha', ← hb', ← Polynomial.hom_eval₂, hr, map_zero]

end TauCeti.AlgebraicGeometry.InvertibleSheaf
