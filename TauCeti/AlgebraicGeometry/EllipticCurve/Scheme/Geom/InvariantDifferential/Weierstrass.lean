/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.InvariantDifferential.BaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.OfWeierstrass
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.VariableChange.Hom
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.VariableChange.Geom

/-!
# The invariant differential of a Weierstrass equation

Let `W` be an elliptic Weierstrass equation over a commutative ring `R`, with elliptic curve
`E = W.toEllipticCurveGeom` over `Spec R`. The line bundle `ω_{E/R}` of invariant differentials is
glued from the free lines of the Weierstrass charts of `E`, so the chart over all of `Spec R` with
equation `W` gives a free generator `ω_W` of it (`WeierstrassCurve.invariantDifferential`). This
generator stands for the invariant differential `dx / (2y + a₁x + a₃)` of the equation and has its
transformation law; no comparison with a section of the relative differentials of `E` is proved
here. This file defines `ω_W` and determines how it pulls back.

Let `V` be an elliptic Weierstrass equation over `R'`, let `φ : R →+* R'`, and let `C` be a change
of variables with `C • W.map φ = V`. These data give a morphism from the elliptic curve of `V` to
that of `W` over `Spec φ` (`WeierstrassCurve.projModelHom`), and every base change square between
the two curves which respects the zero sections arises in this way
(`WeierstrassCurve.existsUnique_eq_projModelHom`). The pullback of `ω_W` along it is `u⁻¹ ω_V`,
where `u` is the scaling factor of `C`
(`WeierstrassCurve.smul_baseChange_invariantDifferential`). This is the rule by which a function of
Weierstrass equations of weight `k` becomes a section of `ω^{⊗k}`.

## Main definitions

* `WeierstrassCurve.invariantDifferential`: the invariant differential `ω_W` of a Weierstrass
  equation.

## Main results

* `WeierstrassCurve.nonvanishingLocus_invariantDifferential`: `ω_W` vanishes nowhere.
* `WeierstrassCurve.smul_baseChange_invariantDifferential`: the pullback of `ω_W` is `u⁻¹ ω_V`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 2.2.
* [J. H. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.1, Table 3.1.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Scheme.Modules TauCeti.AlgebraicGeometry

universe u

noncomputable section

namespace WeierstrassCurve

open PointedWeierstrassChart EllipticCurveGeom

variable {R R' : Type u} [CommRing R] [CommRing R'] (W : WeierstrassCurve R) [W.IsElliptic]

/-- **The invariant differential of a Weierstrass equation** `W` over `R`: the global section `ω_W`
of the line of invariant differentials of the elliptic curve of `W` given by the chart over all of
`Spec R` with equation `W`. It stands for `dx / (2y + a₁x + a₃)` and transforms like it under
changes of variables (`smul_baseChange_invariantDifferential`); it is not compared here with a
section of the relative differentials of the curve. -/
def invariantDifferential : Γ(W.toEllipticCurveGeom.invariantDifferentialLine.obj, ⊤) :=
  W.toEllipticCurveGeom.globalChartDifferential W.toEllipticCurveGeomChart (𝟙 _)
    (Category.comp_id _)

/-- The invariant differential of a Weierstrass equation `W` is the differential of the chart of its
elliptic curve over all of `Spec R` with equation `W`. -/
theorem invariantDifferential_def :
    W.invariantDifferential = W.toEllipticCurveGeom.globalChartDifferential
      W.toEllipticCurveGeomChart (𝟙 _) (Category.comp_id _) :=
  (rfl)

/-- The invariant differential of a Weierstrass equation vanishes nowhere. -/
@[simp]
theorem nonvanishingLocus_invariantDifferential :
    W.toEllipticCurveGeom.invariantDifferentialLine.obj.nonvanishingLocus
      W.invariantDifferential = ⊤ :=
  nonvanishingLocus_globalChartDifferential _ _ _ _

variable {W} in
/-- **The pullback of the invariant differential of an equation.** Let `g` be the morphism from the
elliptic curve of `V` to that of `W` over `Spec φ` given by a change of variables `C = (u, r, s, t)`
with `C • W.map φ = V`. The pullback of `ω_W` along `g`, multiplied by `u`, is `ω_V`. -/
theorem smul_baseChange_invariantDifferential {V : WeierstrassCurve R'} [V.IsElliptic]
    {φ : R →+* R'} {C : VariableChange R'} (hC : C • W.map φ = V)
    {f : Spec (.of R') ⟶ Spec (.of R)}
    {g : V.toEllipticCurveGeom.carrier ⟶ W.toEllipticCurveGeom.carrier}
    (hg : IsPullback g V.toEllipticCurveGeom.structureMap W.toEllipticCurveGeom.structureMap f)
    (h0 : V.toEllipticCurveGeom.zero ≫ g = f ≫ W.toEllipticCurveGeom.zero)
    (hgC : g ≫ W.toEllipticCurveGeomIso.hom =
      V.toEllipticCurveGeomIso.hom ≫ projModelHom φ C hC) :
    (Scheme.ΓSpecIso (.of R')).inv (C.u : R') •
        (invariantDifferentialLineBaseChangeIso hg h0).hom.app ⊤
          (f.pullbackSectionsLE _ ⊤ ⊤ f.preimage_top.ge W.invariantDifferential) =
      V.invariantDifferential := by
  -- the morphism of bases is `Spec φ`, since `g` lies over both and the curve of `V` has a section
  obtain rfl : f = Spec.map (CommRingCat.ofHom φ) := by
    have h : V.toEllipticCurveGeom.structureMap ≫ f =
        V.toEllipticCurveGeom.structureMap ≫ Spec.map (CommRingCat.ofHom φ) := by
      rw [← hg.w, ← W.toEllipticCurveGeomIso_hom_projModelOver, reassoc_of% hgC,
        (isPullback_projModelHom φ C hC).w, V.toEllipticCurveGeomIso_hom_projModelOver_assoc]
    simpa using congr(V.toEllipticCurveGeom.zero ≫ $h)
  -- the chart of the curve of `V` with equation `W.map φ` is a base change of the chart of `W`, and
  -- `C` is its change of variables to the chart with equation `V`
  let e' : V.toEllipticCurveGeom.carrier ≅ (W.map φ).projModel :=
    toEllipticCurveGeomVariableChangeIso hC ≪≫ (W.map φ).toEllipticCurveGeomIso
  have he' : e'.hom ≫ (W.map φ).projModelOver = V.toEllipticCurveGeom.structureMap := by
    simp only [e', Iso.trans_hom, Category.assoc, toEllipticCurveGeomIso_hom_projModelOver,
      toEllipticCurveGeomVariableChangeIso_hom_structureMap]
  have h0' : V.toEllipticCurveGeom.zero ≫ e'.hom = (W.map φ).projModelZero := by
    simp only [e', Iso.trans_hom, zero_toEllipticCurveGeomVariableChangeIso_hom_assoc,
      zero_toEllipticCurveGeomIso_hom]
  have H : IsBaseChange hg (ofModelIso _ e' he' h0') W.toEllipticCurveGeomChart
      (Spec.map (CommRingCat.ofHom φ)) :=
    .of_comp_toTotal φ rfl (by simp) (by
      simp [e', ← cancel_mono W.toEllipticCurveGeomIso.hom, hgC, projModelHom_def])
  have h1 := baseChange_globalChartDifferential hg h0 H (𝟙 _) (Category.comp_id _) (𝟙 _)
    (Category.comp_id _)
  have h2 := globalChartDifferential_eq_smul _ V.toEllipticCurveGeomChart (ofModelIso _ e' he' h0')
    (𝟙 _) (𝟙 _) (Category.comp_id _) (Category.comp_id _)
  rw [variableChange_ofModelIso _ _ he' h0' hC (by simp [e']) rfl
    (φ := (Scheme.ΓSpecIso (.of R')).inv.hom) (by simp), VariableChange.map_u, Units.coe_map,
    MonoidHom.coe_ofClass] at h2
  rw [invariantDifferential_def, invariantDifferential_def, h1, h2]

end WeierstrassCurve

end
