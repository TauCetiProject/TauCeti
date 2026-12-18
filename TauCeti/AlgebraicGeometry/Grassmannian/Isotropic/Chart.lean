/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Isotropic.Basic
public import TauCeti.RingTheory.Grassmannian.Chart.Isotropic.Algebra

/-!
# Affine charts on the isotropic Grassmannian

The open of the isotropic Grassmannian over a Grassmannian chart is the spectrum of the
chart algebra modulo the ideal of the isotropy equations. For a standard chart attached to
a symplectic basis this realizes the open as affine space over the base, in arbitrary
characteristic.

## Main results

* `Module.Grassmannian.isotropicChartIso` realizes the preimage of a Grassmannian chart as
  the spectrum of the chart quotient.
* `Module.Grassmannian.lagrangianChartIso` gives an affine space for every choice of one
  member of each symplectic pair.
* `Module.Grassmannian.lagrangianChartIso_hom_ι_subschemeι` gives the map to the
  Grassmannian as `Spec(e ∘ q)` followed by the ambient chart inclusion, where `q` takes
  the quotient by the isotropy equations and `e` is the polynomial presentation.
* `Module.Grassmannian.lagrangianChartIso_hom_toSpec` proves compatibility with the
  structure map to the base.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace Module.Grassmannian

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M] {k : ℕ}
  (ω : LinearMap.BilinForm R M) (x : Fin k → M)

/-- The pullback of the isotropic locus to the chart at `x` is the spectrum of the chart
algebra modulo the isotropy equations at the universal point. -/
noncomputable abbrev isotropicChartIso :
    Spec (.of (ChartAlgebra R x ⧸ isotropicChartIdeal ω x)) ≅
      ((schemeIsotropicLocus k ω).subschemeι ⁻¹ᵁ (chartι R x).opensRange).toScheme :=
  idealLocusChartIso (fun N ↦ N.isotropicLocus ω) (fun f N ↦ isotropicLocus_map f N ω) x

/-- The map to the ambient Grassmannian is the quotient immersion followed by the chart
inclusion. -/
@[reassoc (attr := simp)]
theorem isotropicChartIso_hom_ι_subschemeι :
    (isotropicChartIso ω x).hom ≫
      ((schemeIsotropicLocus k ω).subschemeι ⁻¹ᵁ (chartι R x).opensRange).ι ≫
        (schemeIsotropicLocus k ω).subschemeι =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (isotropicChartIdeal ω x))) ≫ chartι R x :=
  idealLocusChartIso_hom_ι_subschemeι (fun N ↦ N.isotropicLocus ω)
    (fun f N ↦ isotropicLocus_map f N ω) x

/-- The isomorphism from the chart quotient is over the base scheme. -/
@[reassoc]
theorem isotropicChartIso_hom_toSpec :
    (isotropicChartIso ω x).hom ≫
      ((schemeIsotropicLocus k ω).subschemeι ⁻¹ᵁ (chartι R x).opensRange).ι ≫
        (schemeIsotropicLocus k ω).subschemeι ≫ toSpec R M k =
      Spec.map (CommRingCat.ofHom (algebraMap R (ChartAlgebra R x ⧸ isotropicChartIdeal ω x))) := by
  exact (idealLocusChartIso_hom_ι_assoc (fun N ↦ N.isotropicLocus ω)
    (fun f N ↦ isotropicLocus_map f N ω) x _).trans
    (idealLocusChartι_subschemeι_toSpec (fun N ↦ N.isotropicLocus ω)
      (fun f N ↦ isotropicLocus_map f N ω) x)

variable {ω x} {A : Type u} [CommRing A] [Algebra R A]

/-- An algebra presentation of the chart quotient gives a presentation of the open
subscheme by the corresponding affine scheme. -/
noncomputable def isotropicChartIsoOfAlgEquiv
    (e : (ChartAlgebra R x ⧸ isotropicChartIdeal ω x) ≃ₐ[R] A) :
    Spec (.of A) ≅
      ((schemeIsotropicLocus k ω).subschemeι ⁻¹ᵁ (chartι R x).opensRange).toScheme :=
  Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op ≪≫ isotropicChartIso ω x

/-- The ambient chart map is induced by the quotient followed by the presentation `e`.
The forward ring map gives the map out of `Spec A` by contravariance. -/
@[reassoc (attr := simp)]
theorem isotropicChartIsoOfAlgEquiv_hom_ι_subschemeι
    (e : (ChartAlgebra R x ⧸ isotropicChartIdeal ω x) ≃ₐ[R] A) :
    (isotropicChartIsoOfAlgEquiv e).hom ≫
      ((schemeIsotropicLocus k ω).subschemeι ⁻¹ᵁ (chartι R x).opensRange).ι ≫
        (schemeIsotropicLocus k ω).subschemeι =
      Spec.map (CommRingCat.ofHom
        (e.toRingEquiv.toRingHom.comp (Ideal.Quotient.mk (isotropicChartIdeal ω x)))) ≫
          chartι R x := by
  simp only [isotropicChartIsoOfAlgEquiv, Iso.trans_hom, Category.assoc,
    isotropicChartIso_hom_ι_subschemeι, Functor.mapIso_hom, Iso.op_hom, Scheme.Spec_map,
    Quiver.Hom.unop_op, RingEquiv.toCommRingCatIso_hom]
  rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, RingEquiv.toRingHom_eq_coe]

/-- The chart isomorphism commutes with the structure morphisms to `Spec R`. -/
@[reassoc]
theorem isotropicChartIsoOfAlgEquiv_hom_toSpec
    (e : (ChartAlgebra R x ⧸ isotropicChartIdeal ω x) ≃ₐ[R] A) :
    (isotropicChartIsoOfAlgEquiv e).hom ≫
      ((schemeIsotropicLocus k ω).subschemeι ⁻¹ᵁ (chartι R x).opensRange).ι ≫
        (schemeIsotropicLocus k ω).subschemeι ≫ toSpec R M k =
      Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
  rw [isotropicChartIsoOfAlgEquiv_hom_ι_subschemeι_assoc, chartι_toSpec, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun r ↦ e.commutes r)

/-- **Affine chart on the Lagrangian Grassmannian.** In a symplectic basis the open
where any given selection of one vector per pair spans the quotient is the affine space
with one coordinate for each unordered pair of indices. -/
noncomputable def lagrangianChartIso
    (b : Basis (Fin k ⊕ Fin k) R M) (hb : ω.toMatrix b = Matrix.J (Fin k) R)
    (I : Set (Fin k)) [DecidablePred (· ∈ I)] :
    Spec (.of (MvPolynomial (Sym2 (Fin k)) R)) ≅
      ((schemeIsotropicLocus k ω).subschemeι ⁻¹ᵁ
        (chartι R (I.piecewise (b ∘ Sum.inl) (b ∘ Sum.inr))).opensRange).toScheme :=
  isotropicChartIsoOfAlgEquiv (piecewiseLagrangianChartQuotientEquivMvPolynomial b hb I)

/-- In a Lagrangian chart the ambient map is given by the polynomial presentation
of the isotropic quotient, followed by the ambient chart inclusion. -/
@[reassoc (attr := simp)]
theorem lagrangianChartIso_hom_ι_subschemeι
    (b : Basis (Fin k ⊕ Fin k) R M) (hb : ω.toMatrix b = Matrix.J (Fin k) R)
    (I : Set (Fin k)) [DecidablePred (· ∈ I)] :
    (lagrangianChartIso b hb I).hom ≫
      ((schemeIsotropicLocus k ω).subschemeι ⁻¹ᵁ
        (chartι R (I.piecewise (b ∘ Sum.inl) (b ∘ Sum.inr))).opensRange).ι ≫
        (schemeIsotropicLocus k ω).subschemeι =
      Spec.map (CommRingCat.ofHom
        ((piecewiseLagrangianChartQuotientEquivMvPolynomial b hb I).toRingEquiv.toRingHom.comp
          (Ideal.Quotient.mk _))) ≫ chartι R (I.piecewise (b ∘ Sum.inl) (b ∘ Sum.inr)) :=
  isotropicChartIsoOfAlgEquiv_hom_ι_subschemeι _

/-- The affine chart of the Lagrangian Grassmannian is an isomorphism over the base. -/
@[reassoc]
theorem lagrangianChartIso_hom_toSpec
    (b : Basis (Fin k ⊕ Fin k) R M) (hb : ω.toMatrix b = Matrix.J (Fin k) R)
    (I : Set (Fin k)) [DecidablePred (· ∈ I)] :
    (lagrangianChartIso b hb I).hom ≫
      ((schemeIsotropicLocus k ω).subschemeι ⁻¹ᵁ
        (chartι R (I.piecewise (b ∘ Sum.inl) (b ∘ Sum.inr))).opensRange).ι ≫
        (schemeIsotropicLocus k ω).subschemeι ≫ toSpec R M k =
      Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Sym2 (Fin k)) R))) :=
  isotropicChartIsoOfAlgEquiv_hom_toSpec _

end Module.Grassmannian
