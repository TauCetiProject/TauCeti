/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Kernel
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.ProjModel
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Hom.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.ProjModel.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.ProjModel.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.ProjModel.PointMap
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Hom.Pointed

/-!
# Isogenies of Weierstrass curves are isogenies of elliptic curves over `Spec K`

Let `W₁` and `W₂` be elliptic Weierstrass curves over a field `K`, and let `E₁` and `E₂` be the
elliptic curves over `Spec K` which they define (`WeierstrassCurve.toEllipticCurveGeom`). An isogeny
`φ : W₁ → W₂` in the sense of `TauCeti.Isogeny` is an embedding of function fields; it induces a
morphism of projective models preserving the zero sections, hence a homomorphism `E₁ ⟶ E₂`.

This file shows that these homomorphisms are exactly the isogenies `E₁ ⟶ E₂`, the finite flat
surjective homomorphisms, and compares the degree, the kernel and the base change of `φ` with those
of its homomorphism.

## Main definitions

* `TauCeti.Isogeny.toEllipticCurveGeomHom φ`: the homomorphism `E₁ ⟶ E₂` attached to `φ`.
* `TauCeti.Isogeny.equivEllipticCurveGeomIsogeny`: isogenies `W₁ → W₂` correspond to isogenies
  `E₁ ⟶ E₂`.

## Main results

* `TauCeti.Isogeny.toEllipticCurveGeomHom_id`, `TauCeti.Isogeny.toEllipticCurveGeomHom_comp`:
  functoriality.
* `TauCeti.Isogeny.degree_toEllipticCurveGeomHom`: the degree is preserved.
* `TauCeti.Isogeny.kernelIdeal_toEllipticCurveGeomHom_map`: the kernel of the base change of `φ` is
  the base change of the kernel.
* `TauCeti.Isogeny.comp_toEllipticCurveGeomHom_eq_one_iff`: a rational point of `E₁` lies in the
  kernel of the homomorphism exactly when the corresponding point of `W₁` lies in `φ.ker`.

The analogous comparison with isogenies of abelian varieties is in
`TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.AbelianVariety`.

## References

* [J. H. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.4.
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry MonObj WeierstrassCurve
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.EllipticCurveGeom

universe u

namespace TauCeti.Isogeny

variable {K : Type u} [Field K] {W₁ W₂ W₃ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
  [W₃.IsElliptic]

/-- **The homomorphism of elliptic curves over `Spec K` attached to an isogeny** of Weierstrass
curves. Its underlying morphism is the morphism `toProjModelHom φ` of projective models. -/
noncomputable def toEllipticCurveGeomHom (φ : Isogeny W₁.toAffine W₂.toAffine) :
    W₁.toEllipticCurveGeom.toCommGrp ⟶ W₂.toEllipticCurveGeom.toCommGrp :=
  homOfMapsZero ((toEllipticCurveGeomIso W₁).hom ≫ φ.toProjModelHom.hom ≫
      (toEllipticCurveGeomIso W₂).inv)
    (by
      have h : φ.toProjModelHom.hom ≫ W₂.projModelOver = W₁.projModelOver := by
        rw [← over_projModel, comp_over, over_projModel]
      rw [← toEllipticCurveGeomIso_hom_projModelOver W₂,
        ← toEllipticCurveGeomIso_hom_projModelOver W₁]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, h])
    (by
      rw [zero_toEllipticCurveGeomIso_hom_assoc, ← Category.assoc,
        projModelZero_comp_toProjModelHom, Iso.comp_inv_eq, zero_toEllipticCurveGeomIso_hom])

@[simp]
theorem toEllipticCurveGeomHom_hom_hom_hom_left (φ : Isogeny W₁.toAffine W₂.toAffine) :
    φ.toEllipticCurveGeomHom.hom.hom.hom.left = (toEllipticCurveGeomIso W₁).hom ≫
      φ.toProjModelHom.hom ≫ (toEllipticCurveGeomIso W₂).inv :=
  homOfMapsZero_hom_hom_hom_left _ _ _

/-- The homomorphism attached to the identity isogeny is the identity. -/
@[simp]
theorem toEllipticCurveGeomHom_id :
    (Isogeny.id W₁.toAffine).toEllipticCurveGeomHom = 𝟙 W₁.toEllipticCurveGeom.toCommGrp :=
  hom_ext_left _ (by simp)

/-- The homomorphism attached to a composite of isogenies is the composite of the homomorphisms. -/
@[simp]
theorem toEllipticCurveGeomHom_comp (ψ : Isogeny W₂.toAffine W₃.toAffine)
    (φ : Isogeny W₁.toAffine W₂.toAffine) :
    (ψ.comp φ).toEllipticCurveGeomHom = φ.toEllipticCurveGeomHom ≫ ψ.toEllipticCurveGeomHom :=
  hom_ext_left _ (by simp)

/-- The homomorphism attached to an isogeny of Weierstrass curves is an isogeny: it is finite, flat
and surjective. -/
instance isIsogeny_toEllipticCurveGeomHom (φ : Isogeny W₁.toAffine W₂.toAffine) :
    IsIsogeny φ.toEllipticCurveGeomHom := by
  have : Surjective φ.toProjModelHom.hom := inferInstance
  rw [isIsogeny_iff, toEllipticCurveGeomHom_hom_hom_hom_left]
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- **The degree of the homomorphism attached to an isogeny `φ` is the degree of `φ`.** -/
@[simp]
theorem degree_toEllipticCurveGeomHom (φ : Isogeny W₁.toAffine W₂.toAffine) (s : Spec (.of K)) :
    GroupScheme.degree φ.toEllipticCurveGeomHom.hom s = φ.degree := by
  have h : IsPullback (toEllipticCurveGeomIso W₁).hom φ.toEllipticCurveGeomHom.hom.hom.hom.left
      φ.toProjModelHom.hom (toEllipticCurveGeomIso W₂).hom := .of_horiz_isIso ⟨by simp⟩
  rw [GroupScheme.degree_eq_finrank, Scheme.Hom.finrank_of_isPullback _ _ _ _ h,
    finrank_toProjModelHom_hom]

/-- **Isogenies of Weierstrass curves are the isogenies of elliptic curves over `Spec K`**: the
bijection between isogenies `W₁ → W₂` and isogenies `E₁ ⟶ E₂` which sends `φ` to
`φ.toEllipticCurveGeomHom`. -/
noncomputable def equivEllipticCurveGeomIsogeny :
    Isogeny W₁.toAffine W₂.toAffine ≃
      {f : W₁.toEllipticCurveGeom.toCommGrp ⟶ W₂.toEllipticCurveGeom.toCommGrp // IsIsogeny f} :=
  .ofBijective (fun φ ↦ ⟨φ.toEllipticCurveGeomHom, inferInstance⟩) <| by
    refine ⟨fun φ ψ h ↦ ?_, fun ⟨f, hf⟩ ↦ ?_⟩
    · have h' := congrArg (fun f ↦ f.hom.hom.hom.left) (congrArg Subtype.val h)
      simp only [toEllipticCurveGeomHom_hom_hom_hom_left, Iso.cancel_iso_hom_left,
        Iso.cancel_iso_inv_right] at h'
      refine equivProjModelHom.injective (Subtype.ext (RegularProperCurveCat.hom_ext ?_))
      simpa using h'
    · -- the morphism `m` of projective models underlying `f` is dominant and preserves the zero
      -- sections, so it comes from an isogeny `W₁ → W₂`
      let m := (toEllipticCurveGeomIso W₁).inv ≫ f.hom.hom.hom.left ≫
        (toEllipticCurveGeomIso W₂).hom
      have : IsDominant m := inferInstance
      have : m.IsOver (Spec (.of K)) := ⟨by
        simp only [m, over_projModel, Category.assoc, toEllipticCurveGeomIso_hom_projModelOver,
          hom_hom_hom_left_comp_structureMap, Iso.inv_comp_eq]⟩
      have h0 : W₁.projModelZero ≫ m = W₂.projModelZero := by
        rw [← zero_toEllipticCurveGeomIso_hom W₁, ← zero_toEllipticCurveGeomIso_hom W₂]
        simp only [m, Category.assoc, Iso.hom_inv_id_assoc]
        rw [zero_comp_hom_hom_hom_left_assoc]
      refine ⟨equivProjModelHom.symm ⟨⟨m⟩, h0⟩, Subtype.ext (hom_ext_left _ ?_)⟩
      simp [← coe_equivProjModelHom_apply, m]

@[simp]
theorem coe_equivEllipticCurveGeomIsogeny_apply (φ : Isogeny W₁.toAffine W₂.toAffine) :
    (equivEllipticCurveGeomIsogeny φ :
      W₁.toEllipticCurveGeom.toCommGrp ⟶ W₂.toEllipticCurveGeom.toCommGrp) =
      φ.toEllipticCurveGeomHom :=
  (rfl)

/-- The homomorphism of the isogeny of Weierstrass curves attached to `f` is `f`. -/
@[simp]
theorem toEllipticCurveGeomHom_equivEllipticCurveGeomIsogeny_symm_apply
    (f : {f : W₁.toEllipticCurveGeom.toCommGrp ⟶ W₂.toEllipticCurveGeom.toCommGrp //
      IsIsogeny f}) :
    (equivEllipticCurveGeomIsogeny.symm f).toEllipticCurveGeomHom = f :=
  congrArg Subtype.val (equivEllipticCurveGeomIsogeny.apply_symm_apply f)

/-- Distinct isogenies of Weierstrass curves induce distinct homomorphisms. -/
theorem toEllipticCurveGeomHom_injective :
    Function.Injective (toEllipticCurveGeomHom (W₁ := W₁) (W₂ := W₂)) := fun _ _ h ↦
  equivEllipticCurveGeomIsogeny.injective (Subtype.ext h)

@[simp]
theorem toEllipticCurveGeomHom_inj {φ ψ : Isogeny W₁.toAffine W₂.toAffine} :
    φ.toEllipticCurveGeomHom = ψ.toEllipticCurveGeomHom ↔ φ = ψ :=
  toEllipticCurveGeomHom_injective.eq_iff

/-- **The kernel of an isogeny commutes with base change**: for a homomorphism of fields `f`, the
kernel of the base change of `φ` along `f` is the base change of the kernel of `φ`. -/
theorem kernelIdeal_toEllipticCurveGeomHom_map {L : Type u} [Field L]
    (φ : Isogeny W₁.toAffine W₂.toAffine) (f : K →+* L) :
    kernelIdeal (toEllipticCurveGeomHom (W₁ := W₁.map f) (W₂ := W₂.map f) (φ.map f)) =
      (kernelIdeal φ.toEllipticCurveGeomHom).comap ((toEllipticCurveGeomIso (W₁.map f)).hom ≫
        W₁.projModelBaseChange f ≫ (toEllipticCurveGeomIso W₁).inv) :=
  (comap_kernelIdeal (W₂.isPullback_toEllipticCurveGeomIso_hom_projModelBaseChange f)
    (W₂.zero_toEllipticCurveGeomIso_hom_projModelBaseChange f) _ _ (by
      simp [toProjModelHom_projModelBaseChange_assoc (W₁ := W₁) (W₂ := W₂)])).symm

section Points

variable [DecidableEq K] (φ : Isogeny W₁.toAffine W₂.toAffine)

/-- **The rational points of the kernel**: a rational point of `E₁` is sent to zero by the
homomorphism attached to `φ` if and only if the corresponding point of `W₁` lies in the kernel of
`φ`. -/
theorem comp_toEllipticCurveGeomHom_eq_one_iff
    (x : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk W₁.toEllipticCurveGeom.structureMap) :
    x ≫ φ.toEllipticCurveGeomHom.hom.hom.hom = 1 ↔
      Affine.Point.equivBaseChangeSelf _ (W₁.toEllipticCurveGeomPointsMulEquiv x).toAdd ∈
        φ.ker := by
  rw [mem_ker_iff_comp_toProjModelHom_eq_projModelZero, toAdd_toEllipticCurveGeomPointsMulEquiv,
    Equiv.symm_apply_apply, Over.OverMorphism.ext_iff, Over.comp_left,
    toEllipticCurveGeomHom_hom_hom_hom_left, hom_one_left,
    ← cancel_mono (toEllipticCurveGeomIso W₂).hom]
  simp

/-- The group of rational points of the kernel of the homomorphism attached to `φ` is cyclic if and
only if `φ.ker` is. -/
theorem isCyclic_ker_toEllipticCurveGeomHom_iff :
    IsCyclic (IsMonHom.monoidHom φ.toEllipticCurveGeomHom.hom.hom.hom
      (𝟙_ (Over (Spec (.of K))))).ker ↔ IsAddCyclic φ.ker := by
  -- the isomorphism between the groups of points restricts to one between the kernels
  let e := W₁.toEllipticCurveGeomPointsMulEquiv.toEquiv.trans
    (Multiplicative.toAdd.trans (Affine.Point.equivBaseChangeSelf W₁.toAffine).toEquiv)
  let e' : (IsMonHom.monoidHom φ.toEllipticCurveGeomHom.hom.hom.hom
      (𝟙_ (Over (Spec (.of K))))).ker ≃* Multiplicative φ.ker :=
    { toEquiv := (e.subtypeEquiv fun x ↦ by
        rw [MonoidHom.mem_ker, IsMonHom.monoidHom_apply, φ.comp_toEllipticCurveGeomHom_eq_one_iff]
        simp [e]).trans Multiplicative.ofAdd
      map_mul' := fun x y ↦ Multiplicative.toAdd.injective (Subtype.ext (by simp [e])) }
  rw [e'.isCyclic, isCyclic_multiplicative_iff]

end Points

end TauCeti.Isogeny
