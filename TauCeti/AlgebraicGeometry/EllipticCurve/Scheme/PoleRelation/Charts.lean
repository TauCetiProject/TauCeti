/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.PoleRelation.Coordinates

/-!
# Inverse images of the affine charts and their first coordinate
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TauCeti
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

universe u

namespace WeierstrassCurve

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (W : WeierstrassCurve R)
  (L : InvertibleSheaf X) (s : Fin 3 → Γ(L.obj, ⊤)) (φ : R →+* Γ(X, ⊤))
  (h : W.SectionEquation L s φ) (hcover : (⨆ i, L.obj.nonvanishingLocus (s i)) = ⊤)

/-- A homogeneous coordinate is invertible at the image of a point precisely where its
corresponding section generates the line bundle. -/
@[simp] theorem projModelMapOfSections_preimage_basicOpen (j : Fin 3) :
    W.projModelMapOfSections L s φ h hcover ⁻¹ᵁ
        Proj.basicOpen W.toProjective.grading (W.toProjective.coord j) =
      L.obj.nonvanishingLocus (s j) := by
  let Z := Proj.basicOpen W.toProjective.grading (W.toProjective.coord j)
  have hlocal (i : Fin 3) : L.obj.nonvanishingLocus (s i) ⊓
      (W.projModelMapOfSections L s φ h hcover ⁻¹ᵁ Z) =
      L.obj.nonvanishingLocus (s i) ⊓ L.obj.nonvanishingLocus (s j) := by
    let U := L.obj.nonvanishingLocus (s i)
    let a := (X.presheaf.map U.leTop.op).hom.comp φ
    have hi : IsUnit (L.sectionRatio s i i) := by simp
    have hpt : (W.projModelPoint a (h i) hi) ⁻¹ᵁ Z =
        PrimeSpectrum.basicOpen (L.sectionRatio s i j) := by
      ext x
      exact W.projModelPoint_mem_basicOpen_iff hi x j
    have hrestr : U.toSpecΓ ⁻¹ᵁ PrimeSpectrum.basicOpen (L.sectionRatio s i j) =
        U.toScheme.basicOpen (U.topIso.inv (L.sectionRatio s i j)) :=
      (Scheme.Hom.comp_preimage U.toScheme.toSpecΓ (Spec.map U.topIso.inv) _).trans
        ((congrArg (fun O ↦ U.toScheme.toSpecΓ ⁻¹ᵁ O)
          (SpecMap_preimage_basicOpen U.topIso.inv (L.sectionRatio s i j))).trans
          (U.toScheme.toSpecΓ_preimage_basicOpen _))
    rw [← Scheme.Opens.opensRange_ι (L.obj.nonvanishingLocus (s i)),
      ← Scheme.Hom.image_preimage_eq_opensRange_inf, ← Scheme.Hom.comp_preimage,
      W.ι_projModelMapOfSections, localProjModelMap, Scheme.Hom.comp_preimage, hpt,
      hrestr, Scheme.Opens.ι_image_basicOpen_topIso_inv,
      L.basicOpen_sectionRatio, Scheme.Opens.opensRange_ι]
  ext x
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcover.ge (Opens.mem_top x))
  have hx := congrArg (fun U : X.Opens ↦ x ∈ U) (hlocal i)
  change x ∈ (W.projModelMapOfSections L s φ h hcover ⁻¹ᵁ Z) ↔ x ∈ L.obj.nonvanishingLocus (s j)
  simpa only [Opens.mem_inf, hi, true_and] using Iff.of_eq hx

end WeierstrassCurve

namespace TauCeti.AlgebraicGeometry

variable {X : Scheme.{u}} (L : InvertibleSheaf X) (u : Γ(X, ⊤)) (z : Γ(L.obj, ⊤))
  (x : Γ(tensorPow L.obj 2, ⊤)) (y : Γ(tensorPow L.obj 3, ⊤))

/-- On the affine chart `Z ≠ 0`, the first coordinate ratio satisfies `(X/Z) z² = u x`
as an equality of sections of the second tensor power. -/
theorem sectionRatio_weierstrassPoleCoordinates_smul :
    let v := weierstrassPoleCoordinates u z x y
    let D := (tensorPow L.obj 3).nonvanishingLocus (v 2)
    (L.objTensorPow 3).sectionRatio v 2 0 •
      (tensorPow L.obj 2).presheaf.map D.leTop.op (tensorPowSection z 2) =
        (tensorPow L.obj 2).presheaf.map D.leTop.op (u • x) := by
  let M := L.objTensorPow 3
  let v := weierstrassPoleCoordinates u z x y
  let D := M.obj.nonvanishingLocus (v 2)
  let e := L.obj.presheaf.map D.leTop.op z
  have hD : D = L.obj.nonvanishingLocus z :=
    nonvanishingLocus_tensorPowSection z (by decide : 0 < 3)
  have he : D ≤ L.obj.nonvanishingLocus e := by
    rw [show L.obj.nonvanishingLocus e = _ from nonvanishingLocus_map D.leTop z]
    exact le_inf le_rfl hD.le
  have hepow (n : ℕ) (hn : 0 < n) : D ≤ (tensorPow L.obj n).nonvanishingLocus
      (tensorPowSection e n) := (nonvanishingLocus_tensorPowSection e hn).ge.trans' he
  obtain ⟨b, hb⟩ := surjective_smul_of_le_nonvanishingLocus (hepow 2 (by decide))
    ((tensorPow L.obj 2).presheaf.map D.leTop.op x)
  dsimp only at hb
  let ur := X.presheaf.map D.leTop.op u
  have h₀ : M.obj.presheaf.map D.leTop.op (v 0) = (ur * b) • tensorPowSection e 3 := by
    change (tensorPow L.obj 3).presheaf.map D.leTop.op
      (u • mulTensorPowSections x (tensorPowSection z 1)) = _
    rw [AlgebraicGeometry.Scheme.Modules.map_smul, map_mulTensorPowSections D.leTop x _,
      map_tensorPowSection D.leTop z 1, ← hb]
    have h₁ := mulTensorPowSections_smul_tensorPowSection e b 1 2 1
    simpa [e, ur, smul_smul] using congrArg (ur • ·) h₁
  have h₂ : M.obj.presheaf.map D.leTop.op (v 2) = tensorPowSection e 3 :=
    map_tensorPowSection _ z 3
  have hr := M.sectionRatio_smul v 2 0
  rw [M.sectionOnNonvanishing_def, M.sectionOnNonvanishing_def] at hr
  rw [h₂, h₀] at hr
  have hratio := injective_smul_of_le_nonvanishingLocus (hepow 3 (by decide)) hr
  change M.sectionRatio v 2 0 •
    (tensorPow L.obj 2).presheaf.map D.leTop.op (tensorPowSection z 2) = _
  rw [hratio, map_tensorPowSection D.leTop z 2, AlgebraicGeometry.Scheme.Modules.map_smul,
    ← hb, smul_smul]

/-- The first affine coordinate relation persists as an equality of sections on every base
change, including the closed fibre. -/
theorem pullback_sectionRatio_weierstrassPoleCoordinates_smul {Y : Scheme.{u}} (g : Y ⟶ X) :
    let v := weierstrassPoleCoordinates u z x y
    let D := (tensorPow L.obj 3).nonvanishingLocus (v 2)
    let V := g ⁻¹ᵁ D
    let M := tensorPow L.obj 2
    g.app D ((L.objTensorPow 3).sectionRatio v 2 0) •
      ((Scheme.Modules.pullback g).obj M).presheaf.map V.leTop.op
        (g.pullbackSections M ⊤ (tensorPowSection z 2)) =
      ((Scheme.Modules.pullback g).obj M).presheaf.map V.leTop.op
        (g.pullbackSections M ⊤ (u • x)) := by
  let v := weierstrassPoleCoordinates u z x y
  let D := (tensorPow L.obj 3).nonvanishingLocus (v 2)
  let M := tensorPow L.obj 2
  have hpb (t : Γ(M, ⊤)) := g.pullbackSections_restrict M ⊤ D.leTop t
  refine (congrArg (g.app D ((L.objTensorPow 3).sectionRatio v 2 0) • ·)
    (hpb (tensorPowSection z 2))).trans ?_
  exact ((g.pullbackSections M D).map_smulₛₗ _ _).symm.trans
    ((congrArg (g.pullbackSections M D)
      (sectionRatio_weierstrassPoleCoordinates_smul L u z x y)).trans (hpb (u • x)).symm)

end TauCeti.AlgebraicGeometry
