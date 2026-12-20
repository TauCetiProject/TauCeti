/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.NormalCrossings.Relative
public import TauCeti.AlgebraicGeometry.SmoothPair.AlgebraicChart.StrictNormalCrossings
public import TauCeti.AlgebraicGeometry.AffineSpace.Basic
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

/-!
# Relative transversality of the branches of an algebraic chart

For an étale coordinate chart over a field, each nonempty selection of boundary components
cuts out a smooth stratum of the expected relative codimension. The proof compares the
specified components and all their intersections with the coordinate strata of affine space.

## References

* A. J. de Jong, *Smoothness, semi-stability and alterations*, Publ. Math. IHÉS 83 (1996), 2.4.
-/

public section

namespace TauCeti.SmoothPair

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
  _root_.AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace AlgebraicChart

open CategoryTheory

variable {K : Type u} [Field K] {R : CommRingCat.{u}} {σ : K →+* R} {I : Ideal R}
  (c : AlgebraicChart K σ I)

/-- The étale coordinate morphism `Spec R ⟶ 𝔸(ULift.{u} (Fin c.n); Spec K)` of a chart. -/
noncomputable def coordMor :
    Spec R ⟶ 𝔸(ULift.{u} (Fin c.n); Spec (.of K)) :=
  Spec.map (CommRingCat.ofHom c.coord) ≫
    (AffineSpace.specMvPolynomialIsoAffineSpaceULift K (Fin c.n)).hom.left

/-- The coordinate map lies over the base scheme. -/
@[reassoc (attr := simp)]
theorem coordMor_over :
    coordMor c ≫ 𝔸(ULift.{u} (Fin c.n); Spec (.of K)) ↘ Spec (.of K) =
      Spec.map (CommRingCat.ofHom σ) := by
  erw [coordMor, Category.assoc, AffineSpace.specMvPolynomialIsoAffineSpaceULift_hom_left_over,
    Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    MvPolynomial.algebraMap_eq, c.coord_comp_C]

instance : Etale c.coordMor := by
  have : Etale (Spec.map (CommRingCat.ofHom c.coord)) :=
    (HasRingHomProperty.Spec_iff (P := @Etale.{u})).mpr c.etale
  let η : Spec (.of (MvPolynomial (Fin c.n) K)) ⟶ 𝔸(ULift.{u} (Fin c.n); Spec (.of K)) :=
    (AffineSpace.specMvPolynomialIsoAffineSpaceULift K (Fin c.n)).hom.left
  have : IsIso η := (Over.forget _).map_isIso _
  exact (inferInstance : Etale (Spec.map (CommRingCat.ofHom c.coord) ≫ η))

include c in
/-- An algebraic chart presents a smooth scheme over its ground field. -/
theorem smooth_spec_map : Smooth (Spec.map (CommRingCat.ofHom σ)) := by
  rw [← c.coordMor_over]
  infer_instance

/-- The coordinate morphism sends each coordinate to its specified function. -/
@[simp]
theorem coordMor_appTop_coord (j : Fin c.n) :
    c.coordMor.appTop (AffineSpace.coord (Spec (.of K)) (ULift.up j)) =
      (Scheme.ΓSpecIso R).inv (c.coord (MvPolynomial.X j)) := by
  erw [coordMor, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    AffineSpace.specMvPolynomialIsoAffineSpaceULift_hom_left_appTop_coord,
    Spec.map_appTop_ΓSpecIso_inv]
  simp

/-- **The coordinate hyperplanes of a chart are relatively transverse over the ground field.** -/
theorem isRelativeTransverse_sncData :
    c.sncData.IsRelativeTransverse (Spec.map (CommRingCat.ofHom σ)) := by
  let emb : Fin c.r ↪ ULift.{u} (Fin c.n) :=
    (Fin.castLEEmb c.le).trans Equiv.ulift.symm.toEmbedding
  let Kset : Finset (ULift.{u} (Fin c.n)) := Finset.univ.map emb
  have hrel := (AffineSpace.isRelativeTransverse_coordHyperplaneSNCData (Spec (.of K)) Kset).comap
    (coordMor c)
  rw [coordMor_over c, SNCData.isRelativeTransverse_iff] at hrel
  let e : c.sncData.ι ≃ Kset :=
    Equiv.ofBijective
      (fun i ↦ ⟨emb i.down, Finset.mem_map_of_mem emb (Finset.mem_univ _)⟩)
      ⟨fun _ _ h ↦ congrArg ULift.up (emb.injective (congrArg Subtype.val h)),
       fun ⟨_, hj⟩ ↦ let ⟨i, _, hi⟩ := Finset.mem_map.mp hj; ⟨ULift.up i, Subtype.ext hi⟩⟩
  have hcomp (i : c.sncData.ι) :
      ((AffineSpace.coordHyperplaneSNCData (Spec (.of K)) Kset).comap (coordMor c)).comp (e i) =
        c.sncData.comp i := by
    rw [SNCData.comp_comap, AffineSpace.coordHyperplaneSNCData_comp,
      AffineSpace.coordHyperplane_def, comap_ofIdealTop, Ideal.map_span, Set.image_singleton]
    have hpull : c.coordMor.appTop (AffineSpace.coord (Spec (.of K)) (e i).val) =
        (Scheme.ΓSpecIso R).inv (c.boundaryCoord i.down) := by
      rw [c.boundaryCoord_def]
      exact c.coordMor_appTop_coord (Fin.castLE c.le i.down)
    rw [hpull, sncData_comp, Ideal.map_span, Set.image_singleton]
  rw [SNCData.isRelativeTransverse_iff]
  intro J hJ
  have hstr : ((AffineSpace.coordHyperplaneSNCData (Spec (.of K)) Kset).comap (coordMor c)).stratum
      (J.map e.toEmbedding) = c.sncData.stratum J := by
    rw [SNCData.stratum_def, SNCData.stratum_def, Finset.map_eq_image, Finset.iSup_finset_image]
    exact iSup_congr fun i ↦ iSup_congr fun _ ↦ hcomp i
  have h := hrel (J.map e.toEmbedding) hJ.map
  rwa [hstr, Finset.card_map] at h

end AlgebraicChart

end TauCeti.SmoothPair
