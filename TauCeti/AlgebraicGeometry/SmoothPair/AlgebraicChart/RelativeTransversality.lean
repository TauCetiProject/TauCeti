/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.NormalCrossings.Relative
public import TauCeti.AlgebraicGeometry.SmoothPair.AlgebraicChart.StrictNormalCrossings
import TauCeti.AlgebraicGeometry.AffineSpace.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

/-!
# Relative transversality of the branches of an algebraic chart

For an étale coordinate chart over a field, each nonempty selection of boundary components
cuts out a smooth stratum of the expected relative codimension. The proof compares the
specified components and all their intersections with the coordinate strata of affine space.
For the polynomial model this gives relative strict normal crossings of the product of the
first `r` coordinate variables.

## References

* A. J. de Jong, *Smoothness, semi-stability and alterations*, Publ. Math. IHÉS 83 (1996), 2.4.
-/

public section

namespace TauCeti.SmoothPair

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
  _root_.AlgebraicGeometry.Scheme.IdealSheafData

universe u

section Relative

open CategoryTheory

variable {K : Type u} [Field K] {R : CommRingCat.{u}} {σ : K →+* R} {I : Ideal R}
  (c : AlgebraicChart K σ I)

/-- The underlying scheme isomorphism from `Spec K[X_0, …, X_{n-1}]` to affine space. -/
private noncomputable def specIsoAffineSpace (K : Type u) [Field K] (n : ℕ) :
    Spec (.of (MvPolynomial (Fin n) K)) ≅ 𝔸(ULift.{u} (Fin n); Spec (.of K)) :=
  (Over.forget _).mapIso (AffineSpace.specMvPolynomialIsoAffineSpaceULift K (Fin n))

/-- The étale coordinate morphism `Spec R ⟶ 𝔸(ULift.{u} (Fin c.n); Spec K)` of a chart. -/
private noncomputable def coordMor :
    Spec R ⟶ 𝔸(ULift.{u} (Fin c.n); Spec (.of K)) :=
  Spec.map (CommRingCat.ofHom c.coord) ≫ (specIsoAffineSpace K c.n).hom

private theorem coordMor_over :
    coordMor c ≫ 𝔸(ULift.{u} (Fin c.n); Spec (.of K)) ↘ Spec (.of K) =
      Spec.map (CommRingCat.ofHom σ) := by
  have hw : (specIsoAffineSpace K c.n).hom ≫
      𝔸(ULift.{u} (Fin c.n); Spec (.of K)) ↘ Spec (.of K) =
      Spec.algebraMap K (MvPolynomial (Fin c.n) K) :=
    Over.w (AffineSpace.specMvPolynomialIsoAffineSpaceULift K (Fin c.n)).hom
  dsimp only [coordMor]
  rw [Category.assoc, hw, Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    MvPolynomial.algebraMap_eq, c.coord_comp_C]

private theorem smooth_coordMor : Smooth (coordMor c) := by
  have : Etale (Spec.map (CommRingCat.ofHom c.coord)) :=
    (HasRingHomProperty.Spec_iff (P := @Etale.{u})).mpr c.etale
  have : Etale (coordMor c) := by dsimp only [coordMor]; infer_instance
  infer_instance

/-- **The coordinate hyperplanes of a chart are relatively transverse over the ground field.** -/
theorem AlgebraicChart.isRelativeTransverse_sncData :
    c.sncData.IsRelativeTransverse (Spec.map (CommRingCat.ofHom σ)) := by
  have : Smooth (coordMor c) := smooth_coordMor c
  let emb : Fin c.r ↪ ULift.{u} (Fin c.n) :=
    ⟨fun i ↦ ULift.up (Fin.castLE c.le i), fun _ _ h ↦
      Fin.castLE_injective c.le (ULift.up_injective h)⟩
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
    change ((AffineSpace.coordHyperplaneSNCData (Spec (.of K)) Kset).comp (e i)).comap
      (coordMor c) = c.sncData.comp i
    rw [AffineSpace.coordHyperplaneSNCData_comp,
      AffineSpace.coordHyperplane_def, comap_ofIdealTop, Ideal.map_span, Set.image_singleton]
    have hpull : (coordMor c).appTop (AffineSpace.coord (Spec (.of K)) (e i).val) =
        (Scheme.ΓSpecIso R).inv (c.boundaryCoord i.down) := by
      dsimp only [coordMor, specIsoAffineSpace, e, emb, Equiv.ofBijective_apply]
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      exact (congrArg (Spec.map (CommRingCat.ofHom c.coord)).appTop
        (AffineSpace.specMvPolynomialIsoAffineSpaceULift_hom_left_appTop_coord K (Fin c.n)
          (Fin.castLE c.le i.down))).trans (by
        rw [c.boundaryCoord_def]
        exact congrArg (fun φ ↦ φ (MvPolynomial.X (Fin.castLE c.le i.down)))
          (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom c.coord)).symm)
    rw [hpull, AlgebraicChart.sncData_comp, Ideal.map_span, Set.image_singleton]
  rw [SNCData.isRelativeTransverse_iff]
  intro J hJ
  have hstr : ((AffineSpace.coordHyperplaneSNCData (Spec (.of K)) Kset).comap (coordMor c)).stratum
      (J.map e.toEmbedding) = c.sncData.stratum J := by
    rw [SNCData.stratum_def, SNCData.stratum_def, Finset.map_eq_image, Finset.iSup_finset_image]
    exact iSup_congr fun i ↦ iSup_congr fun _ ↦ hcomp i
  have h := hrel (J.map e.toEmbedding) hJ.map
  rwa [hstr, Finset.card_map] at h

end Relative

variable (K : Type u) [Field K]

open _root_.MvPolynomial in
/-- **Coordinate hyperplanes are relatively strict normal crossings** over the ground field. -/
theorem isRelativeStrictNormalCrossings_ofIdealTop_span_prod_X (n r : ℕ) (hr : r ≤ n) :
    (ofIdealTop
      ((Ideal.span {∏ i : Fin r, (X (Fin.castLE hr i) : MvPolynomial (Fin n) K)}).map
        (Scheme.ΓSpecIso (CommRingCat.of
          (MvPolynomial (Fin n) K))).inv.hom)).IsRelativeStrictNormalCrossings
      (Spec.map (CommRingCat.ofHom (C : K →+* MvPolynomial (Fin n) K))) :=
  by
    let c : AlgebraicChart K (C : K →+* (CommRingCat.of (MvPolynomial (Fin n) K)))
        (Ideal.span {∏ i : Fin r, X (Fin.castLE hr i)}) := modelAlgebraicChart K n r hr
    have hsm : Smooth (Spec.map (CommRingCat.ofHom (C : K →+* MvPolynomial (Fin n) K))) := by
      have := smooth_coordMor (R := .of (MvPolynomial (Fin n) K)) c
      rw [← coordMor_over (R := .of (MvPolynomial (Fin n) K)) c]
      infer_instance
    exact (isRelativeStrictNormalCrossings_iff _).mpr
      ⟨hsm, AlgebraicChart.sncData (R := .of (MvPolynomial (Fin n) K)) c,
        (AlgebraicChart.divisor_sncData (R := .of (MvPolynomial (Fin n) K)) c).symm,
        AlgebraicChart.isRelativeTransverse_sncData (R := .of (MvPolynomial (Fin n) K)) c⟩

end TauCeti.SmoothPair
