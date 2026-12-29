/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Smooth

/-!
# Étale atlases characterize smoothness of fixed relative dimension

An atlas on the points functor of a scheme over an affine base gives an open cover by schemes
étale over affine space. Consequently, for a separated, quasi-compact scheme over that base,
having an atlas of dimension `d` is equivalent to being smooth of relative dimension `d`.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.FunctorOfPoints

universe u

namespace TauCeti.CommAlgCat

variable {R : Type u} [CommRing R] {Y : Over (Spec (CommRingCat.of R))} {d : ℕ}

/-- If the canonical residue-field point of each point of a scheme lies in an étale chart
of dimension `d` from `S`, the scheme is smooth of relative dimension `d` over the base. -/
theorem smoothOfRelativeDimension_of_etaleCharts
    (S : Set (EtaleChart ((pointsFunctor R).obj Y) d))
    (hS : ∀ x : Y.left, ∃ c ∈ S, residuePoint Y x ∈ c.locus.obj (op (op (residueFieldAlg Y x)))) :
    SmoothOfRelativeDimension d Y.hom := by
  let 𝒰 : Y.left.OpenCover := Scheme.Cover.mkOfCovers S (fun c ↦ Spec (.of c.val.R))
    (fun c ↦ pointHom c.val.pt) (by
      intro x
      obtain ⟨c, hc, hx⟩ := hS x
      obtain ⟨φ, hφ⟩ := c.mem_locus_obj_iff.mp hx
      let j := (algSpec (CommRingCat.of R)).map φ.op
      have hmap : j.left ≫ pointHom c.pt = pointHom (residuePoint Y x) :=
        (pointHom_map c.pt φ).symm.trans
          (congrArg (pointHom (X := Y) (A := residueFieldAlg Y x)) hφ)
      let t := IsLocalRing.closedPoint (Y.left.residueField x)
      refine ⟨⟨c, hc⟩, j.left t, ?_⟩
      calc
        _ = (j.left ≫ pointHom c.pt) t := (Scheme.Hom.comp_apply _ _ _).symm
        _ = pointHom (residuePoint Y x) t := congrArg (fun f : _ ⟶ Y.left ↦ f t) hmap
        _ = Y.left.fromSpecResidueField x t :=
          congrArg (fun f : _ ⟶ Y.left ↦ f t) (pointHom_residuePoint (X := Y) x)
        _ = x := Scheme.fromSpecResidueField_apply x t)
    (fun c ↦ (isOpenImmersion_pointHom_iff c.val.pt).2 c.val.isOpenImmersion)
  refine IsZariskiLocalAtSource.of_openCover (P := @SmoothOfRelativeDimension d) 𝒰 fun (c : S) ↦ ?_
  let eval := MvPolynomial.aeval (R := R) c.val.coord
  let g := Spec.map (CommRingCat.ofHom eval.toRingHom)
  let p := Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin d) R)))
  have : Etale g := by
    dsimp only [g]
    rw [HasRingHomProperty.Spec_iff (P := @Etale), CommRingCat.hom_ofHom]
    exact c.val.etale_aeval
  have : SmoothOfRelativeDimension d p := by
    dsimp only [p]
    rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension d)]
    apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
    rw [CommRingCat.hom_ofHom, RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
    infer_instance
  have hcomp : SmoothOfRelativeDimension (0 + d) (g ≫ p) := inferInstance
  -- The composite of the two affine structure maps is the chart's structural map.
  have hgp : g ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R c.val.R)) := by
    have heval : eval.toRingHom.comp (algebraMap R (MvPolynomial (Fin d) R)) =
        algebraMap R c.val.R := eval.comp_algebraMap
    dsimp only [g, p]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, heval]
  rw [Nat.zero_add, hgp] at hcomp
  have hbase : SmoothOfRelativeDimension d ((algSpec (CommRingCat.of R)).obj (op c.val.R)).hom := by
    rwa [algSpec_obj_hom]
  -- The cover was defined using the underlying scheme morphisms of the chart points.
  change SmoothOfRelativeDimension d (pointHom c.val.pt ≫ Y.hom)
  exact (Over.w c.val.pt).symm ▸ hbase

/-- If the points functor of a scheme over an affine base has an atlas of dimension `d`,
its structure morphism is smooth of relative dimension `d`. -/
theorem smoothOfRelativeDimension_of_hasAtlas
    (h : HasAtlas ((pointsFunctor R).obj Y) d) : SmoothOfRelativeDimension d Y.hom := by
  obtain ⟨S, _, hS⟩ := h.exists_finite_charts
  exact smoothOfRelativeDimension_of_etaleCharts S fun x ↦
    hS (residueFieldAlg Y x) (Field.toIsField _) (residuePoint Y x)

/-- The points functor of a separated, quasi-compact scheme over an affine base has an atlas
of dimension `d` exactly when the scheme is smooth of relative dimension `d` over the base. -/
theorem hasAtlas_pointsFunctor_obj_iff [IsSeparated Y.hom] [QuasiCompact Y.hom] :
    HasAtlas ((pointsFunctor R).obj Y) d ↔ SmoothOfRelativeDimension d Y.hom :=
  ⟨smoothOfRelativeDimension_of_hasAtlas, fun h ↦ by
    let := h
    exact hasAtlas_pointsFunctor_obj d⟩

end TauCeti.CommAlgCat
