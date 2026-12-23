/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.AffineSpace.PolynomialGraph.MarkedComponent
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RationalPoint
import TauCeti.AlgebraicGeometry.RationalPoint.Basic

/-!
# Curves over the same field through smooth rational points

Let `Y` be a scheme over a field `k` and `y : Spec k ⟶ Y` a `k`-rational point lying in an open
neighbourhood `V ⊆ Y` smooth over `k`. For any open subset `U ⊆ Y` whose intersection with `V` is
dense in `V`, there exist an affine curve `C` smooth of relative dimension one and geometrically
integral over `k`, a `k`-rational point `c` of `C`, and a `k`-morphism `g : C ⟶ Y` sending `c` to
`y` such that `g⁻¹(U)` is nonempty and dense in `C`. The point `y` need not lie in `U`, and
nothing is assumed of `Y` away from `V`.

Unlike Bertini constructions over finite fields, the curve is produced over `k` itself with no
extension of scalars. The proof reduces to an integral affine étale chart centred at `y` via
`AlgebraicGeometry.Smooth.exists_etale_chart_of_section` and applies
`AlgebraicGeometry.Scheme.Hom.exists_marked_etale_curve`.

The theorem also records the residue fields at the marks. Since `c` is a section of the structure
morphism of `C`, which is `g` followed by that of `Y`, evaluation at `c` identifies `κ(c)` with `k`
(`TauCeti.AlgebraicGeometry.descResidueField_bijective_of_section`) and the map `κ(y) ⟶ κ(c)`
induced by `g` is bijective (`TauCeti.AlgebraicGeometry.residueFieldMap_bijective_of_section_comp`).
Composed with evaluation at `c`, that map is evaluation at `c ≫ g = y` (Mathlib's
`AlgebraicGeometry.Scheme.descResidueField_stalkClosedPointTo_comp`), so under the identifications
of `κ(c)` and `κ(y)` with `k` it is the identity of `k`. Over a finite field this is the input for
comparing Frobenius at `c` with Frobenius at `y`, with no power of Frobenius arising.

## Main results

* `AlgebraicGeometry.Scheme.Hom.exists_same_field_curve`: a smooth, geometrically integral affine
  curve over `k` through a smooth rational point meeting a prescribed dense open subset, with
  residue field `k` at the mark and a bijection of residue fields at the marks.

## References

* M. Kisin and R. Zhou, *Independence of ℓ for Frobenius conjugacy classes attached to abelian
  varieties*, arXiv:2103.09945v2, proofs of Corollary 5.2.7 (pp. 52–53) and Proposition 5.3.5
  (p. 54).
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

universe u

/-- **A curve over the same field through a smooth rational point.** Let `Y` be a scheme over a
field `k` with a `k`-rational point `y`, let `V ⊆ Y` be an open neighbourhood of `y` smooth over
`k`, and let `U ⊆ Y` be open with `U ∩ V` dense in `V`. Then there exist an affine curve `C` over
`k`, smooth of relative dimension one and geometrically integral, a `k`-rational point `c` of `C`,
and a `k`-morphism `g : C ⟶ Y` sending `c` to `y` such that `g⁻¹(U)` is nonempty and dense in
`C`.

At the marks, evaluation at `c` is a bijection `κ(c) ⟶ k`, and the residue-field map
`κ(y) ⟶ κ(c)` of `g` is bijective; composed with evaluation at `c` it is evaluation at `c ≫ g = y`
(`AlgebraicGeometry.Scheme.descResidueField_stalkClosedPointTo_comp`), so `g` induces the identity
of `k` on the residue fields at the marks. -/
theorem exists_same_field_curve {k : Type u} [Field k] {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k))
    (y : Spec (.of k) ⟶ Y) (hy : y ≫ f = 𝟙 _) (V : Y.Opens) (hyV : Set.range y ⊆ V)
    [Smooth (V.ι ≫ f)] (U : Y.Opens) (hU : Dense (V.ι ⁻¹ᵁ U : Set V.toScheme)) :
    ∃ (C : Scheme.{u}) (sC : C ⟶ Spec (.of k)) (g : C ⟶ Y) (c : Spec (.of k) ⟶ C),
      IsAffine C ∧ SmoothOfRelativeDimension 1 sC ∧ GeometricallyIntegral sC ∧
      g ≫ f = sC ∧ c ≫ sC = 𝟙 _ ∧ c ≫ g = y ∧
      (g ⁻¹ᵁ U : Set C).Nonempty ∧ Dense (g ⁻¹ᵁ U : Set C) ∧
      Function.Bijective (C.descResidueField (Scheme.stalkClosedPointTo c)) ∧
      Function.Bijective (g.residueFieldMap (c (IsLocalRing.closedPoint k))) := by
  let yV : Spec (.of k) ⟶ V.toScheme :=
    IsOpenImmersion.lift V.ι y (by rwa [Scheme.Opens.range_ι])
  have hyV_fac : yV ≫ V.ι = y := IsOpenImmersion.lift_fac _ _ _
  have hyV_sec : yV ≫ V.ι ≫ f = 𝟙 _ := by rw [← Category.assoc, hyV_fac, hy]
  obtain ⟨W, _, _, m, π, y₀, _, hπ, hy₀W, hy₀π⟩ :=
    Smooth.exists_etale_chart_of_section (V.ι ≫ f) yV hyV_sec
  have hUW : Dense (W.ι ⁻¹ᵁ (V.ι ⁻¹ᵁ U) : Set W.toScheme) := hU.preimage W.ι.isOpenMap
  obtain ⟨B, C, q, g₀, c, _, _, _, hg₀π, hcg₀, hcq, hsmooth, hgi, hne, hdense⟩ :=
    π.exists_marked_etale_curve y₀ hy₀π (W.ι ⁻¹ᵁ (V.ι ⁻¹ᵁ U)) hUW
  have hgf : (g₀ ≫ W.ι ≫ V.ι) ≫ f =
      q ≫ Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))) := by
    rw [Category.assoc, Category.assoc, ← hπ, ← MvPolynomial.algebraMap_eq, ← Category.assoc,
      hg₀π, Category.assoc, SpecMap_polynomialGraph_comp_SpecMap_algebraMap]
  have hcs : c ≫ q ≫ Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))) = 𝟙 _ := by
    rw [← Category.assoc, hcq, SpecMap_constantCoeff_comp_SpecMap_algebraMap]
  refine ⟨C, q ≫ Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))), g₀ ≫ W.ι ≫ V.ι, c,
    inferInstance, hsmooth, hgi, hgf, hcs, ?_, ?_, ?_,
    TauCeti.AlgebraicGeometry.descResidueField_bijective_of_section hcs,
    TauCeti.AlgebraicGeometry.residueFieldMap_bijective_of_section_comp (h := f) (by rwa [hgf]) _⟩
  · rw [← Category.assoc, hcg₀, ← Category.assoc, hy₀W, hyV_fac]
  · simpa only [Scheme.Hom.comp_preimage] using hne
  · simpa only [Scheme.Hom.comp_preimage] using hdense

end AlgebraicGeometry.Scheme.Hom
