/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Sphere

/-!
# The generators of the homology of spheres are natural in the coefficients

An orthonormal basis `b` of a real inner product space `E` of dimension `n + 1` identifies the
reduced homology `H~ₙ(S; R)` of the unit sphere `S` of `E` with the coefficient object `R`
(`TauCeti.reducedSingularHomologySphereIso`): in dimension one through the class `[b₀] - [-b₀]` of
the zero-sphere, and in higher dimensions by suspending through the Mayer–Vietoris connecting
morphism of the cover of `S` by the complements of the last basis vector and its antipode, with the
sign `(-1) ^ n` on the suspension step out of degree `n + 1`. These identifications are natural
in the coefficients: for a morphism `φ : R ⟶ R'`, the map `H~ₙ(S; R) ⟶ H~ₙ(S; R')` it induces
(`TauCeti.reducedSingularHomologyCoefficientMap`) corresponds to `φ` itself
(`TauCeti.reducedSingularHomologySphereIso_hom_coefficient_naturality`): the isomorphisms
`H~ₙ(S; R) ≅ R` and `H~ₙ(S; R') ≅ R'` selected by `b` turn the coefficient map of `φ`
into `φ`. So for module coefficients the class corresponding to `r : R` goes to the class
corresponding to `φ r`; for instance `TauCeti.uliftIntIso`, which sends `1` to `1`, carries the
generator selected by `b` with coefficients `ULift ℤ` to the one selected by `b` with
coefficients `ℤ`.

The proof is by induction on the dimension, through the suspension isomorphism
(`TauCeti.reducedSingularHomologySphereSuccIso_hom_coefficient_naturality`) and the
identification of the reduced homology of the zero-sphere
(`TauCeti.reducedSingularHomologySphereZeroIso_inv_coefficient_naturality`), using that the class
of a point and the reduced Mayer–Vietoris connecting morphism are natural in the coefficients.

## Main results

* `TauCeti.reducedSingularHomologySphereIso_hom_coefficient_naturality`: the generator selected by
  an orthonormal basis is natural in the coefficients.
* `TauCeti.reducedSingularHomologySphereSuccIso_hom_coefficient_naturality`: the suspension
  isomorphism is natural in the coefficients.

## References

* A. Hatcher, *Algebraic Topology*, Section 2.2 (the homology of spheres, Mayer–Vietoris
  sequences, and homology with coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits Metric Module AlgebraicTopology

universe w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {R R' : C}
  (φ : R ⟶ R') {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The identification of the reduced homology of the zero-sphere `{p, -p}` with the coefficients,
through the class `[-p] - [p]`, is natural in the coefficients. -/
@[reassoc]
lemma reducedSingularHomologySphereZeroIso_inv_coefficient_naturality (h : finrank ℝ E = 1)
    (p : sphere (0 : E) 1) :
    (reducedSingularHomologySphereZeroIso R h p).inv ≫
        (reducedSingularHomologyCoefficientMap φ 0).app (TopCat.of (sphere (0 : E) 1)) =
      φ ≫ (reducedSingularHomologySphereZeroIso R' h p).inv := by
  rw [← cancel_mono ((reducedSingularHomologyι R' 0).app (TopCat.of (sphere (0 : E) 1))),
    Category.assoc, Category.assoc, reducedSingularHomologyCoefficientMap_app_comp_ι,
    reducedSingularHomologySphereZeroIso_inv_ι_assoc, reducedSingularHomologySphereZeroIso_inv_ι,
    Preadditive.sub_comp, Preadditive.comp_sub,
    singularHomology₀Section_coefficient_naturality,
    singularHomology₀Section_coefficient_naturality]

/-- The identification of the reduced homology of the zero-sphere with the coefficients is natural
in the coefficients. -/
@[reassoc]
lemma reducedSingularHomologySphereZeroIso_hom_coefficient_naturality (h : finrank ℝ E = 1)
    (p : sphere (0 : E) 1) :
    (reducedSingularHomologyCoefficientMap φ 0).app (TopCat.of (sphere (0 : E) 1)) ≫
        (reducedSingularHomologySphereZeroIso R' h p).hom =
      (reducedSingularHomologySphereZeroIso R h p).hom ≫ φ := by
  rw [← cancel_epi (reducedSingularHomologySphereZeroIso R h p).inv,
    reducedSingularHomologySphereZeroIso_inv_coefficient_naturality_assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]

variable (p : sphere (0 : E) 1)

/-- The suspension isomorphism `H~ₖ₊₁(S) ≅ H~ₖ(S ∩ pᗮ)` of the reduced homology of spheres is
natural in the coefficients. -/
@[reassoc]
lemma reducedSingularHomologySphereSuccIso_hom_coefficient_naturality (k : ℕ) :
    (reducedSingularHomologyCoefficientMap φ (k + 1)).app (TopCat.of (sphere (0 : E) 1)) ≫
        (reducedSingularHomologySphereSuccIso R' p k).hom =
      (reducedSingularHomologySphereSuccIso R p k).hom ≫
        (reducedSingularHomologyCoefficientMap φ k).app
          (TopCat.of (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1)) := by
  rw [reducedSingularHomologySphereSuccIso_hom, reducedSingularHomologySphereSuccIso_hom,
    reducedSingularHomologyCoefficientMap_app_comp_ι_assoc]
  -- The suspension isomorphism composes the inclusion of reduced homology, whose target is
  -- written `((singularHomologyFunctor C (k + 1)).obj R).obj S`, with the Mayer–Vietoris
  -- connecting morphism, whose source is written `(TopCat.toSSet.obj S).homology R (k + 1)`. The
  -- two agree only after unfolding, so the reassociations and rewrites below are up to unfolding.
  erw [Category.assoc, Category.assoc, (reducedSingularHomologyCoefficientMap φ k).naturality,
    TopCat.reducedMayerVietorisδ_coefficient_naturality_assoc]
  rfl

/-- **The generator of the homology of a sphere selected by an orthonormal basis is natural in the
coefficients.** For an orthonormal basis `b` of `E`, indexed by `Fin (n + 1)`, the identification
`H~ₙ(S; R) ≅ R` of the reduced homology of the unit sphere of `E` selected by `b` carries the
coefficient map of `φ : R ⟶ R'` to `φ`. -/
@[reassoc]
theorem reducedSingularHomologySphereIso_hom_coefficient_naturality {n : ℕ}
    (b : OrthonormalBasis (Fin (n + 1)) ℝ E) :
    (reducedSingularHomologyCoefficientMap φ n).app (TopCat.of (sphere (0 : E) 1)) ≫
        (reducedSingularHomologySphereIso R' b).hom =
      (reducedSingularHomologySphereIso R b).hom ≫ φ := by
  induction n generalizing E with
  | zero =>
    rw [reducedSingularHomologySphereIso_zero, reducedSingularHomologySphereIso_zero]
    exact reducedSingularHomologySphereZeroIso_hom_coefficient_naturality φ _ _
  | succ n ih =>
    rw [reducedSingularHomologySphereIso_succ, reducedSingularHomologySphereIso_succ,
      Preadditive.smul_iso_hom, Preadditive.smul_iso_hom, Linear.comp_units_smul,
      Linear.units_smul_comp, Iso.trans_hom, Iso.trans_hom,
      reducedSingularHomologySphereSuccIso_hom_coefficient_naturality_assoc, ih, Category.assoc]

end TauCeti
