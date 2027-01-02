/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.AlgHom
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.ProjectiveEmbedding.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.LinearAction
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SectionRing

import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import TauCeti.AlgebraicGeometry.Morphisms.Dominant.AffineChart

/-!
# Automorphisms act on the pole-divisor embedding by projective transformations

Let `F / k` be an algebraic function field, `z ∈ Fˣ` transcendental over `k`, and `D = (z)_∞` its
pole divisor. Let `σ` be a `k`-automorphism of `F` that preserves the linear equivalence class of
`D`, in the form `D = σ • D - div u` for some `u ∈ Fˣ`. The twist `∑ fₙ Xⁿ ↦ ∑ uⁿ σ(fₙ) Xⁿ`
(`TauCeti.Divisor.sectionRingTwist`) is then a graded automorphism of the section ring
`⨁ₙ L(nD)`, so it induces an automorphism of `Proj` of the section ring
(`TauCeti.AlgebraicGeometry.sectionRingTwistProjIso`).

Under the identification of `Proj` of the section ring with the two-chart model
(`TauCeti.AlgebraicGeometry.twoChartModel.sectionRingProjIso`), this automorphism is the
automorphism of the model induced by `σ`
(`TauCeti.AlgebraicGeometry.twoChartModel.homOfAlgHom_eq_sectionRingProjIso_inv_comp`). The
proof computes the pullback of rational functions on standard opens: on homogeneous localizations
the twist is `σ` (`TauCeti.Divisor.coe_sectionRingAwayEquiv_awayMap_sectionRingTwistGraded`),
and every standard open `D₊(s)` of `Proj` reads rational functions as elements of `F` compatibly
with the finite chart of the model
(`TauCeti.AlgebraicGeometry.twoChartModel.functionFieldEquiv_germToFunctionField_awayι`).

When the section ring is generated in degree one, the embedding of the model into the projective
space `Proj (Sym_k L(D))` (`TauCeti.AlgebraicGeometry.twoChartModel.toProjSymmetricAlgebra`) is
therefore **equivariant**: `σ` acts on the projective space by the projective transformation
induced by the linear automorphism `f ↦ u σ(f)` of `L(D)`
(`TauCeti.AlgebraicGeometry.twoChartModel.homOfAlgHom_comp_toProjSymmetricAlgebra`). For a
canonical divisor and the multiplier of a nonzero differential every automorphism satisfies the
hypothesis, which is how automorphisms of a curve of genus at least two act on its pluricanonical
models by projective transformations.

## Main results

All in the namespace `TauCeti.AlgebraicGeometry.twoChartModel`:

* `TauCeti.AlgebraicGeometry.twoChartModel.homOfAlgHom_eq_sectionRingProjIso_inv_comp`: the
  automorphism of the two-chart model induced by `σ` is the twist on `Proj` of the section ring of
  the pole divisor.
* `sectionRingTwistProjIso_hom_comp_sectionRingProjIso_hom_comp_toProjSymmetricAlgebra`: the
  embedding of `Proj` of the section ring by the sections of the pole divisor intertwines the twist
  on `Proj` with a projective transformation, for any `z ∈ Fˣ`.
* `TauCeti.AlgebraicGeometry.twoChartModel.homOfAlgHom_comp_toProjSymmetricAlgebra`: the
  embedding by the sections of the pole divisor intertwines `σ` with a projective transformation.
* `TauCeti.AlgebraicGeometry.twoChartModel.comp_toProjSymmetricAlgebra_eq_iff`: the morphism of
  the model induced by `σ` is the only endomorphism of the model that the embedding intertwines
  with this projective transformation.
* `symmetricAlgebraMapIso_image_range_toProjSymmetricAlgebra`:
  this projective transformation maps the embedded model onto itself.
* `toProjSymmetricAlgebra_comp_symmetricAlgebraMapIso_hom_eq_self_iff`:
  it restricts to the identity on the embedded model exactly when `σ = 1`.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955), 1–11,
  §2, first Lemma.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section III.5 and Appendix B.
-/

public section

open CategoryTheory HomogeneousLocalization

namespace TauCeti

open _root_.AlgebraicGeometry

universe u

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

namespace AlgebraicGeometry

open Divisor

variable (hF : IsFunctionField k F)

namespace twoChartModel

variable {z : Fˣ} (hzt : Transcendental k (z : F)) (σ : F ≃ₐ[k] F) (u : Fˣ)
  (hD : poles hF z = σ • poles hF z - principal hF u)

/-- **The automorphism of the two-chart model induced by `σ` is the twist on `Proj`.** If
`σ • D - D = div u` for the pole divisor `D = (z)_∞`, then under the identification of the
two-chart model with `Proj (⨁ₙ L(nD))`, the morphism of the model induced by `σ` is the
automorphism of `Proj` induced by the graded automorphism `∑ fₙ Xⁿ ↦ ∑ uⁿ σ(fₙ) Xⁿ` of the
section ring. -/
theorem homOfAlgHom_eq_sectionRingProjIso_inv_comp :
    homOfAlgHom hF hF z.ne_zero z.ne_zero hzt hzt σ.toAlgHom =
      (sectionRingProjIso hF z).inv ≫ (sectionRingTwistProjIso hF σ u hD).hom ≫
        (sectionRingProjIso hF z).hom := by
  set X := polesSectionOne hF z
  have hX : X ∈ sectionRingGrade (poles hF z) 1 := monomialDegreeOne_mem_sectionRingGrade _
  have hX0 : X ≠ 0 := polesSectionOne_ne_zero hF z
  set Φ := sectionRingTwistGraded hF σ u hD
  have hΦX : Φ X ∈ sectionRingGrade (poles hF z) 1 := Φ.map_mem hX
  have hΦX0 : Φ X ≠ 0 := sectionRingTwistGraded_ne_zero hF σ u hD hX0
  have := nonempty_image_awayι_comp_sectionRingProjIso_hom hF z hX one_pos hX0
  have := nonempty_image_awayι_comp_sectionRingProjIso_hom hF z hΦX one_pos hΦX0
  set τ := (sectionRingProjIso hF z).inv ≫ (sectionRingTwistProjIso hF σ u hD).hom ≫
    (sectionRingProjIso hF z).hom
  have hτ : (Proj.awayι _ (Φ X) hΦX one_pos ≫ (sectionRingProjIso hF z).hom) ≫ τ =
      Spec.map (CommRingCat.ofHom (Away.map Φ X)) ≫
        Proj.awayι _ X hX one_pos ≫ (sectionRingProjIso hF z).hom := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, sectionRingTwistProjIso_hom,
      Proj.awayι_comp_map_assoc]
  refine ((eq_homOfAlgHom_iff hF hF z.ne_zero z.ne_zero (hxt := hzt) (hx't := hzt) σ.toAlgHom
    τ).mpr fun w ↦ ?_).symm
  -- Both sides are ring maps `F → F`; it suffices to compare them on `𝒪_z`, whose fraction
  -- field is `F`.
  have := isFractionRing_holomorphyRing_setOf_mem hF hzt
  refine congr($(IsLocalization.ringHom_ext
    (nonZeroDivisors (holomorphyRing {P : Place k F | (z : F) ∈ P.integers}))
    (j := (RingHomClass.toRingHom (functionFieldEquiv hzt)).comp (τ.functionFieldMap.hom.comp
      (RingHomClass.toRingHom (functionFieldEquiv hzt).symm))) (k := RingHomClass.toRingHom σ)
    (RingHom.ext fun a ↦ ?_)) w)
  obtain ⟨b, rfl⟩ := (sectionRingAwayOneEquiv hF z).surjective a
  -- On `𝒪_z = A₍X₎`, compute through the charts `D₊(Φ X)` and `D₊(X)`, which `τ` relates.
  have hb := functionFieldEquiv_germToFunctionField_awayι hF hzt hX one_pos hX0 b
  simp only [RingHom.comp_apply, RingHom.coe_coe, Subalgebra.algebraMap_apply]
  rw [coe_sectionRingAwayOneEquiv, ← hb, AlgEquiv.symm_apply_apply,
    Scheme.Hom.functionFieldMap_germToFunctionField_of_comp_eq τ _ _ _ hτ b,
    functionFieldEquiv_germToFunctionField_awayι hF hzt hΦX one_pos hΦX0, hb]
  exact coe_sectionRingAwayEquiv_awayMap_sectionRingTwistGraded hX hX0 b

/-- **The twist on `Proj` is equivariant for the pole-divisor embedding.** Suppose the section
ring of the pole divisor `D = (z)_∞` is generated in degree one, so that the two-chart model embeds
into the projective space `Proj (Sym_k L(D))`
(`TauCeti.AlgebraicGeometry.twoChartModel.toProjSymmetricAlgebra`). If `σ • D - D = div u`, then
the composite of `TauCeti.AlgebraicGeometry.twoChartModel.sectionRingProjIso` with this embedding
intertwines the twist on `Proj (⨁ₙ L(nD))` with the projective transformation induced by the
linear automorphism `f ↦ u σ(f)` of `L(D)`. Unlike
`TauCeti.AlgebraicGeometry.twoChartModel.homOfAlgHom_comp_toProjSymmetricAlgebra`, this does not
need `z` to be transcendental over `k`. -/
theorem sectionRingTwistProjIso_hom_comp_sectionRingProjIso_hom_comp_toProjSymmetricAlgebra
    (hgen : ∀ n ≠ 0, riemannRochSpace (n • poles hF z) ≤ riemannRochSpace (poles hF z) ^ n) :
    (sectionRingTwistProjIso hF σ u hD).hom ≫ (sectionRingProjIso hF z).hom ≫
        toProjSymmetricAlgebra hF z hgen =
      (sectionRingProjIso hF z).hom ≫ toProjSymmetricAlgebra hF z hgen ≫
        (Proj.symmetricAlgebraMapIso k (riemannRochSpaceTwistEquiv σ hF u hD)).hom := by
  rw [toProjSymmetricAlgebra_def, Proj.symmetricAlgebraMapIso_hom, sectionRingTwistProjIso_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Proj.map_comp, ← Proj.map_comp]
  exact Proj.map_congr (sectionRingTwistGraded_comp_gradedLift hF σ u hD) _ _

/-- **Automorphisms act on the pole-divisor embedding by projective transformations.** Suppose
the section ring of the pole divisor `D = (z)_∞` is generated in degree one, so that the two-chart
model embeds into the projective space `Proj (Sym_k L(D))`
(`TauCeti.AlgebraicGeometry.twoChartModel.toProjSymmetricAlgebra`). If `σ • D - D = div u`, then
this embedding intertwines the automorphism of the model induced by `σ` with the projective
transformation induced by the linear automorphism `f ↦ u σ(f)` of `L(D)`. -/
theorem homOfAlgHom_comp_toProjSymmetricAlgebra
    (hgen : ∀ n ≠ 0, riemannRochSpace (n • poles hF z) ≤ riemannRochSpace (poles hF z) ^ n) :
    homOfAlgHom hF hF z.ne_zero z.ne_zero hzt hzt σ.toAlgHom ≫ toProjSymmetricAlgebra hF z hgen =
      toProjSymmetricAlgebra hF z hgen ≫
        (Proj.symmetricAlgebraMapIso k (riemannRochSpaceTwistEquiv σ hF u hD)).hom := by
  rw [homOfAlgHom_eq_sectionRingProjIso_inv_comp hF hzt σ u hD, Category.assoc, Category.assoc,
    sectionRingTwistProjIso_hom_comp_sectionRingProjIso_hom_comp_toProjSymmetricAlgebra,
    Iso.inv_hom_id_assoc]

/-- **A morphism of the model compatible with a twist is the morphism of its automorphism.**
Suppose the section ring of the pole divisor `D = (z)_∞` is generated in degree one, so that the
two-chart model embeds into `Proj (Sym_k L(D))`, and let `σ • D - D = div u`. An endomorphism `τ`
of the model satisfies `ι ∘ τ = P ∘ ι` for the embedding `ι` and the projective transformation `P`
induced by the twist `f ↦ u σ(f)` of `L(D)` exactly when `τ` is the morphism of the model induced
by `σ`. So when a group acts on the model compatibly with its projective action by twists, the
twist of a point determines the automorphism of the model by which the point acts. -/
theorem comp_toProjSymmetricAlgebra_eq_iff
    (hgen : ∀ n ≠ 0, riemannRochSpace (n • poles hF z) ≤ riemannRochSpace (poles hF z) ^ n)
    (τ : twoChartModel hF z.ne_zero ⟶ twoChartModel hF z.ne_zero) :
    τ ≫ toProjSymmetricAlgebra hF z hgen = toProjSymmetricAlgebra hF z hgen ≫
        (Proj.symmetricAlgebraMapIso k (riemannRochSpaceTwistEquiv σ hF u hD)).hom ↔
      τ = homOfAlgHom hF hF z.ne_zero z.ne_zero hzt hzt σ.toAlgHom := by
  rw [← homOfAlgHom_comp_toProjSymmetricAlgebra hF hzt σ u hD hgen]
  exact cancel_mono _

variable (hgen : ∀ n ≠ 0, riemannRochSpace (n • poles hF z) ≤ riemannRochSpace (poles hF z) ^ n)

/-- **The projective transformation of `σ` preserves the embedded model.** When the section ring
of `D = (z)_∞` is generated in degree one and `σ • D - D = div u`, the projective transformation
of `Proj (Sym_k L(D))` induced by `f ↦ u σ(f)` maps the image of the two-chart model onto
itself. -/
theorem symmetricAlgebraMapIso_image_range_toProjSymmetricAlgebra :
    (Proj.symmetricAlgebraMapIso k (riemannRochSpaceTwistEquiv σ hF u hD)).hom ''
        Set.range (toProjSymmetricAlgebra hF z hgen) =
      Set.range (toProjSymmetricAlgebra hF z hgen) := by
  let e := (sectionRingProjIso hF z).symm ≪≫ sectionRingTwistProjIso hF σ u hD ≪≫
    sectionRingProjIso hF z
  have he : e.hom ≫ toProjSymmetricAlgebra hF z hgen =
      toProjSymmetricAlgebra hF z hgen ≫
        (Proj.symmetricAlgebraMapIso k (riemannRochSpaceTwistEquiv σ hF u hD)).hom := by
    simp only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      sectionRingTwistProjIso_hom_comp_sectionRingProjIso_hom_comp_toProjSymmetricAlgebra,
      Iso.inv_hom_id_assoc]
  simpa only [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp] using
    range_eq_range_of_surjective _ _ e.hom he

include hzt in
/-- **The projective action on the embedded model is faithful.** When the section ring of
`D = (z)_∞` is generated in degree one and `σ • D - D = div u`, the projective transformation
of `Proj (Sym_k L(D))` induced by `f ↦ u σ(f)` restricts to the identity of the embedded
two-chart model exactly when `σ` is the identity. No assumption on `k` is needed. -/
theorem toProjSymmetricAlgebra_comp_symmetricAlgebraMapIso_hom_eq_self_iff :
    toProjSymmetricAlgebra hF z hgen ≫
        (Proj.symmetricAlgebraMapIso k (riemannRochSpaceTwistEquiv σ hF u hD)).hom =
      toProjSymmetricAlgebra hF z hgen ↔ σ = 1 := by
  rw [← homOfAlgHom_comp_toProjSymmetricAlgebra hF hzt σ u hD hgen, cancel_mono_id,
    homOfAlgHom_eq_id_iff]
  simpa only [AlgEquiv.aut_one, AlgEquiv.refl_toAlgHom] using
    AlgEquiv.coe_toAlgHom_injective.eq_iff (a := σ) (b := 1)

end twoChartModel

end AlgebraicGeometry

end TauCeti
