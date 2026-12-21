/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.AlgHom
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.ProjectiveEmbedding.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.LinearAction
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.SectionRing.Twist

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
with the finite chart of the model, by localizing further to `D₊(X s)`.

When the section ring is generated in degree one, the embedding of the model into the projective
space `Proj (Sym_k L(D))` (`TauCeti.AlgebraicGeometry.twoChartModel.toProjSymmetricAlgebra`) is
therefore **equivariant**: `σ` acts on the projective space by the projective transformation
induced by the linear automorphism `f ↦ u σ(f)` of `L(D)`
(`TauCeti.AlgebraicGeometry.twoChartModel.homOfAlgHom_comp_toProjSymmetricAlgebra`). For a
canonical divisor and the multiplier of a nonzero differential every automorphism satisfies the
hypothesis, which is how automorphisms of a curve of genus at least two act on its pluricanonical
models by projective transformations.

## Main definitions

* `TauCeti.AlgebraicGeometry.sectionRingTwistProjIso`: the isomorphism of projective spectra
  of section rings induced by the twist by `σ` and `u`.

## Main results

* `TauCeti.AlgebraicGeometry.twoChartModel.homOfAlgHom_eq_sectionRingProjIso_inv_comp`: the
  automorphism of the two-chart model induced by `σ` is the twist on `Proj` of the section ring of
  the pole divisor.
* `TauCeti.AlgebraicGeometry.twoChartModel.homOfAlgHom_comp_toProjSymmetricAlgebra`: the
  embedding by the sections of the pole divisor intertwines `σ` with a projective transformation.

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

variable (hF : IsFunctionField k F) (σ : F ≃ₐ[k] F) (u : Fˣ) {D D' : Divisor k F}
  (hD : D' = σ • D - principal hF u)

/-- **The twist by `σ` and `u` on projective spectra**: for `D' = σ • D - div u`, the isomorphism
`Proj (⨁ₙ L(nD')) ≅ Proj (⨁ₙ L(nD))` induced by the graded isomorphism
`∑ fₙ Xⁿ ↦ ∑ uⁿ σ(fₙ) Xⁿ` of section rings, whose inverse is the twist by `σ⁻¹` and
`σ⁻¹ (u⁻¹)`. -/
noncomputable def sectionRingTwistProjIso :
    Proj (sectionRingGrade D') ≅ Proj (sectionRingGrade D) :=
  Proj.mapIso (sectionRingTwistGraded hF σ u hD)
    (sectionRingTwistGraded hF σ⁻¹ (Units.map ((σ⁻¹ : F ≃ₐ[k] F) : F →* F) u⁻¹)
      (eq_inv_smul_sub_principal hF σ u hD))
    (fun p ↦ by rw [sectionRingTwistGraded_apply, sectionRingTwistGraded_apply,
      sectionRingTwist_sectionRingTwist_inv])
    (fun p ↦ by rw [sectionRingTwistGraded_apply, sectionRingTwistGraded_apply,
      sectionRingTwist_inv_sectionRingTwist])

/-- The isomorphism `TauCeti.AlgebraicGeometry.sectionRingTwistProjIso` is `Proj.map` of the
twist. -/
theorem sectionRingTwistProjIso_hom :
    (sectionRingTwistProjIso hF σ u hD).hom =
      Proj.map (sectionRingTwistGraded hF σ u hD)
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _ fun p ↦
          ⟨sectionRingTwist hF σ⁻¹ (Units.map ((σ⁻¹ : F ≃ₐ[k] F) : F →* F) u⁻¹)
            (eq_inv_smul_sub_principal hF σ u hD) p, by
          rw [sectionRingTwistGraded_apply, sectionRingTwist_sectionRingTwist_inv]⟩) :=
  Proj.mapIso_hom _ _ _ _

namespace twoChartModel

variable (z : Fˣ)

/-- The standard open `D₊(s)` of `Proj` of the section ring of `(z)_∞`, as an affine chart of the
two-chart model. -/
private noncomputable abbrev chart {n : ℕ} (s : sectionRing (poles hF z))
    (hs : s ∈ sectionRingGrade (poles hF z) n) (hn : 0 < n) :
    Spec (.of (Away (sectionRingGrade (poles hF z)) s)) ⟶ twoChartModel hF z.ne_zero :=
  Proj.awayι _ s hs hn ≫ (sectionRingProjIso hF z).hom

/-- The standard open of a nonzero homogeneous element is nonempty. -/
private theorem nonempty_chart {n : ℕ} {s : sectionRing (poles hF z)}
    (hs : s ∈ sectionRingGrade (poles hF z) n) (hn : 0 < n) (hs0 : s ≠ 0) :
    Nonempty (chart hF z s hs hn ''ᵁ ⊤) := by
  have := (sectionRingAwayEquiv hF hs hs0).toEquiv.nontrivial
  obtain ⟨x⟩ : Nonempty (Spec (.of (Away (sectionRingGrade (poles hF z)) s))) := inferInstance
  exact ⟨⟨_, x, trivial, rfl⟩⟩

variable {z} (hzt : Transcendental k (z : F))

/-- Reading the coordinate ring of an affine chart `Spec A ⟶ twoChartModel` in the function field
`F` of the model. -/
private noncomputable def chartToField {A : CommRingCat.{u}}
    (ι : Spec A ⟶ twoChartModel hF z.ne_zero)
    [IsOpenImmersion ι] [Nonempty (ι ''ᵁ ⊤)] : A →+* F :=
  (functionFieldEquiv hzt).toRingHom.comp ((Scheme.ΓSpecIso A).inv ≫ (ι.appIso ⊤).inv ≫
    (twoChartModel hF z.ne_zero).germToFunctionField (ι ''ᵁ ⊤)).hom

private theorem chartToField_apply {A : CommRingCat.{u}}
    (ι : Spec A ⟶ twoChartModel hF z.ne_zero) [IsOpenImmersion ι] [Nonempty (ι ''ᵁ ⊤)] (a : A) :
    chartToField hF hzt ι a = functionFieldEquiv hzt
      ((twoChartModel hF z.ne_zero).germToFunctionField (ι ''ᵁ ⊤)
        ((ι.appIso ⊤).inv ((Scheme.ΓSpecIso A).inv a))) :=
  rfl

/-- Compatible charts read functions compatibly. -/
private theorem chartToField_of_eq {A B : CommRingCat.{u}}
    (ιA : Spec A ⟶ twoChartModel hF z.ne_zero) [IsOpenImmersion ιA] [Nonempty (ιA ''ᵁ ⊤)]
    (ιB : Spec B ⟶ twoChartModel hF z.ne_zero) [IsOpenImmersion ιB] [Nonempty (ιB ''ᵁ ⊤)]
    (φ : B →+* A) (h : ιA = Spec.map (CommRingCat.ofHom φ) ≫ ιB) (b : B) :
    chartToField hF hzt ιB b = chartToField hF hzt ιA (φ b) := by
  have := Scheme.Hom.functionFieldMap_germToFunctionField_of_comp_eq (𝟙 _) ιA ιB
    (CommRingCat.ofHom φ)
    (by rw [Category.comp_id, h]) b
  rw [Scheme.Hom.functionFieldMap_id] at this
  rw [chartToField_apply, chartToField_apply]
  exact congrArg (functionFieldEquiv hzt) this

/-- A dominant endomorphism `τ` of the model compatible with charts acts on the functions they
read compatibly. -/
private theorem functionFieldMap_chartToField {A B : CommRingCat.{u}}
    (τ : twoChartModel hF z.ne_zero ⟶ twoChartModel hF z.ne_zero) [IsDominant τ]
    (ιA : Spec A ⟶ twoChartModel hF z.ne_zero) [IsOpenImmersion ιA] [Nonempty (ιA ''ᵁ ⊤)]
    (ιB : Spec B ⟶ twoChartModel hF z.ne_zero) [IsOpenImmersion ιB] [Nonempty (ιB ''ᵁ ⊤)]
    (φ : B →+* A) (h : ιA ≫ τ = Spec.map (CommRingCat.ofHom φ) ≫ ιB) (b : B) :
    functionFieldEquiv hzt (τ.functionFieldMap
        ((functionFieldEquiv hzt).symm (chartToField hF hzt ιB b))) =
      chartToField hF hzt ιA (φ b) := by
  rw [chartToField_apply, chartToField_apply, AlgEquiv.symm_apply_apply]
  exact congrArg (functionFieldEquiv hzt)
    (Scheme.Hom.functionFieldMap_germToFunctionField_of_comp_eq τ ιA ιB (CommRingCat.ofHom φ) h b)

/-- The finite chart reads functions as themselves. -/
private theorem chartToField_ιFinite (a : holomorphyRing {P : Place k F | (z : F) ∈ P.integers}) :
    chartToField hF hzt (ιFinite hF z.ne_zero) a = a := by
  rw [chartToField_apply, functionFieldEquiv_germToFunctionField, finiteChartSectionsEquiv_apply,
    Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]

/-- `TauCeti.Divisor.sectionRingAwayOneEquiv` is the general identification
`TauCeti.Divisor.sectionRingAwayEquiv` at `X`. -/
private theorem coe_sectionRingAwayOneEquiv
    (w : Away (sectionRingGrade (poles hF z)) (polesSectionOne hF z)) :
    (sectionRingAwayOneEquiv hF z w : F) =
      sectionRingAwayEquiv hF (monomialDegreeOne_mem_sectionRingGrade _)
        (polesSectionOne_ne_zero hF z) w := by
  obtain ⟨r, g, hg, rfl⟩ := Away.mk_surjective _ (monomialDegreeOne_mem_sectionRingGrade _) w
  rw [sectionRingAwayOneEquiv_mk hF z r g (by simpa using hg), sectionRingAwayEquiv_mk]
  simp [coe_monomialDegreeOne]

/-- On `D₊(X)`, functions are read as in `TauCeti.Divisor.sectionRingAwayEquiv`. -/
private theorem chartToField_chart_polesSectionOne
    (w : Away (sectionRingGrade (poles hF z)) (polesSectionOne hF z)) :
    haveI := nonempty_chart hF z (monomialDegreeOne_mem_sectionRingGrade _) one_pos
      (polesSectionOne_ne_zero hF z)
    chartToField hF hzt (chart hF z _ (monomialDegreeOne_mem_sectionRingGrade _) one_pos) w =
      sectionRingAwayEquiv hF (monomialDegreeOne_mem_sectionRingGrade _)
        (polesSectionOne_ne_zero hF z) w := by
  have := nonempty_chart hF z (monomialDegreeOne_mem_sectionRingGrade _) one_pos
    (polesSectionOne_ne_zero hF z)
  have h : chart hF z _ (monomialDegreeOne_mem_sectionRingGrade _) one_pos =
      Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom (sectionRingAwayOneEquiv hF z).symm)) ≫
        ιFinite hF z.ne_zero := by
    rw [← cancel_mono (sectionRingProjIso hF z).inv, Category.assoc, Category.assoc,
      Iso.hom_inv_id, Category.comp_id, ιFinite_sectionRingProjIso_inv,
      sectionRingProjFiniteChartIso_inv_ι, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
    convert (Category.id_comp _).symm
    rw [← Spec.map_id]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun a ↦ ?_)
    simp
  have hw := chartToField_of_eq hF hzt _ _ _ h (sectionRingAwayOneEquiv hF z w)
  rw [chartToField_ιFinite, RingHom.coe_coe, AlgEquiv.symm_apply_apply] at hw
  rw [← hw, coe_sectionRingAwayOneEquiv]

/-- **Every standard open reads functions as `TauCeti.Divisor.sectionRingAwayEquiv`.** -/
private theorem chartToField_chart {n : ℕ} {s : sectionRing (poles hF z)}
    (hs : s ∈ sectionRingGrade (poles hF z) n) (hn : 0 < n) (hs0 : s ≠ 0)
    (w : Away (sectionRingGrade (poles hF z)) s) :
    haveI := nonempty_chart hF z hs hn hs0
    chartToField hF hzt (chart hF z s hs hn) w = sectionRingAwayEquiv hF hs hs0 w := by
  set X := polesSectionOne hF z
  have hX : X ∈ sectionRingGrade (poles hF z) 1 := monomialDegreeOne_mem_sectionRingGrade _
  have hX0 : X ≠ 0 := polesSectionOne_ne_zero hF z
  have hx : X * s ∈ sectionRingGrade (poles hF z) (1 + n) := SetLike.mul_mem_graded hX hs
  have hx0 : X * s ≠ 0 := mul_ne_zero hX0 hs0
  have hxn : 0 < 1 + n := by omega
  have := nonempty_chart hF z hs hn hs0
  have := nonempty_chart hF z hX one_pos hX0
  have := nonempty_chart hF z hx hxn hx0
  -- The standard open `D₊(X s)` does not depend on the degree in which `X s` is homogeneous.
  have hdeg {m m' : ℕ} (h : X * s ∈ sectionRingGrade (poles hF z) m)
      (h' : X * s ∈ sectionRingGrade (poles hF z) m') (hm : 0 < m) (hm' : 0 < m') :
      Proj.awayι _ (X * s) h hm = Proj.awayι _ (X * s) h' hm' := by
    obtain rfl := DirectSum.degree_eq_of_mem_mem _ h h' hx0
    rfl
  have hXx : chart hF z _ hx hxn =
      Spec.map (CommRingCat.ofHom (awayMap _ hs rfl)) ≫ chart hF z X hX one_pos := by
    rw [chart, chart, ← Category.assoc, Proj.SpecMap_awayMap_awayι]
  have hsx : chart hF z _ hx hxn =
      Spec.map (CommRingCat.ofHom (awayMap _ hX (mul_comm X s))) ≫ chart hF z s hs hn := by
    rw [chart, chart, ← Category.assoc, Proj.SpecMap_awayMap_awayι]
    exact congrArg (· ≫ _) (hdeg _ _ _ _)
  -- On `D₊(X s)` both readings agree, since they agree on `A₍X₎` and `A₍X s₎` is a localization
  -- of `A₍X₎`.
  have key : chartToField hF hzt (chart hF z _ hx hxn) =
      (holomorphyRing _).val.toRingHom.comp (sectionRingAwayEquiv hF hx hx0).toRingHom := by
    let := (awayMap (sectionRingGrade (poles hF z)) hs (rfl : X * s = X * s)).toAlgebra
    have := Away.isLocalization_mul hX hs (rfl : X * s = X * s) one_ne_zero
    refine IsLocalization.ringHom_ext (Submonoid.powers (Away.isLocalizationElem hX hs))
      (RingHom.ext fun b ↦ ?_)
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.algebraMap_toAlgebra,
      ← chartToField_of_eq hF hzt _ _ _ hXx,
      chartToField_chart_polesSectionOne]
    exact (coe_sectionRingAwayEquiv_awayMap hF hX hX0 hs rfl hx hx0 b).symm
  rw [chartToField_of_eq hF hzt _ _ _ hsx, key]
  exact coe_sectionRingAwayEquiv_awayMap hF hs hs0 hX (mul_comm X s) hx hx0 w

variable (σ : F ≃ₐ[k] F) (u : Fˣ) (hD : poles hF z = σ • poles hF z - principal hF u)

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
  have hΦX0 : Φ X ≠ 0 := fun h ↦ hX0 <| by
    have h' : sectionRingTwist hF σ u hD X = 0 := by rw [← sectionRingTwistGraded_apply]; exact h
    rw [← sectionRingTwist_inv_sectionRingTwist hF σ u hD X, h', map_zero]
  have := nonempty_chart hF z hX one_pos hX0
  have := nonempty_chart hF z hΦX one_pos hΦX0
  set τ := (sectionRingProjIso hF z).inv ≫ (sectionRingTwistProjIso hF σ u hD).hom ≫
    (sectionRingProjIso hF z).hom
  have hτ : chart hF z (Φ X) hΦX one_pos ≫ τ =
      Spec.map (CommRingCat.ofHom (Away.map Φ X)) ≫ chart hF z X hX one_pos := by
    rw [chart, chart, Category.assoc, Iso.hom_inv_id_assoc, sectionRingTwistProjIso_hom,
      Proj.awayι_comp_map_assoc]
  refine ((eq_homOfAlgHom_iff hF hF z.ne_zero z.ne_zero (hxt := hzt) (hx't := hzt) σ.toAlgHom
    τ).mpr fun w ↦ ?_).symm
  -- Both sides are ring maps `F → F`; it suffices to compare them on `𝒪_z`, whose fraction
  -- field is `F`.
  have := isFractionRing_holomorphyRing_setOf_mem hF hzt
  refine congr($(IsLocalization.ringHom_ext
    (nonZeroDivisors (holomorphyRing {P : Place k F | (z : F) ∈ P.integers}))
    (j := (functionFieldEquiv hzt).toRingHom.comp (τ.functionFieldMap.hom.comp
      (functionFieldEquiv hzt).symm.toRingHom)) (k := σ.toRingHom)
    (RingHom.ext fun a ↦ ?_)) w)
  obtain ⟨b, rfl⟩ := (sectionRingAwayOneEquiv hF z).surjective a
  have hb : (sectionRingAwayOneEquiv hF z b : F) =
      chartToField hF hzt (chart hF z X hX one_pos) b := by
    rw [chartToField_chart_polesSectionOne, coe_sectionRingAwayOneEquiv]
  change functionFieldEquiv hzt (τ.functionFieldMap ((functionFieldEquiv hzt).symm
    (sectionRingAwayOneEquiv hF z b : F))) = σ (sectionRingAwayOneEquiv hF z b : F)
  rw [hb, functionFieldMap_chartToField hF hzt τ _ _ _ hτ, chartToField_chart,
    chartToField_chart_polesSectionOne]
  exact coe_sectionRingAwayEquiv_awayMap_sectionRingTwistGraded hX hX0 hΦX hΦX0 b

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
        (Proj.symmetricAlgebraMapIso k (riemannRochSpaceTwistEquiv hF σ u hD)).hom := by
  rw [homOfAlgHom_eq_sectionRingProjIso_inv_comp hF hzt σ u hD, toProjSymmetricAlgebra_def,
    Proj.symmetricAlgebraMapIso_hom, sectionRingTwistProjIso_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, riemannRochSpaceTwistEquiv_toLinearMap]
  rw [← Proj.map_comp, ← Proj.map_comp]
  exact congrArg ((sectionRingProjIso hF z).inv ≫ ·)
    (Proj.map_congr (sectionRingTwistGraded_comp_gradedLift hF σ u hD) _ _)

end twoChartModel

end AlgebraicGeometry

end TauCeti
