/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.VariableChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-!
# The projective Weierstrass model

For a Weierstrass curve `W` over a commutative ring `R`, the projective Weierstrass model is the
scheme over `R` cut out by the cubic

`Y²Z + a₁XYZ + a₃YZ² = X³ + a₂X²Z + a₄XZ² + a₆Z³`

in homogeneous coordinates `[X : Y : Z]`. It is constructed here as the `Proj` of the graded
homogeneous coordinate ring `WeierstrassCurve.Projective.CoordinateRing W`. No ellipticity
hypothesis is needed for the construction, for properness, or for the zero section `[0 : 1 : 0]`;
ellipticity enters only for smoothness.

The zero section is defined on the standard affine chart `D₊(Y)`, where it is the point
`X/Y = Z/Y = 0`.

An admissible change of variables `C` induces an isomorphism `projModel (C • W) ≅ projModel W`
over `Spec R` carrying the zero section to the zero section: `Proj` of the graded isomorphism of
homogeneous coordinate rings `WeierstrassCurve.Projective.variableChangeEquiv W C`.

## Main definitions

* `WeierstrassCurve.projModel W`: the projective Weierstrass model, a scheme.
* `WeierstrassCurve.projModelOver W`: its structure morphism to `Spec R`, which makes
  `projModel W` a scheme over `Spec R`.
* `WeierstrassCurve.projModelZero W`: the zero section `[0 : 1 : 0]`, a morphism
  `Spec R ⟶ projModel W`, defined on the standard affine chart `D₊(Y)`.
* `WeierstrassCurve.projModelVariableChangeIso W C`: the isomorphism
  `projModel (C • W) ≅ projModel W` induced by a change of variables `C`.

## Main results

* `WeierstrassCurve.isProper_projModelOver`: the projective Weierstrass model is proper over the
  base.
* `WeierstrassCurve.projModelOver_eq_toSpecCoeff`: the structure morphism is the coefficient map
  `Proj.toSpecCoeff` of the homogeneous coordinate ring.
* `WeierstrassCurve.isSeparated_projModel` and
  `WeierstrassCurve.valuativeCriterionExistence_projModel`: as a proper scheme over `Spec R`, the
  projective Weierstrass model is separated and satisfies the existence part of the valuative
  criterion.
* `WeierstrassCurve.compactSpace_projModel`: the projective Weierstrass model is quasi-compact.
* `WeierstrassCurve.isNoetherian_projModel`: over a Noetherian ring, the projective Weierstrass
  model is a Noetherian scheme.
* `WeierstrassCurve.projModelZero_projModelOver`: the zero section is a section of the structure
  morphism.
* `WeierstrassCurve.awayι_projModelOver`: on a standard affine chart, the structure morphism is
  `Spec` of the structure map of the chart.
* `WeierstrassCurve.projModelZero_map`: `Proj.map F` of a graded ring homomorphism `F` of
  homogeneous coordinate rings carries the zero section to the zero section, over `Spec φ`, when
  evaluating `F a` at `[0 : 1 : 0]` gives `cⁿ` times `φ` of the value of `a` for `a` of degree `n`.
* `WeierstrassCurve.projModelVariableChangeIso_one` and
  `WeierstrassCurve.projModelVariableChangeIso_mul`: the isomorphisms induced by changes of
  variables are compatible with the identity and with products.
* `WeierstrassCurve.exists_eq_comp_projModelVariableChangeIso_mul_hom`: relations by changes of
  variables between morphisms into projective models compose;
  `WeierstrassCurve.exists_eq_comp_projModelVariableChangeIso_hom_of_eq` transports them along
  equalities of Weierstrass curves.
* `WeierstrassCurve.projModelVariableChangeIso_hom_projModelOver` and
  `WeierstrassCurve.projModelZero_projModelVariableChangeIso_hom`: the isomorphism induced by a
  change of variables lies over `Spec R` and preserves the zero section.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 2.2.
* P. Deligne and M. Rapoport, *Les schémas de modules de courbes elliptiques*, II.1.

## Provenance

`isNoetherian_projModel` is adapted from AINTLIB (`github.com/CBirkbeck/AINTLIB`, Apache-2.0) at
commit `c3415f32a313e19ace43e05479aeaa0d56ca287a`, directory
`projects/ModularCurves/ModularCurves/EllipticCurve/`: the unnamed instance
`IsLocallyNoetherian universalCurve` in `PointsDictionary.lean` and its universe-polymorphic
counterpart `IsLocallyNoetherian (projModel universalWeierstrassLocU)` in `GroupLawAxioms.lean`.
The source proves that the universal Weierstrass curve over `ℤ[a₁, a₂, a₃, a₄, a₆][Δ⁻¹]` is
locally Noetherian. Here every Weierstrass curve over every Noetherian ring is treated, and the
model is shown to be a Noetherian scheme: it is also quasi-compact, by `compactSpace_projModel`.
-/

public section

open CategoryTheory AlgebraicGeometry MvPolynomial

universe u

namespace WeierstrassCurve

variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)

/-- The **projective Weierstrass model** of `W`: the projective cubic
`Y²Z + a₁XYZ + a₃YZ² = X³ + a₂X²Z + a₄XZ² + a₆Z³` over `R`, as the `Proj` of the homogeneous
coordinate ring `R[X, Y, Z] ⧸ (W(X, Y, Z))` graded by total degree. -/
noncomputable abbrev projModel : Scheme.{u} :=
  Proj W.toProjective.grading

/-- The structure morphism `projModel W ⟶ Spec R` of the projective Weierstrass model: the
structure morphism of `Proj` to the spectrum of the degree-zero part, which is `R`. -/
noncomputable def projModelOver : W.projModel ⟶ Spec (.of R) :=
  Proj.toSpecZero W.toProjective.grading ≫
    Spec.map W.toProjective.gradingZeroEquiv.toRingEquiv.toCommRingCatIso.hom

/-- The projective Weierstrass model is proper over its base. -/
instance isProper_projModelOver : IsProper W.projModelOver := by
  unfold projModelOver
  infer_instance

/-- The projective Weierstrass model is a scheme over `Spec R` through its structure morphism
`projModelOver`. -/
noncomputable instance : W.projModel.Over (Spec (.of R)) where
  hom := W.projModelOver

/-- The structure morphism of the projective Weierstrass model as a scheme over `Spec R` is
`projModelOver`. -/
@[simp]
theorem over_projModel : W.projModel ↘ Spec (.of R) = W.projModelOver :=
  (rfl)

/-- The structure morphism of the projective Weierstrass model is the coefficient structure map
`Proj.toSpecCoeff` of its homogeneous coordinate ring, an algebra over `R`. -/
theorem projModelOver_eq_toSpecCoeff :
    W.projModelOver = Proj.toSpecCoeff W.toProjective.grading := by
  rw [projModelOver, Proj.toSpecCoeff_def]
  congr 2
  ext r
  simp

/-- The projective Weierstrass model is proper over `Spec R`, as a scheme over `Spec R`. -/
instance isProper_over_projModel : IsProper (W.projModel ↘ Spec (.of R)) :=
  inferInstanceAs (IsProper W.projModelOver)

/-- The projective Weierstrass model is a separated scheme, being proper over `Spec R`. -/
instance isSeparated_projModel : W.projModel.IsSeparated :=
  ⟨by rw [← Limits.terminal.comp_from (W.projModel ↘ Spec (.of R))]; infer_instance⟩

/-- The structure morphism of the projective Weierstrass model satisfies the existence part of the
valuative criterion, being proper. -/
theorem valuativeCriterionExistence_projModel :
    ValuativeCriterion.Existence (W.projModel ↘ Spec (.of R)) :=
  (UniversallyClosed.eq_valuativeCriterion ▸
    (inferInstance : UniversallyClosed (W.projModel ↘ Spec (.of R)))).1

/-- The structure morphisms of equal Weierstrass curves agree through the identification of their
projective models. -/
@[reassoc (attr := simp)]
theorem eqToHom_projModelOver {W₁ W₂ : WeierstrassCurve R} (h : W₁ = W₂) :
    eqToHom (congrArg projModel h) ≫ W₂.projModelOver = W₁.projModelOver := by
  subst h
  simp

/-- The projective Weierstrass model is quasi-compact. -/
instance compactSpace_projModel : CompactSpace W.projModel :=
  QuasiCompact.compactSpace_of_compactSpace W.projModelOver

/-- Over a Noetherian ring, the projective Weierstrass model is a Noetherian scheme. -/
instance isNoetherian_projModel [IsNoetherianRing R] : IsNoetherian W.projModel where
  toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian W.projModelOver
  toCompactSpace := inferInstance

/-- On a standard affine chart `D₊(f)`, the structure morphism of the projective model is `Spec` of
the structure map `R → A_(f)`, through the degree-zero part of the homogeneous coordinate ring. -/
@[reassoc]
theorem awayι_projModelOver {f : W.toProjective.CoordinateRing} {m : ℕ}
    (f_deg : f ∈ W.toProjective.grading m) (hm : 0 < m) :
    Proj.awayι W.toProjective.grading f f_deg hm ≫ W.projModelOver =
      Spec.map (CommRingCat.ofHom ((HomogeneousLocalization.fromZeroRingHom _ _).comp
        (algebraMap R (W.toProjective.grading 0)))) := by
  rw [projModelOver, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  congr 1
  ext r
  simp

/-- The point `[0 : 1 : 0]` on the standard affine chart `D₊(Y)` of the projective model:
evaluation of the degree-zero part of the localization away from `Y` at `X/Y = Z/Y = 0`. -/
private noncomputable def awayYEvalZero :
    HomogeneousLocalization.Away W.toProjective.grading (W.toProjective.coord 1) →+* R :=
  HomogeneousLocalization.Away.lift _ W.toProjective.evalZero.toRingHom
    (f := W.toProjective.coord 1) (by simp)

/-- The **zero section** `[0 : 1 : 0]` of the projective Weierstrass model, a morphism
`Spec R ⟶ projModel W` through the standard affine chart `D₊(Y)`. -/
noncomputable def projModelZero : Spec (.of R) ⟶ W.projModel :=
  Spec.map (CommRingCat.ofHom W.awayYEvalZero) ≫
    Proj.awayι W.toProjective.grading (W.toProjective.coord 1)
      (W.toProjective.coord_mem_grading 1) one_pos

/-- The zero section is a section of the structure morphism. -/
@[reassoc (attr := simp)]
theorem projModelZero_projModelOver : W.projModelZero ≫ W.projModelOver = 𝟙 _ := by
  rw [projModelZero, projModelOver, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp,
    ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext r
  simp [awayYEvalZero, ← HomogeneousLocalization.algebraMap_eq]

/-- The origin of the projective model of a Weierstrass curve `W` over a commutative ring `R` is a
section of its structure morphism to `Spec R`. -/
theorem projModelZero_over : W.projModelZero ≫ (W.projModel ↘ Spec (.of R)) = 𝟙 _ := by
  rw [over_projModel, projModelZero_projModelOver]

-- Not `@[simp]`: `simp` proves it with `eqToHom_naturality`.
/-- The zero sections of equal Weierstrass curves agree through the identification of their
projective models. -/
@[reassoc]
theorem projModelZero_eqToHom {W₁ W₂ : WeierstrassCurve R} (h : W₁ = W₂) :
    W₁.projModelZero ≫ eqToHom (congrArg projModel h) = W₂.projModelZero := by
  subst h
  simp

/-- Let `F` be a graded ring homomorphism from the homogeneous coordinate ring of `W` over `R` to
that of `W'` over `R'`, and `φ : R →+* R'`. If, for a unit `c` of `R'` and every homogeneous `a`
of degree `n`, the value of `F a` at `[0 : 1 : 0]` is `cⁿ` times `φ` of the value of `a` there,
then `Proj.map F` carries the zero section of `projModel W'` to the zero section of `projModel W`,
over `Spec φ : Spec R' ⟶ Spec R`. -/
@[reassoc]
theorem projModelZero_map {R' : Type u} [CommRing R'] {W' : WeierstrassCurve R'}
    (F : W.toProjective.grading →+*ᵍ W'.toProjective.grading)
    (hF : HomogeneousIdeal.irrelevant W'.toProjective.grading ≤
      (HomogeneousIdeal.irrelevant W.toProjective.grading).map F)
    (φ : R →+* R') (c : R'ˣ) (h : ∀ n, ∀ a ∈ W.toProjective.grading n,
      W'.toProjective.evalZero (F a) = c ^ n * φ (W.toProjective.evalZero a)) :
    W'.projModelZero ≫ Proj.map F hF = Spec.map (CommRingCat.ofHom φ) ≫ W.projModelZero := by
  have hY := W.toProjective.coord_mem_grading 1
  have hFY : IsUnit (W'.toProjective.evalZero.toRingHom (F (W.toProjective.coord 1))) := by
    simp [h _ _ hY]
  -- both zero sections are read on the charts `D₊(Y)`, and `Proj.map F` carries `D₊(F Y)` into
  -- `D₊(Y)`
  rw [projModelZero, projModelZero, awayYEvalZero, awayYEvalZero,
    Proj.SpecMap_awayLift_awayι_eq _ _ one_pos (GradedFunLike.map_mem F hY) one_pos _ hFY,
    Category.assoc, Proj.awayι_comp_map _ _ one_pos _ hY]
  simp only [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
    HomogeneousLocalization.Away.lift_comp_map, RingHom.comp_homogeneousLocalizationAwayLift]
  congr 3
  exact HomogeneousLocalization.Away.lift_eq_of_forall_mem _ _ c h hY _ _

section VariableChange

variable (C : VariableChange R)

/-- `Projective.variableChangeEquiv W C` as a graded ring homomorphism. -/
private noncomputable def variableChangeGradedHom :
    W.toProjective.grading →+*ᵍ (C • W).toProjective.grading where
  __ := (Projective.variableChangeEquiv W C).toRingEquiv.toRingHom
  map_mem := Projective.variableChangeEquiv_mem_grading W C

/-- The inverse of `Projective.variableChangeEquiv W C` as a graded ring homomorphism. -/
private noncomputable def variableChangeGradedHomSymm :
    (C • W).toProjective.grading →+*ᵍ W.toProjective.grading where
  __ := (Projective.variableChangeEquiv W C).symm.toRingEquiv.toRingHom
  map_mem := Projective.variableChangeEquiv_symm_mem_grading W C

private theorem variableChangeGradedHom_apply (x : W.toProjective.CoordinateRing) :
    variableChangeGradedHom W C x = Projective.variableChangeEquiv W C x :=
  rfl

/- `Projective.variableChangeEquiv` is not exposed, so the graded-hom statements of the inverse laws
are recorded once here: inline `AlgEquiv.apply_symm_apply` leaves `projModelVariableChangeIso`
with an argument whose inferred type matches the expected one only after unfolding it. -/
private theorem rightInverse_variableChangeGradedHomSymm :
    Function.RightInverse (variableChangeGradedHomSymm W C) (variableChangeGradedHom W C) :=
  (Projective.variableChangeEquiv W C).apply_symm_apply

private theorem leftInverse_variableChangeGradedHomSymm :
    Function.LeftInverse (variableChangeGradedHomSymm W C) (variableChangeGradedHom W C) :=
  (Projective.variableChangeEquiv W C).symm_apply_apply

/-- The isomorphism `projModel (C • W) ≅ projModel W` of projective Weierstrass models induced by
the change of variables `C`. On homogeneous coordinates it is
`[X : Y : Z] ↦ [u²X + rZ : u²sX + u³Y + tZ : Z]`, so on the affine part it is
`(x, y) ↦ (u²x + r, u³y + u²sx + t)`. -/
noncomputable def projModelVariableChangeIso : (C • W).projModel ≅ W.projModel :=
  Proj.mapIso (variableChangeGradedHom W C) (variableChangeGradedHomSymm W C)
    (rightInverse_variableChangeGradedHomSymm W C) (leftInverse_variableChangeGradedHomSymm W C)

/-- Let `g₁` and `g₂` be graded ring homomorphisms from the homogeneous coordinate ring of `W` to
those of equal Weierstrass curves `W₁ = W₂` over `S`. If both send the class of each polynomial `p`
to the class of the same polynomial `q p`, then `Proj.map g₁` is `Proj.map g₂` preceded by the
`eqToHom` identifying the projective models of `W₁` and `W₂`. -/
theorem ProjMap_eq_eqToHom_comp_ProjMap {S : Type u} [CommRing S] {W₁ W₂ : WeierstrassCurve S}
    (h : W₁ = W₂) (g₁ : W.toProjective.grading →+*ᵍ W₁.toProjective.grading)
    (g₂ : W.toProjective.grading →+*ᵍ W₂.toProjective.grading)
    (q : MvPolynomial (Fin 3) R → MvPolynomial (Fin 3) S)
    (hg₁ : ∀ p, g₁ (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (q p))
    (hg₂ : ∀ p, g₂ (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (q p)) (hf₁ hf₂) :
    Proj.map g₁ hf₁ = eqToHom (congrArg projModel h) ≫ Proj.map g₂ hf₂ := by
  subst h
  obtain rfl : g₁ = g₂ := GradedRingHom.ext fun x ↦ by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hg₁, hg₂]
  rw [eqToHom_refl, Category.id_comp]

/-- The identity change of variables induces the identity of the projective Weierstrass model, up
to `1 • W = W`. -/
@[simp]
theorem projModelVariableChangeIso_one :
    W.projModelVariableChangeIso 1 = eqToIso (congrArg projModel (one_smul _ W)) := by
  refine Iso.ext ?_
  rw [projModelVariableChangeIso, Proj.mapIso_hom, eqToIso.hom,
    ProjMap_eq_eqToHom_comp_ProjMap W (one_smul _ W) _ (.id _) id
      (fun p ↦ by simp [variableChangeGradedHom_apply]) (fun _ ↦ rfl) _ (by simp),
    Proj.map_id, Category.comp_id]

/-- The isomorphism induced by a product `C * C'` is the isomorphism induced by `C` followed by
the one induced by `C'`, up to `(C * C') • W = C • C' • W`. -/
@[simp]
theorem projModelVariableChangeIso_mul (C' : VariableChange R) :
    W.projModelVariableChangeIso (C * C') = eqToIso (congrArg projModel (mul_smul C C' W)) ≪≫
      (C' • W).projModelVariableChangeIso C ≪≫ W.projModelVariableChangeIso C' := by
  refine Iso.ext ?_
  rw [Iso.trans_hom, Iso.trans_hom, eqToIso.hom, projModelVariableChangeIso,
    projModelVariableChangeIso, projModelVariableChangeIso, Proj.mapIso_hom, Proj.mapIso_hom,
    Proj.mapIso_hom, ← Proj.map_comp]
  exact ProjMap_eq_eqToHom_comp_ProjMap W (mul_smul C C' W) _ _ (linearSubst (C * C').toMatrix)
    (fun p ↦ by simp [variableChangeGradedHom_apply, linearSubst_mul_apply])
    (fun p ↦ by simp [variableChangeGradedHom_apply, linearSubst_mul_apply]) _ _

/-- Relations by changes of variables between morphisms into projective models compose: if `j₂` is
`j₁` followed by the isomorphism induced by `C₁`, and `j₃` is `j₂` followed by the one induced by
`C₂`, then `j₃` is `j₁` followed by the isomorphism induced by `C₁ * C₂`. -/
theorem exists_eq_comp_projModelVariableChangeIso_mul_hom {V₁ V₂ V₃ : WeierstrassCurve R}
    {Z : Scheme.{u}} {j₁ : Z ⟶ V₁.projModel} {j₂ : Z ⟶ V₂.projModel} {j₃ : Z ⟶ V₃.projModel}
    {C₁ C₂ : VariableChange R} (h₁ : C₁ • V₂ = V₁) (h₂ : C₂ • V₃ = V₂)
    (hj₂ : j₂ = j₁ ≫ eqToHom (congrArg projModel h₁.symm) ≫
      (V₂.projModelVariableChangeIso C₁).hom)
    (hj₃ : j₃ = j₂ ≫ eqToHom (congrArg projModel h₂.symm) ≫
      (V₃.projModelVariableChangeIso C₂).hom) :
    ∃ h : (C₁ * C₂) • V₃ = V₁, j₃ = j₁ ≫ eqToHom (congrArg projModel h.symm) ≫
      (V₃.projModelVariableChangeIso (C₁ * C₂)).hom := by
  subst h₁ h₂
  refine ⟨mul_smul C₁ C₂ V₃, ?_⟩
  rw [hj₃, hj₂, projModelVariableChangeIso_mul]
  simp

/-- A relation by a change of variables between morphisms into projective models is unchanged by
replacing the Weierstrass curves by propositionally equal ones. -/
theorem exists_eq_comp_projModelVariableChangeIso_hom_of_eq {W₁ W₂ W₁' W₂' : WeierstrassCurve R}
    {Z : Scheme.{u}} {t₁ : Z ⟶ W₁.projModel} {t₂ : Z ⟶ W₂.projModel} {t₁' : Z ⟶ W₁'.projModel}
    {t₂' : Z ⟶ W₂'.projModel} {C : VariableChange R} (h₁ : W₁ = W₁') (h₂ : W₂ = W₂')
    (ht₁ : t₁ ≫ eqToHom (congrArg projModel h₁) = t₁')
    (ht₂ : t₂ ≫ eqToHom (congrArg projModel h₂) = t₂') (hC : C • W₂ = W₁)
    (ht : t₂ = t₁ ≫ eqToHom (congrArg projModel hC.symm) ≫ (W₂.projModelVariableChangeIso C).hom) :
    ∃ hC' : C • W₂' = W₁', t₂' = t₁' ≫ eqToHom (congrArg projModel hC'.symm) ≫
      (W₂'.projModelVariableChangeIso C).hom := by
  subst h₁ h₂
  refine ⟨hC, ?_⟩
  rw [← ht₁, ← ht₂, eqToHom_refl, eqToHom_refl, Category.comp_id, Category.comp_id, ht]

/-- The isomorphism induced by a change of variables lies over the base. -/
@[reassoc (attr := simp)]
theorem projModelVariableChangeIso_hom_projModelOver :
    (W.projModelVariableChangeIso C).hom ≫ W.projModelOver = (C • W).projModelOver := by
  rw [projModelVariableChangeIso, Proj.mapIso_hom, projModelOver, Proj.map_toSpecZero_assoc,
    projModelOver, ← Spec.map_comp]
  congr 2
  ext r
  simp [variableChangeGradedHom]

/-- The isomorphism induced by a change of variables carries the zero section to the zero
section: `[0 : 1 : 0] ↦ [0 : u³ : 0] = [0 : 1 : 0]`. -/
@[reassoc (attr := simp)]
theorem projModelZero_projModelVariableChangeIso_hom :
    (C • W).projModelZero ≫ (W.projModelVariableChangeIso C).hom = W.projModelZero := by
  -- in degree `n`, the change of variables multiplies the value at `[0 : 1 : 0]` by `(u³)ⁿ`
  rw [projModelVariableChangeIso, Proj.mapIso_hom, projModelZero_map W _ _ (.id R) (C.u ^ 3)
    fun _ _ ha ↦ by
      simpa [variableChangeGradedHom_apply] using Projective.evalZero_variableChangeEquiv W C ha]
  simp

end VariableChange

end WeierstrassCurve
