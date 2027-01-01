/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Degree
public import TauCeti.AlgebraicGeometry.AbelianVariety.MorphismGroup
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.ProjModel
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.AbelianVariety
import TauCeti.AlgebraicGeometry.AbelianVariety.Dimension.Zero
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Rigidity
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Dimension
import TauCeti.AlgebraicGeometry.AbelianVariety.Simple.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.ProjModel.Degree

/-!
# Homomorphisms of elliptic curves as homomorphisms of abelian varieties

Let `W₁` and `W₂` be elliptic Weierstrass curves over a field `K`, and let
`E₁ = W₁.toAbelianVariety` and `E₂ = W₂.toAbelianVariety` be the one-dimensional abelian varieties
given by their projective models with the Bosma–Lenstra group law. This file identifies Tau Ceti's
homomorphisms `TauCeti.Isogeny.Hom W₁ W₂` of Weierstrass curves (the zero map and the isogenies)
with the homomorphisms `E₁ ⟶ E₂` of abelian varieties, compatibly with identities, composition
and degrees.

The identification combines two existing correspondences. An isogeny `φ : W₁ → W₂` is the same
as a dominant `K`-morphism `projModel W₁ ⟶ projModel W₂` carrying the zero section to the zero
section (`TauCeti.Isogeny.equivProjModelHom`). By rigidity, a morphism of abelian varieties that
preserves the identity is a homomorphism
(`TauCeti.AlgebraicGeometry.AbelianVariety.Hom.equivPointed`).
In the other direction, `E₂` has dimension one and is therefore simple, so a homomorphism
`E₁ ⟶ E₂` is either the trivial homomorphism, written `1` in the multiplicative group of
homomorphisms, or surjective, hence dominant and an isogeny. The zero map of Weierstrass curves
corresponds to the trivial homomorphism `1`.

The degree of an isogeny of Weierstrass curves, the degree of its extension of function fields,
is the degree of the corresponding isogeny of abelian varieties, the rank of its finite flat
underlying morphism. This file does not compare the addition of `TauCeti.Isogeny.Hom W₁ W₂` with
the group law of `E₁ ⟶ E₂`.

## Main definitions

* `TauCeti.Isogeny.toAbelianVarietyHom φ`: the homomorphism `E₁ ⟶ E₂` of abelian varieties
  attached to an isogeny `φ : W₁ → W₂`; its underlying morphism of schemes is the morphism
  `TauCeti.Isogeny.toProjModelHom φ` of projective models.
* `TauCeti.Isogeny.equivAbelianVarietyIsogeny`: isogenies `W₁ → W₂` correspond to isogenies
  `E₁ ⟶ E₂`.
* `TauCeti.Isogeny.Hom.equivAbelianVarietyHom`: homomorphisms `W₁ → W₂` of Weierstrass curves
  correspond to homomorphisms `E₁ ⟶ E₂` of abelian varieties.

## Main results

* `TauCeti.Isogeny.toAbelianVarietyHom_id` and `TauCeti.Isogeny.toAbelianVarietyHom_comp`:
  functoriality.
* `TauCeti.Isogeny.deg_toAbelianVarietyHom`: the degree of `toAbelianVarietyHom φ` is the degree
  of `φ`.
* `TauCeti.Isogeny.Hom.equivAbelianVarietyHom_zero`,
  `TauCeti.Isogeny.Hom.equivAbelianVarietyHom_id` and
  `TauCeti.Isogeny.Hom.equivAbelianVarietyHom_comp`: the zero map goes to the trivial
  homomorphism, and identities and composites are preserved.
* `TauCeti.Isogeny.Hom.deg_equivAbelianVarietyHom`: degrees are preserved, the zero map included.

## References

* J. S. Milne, *Abelian Varieties*, I §1, Corollary 1.2, and III §6, Proposition 6.1.
* [J. H. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.3 and III.4.
-/

public section

open CategoryTheory AlgebraicGeometry MonObj TauCeti.AlgebraicGeometry WeierstrassCurve

open scoped TauCeti.AlgebraicGeometry.AbelianVariety.Hom

universe u

namespace TauCeti.Isogeny

variable {K : Type u} [Field K] {W₁ W₂ W₃ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
  [W₃.IsElliptic]

/-! ### The homomorphism of abelian varieties of an isogeny -/

/-- The morphism over `Spec K` of projective models underlying the morphism of an isogeny. -/
private noncomputable def projModelOverHom (φ : Isogeny W₁.toAffine W₂.toAffine) :
    Over.mk W₁.projModelOver ⟶ Over.mk W₂.projModelOver :=
  Over.homMk φ.toProjModelHom.hom (by
    simpa only [Over.mk_left, Over.mk_hom, over_projModel] using
      comp_over φ.toProjModelHom.hom (Spec (.of K)))

/-- The morphism of an isogeny carries the zero section to the zero section, as a morphism of
group schemes over `Spec K`. -/
@[reassoc]
private theorem one_comp_projModelOverHom (φ : Isogeny W₁.toAffine W₂.toAffine) :
    η[Over.mk W₁.projModelOver] ≫ projModelOverHom φ = η[Over.mk W₂.projModelOver] := by
  ext1
  simp [projModelOverHom, one_projModelOver_left]

/-- The morphism of an isogeny, as a morphism of the group schemes underlying the abelian
varieties. -/
private noncomputable def abelianVarietyOverHom (φ : Isogeny W₁.toAffine W₂.toAffine) :
    W₁.toAbelianVariety.toOver ⟶ W₂.toAbelianVariety.toOver :=
  eqToHom W₁.toAbelianVariety_toOver ≫ projModelOverHom φ ≫
    eqToHom W₂.toAbelianVariety_toOver.symm

private theorem one_comp_abelianVarietyOverHom (φ : Isogeny W₁.toAffine W₂.toAffine) :
    η[W₁.toAbelianVariety.toOver] ≫ abelianVarietyOverHom φ = η[W₂.toAbelianVariety.toOver] := by
  rw [abelianVarietyOverHom, IsMonHom.one_hom_assoc, one_comp_projModelOverHom_assoc,
    IsMonHom.one_hom]

/-- **The homomorphism of abelian varieties of an isogeny.** An isogeny `φ : W₁ → W₂` of elliptic
Weierstrass curves induces the morphism `toProjModelHom φ` of projective models, which carries the
zero section to the zero section; by rigidity it is a homomorphism of the abelian varieties
`W₁.toAbelianVariety ⟶ W₂.toAbelianVariety` (`toSchemeHom_toAbelianVarietyHom`). -/
noncomputable def toAbelianVarietyHom (φ : Isogeny W₁.toAffine W₂.toAffine) :
    W₁.toAbelianVariety ⟶ W₂.toAbelianVariety :=
  (AbelianVariety.Hom.equivPointed _ _).symm
    ⟨abelianVarietyOverHom φ, one_comp_abelianVarietyOverHom φ⟩

/-- **The underlying morphism of schemes of `toAbelianVarietyHom φ` is the morphism
`toProjModelHom φ` of projective models**, up to the identifications
`toAbelianVariety_toScheme` of the schemes underlying the abelian varieties with the projective
models. -/
@[simp]
theorem toSchemeHom_toAbelianVarietyHom (φ : Isogeny W₁.toAffine W₂.toAffine) :
    AbelianVariety.Hom.toSchemeHom φ.toAbelianVarietyHom =
      eqToHom W₁.toAbelianVariety_toScheme ≫ φ.toProjModelHom.hom ≫
        eqToHom W₂.toAbelianVariety_toScheme.symm := by
  rw [AbelianVariety.Hom.toSchemeHom, toAbelianVarietyHom,
    AbelianVariety.Hom.toOverHom_equivPointed_symm_apply]
  simp [abelianVarietyOverHom, projModelOverHom]

/-- The underlying morphism of schemes of `toAbelianVarietyHom φ` is dominant. -/
private theorem isDominant_toSchemeHom_toAbelianVarietyHom (φ : Isogeny W₁.toAffine W₂.toAffine) :
    IsDominant (AbelianVariety.Hom.toSchemeHom φ.toAbelianVarietyHom) := by
  rw [toSchemeHom_toAbelianVarietyHom]
  infer_instance

/-- **The homomorphism of abelian varieties of an isogeny is an isogeny**: its underlying
morphism is dominant and proper, hence surjective, between abelian varieties of dimension one. -/
theorem isIsogeny_toAbelianVarietyHom (φ : Isogeny W₁.toAffine W₂.toAffine) :
    AbelianVariety.IsIsogeny φ.toAbelianVarietyHom := by
  have := isDominant_toSchemeHom_toAbelianVarietyHom φ
  exact AbelianVariety.isIsogeny_of_surjective_of_dim_eq _
    (by rw [dim_toAbelianVariety, dim_toAbelianVariety])

/-- **The homomorphism of abelian varieties of an isogeny is not the trivial homomorphism.** -/
@[simp]
theorem toAbelianVarietyHom_ne_one (φ : Isogeny W₁.toAffine W₂.toAffine) :
    φ.toAbelianVarietyHom ≠ 1 := fun h ↦
  AbelianVariety.not_isIsogeny_one (by simp) (h ▸ φ.isIsogeny_toAbelianVarietyHom)

/-- The identity isogeny induces the identity homomorphism. -/
@[simp]
theorem toAbelianVarietyHom_id :
    (Isogeny.id W₁.toAffine).toAbelianVarietyHom = 𝟙 W₁.toAbelianVariety :=
  AbelianVariety.Hom.ext (by simp)

/-- A composite of isogenies induces the composite of the homomorphisms. -/
@[simp]
theorem toAbelianVarietyHom_comp (ψ : Isogeny W₂.toAffine W₃.toAffine)
    (φ : Isogeny W₁.toAffine W₂.toAffine) :
    (ψ.comp φ).toAbelianVarietyHom = φ.toAbelianVarietyHom ≫ ψ.toAbelianVarietyHom :=
  AbelianVariety.Hom.ext (by simp)

/-- **The degree of the homomorphism of abelian varieties of an isogeny is the degree of the
isogeny**: the rank of the finite flat morphism underlying `toAbelianVarietyHom φ` is the degree
`[K(W₁) : φ^* K(W₂)]` of `φ`. -/
@[simp]
theorem deg_toAbelianVarietyHom (φ : Isogeny W₁.toAffine W₂.toAffine) :
    AbelianVariety.deg φ.toAbelianVarietyHom = φ.degree := by
  have hf := φ.isIsogeny_toAbelianVarietyHom
  have := hf.surjective
  rw [AbelianVariety.deg_eq_finrank_fieldRange_functionFieldMap hf,
    ← finrank_fieldRange_functionFieldMap_toProjModelHom]
  -- the finite rank does not change when source and target are rewritten along equalities
  have key {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (hX : X = W₁.projModel)
      (hY : Y = W₂.projModel) (f : X ⟶ Y) [IsDominant f]
      (h : f = eqToHom hX ≫ φ.toProjModelHom.hom ≫ eqToHom hY.symm) :
      Module.finrank f.functionFieldMap.hom.fieldRange X.functionField =
        Module.finrank φ.toProjModelHom.hom.functionFieldMap.hom.fieldRange
          W₁.projModel.functionField := by
    subst hX hY
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
    subst h
    rfl
  exact key W₁.toAbelianVariety_toScheme W₂.toAbelianVariety_toScheme _
    (toSchemeHom_toAbelianVarietyHom φ)

/-! ### The isogeny of a homomorphism of abelian varieties -/

/-- A homomorphism of abelian varieties, as a morphism over `Spec K` of projective models. -/
private noncomputable def projModelOverHomOf
    (f : W₁.toAbelianVariety ⟶ W₂.toAbelianVariety) :
    Over.mk W₁.projModelOver ⟶ Over.mk W₂.projModelOver :=
  eqToHom W₁.toAbelianVariety_toOver.symm ≫ AbelianVariety.Hom.toOverHom f ≫
    eqToHom W₂.toAbelianVariety_toOver

private theorem projModelOverHomOf_left (f : W₁.toAbelianVariety ⟶ W₂.toAbelianVariety) :
    (projModelOverHomOf f).left = eqToHom W₁.toAbelianVariety_toScheme.symm ≫
      AbelianVariety.Hom.toSchemeHom f ≫ eqToHom W₂.toAbelianVariety_toScheme := by
  simp [projModelOverHomOf]

/-- An isogeny of abelian varieties, as a dominant morphism of the projective models as curves. -/
private noncomputable def projModelCurveHomOf (f : {f : W₁.toAbelianVariety ⟶ W₂.toAbelianVariety //
    AbelianVariety.IsIsogeny f}) : W₁.projModelCurve ⟶ W₂.projModelCurve :=
  haveI := f.property.surjective
  haveI : IsDominant (projModelOverHomOf f.val).left := by
    rw [projModelOverHomOf_left]
    infer_instance
  haveI : (projModelOverHomOf f.val).left.IsOver (Spec (.of K)) :=
    ⟨(congrArg (_ ≫ ·) (over_projModel (W := W₂))).trans
      ((Over.w (projModelOverHomOf f.val)).trans (over_projModel (W := W₁)).symm)⟩
  ⟨(projModelOverHomOf f.val).left⟩

private theorem projModelCurveHomOf_hom (f : {f : W₁.toAbelianVariety ⟶ W₂.toAbelianVariety //
    AbelianVariety.IsIsogeny f}) :
    (projModelCurveHomOf f).hom = (projModelOverHomOf f.val).left :=
  (rfl)

private theorem projModelZero_comp_projModelCurveHomOf
    (f : {f : W₁.toAbelianVariety ⟶ W₂.toAbelianVariety // AbelianVariety.IsIsogeny f}) :
    W₁.projModelZero ≫ (projModelCurveHomOf f).hom = W₂.projModelZero := by
  have h : η[Over.mk W₁.projModelOver] ≫ projModelOverHomOf f.val =
      η[Over.mk W₂.projModelOver] := by
    rw [projModelOverHomOf, IsMonHom.one_hom_assoc, AbelianVariety.Hom.one_hom_assoc,
      IsMonHom.one_hom]
  rw [← one_projModelOver_left, ← one_projModelOver_left, projModelCurveHomOf_hom, ← Over.comp_left,
    h]

/-- **Isogenies of elliptic curves are isogenies of abelian varieties.** An isogeny `φ : W₁ → W₂`
goes to the homomorphism `toAbelianVarietyHom φ`; conversely an isogeny of abelian varieties
`W₁.toAbelianVariety ⟶ W₂.toAbelianVariety` has a dominant underlying morphism of projective
models preserving the zero sections, which is the morphism of a unique isogeny
(`equivProjModelHom`). -/
noncomputable def equivAbelianVarietyIsogeny :
    Isogeny W₁.toAffine W₂.toAffine ≃
      {f : W₁.toAbelianVariety ⟶ W₂.toAbelianVariety // AbelianVariety.IsIsogeny f} where
  toFun φ := ⟨φ.toAbelianVarietyHom, φ.isIsogeny_toAbelianVarietyHom⟩
  invFun f :=
    equivProjModelHom.symm ⟨projModelCurveHomOf f, projModelZero_comp_projModelCurveHomOf f⟩
  left_inv φ := by
    rw [Equiv.symm_apply_eq]
    refine Subtype.ext (RegularProperCurveCat.hom_ext ?_)
    rw [coe_equivProjModelHom_apply, projModelCurveHomOf_hom, projModelOverHomOf_left,
      toSchemeHom_toAbelianVarietyHom]
    simp
  right_inv f := by
    refine Subtype.ext (AbelianVariety.Hom.ext ?_)
    rw [toSchemeHom_toAbelianVarietyHom, ← coe_equivProjModelHom_apply, Equiv.apply_symm_apply,
      projModelCurveHomOf_hom, projModelOverHomOf_left]
    simp

/-- The isogeny of abelian varieties attached to an isogeny `φ` is `toAbelianVarietyHom φ`. -/
@[simp]
theorem coe_equivAbelianVarietyIsogeny_apply (φ : Isogeny W₁.toAffine W₂.toAffine) :
    (equivAbelianVarietyIsogeny φ : W₁.toAbelianVariety ⟶ W₂.toAbelianVariety) =
      φ.toAbelianVarietyHom :=
  (rfl)

/-- The homomorphism of abelian varieties of the isogeny attached to an isogeny `f` of abelian
varieties is `f`. -/
@[simp]
theorem toAbelianVarietyHom_equivAbelianVarietyIsogeny_symm_apply
    (f : {f : W₁.toAbelianVariety ⟶ W₂.toAbelianVariety // AbelianVariety.IsIsogeny f}) :
    (equivAbelianVarietyIsogeny.symm f).toAbelianVarietyHom = f :=
  congrArg Subtype.val (equivAbelianVarietyIsogeny.apply_symm_apply f)

/-- Distinct isogenies induce distinct homomorphisms of abelian varieties. -/
theorem toAbelianVarietyHom_injective :
    Function.Injective (toAbelianVarietyHom (W₁ := W₁) (W₂ := W₂)) := fun _ _ h ↦
  equivAbelianVarietyIsogeny.injective (Subtype.ext h)

/-- Two isogenies induce the same homomorphism of abelian varieties if and only if they are
equal. -/
@[simp]
theorem toAbelianVarietyHom_inj {φ ψ : Isogeny W₁.toAffine W₂.toAffine} :
    φ.toAbelianVarietyHom = ψ.toAbelianVarietyHom ↔ φ = ψ :=
  toAbelianVarietyHom_injective.eq_iff

/-! ### Homomorphisms of elliptic curves and of abelian varieties -/

namespace Hom

/-- **Homomorphisms of elliptic curves are homomorphisms of abelian varieties.** The zero map goes
to the trivial homomorphism `1` and an isogeny `φ` to `toAbelianVarietyHom φ`. Every homomorphism
`W₁.toAbelianVariety ⟶ W₂.toAbelianVariety` is reached: a nontrivial one is an isogeny, since the
target has dimension one and is therefore simple. -/
noncomputable def equivAbelianVarietyHom :
    Hom W₁.toAffine W₂.toAffine ≃ (W₁.toAbelianVariety ⟶ W₂.toAbelianVariety) := by
  classical
  exact
    { toFun h := if hz : h = 0 then 1 else (toIsogeny hz).toAbelianVarietyHom
      invFun f := if hf : AbelianVariety.IsIsogeny f then
        ofIsogeny (equivAbelianVarietyIsogeny.symm ⟨f, hf⟩) else 0
      left_inv h := by
        rcases h.eq_zero_or_exists_ofIsogeny with rfl | ⟨φ, rfl⟩
        · simp only [↓reduceDIte,
            AbelianVariety.not_isIsogeny_one (by simp : W₂.toAbelianVariety.dim ≠ 0)]
        · simp only [ofIsogeny_ne_zero, ↓reduceDIte, toIsogeny_ofIsogeny,
            isIsogeny_toAbelianVarietyHom]
          exact congrArg ofIsogeny (equivAbelianVarietyIsogeny.symm_apply_apply φ)
      right_inv f := by
        by_cases hf : AbelianVariety.IsIsogeny f
        · simp only [hf, ↓reduceDIte, ofIsogeny_ne_zero, toIsogeny_ofIsogeny,
            toAbelianVarietyHom_equivAbelianVarietyIsogeny_symm_apply]
        · have hB := AbelianVariety.isSimple_of_dim_eq_one (dim_toAbelianVariety W₂)
          have h1 : f = 1 := by
            by_contra h
            exact hf ((hB.isIsogeny_iff_ne_one
              (by rw [dim_toAbelianVariety, dim_toAbelianVariety])).mpr h)
          subst h1
          simp only [hf, ↓reduceDIte] }

/-- The zero map goes to the trivial homomorphism. -/
@[simp]
theorem equivAbelianVarietyHom_zero :
    equivAbelianVarietyHom (0 : Hom W₁.toAffine W₂.toAffine) = 1 := by
  simp [equivAbelianVarietyHom]

/-- An isogeny goes to its homomorphism of abelian varieties. -/
@[simp]
theorem equivAbelianVarietyHom_ofIsogeny (φ : Isogeny W₁.toAffine W₂.toAffine) :
    equivAbelianVarietyHom (ofIsogeny φ) = φ.toAbelianVarietyHom := by
  simp [equivAbelianVarietyHom]

/-- The trivial homomorphism comes from the zero map. -/
@[simp]
theorem equivAbelianVarietyHom_symm_one :
    equivAbelianVarietyHom.symm (1 : W₁.toAbelianVariety ⟶ W₂.toAbelianVariety) = 0 :=
  equivAbelianVarietyHom.symm_apply_eq.mpr equivAbelianVarietyHom_zero.symm

/-- The homomorphism of abelian varieties of an isogeny comes from that isogeny. -/
@[simp]
theorem equivAbelianVarietyHom_symm_toAbelianVarietyHom (φ : Isogeny W₁.toAffine W₂.toAffine) :
    equivAbelianVarietyHom.symm φ.toAbelianVarietyHom = ofIsogeny φ :=
  equivAbelianVarietyHom.symm_apply_eq.mpr (equivAbelianVarietyHom_ofIsogeny φ).symm

/-- **A homomorphism of elliptic curves is zero exactly when its homomorphism of abelian varieties
is trivial.** -/
@[simp]
theorem equivAbelianVarietyHom_eq_one_iff {h : Hom W₁.toAffine W₂.toAffine} :
    equivAbelianVarietyHom h = 1 ↔ h = 0 := by
  rw [← equivAbelianVarietyHom_zero, equivAbelianVarietyHom.apply_eq_iff_eq]

/-- **A homomorphism of elliptic curves is nonzero exactly when its homomorphism of abelian
varieties is an isogeny.** -/
-- Not `@[simp]`: `simp` unfolds `IsIsogeny` through `AbelianVariety.isIsogeny_iff`.
theorem isIsogeny_equivAbelianVarietyHom_iff {h : Hom W₁.toAffine W₂.toAffine} :
    AbelianVariety.IsIsogeny (equivAbelianVarietyHom h) ↔ h ≠ 0 := by
  rcases h.eq_zero_or_exists_ofIsogeny with rfl | ⟨φ, rfl⟩
  · simp only [equivAbelianVarietyHom_zero, ne_eq, not_true_eq_false, iff_false]
    exact AbelianVariety.not_isIsogeny_one (by simp)
  · rw [equivAbelianVarietyHom_ofIsogeny]
    exact iff_of_true φ.isIsogeny_toAbelianVarietyHom (ofIsogeny_ne_zero φ)

/-- The identity goes to the identity homomorphism. -/
@[simp]
theorem equivAbelianVarietyHom_id :
    equivAbelianVarietyHom (Hom.id W₁.toAffine) = 𝟙 W₁.toAbelianVariety := by
  rw [id_def, equivAbelianVarietyHom_ofIsogeny, toAbelianVarietyHom_id]

/-- **Composition is preserved**: a composite of homomorphisms of elliptic curves goes to the
composite of the homomorphisms of abelian varieties, the zero map included. -/
@[simp]
theorem equivAbelianVarietyHom_comp (g : Hom W₂.toAffine W₃.toAffine)
    (f : Hom W₁.toAffine W₂.toAffine) :
    equivAbelianVarietyHom (g.comp f) = equivAbelianVarietyHom f ≫ equivAbelianVarietyHom g := by
  rcases g.eq_zero_or_exists_ofIsogeny with rfl | ⟨ψ, rfl⟩ <;>
    rcases f.eq_zero_or_exists_ofIsogeny with rfl | ⟨φ, rfl⟩ <;> simp

/-- **Degrees are preserved**: the degree of a homomorphism of elliptic curves is the degree of
its homomorphism of abelian varieties, both being zero at the zero map. -/
@[simp]
theorem deg_equivAbelianVarietyHom (h : Hom W₁.toAffine W₂.toAffine) :
    AbelianVariety.deg (equivAbelianVarietyHom h) = h.degree := by
  rcases h.eq_zero_or_exists_ofIsogeny with rfl | ⟨φ, rfl⟩
  · rw [equivAbelianVarietyHom_zero, degree_zero, AbelianVariety.deg_eq_zero_iff]
    exact AbelianVariety.not_isIsogeny_one (by simp)
  · simp

end Hom

end TauCeti.Isogeny
