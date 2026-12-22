/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.BaseChange

import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Section
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.VariableChange.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.Basic

/-!
# Morphisms of projective Weierstrass models over a ring homomorphism

Let `φ : R →+* R'` be a ring homomorphism, `W` a Weierstrass curve over `R` and `V` one over `R'`.
A change of variables `C` over `R'` with `C • W.map φ = V` induces a morphism
`projModel V ⟶ projModel W` over `Spec φ`, the isomorphism with `projModel (W.map φ)` followed by
base change (`WeierstrassCurve.projModelHom`). These are the morphisms of a category fibred over
affine schemes: the identity is the morphism given by `(id, 1)`
(`WeierstrassCurve.projModelHom_id`), and the composite of the morphisms given by `(ψ, C')` and
`(φ, C)` is the one given by `(ψ.comp φ, C' * C.map ψ)` (`WeierstrassCurve.projModelHom_comp`).

By the classification of pointed isomorphisms of projective Weierstrass models, every cartesian
square over `Spec φ` which preserves the zero sections is given by a unique change of variables
(`WeierstrassCurve.existsUnique_eq_projModelHom`). Working with these morphisms, rather than with
isomorphisms between iterated coefficient extensions, absorbs the identifications
`(W.map φ).map ψ = W.map (ψ.comp φ)`.

## Main definitions

* `WeierstrassCurve.projModelHom`: the morphism of projective Weierstrass models given by a ring
  homomorphism and a change of variables.

## Main results

* `WeierstrassCurve.projModelHom_id` and `WeierstrassCurve.projModelHom_comp`: the identity and
  composition laws.
* `WeierstrassCurve.isPullback_projModelHom`: the morphism is a base change.
* `WeierstrassCurve.isKernelPair_projModelBaseChange`: the kernel pair of a base change of
  projective models is the base change of the kernel pair.
* `WeierstrassCurve.existsUnique_eq_projModelHom`: pointed cartesian morphisms of projective
  Weierstrass models are given by a unique change of variables.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace WeierstrassCurve

variable {R R' R'' : Type u} [CommRing R] [CommRing R'] [CommRing R''] {W : WeierstrassCurve R}
  {V : WeierstrassCurve R'} {U : WeierstrassCurve R''}

/-- The morphism `projModel V ⟶ projModel W` over `Spec φ` given by a ring homomorphism
`φ : R →+* R'` and a change of variables `C` over `R'` with `C • W.map φ = V`. -/
noncomputable def projModelHom (φ : R →+* R') (C : VariableChange R') (h : C • W.map φ = V) :
    V.projModel ⟶ W.projModel :=
  eqToHom (congrArg projModel h.symm) ≫ ((W.map φ).projModelVariableChangeIso C).hom ≫
    W.projModelBaseChange φ

theorem projModelHom_def (φ : R →+* R') (C : VariableChange R') (h : C • W.map φ = V) :
    projModelHom φ C h = eqToHom (congrArg projModel h.symm) ≫
      ((W.map φ).projModelVariableChangeIso C).hom ≫ W.projModelBaseChange φ :=
  (rfl)

/-- Equal ring homomorphisms and equal changes of variables give equal morphisms. -/
theorem projModelHom_congr {φ φ' : R →+* R'} {C C' : VariableChange R'} (hφ : φ = φ')
    (hC : C = C') (h : C • W.map φ = V) :
    projModelHom φ C h = projModelHom φ' C' (by rw [← hφ, ← hC, h]) := by
  subst hφ hC
  rfl

/-- The base change morphism is the morphism given by the trivial change of variables. -/
theorem projModelHom_one (φ : R →+* R') :
    projModelHom φ 1 (one_smul _ (W.map φ)) = W.projModelBaseChange φ := by
  rw [projModelHom_def, projModelVariableChangeIso_one, eqToIso.hom, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]

/-- The morphism given by the identity of `R` and the trivial change of variables is the
identity. -/
@[simp]
theorem projModelHom_id (h : (1 : VariableChange R) • W.map (.id R) = W) :
    projModelHom (.id R) 1 h = 𝟙 W.projModel := by
  rw [projModelHom_def, projModelVariableChangeIso_one, projModelBaseChange_id, eqToIso.hom,
    eqToHom_trans, eqToHom_trans, eqToHom_refl]

/-- The morphism `projModelHom φ C h` lies over `Spec φ`. -/
@[reassoc (attr := simp)]
theorem projModelHom_projModelOver (φ : R →+* R') (C : VariableChange R')
    (h : C • W.map φ = V) :
    projModelHom φ C h ≫ W.projModelOver =
      V.projModelOver ≫ Spec.map (CommRingCat.ofHom φ) := by
  subst h
  simp [projModelHom_def, projModelBaseChange_projModelOver]

/-- The morphism `projModelHom φ C h` carries the zero section to the zero section. -/
@[reassoc (attr := simp)]
theorem projModelZero_projModelHom (φ : R →+* R') (C : VariableChange R')
    (h : C • W.map φ = V) :
    V.projModelZero ≫ projModelHom φ C h =
      Spec.map (CommRingCat.ofHom φ) ≫ W.projModelZero := by
  subst h
  simp [projModelHom_def, projModelZero_projModelBaseChange]

/-- The morphism `projModelHom φ C h` exhibits `projModel V` as the base change of `projModel W`
along `Spec φ`. -/
theorem isPullback_projModelHom (φ : R →+* R') (C : VariableChange R') (h : C • W.map φ = V) :
    IsPullback (projModelHom φ C h) V.projModelOver W.projModelOver
      (Spec.map (CommRingCat.ofHom φ)) := by
  subst h
  refine (W.isPullback_projModelBaseChange φ).of_iso
    ((W.map φ).projModelVariableChangeIso C).symm (.refl _) (.refl _) (.refl _) ?_ ?_ ?_ ?_ <;>
      simp [projModelHom_def, Iso.eq_inv_comp]

-- The morphism over a composite `ψ.comp φ`, in terms of the iterated coefficient extension.
private theorem projModelHom_ringHomComp_eq {φ : R →+* R'} {ψ : R' →+* R''} {C : VariableChange R''}
    (h : C • W.map (ψ.comp φ) = U) : projModelHom (ψ.comp φ) C h =
      eqToHom (congrArg projModel (by rw [W.map_map, h] : U = C • (W.map φ).map ψ)) ≫
        (((W.map φ).map ψ).projModelVariableChangeIso C).hom ≫
          (W.map φ).projModelBaseChange ψ ≫ W.projModelBaseChange φ := by
  subst h
  rw [projModelHom_def, projModelBaseChange_comp,
    eqToHom_iso_hom_naturality_assoc
      (fun W' : WeierstrassCurve R'' ↦ W'.projModelVariableChangeIso C)
      (W.map_map φ ψ).symm, eqToHom_trans_assoc]

-- Base change along `ψ` commutes with the isomorphism induced by a change of variables.
@[reassoc]
private theorem projModelBaseChange_projModelVariableChangeIso_hom (V : WeierstrassCurve R')
    (C : VariableChange R') (ψ : R' →+* R'') :
    (C • V).projModelBaseChange ψ ≫ (V.projModelVariableChangeIso C).hom =
      eqToHom (congrArg projModel (map_variableChange V C ψ).symm) ≫
        ((V.map ψ).projModelVariableChangeIso (C.map ψ)).hom ≫ V.projModelBaseChange ψ := by
  rw [projModelVariableChangeIso_hom_projModelBaseChange, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]

/-- **Composition of morphisms of projective Weierstrass models.** The composite of the morphisms
given by `(ψ, C')` and `(φ, C)` is the one given by `(ψ.comp φ, C' * C.map ψ)`. -/
@[reassoc]
theorem projModelHom_comp {φ : R →+* R'} {C : VariableChange R'} (h : C • W.map φ = V)
    {ψ : R' →+* R''} {C' : VariableChange R''} (h' : C' • V.map ψ = U) :
    projModelHom ψ C' h' ≫ projModelHom φ C h =
      projModelHom (ψ.comp φ) (C' * C.map ψ)
        (by rw [mul_smul, ← W.map_map φ ψ, map_variableChange, h, h']) := by
  subst h h'
  rw [projModelHom_ringHomComp_eq]
  simp only [projModelHom_def, eqToHom_refl, Category.id_comp, Category.assoc,
    projModelBaseChange_projModelVariableChangeIso_hom_assoc, projModelVariableChangeIso_mul,
    Iso.trans_hom, eqToIso.hom, eqToHom_trans_assoc,
    eqToHom_iso_hom_naturality_assoc
      (fun W' : WeierstrassCurve R'' ↦ W'.projModelVariableChangeIso C')
      (map_variableChange (W.map φ) C ψ).symm]

/-- The morphism given by `φ` and a product `C' * C` factors through the projective model of
`C • W.map φ`, by the morphism over the identity given by `C'`. -/
@[reassoc]
theorem projModelHom_id_comp {V' : WeierstrassCurve R'} {φ : R →+* R'} {C C' : VariableChange R'}
    (h : C • W.map φ = V) (h' : C' • V = V') :
    projModelHom (.id R') C' (by rwa [map_id]) ≫ projModelHom φ C h =
      projModelHom (V := V') φ (C' * C) (by rw [mul_smul, h, h']) := by
  rw [projModelHom_comp]
  exact projModelHom_congr (RingHom.id_comp φ) (by rw [VariableChange.map_id]) _

/-- The iterated coefficient extension of `W` along `φ` and `ψ` is the extension along `χ = ψ ∘ φ`,
through the trivial change of variables. -/
theorem one_smul_map_map {φ : R →+* R'} {ψ : R' →+* R''} {χ : R →+* R''} (h : ψ.comp φ = χ) :
    (1 : VariableChange R'') • (W.map φ).map ψ = W.map χ := by
  rw [one_smul, WeierstrassCurve.map_map, h]

/-- Base change along `χ = ψ ∘ φ` is base change along `ψ` followed by base change along `φ`. -/
@[reassoc]
theorem projModelHom_projModelBaseChange {φ : R →+* R'} {ψ : R' →+* R''} {χ : R →+* R''}
    (h : ψ.comp φ = χ) : projModelHom ψ 1 (one_smul_map_map h) ≫ W.projModelBaseChange φ =
      W.projModelBaseChange χ := by
  rw [← projModelHom_one, ← projModelHom_one, projModelHom_comp]
  exact projModelHom_congr h (by rw [VariableChange.map_one, one_mul]) _

variable (W) in
/-- **The kernel pair of a base change of projective models.** Let `Spec x`, `Spec y` be a kernel
pair of `Spec φ`, for instance the two projections of `Spec (R' ⊗[R] R')`, and let `χ` be the
common composite of `x` and `y` with `φ`. Then the morphisms `projModel (W.map χ) ⟶ projModel
(W.map φ)` over `Spec x` and `Spec y` are a kernel pair of the base change morphism
`projModel (W.map φ) ⟶ projModel W`. -/
theorem isKernelPair_projModelBaseChange {φ : R →+* R'} {x y : R' →+* R''} {χ : R →+* R''}
    (hx : x.comp φ = χ) (hy : y.comp φ = χ)
    (h : IsKernelPair (Spec.map (CommRingCat.ofHom φ)) (Spec.map (CommRingCat.ofHom x))
      (Spec.map (CommRingCat.ofHom y))) :
    IsKernelPair (W.projModelBaseChange φ) (projModelHom x 1 (one_smul_map_map hx))
      (projModelHom y 1 (one_smul_map_map hy)) :=
  .of_isPullback h (W.isPullback_projModelBaseChange φ).flip (isPullback_projModelHom _ _ _).flip
    (projModelHom_projModelOver _ _ _)
    ((projModelHom_projModelBaseChange hx).trans (projModelHom_projModelBaseChange hy).symm)

/-- The change of variables is determined by the morphism of projective models. -/
@[simp]
theorem projModelHom_inj {φ : R →+* R'} {C C' : VariableChange R'} (h : C • W.map φ = V)
    (h' : C' • W.map φ = V) : projModelHom φ C h = projModelHom φ C' h' ↔ C = C' := by
  rw [projModelHom_def, projModelHom_def, ← Category.assoc, ← Category.assoc,
    comp_projModelBaseChange_eq_iff _ _ (by
      simp [eqToHom_projModelOver h.symm, eqToHom_projModelOver h'.symm])]
  exact eqToHom_comp_projModelVariableChangeIso_hom_inj h h'

/-- **Pointed cartesian morphisms of projective Weierstrass models are changes of variables.** Let
`g : projModel V ⟶ projModel W` exhibit `projModel V` as the base change of `projModel W` along
`Spec φ`, and carry the zero section to the zero section. Then `g` is given by a unique change of
variables `C` with `C • W.map φ = V`. -/
theorem existsUnique_eq_projModelHom {φ : R →+* R'} {g : V.projModel ⟶ W.projModel}
    (hg : IsPullback g V.projModelOver W.projModelOver (Spec.map (CommRingCat.ofHom φ)))
    (hg₀ : V.projModelZero ≫ g = Spec.map (CommRingCat.ofHom φ) ≫ W.projModelZero) :
    ∃! C : VariableChange R', ∃ h : C • W.map φ = V, g = projModelHom φ C h := by
  have hφ := W.isPullback_projModelBaseChange φ
  refine existsUnique_of_exists_of_unique ?_ fun C C' ⟨h, hC⟩ ⟨h', hC'⟩ ↦
    (projModelHom_inj h h').mp (hC.symm.trans hC')
  obtain ⟨C, ⟨h, hC⟩, -⟩ := existsUnique_eq_eqToHom_comp_projModelVariableChangeIso_hom
    (hg.isoIsPullback _ _ hφ) (hg.isoIsPullback_hom_snd _ _ hφ)
    (hφ.hom_ext (by simp [hg₀, projModelZero_projModelBaseChange]) (by simp))
  exact ⟨C, h, by
    rw [projModelHom_def, ← Category.assoc, ← hC, hg.isoIsPullback_hom_fst _ _ hφ]⟩

end WeierstrassCurve
