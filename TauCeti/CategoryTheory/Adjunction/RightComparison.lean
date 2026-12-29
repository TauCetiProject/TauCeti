/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
import TauCeti.CategoryTheory.Adjunction.Mates

/-!
# Transitions from right-adjoint comparisons

For a common source object, the units of the stage adjunctions define
transition maps between its pullbacks. Coherence of those transitions
follows from coherence of the corresponding right-adjoint comparisons.

Conversely, let ηᵢ denote the unit of Lᵢ ⊣ Rᵢ. For a transition H and an
isomorphism a : L₂ ≅ L₁ ⋙ H, a comparison p : R₁ ⟶ H ⋙ R₂ is the mate of
a.hom exactly when η₂ x = η₁ x ≫ p (L₁ x) ≫ R₂ (a⁻¹ x), by
`Adjunction.mateEquiv_eq_iff_unit_compat`. The identity and composition
laws for the left comparisons then give the same laws for their mates.

For example, a cutoff cardinal κ bounds the objects allowed in a stage Cκ.
For three increasing cutoffs the direct comparison from the first right
adjoint to the restriction of the third agrees with the comparison through
the middle stage. For the cutoff setting see P. Scholze, *Étale cohomology
of diamonds*, arXiv:1709.07343v4, Lemma 17.1 and Corollary 17.2.
-/

public section

open CategoryTheory

namespace CategoryTheory.Adjunction

variable {B C₁ C₂ C₃ : Type*} [Category* B] [Category* C₁] [Category* C₂] [Category* C₃]
variable {L₁ : B ⥤ C₁} {L₂ : B ⥤ C₂} {L₃ : B ⥤ C₃}
variable {R₁ : C₁ ⥤ B} {R₂ : C₂ ⥤ B} {R₃ : C₃ ⥤ B}
variable (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₃ : L₃ ⊣ R₃)
variable {U : C₂ ⥤ C₁} {V : C₃ ⥤ C₂} {W : C₃ ⥤ C₁}

/-- The transition from one stage pullback to the restriction of the next,
obtained by transposing the unit at the next stage across the comparison. -/
def transitionOfRightComparison (e : R₂ ⟶ U ⋙ R₁) (P : B) :
    L₁.obj P ⟶ U.obj (L₂.obj P) :=
  (adj₁.homEquiv P _).symm (adj₂.unit.app P ≫ e.app (L₂.obj P))

/-- Restriction of the stage transition takes the first unit to the second,
after transport along the right-adjoint comparison. -/
@[reassoc (attr := simp)]
theorem unit_map_transitionOfRightComparison (e : R₂ ⟶ U ⋙ R₁) (P : B) :
    adj₁.unit.app P ≫ R₁.map (adj₁.transitionOfRightComparison adj₂ e P) =
      adj₂.unit.app P ≫ e.app (L₂.obj P) := by
  exact (adj₁.homEquiv P (U.obj (L₂.obj P))).apply_symm_apply
    (adj₂.unit.app P ≫ e.app (L₂.obj P))

/-- The right-adjoint comparison induces a transition natural in the source object. -/
@[reassoc]
theorem transitionOfRightComparison_naturality
    (e : R₂ ⟶ U ⋙ R₁) {P Q : B} (f : P ⟶ Q) :
    adj₁.transitionOfRightComparison adj₂ e P ≫ U.map (L₂.map f) =
      L₁.map f ≫ adj₁.transitionOfRightComparison adj₂ e Q := by
  apply (adj₁.homEquiv P _).injective
  simp only [Adjunction.homEquiv_apply, Functor.map_comp]
  have h₁ : f ≫ adj₁.unit.app Q = adj₁.unit.app P ≫ R₁.map (L₁.map f) :=
    adj₁.unit.naturality f
  have h₂ : f ≫ adj₂.unit.app Q = adj₂.unit.app P ≫ R₂.map (L₂.map f) :=
    adj₂.unit.naturality f
  rw [adj₁.unit_map_transitionOfRightComparison_assoc adj₂ e,
    ← reassoc_of% h₁, adj₁.unit_map_transitionOfRightComparison adj₂ e, reassoc_of% h₂]
  have h := e.naturality (L₂.map f)
  simp only [Functor.comp_map] at h
  rw [h]

/-- Coherent right-adjoint comparisons induce coherent stage transitions. -/
theorem transitionOfRightComparison_comp (e : R₂ ⟶ U ⋙ R₁) (d : R₃ ⟶ V ⋙ R₂)
    (s : R₃ ⟶ W ⋙ R₁) (k : V ⋙ U ⟶ W) (P : B)
    (h : s.app (L₃.obj P) = d.app (L₃.obj P) ≫
      e.app (V.obj (L₃.obj P)) ≫ R₁.map (k.app (L₃.obj P))) :
    adj₁.transitionOfRightComparison adj₃ s P =
      adj₁.transitionOfRightComparison adj₂ e P ≫
        U.map (adj₂.transitionOfRightComparison adj₃ d P) ≫ k.app (L₃.obj P) := by
  apply (adj₁.homEquiv P _).injective
  simp only [Adjunction.homEquiv_apply, Functor.map_comp]
  rw [unit_map_transitionOfRightComparison, unit_map_transitionOfRightComparison_assoc, h]
  have hn := (e.naturality (adj₂.transitionOfRightComparison adj₃ d P)).symm
  -- Expand the map of the composite right functor in naturality.
  change e.app (L₂.obj P) ≫ R₁.map (U.map (adj₂.transitionOfRightComparison adj₃ d P)) =
    R₂.map (adj₂.transitionOfRightComparison adj₃ d P) ≫ e.app (V.obj (L₃.obj P)) at hn
  rw [reassoc_of% hn, unit_map_transitionOfRightComparison_assoc]

/-- If the right comparison at `L₁.obj P` is the image under `R₁` of the component
of `k`, then the induced transition is that component of `k`. -/
theorem transitionOfRightComparison_id {U : C₁ ⥤ C₁}
    (e : R₁ ⟶ U ⋙ R₁) (k : 𝟭 C₁ ⟶ U) (P : B)
    (h : e.app (L₁.obj P) = R₁.map (k.app (L₁.obj P))) :
    adj₁.transitionOfRightComparison adj₁ e P = k.app (L₁.obj P) := by
  apply (adj₁.homEquiv P _).injective
  rw [Adjunction.homEquiv_apply, Adjunction.homEquiv_apply, unit_map_transitionOfRightComparison, h]

/-- An endomorphism of a right adjoint that preserves the unit is the identity. -/
theorem eq_id_of_unit_compat (p : R₁ ⟶ R₁)
    (hp : ∀ x, adj₁.unit.app x = adj₁.unit.app x ≫ p.app (L₁.obj x)) :
    p = 𝟙 R₁ := by
  apply (conjugateEquiv adj₁ adj₁).symm.injective
  rw [← conjugateEquiv_id adj₁, Equiv.symm_apply_apply]
  ext x
  apply (adj₁.homEquiv x _).injective
  rw [Adjunction.homEquiv_apply, ← unit_conjugateEquiv_symm, ← hp]
  simp [Adjunction.homEquiv_apply]

/-- If the left comparisons compose, the unit equations force the direct right
comparison to be the composite through the middle stage. -/
theorem eq_comp_whiskerLeft_of_unit_compat {H : C₁ ⥤ C₂} {K : C₂ ⥤ C₃}
    (a : L₂ ≅ L₁ ⋙ H) (b : L₃ ≅ L₂ ⋙ K) (c : L₃ ≅ L₁ ⋙ H ⋙ K)
    (p : R₁ ⟶ H ⋙ R₂) (q : R₂ ⟶ K ⋙ R₃) (r : R₁ ⟶ (H ⋙ K) ⋙ R₃)
    (hc : c.hom = b.hom ≫ Functor.whiskerRight a.hom K)
    (hp : ∀ x, adj₂.unit.app x = adj₁.unit.app x ≫ p.app (L₁.obj x) ≫ R₂.map (a.inv.app x))
    (hq : ∀ x, adj₃.unit.app x = adj₂.unit.app x ≫ q.app (L₂.obj x) ≫ R₃.map (b.inv.app x))
    (hr : ∀ x, adj₃.unit.app x = adj₁.unit.app x ≫ r.app (L₁.obj x) ≫ R₃.map (c.inv.app x)) :
    r = p ≫ Functor.whiskerLeft H q := by
  have ha := (mateEquiv_eq_iff_unit_compat adj₁ adj₂ (L₂.leftUnitor ≪≫ a)
    (R₁.rightUnitor.hom ≫ p)).mpr (by simpa using hp)
  have hb := (mateEquiv_eq_iff_unit_compat adj₂ adj₃ (L₃.leftUnitor ≪≫ b)
    (R₂.rightUnitor.hom ≫ q)).mpr (by simpa using hq)
  -- The top edge of the pasted square is the composite of two identity functors.
  let e := Functor.associator (𝟭 B) (𝟭 B) L₃ ≪≫ (𝟭 B ⋙ L₃).leftUnitor ≪≫ L₃.leftUnitor ≪≫ c
  have he := (mateEquiv_eq_iff_unit_compat adj₁ adj₃ e
    ((Functor.associator R₁ (𝟭 B) (𝟭 B)).inv ≫ (R₁ ⋙ 𝟭 B).rightUnitor.hom ≫
      R₁.rightUnitor.hom ≫ r)).mpr (by simpa [e] using hr)
  have paste := mateEquiv_vcomp adj₁ adj₂ adj₃ (L₂.leftUnitor ≪≫ a).hom
    (L₃.leftUnitor ≪≫ b).hom
  have left : TwoSquare.hComp (L₂.leftUnitor ≪≫ a).hom (L₃.leftUnitor ≪≫ b).hom = e.hom := by
    ext x
    simp [e, hc, TwoSquare.hComp]
  rw [left, he, ha, hb] at paste
  ext x
  simpa [TwoSquare.vComp] using congr_app paste x

end CategoryTheory.Adjunction
