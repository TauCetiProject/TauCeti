/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Adjunction.Mates

/-!
# Coherence of right adjoint comparisons with fixed source

For adjunctions with common source, a transition `H` and an isomorphism
`L₂ ≅ L₁ ⋙ H` give a mate `R₁ ⟶ H ⋙ R₂`. We take right comparison
isomorphisms satisfying the unit equations. The identity and cocycle laws
for the left comparisons imply the corresponding laws for the right
comparisons. The equations do not require full faithfulness.

## References

* P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343v4,
  Lemma 17.1 and Corollary 17.2, pp. 96–97, for the cutoff setting.
* `Adjunction.mateEquiv_eq_iff_unit_compat` for the unit test.
-/

public section

namespace CategoryTheory.Adjunction

variable {C D E F : Type*} [Category* C] [Category* D] [Category* E] [Category* F]
  {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : C ⥤ E} {R₂ : E ⥤ C} {L₃ : C ⥤ F} {R₃ : F ⥤ C}

/-- A right comparison satisfying the unit equation for the identity transition is
the identity. -/
theorem rightComparison_id (adj : L₁ ⊣ R₁) (p : R₁ ≅ R₁)
    (hp : ∀ x, adj.unit.app x = adj.unit.app x ≫ p.hom.app (L₁.obj x)) :
    p = Iso.refl R₁ := by
  apply Iso.ext
  have h := mateEquiv_eq_iff_unit_compat adj adj
    (G := 𝟭 C) (H := 𝟭 D) (Iso.refl L₁)
  exact (h p.hom).mpr (by simpa using hp) |>.symm.trans
    ((h (𝟙 R₁)).mpr (by simp))

/-- For three adjunctions with common source, the left cocycle implies the right
cocycle for comparison isomorphisms satisfying the unit equations. -/
theorem rightComparison_comp (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₃ : L₃ ⊣ R₃)
    {H : D ⥤ E} {K : E ⥤ F} (a : L₂ ≅ L₁ ⋙ H) (b : L₃ ≅ L₂ ⋙ K)
    (c : L₃ ≅ L₁ ⋙ H ⋙ K) (p : R₁ ≅ H ⋙ R₂) (q : R₂ ≅ K ⋙ R₃)
    (r : R₁ ≅ (H ⋙ K) ⋙ R₃)
    (hc : c.hom = b.hom ≫ Functor.whiskerRight a.hom K)
    (hp : ∀ x, adj₂.unit.app x = adj₁.unit.app x ≫ p.hom.app (L₁.obj x) ≫
      R₂.map (a.inv.app x))
    (hq : ∀ x, adj₃.unit.app x = adj₂.unit.app x ≫ q.hom.app (L₂.obj x) ≫
      R₃.map (b.inv.app x))
    (hr : ∀ x, adj₃.unit.app x = adj₁.unit.app x ≫ r.hom.app (L₁.obj x) ≫
      R₃.map (c.inv.app x)) :
    r.hom = p.hom ≫ Functor.whiskerLeft H q.hom := by
  have h := mateEquiv_eq_iff_unit_compat adj₁ adj₃ (G := 𝟭 C) (H := H ⋙ K) c
  refine ((h r.hom).mpr (by simpa using hr)).symm.trans ((h _).mpr ?_)
  intro x
  have hinv : c.inv.app x = K.map (a.inv.app x) ≫ b.inv.app x := by
    apply (cancel_epi (c.hom.app x)).mp
    rw [Iso.hom_inv_id_app, hc]
    simp
  rw [hq, hp, hinv]
  simp [Category.assoc]

end CategoryTheory.Adjunction
