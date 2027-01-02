/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Envelope.Mat.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor

/-!
# Duals in the matrix category

Let `C` be a monoidal preadditive category, and let `M` and `N` be objects of the matrix category
`Mat_ C`, that is finite families of objects of `C`. If the index types of `M` and `N` are
identified by an equivalence `e : M.ι ≃ N.ι` and each `M.X i` is paired with `N.X (e i)` by an
exact pairing of `C`, then `M` and `N` form an exact pairing in `Mat_ C`. Its coevaluation and
evaluation are the diagonal matrices whose diagonal entries are the coevaluations and evaluations of
the summands:

```
η u (i, j) = η_ (M.X i) (N.X (e i)) ≫ M.X i ◁ 𝟙 (e i) j
ε (j, i) u = 𝟙 j (e i) ▷ M.X i ≫ ε_ (M.X i) (N.X (e i))
```

where `𝟙 j j'` is the entry of the identity matrix of `N`, so that only the entries with
`j = e i` are nonzero. The zigzag identities hold entrywise because they hold in `C`.

In particular the right dual of `M` is the family of right duals `i ↦ (M.X i)ᘁ` and its left dual
is the family of left duals `i ↦ ᘁ(M.X i)`, both over the same index type, so the matrix category
of a right rigid, left rigid or rigid monoidal preadditive category is again right rigid, left
rigid or rigid. The adjoint mate of a matrix is the transpose of the matrix of adjoint mates of its
entries. Together with the rigid structure on the idempotent completion
(`CategoryTheory.Idempotents.Karoubi.instRigidCategory`), this makes the additive and idempotent
envelope `Karoubi (Mat_ C)` of a rigid monoidal preadditive category rigid.

## Main declarations

* `CategoryTheory.Mat_.exactPairing`: the exact pairing of `M` and `N` induced by an equivalence
  `e : M.ι ≃ N.ι` and exact pairings of `M.X i` and `N.X (e i)`, with entries given by
  `Mat_.exactPairing_coevaluation_apply` and `Mat_.exactPairing_evaluation_apply`.
* `CategoryTheory.Mat_.instHasRightDual` and `CategoryTheory.Mat_.instHasLeftDual`: the right and
  left duals of `M` are the families of right and left duals of its summands, characterized by
  `Mat_.rightDual_ι`, `Mat_.rightDual_X`, `Mat_.leftDual_ι` and `Mat_.leftDual_X`.
* `CategoryTheory.Mat_.instRigidCategory`: the matrix category of a rigid monoidal preadditive
  category is rigid, and likewise for right and left rigidity.
* `CategoryTheory.Mat_.rightAdjointMate_apply` and `CategoryTheory.Mat_.leftAdjointMate_apply`:
  adjoint mates in `Mat_ C` are computed entrywise, with the indices transposed.
* `CategoryTheory.Mat_.mapRightDualIso_embedding_hom_apply`,
  `CategoryTheory.Mat_.mapLeftDualIso_embedding_hom_apply` and
  `CategoryTheory.Mat_.mapDoubleRightDualIso_embedding_hom_apply`: the comparisons of right duals,
  of left duals and of double right duals for the embedding of `C` are identity matrices, and so
  are their inverses.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §2.10, for
  duals and adjoint mates in a monoidal category.
-/

public section

namespace CategoryTheory.Mat_

open MonoidalCategory ExactPairing

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

section ExactPairing

variable {M N : Mat_ C} (e : M.ι ≃ N.ι) (p : ∀ i, ExactPairing (M.X i) (N.X (e i)))

/-- The coevaluation of `Mat_.exactPairing e p`: the diagonal matrix of the coevaluations of the
summands. -/
private noncomputable def coev : 𝟙_ (Mat_ C) ⟶ M ⊗ N :=
  fun _ q ↦ η_ (M.X q.1) (N.X (e q.1)) ≫ M.X q.1 ◁ (𝟙 N : N ⟶ N) (e q.1) q.2

/-- The evaluation of `Mat_.exactPairing e p`: the diagonal matrix of the evaluations of the
summands. -/
private noncomputable def ev : N ⊗ M ⟶ 𝟙_ (Mat_ C) :=
  fun q _ ↦ (𝟙 N : N ⟶ N) q.1 (e q.2) ▷ M.X q.2 ≫ ε_ (M.X q.2) (N.X (e q.2))

/-- The zigzag identity on `M`, entrywise: only the summand of `(M ⊗ N) ⊗ M` indexed by
`((k, e k), i)` contributes to the entry at `((u, i), (k, u'))`, and there the zigzag identity of
`C` applies. -/
private theorem coev_whiskerRight_comp_whiskerLeft_ev :
    coev e p ▷ M ≫ (α_ M N M).hom ≫ M ◁ ev e p = (λ_ M).hom ≫ (ρ_ M).inv := by
  ext ⟨u, i⟩ ⟨k, u'⟩
  rw [comp_apply, leftUnitor_hom_comp_apply, ← Category.id_comp (ρ_ M).inv,
    comp_rightUnitor_inv_apply]
  simp only [associator_hom_comp_apply]
  refine (Fintype.sum_eq_single ((k, e k), i) ?_).trans ?_
  · rintro ⟨⟨a, b⟩, c⟩ h
    simp only [whiskerRight_apply, whiskerLeft_apply, coev, ev]
    by_cases hc : i = c
    · subst hc
      by_cases ha : a = k
      · subst ha
        have hb : e a ≠ b := fun hb ↦ h (by rw [hb])
        simp [hb]
      · simp [ha]
    · simp [hc]
  · simp only [whiskerRight_apply, whiskerLeft_apply, coev, ev]
    by_cases hik : i = k
    · subst hik
      simp
    · simp [hik, Ne.symm hik]

/-- The zigzag identity on `N`, entrywise: only the summand of `(N ⊗ M) ⊗ N` indexed by
`((e b, b), l)` contributes to the entry at `((e b, u), (u', l))`, and there the zigzag identity
of `C` applies. -/
private theorem whiskerLeft_coev_comp_ev_whiskerRight :
    N ◁ coev e p ≫ (α_ N M N).inv ≫ ev e p ▷ N = (ρ_ N).hom ≫ (λ_ N).inv := by
  ext ⟨j, u⟩ ⟨u', l⟩
  obtain ⟨b, rfl⟩ := e.surjective j
  rw [← Category.assoc, comp_apply, rightUnitor_hom_comp_apply, ← Category.id_comp (λ_ N).inv,
    comp_leftUnitor_inv_apply]
  simp only [comp_associator_inv_apply]
  refine (Fintype.sum_eq_single ((e b, b), l) ?_).trans ?_
  · rintro ⟨⟨a, b'⟩, c⟩ h
    simp only [whiskerRight_apply, whiskerLeft_apply, coev, ev]
    by_cases ha : e b = a
    · subst ha
      by_cases hc : c = l
      · subst hc
        have hb : e b ≠ e b' := fun hb ↦ h (by rw [e.injective hb])
        simp [hb]
      · simp [hc]
    · simp [ha]
  · simp only [whiskerRight_apply, whiskerLeft_apply, coev, ev]
    by_cases hl : e b = l
    · subst hl
      simp
    · simp [hl]

/-- An equivalence `e : M.ι ≃ N.ι` of index types, together with exact pairings of the summands
`M.X i` and `N.X (e i)`, induces an exact pairing of `M` and `N` in `Mat_ C`. Its coevaluation and
evaluation are the diagonal matrices of the coevaluations and evaluations of the summands
(`Mat_.exactPairing_coevaluation_apply`, `Mat_.exactPairing_evaluation_apply`). -/
@[instance_reducible]
noncomputable def exactPairing : ExactPairing M N where
  coevaluation' := coev e p
  evaluation' := ev e p
  coevaluation_evaluation' := whiskerLeft_coev_comp_ev_whiskerRight e p
  evaluation_coevaluation' := coev_whiskerRight_comp_whiskerLeft_ev e p

/-- The entries of the coevaluation of `Mat_.exactPairing`: the coevaluations of the summands on
the diagonal `j = e i`, and zero elsewhere. -/
@[simp]
theorem exactPairing_coevaluation_apply (u : (𝟙_ (Mat_ C)).ι) (q : M.ι × N.ι) :
    (@ExactPairing.coevaluation _ _ _ M N (exactPairing e p)) u q =
      η_ (M.X q.1) (N.X (e q.1)) ≫ M.X q.1 ◁ (𝟙 N : N ⟶ N) (e q.1) q.2 :=
  (rfl)

/-- The entries of the evaluation of `Mat_.exactPairing`: the evaluations of the summands on the
diagonal `j = e i`, and zero elsewhere. -/
@[simp]
theorem exactPairing_evaluation_apply (q : N.ι × M.ι) (u : (𝟙_ (Mat_ C)).ι) :
    (@ExactPairing.evaluation _ _ _ M N (exactPairing e p)) q u =
      (𝟙 N : N ⟶ N) q.1 (e q.2) ▷ M.X q.2 ≫ ε_ (M.X q.2) (N.X (e q.2)) :=
  (rfl)

end ExactPairing

-- The dual objects are exposed so that the projection lemmas below are `rfl` lemmas, usable by
-- `dsimp` to rewrite duals occurring inside the types of morphisms.
@[expose] section Duals

/-- The right dual of a family `M` is the family `i ↦ (M.X i)ᘁ` of right duals of its summands. -/
noncomputable instance instHasRightDual (M : Mat_ C) [∀ i, HasRightDual (M.X i)] :
    HasRightDual M where
  rightDual := ⟨M.ι, fun i ↦ (M.X i)ᘁ⟩
  exact := exactPairing (Equiv.refl M.ι) fun _ ↦ HasRightDual.exact

/-- The right dual of `M` is indexed by the index type of `M`. -/
@[simp]
theorem rightDual_ι (M : Mat_ C) [∀ i, HasRightDual (M.X i)] : (Mᘁ).ι = M.ι :=
  rfl

/-- The summands of the right dual of `M` are the right duals of the summands of `M`. -/
@[simp]
theorem rightDual_X (M : Mat_ C) [∀ i, HasRightDual (M.X i)] (i : M.ι) : (Mᘁ).X i = (M.X i)ᘁ :=
  rfl

/-- The entries of the coevaluation of the right dual of `M`: the coevaluations of the summands on
the diagonal, and zero elsewhere. -/
@[simp]
theorem coevaluation_rightDual_apply (M : Mat_ C) [∀ i, HasRightDual (M.X i)]
    (u : (𝟙_ (Mat_ C)).ι) (q : M.ι × M.ι) :
    (η_ M Mᘁ) u q = η_ (M.X q.1) (M.X q.1)ᘁ ≫ M.X q.1 ◁ (𝟙 Mᘁ : Mᘁ ⟶ Mᘁ) q.1 q.2 :=
  (rfl)

/-- The entries of the evaluation of the right dual of `M`: the evaluations of the summands on the
diagonal, and zero elsewhere. -/
@[simp]
theorem evaluation_rightDual_apply (M : Mat_ C) [∀ i, HasRightDual (M.X i)] (q : M.ι × M.ι)
    (u : (𝟙_ (Mat_ C)).ι) :
    (ε_ M Mᘁ) q u = (𝟙 Mᘁ : Mᘁ ⟶ Mᘁ) q.1 q.2 ▷ M.X q.2 ≫ ε_ (M.X q.2) (M.X q.2)ᘁ :=
  (rfl)

/-- The left dual of a family `M` is the family `i ↦ ᘁ(M.X i)` of left duals of its summands. -/
noncomputable instance instHasLeftDual (M : Mat_ C) [∀ i, HasLeftDual (M.X i)] :
    HasLeftDual M where
  leftDual := ⟨M.ι, fun i ↦ ᘁ(M.X i)⟩
  exact := exactPairing (N := M) (Equiv.refl M.ι) fun _ ↦ HasLeftDual.exact

/-- The left dual of `M` is indexed by the index type of `M`. -/
@[simp]
theorem leftDual_ι (M : Mat_ C) [∀ i, HasLeftDual (M.X i)] : (ᘁM : Mat_ C).ι = M.ι :=
  rfl

/-- The summands of the left dual of `M` are the left duals of the summands of `M`. -/
@[simp]
theorem leftDual_X (M : Mat_ C) [∀ i, HasLeftDual (M.X i)] (i : M.ι) :
    (ᘁM : Mat_ C).X i = (ᘁ(M.X i) : C) :=
  rfl

/-- The entries of the coevaluation of the left dual of `M`: the coevaluations of the summands on
the diagonal, and zero elsewhere. -/
@[simp]
theorem coevaluation_leftDual_apply (M : Mat_ C) [∀ i, HasLeftDual (M.X i)]
    (u : (𝟙_ (Mat_ C)).ι) (q : M.ι × M.ι) :
    (η_ (ᘁM) M) u q = η_ (ᘁ(M.X q.1) : C) (M.X q.1) ≫ (ᘁ(M.X q.1) : C) ◁ (𝟙 M : M ⟶ M) q.1 q.2 :=
  (rfl)

/-- The entries of the evaluation of the left dual of `M`: the evaluations of the summands on the
diagonal, and zero elsewhere. -/
@[simp]
theorem evaluation_leftDual_apply (M : Mat_ C) [∀ i, HasLeftDual (M.X i)] (q : M.ι × M.ι)
    (u : (𝟙_ (Mat_ C)).ι) :
    (ε_ (ᘁM) M) q u = (𝟙 M : M ⟶ M) q.1 q.2 ▷ (ᘁ(M.X q.2) : C) ≫ ε_ (ᘁ(M.X q.2) : C) (M.X q.2) :=
  (rfl)

/-- The matrix category of a right rigid monoidal preadditive category is right rigid. -/
noncomputable instance instRightRigidCategory [RightRigidCategory C] :
    RightRigidCategory (Mat_ C) where

/-- The matrix category of a left rigid monoidal preadditive category is left rigid. -/
noncomputable instance instLeftRigidCategory [LeftRigidCategory C] :
    LeftRigidCategory (Mat_ C) where

/-- The matrix category of a rigid monoidal preadditive category is rigid. -/
noncomputable instance instRigidCategory [RigidCategory C] : RigidCategory (Mat_ C) where

end Duals

-- Prefer the singleton instances on embeddings so the duality formulas can match independently
-- of whether the ambient category is rigid. Both instances use the family construction above.
/-- A one-term family has a right dual when its summand does. -/
@[reducible]
noncomputable instance (priority := high) instHasRightDualEmbeddingObj
    (X : C) [HasRightDual X] : HasRightDual ((embedding C).obj X) :=
  @instHasRightDual C _ _ _ _ ((embedding C).obj X) (fun _ ↦ ‹HasRightDual X›)

/-- The right dual of a one-term family is the embedding of the right dual of its summand. -/
@[simp]
theorem rightDual_embedding_obj (X : C) [HasRightDual X] :
    ((embedding C).obj X)ᘁ = (embedding C).obj Xᘁ :=
  rfl

-- Apply the entry formulas to the explicit singleton family so the diagonal identities simplify
-- on its summand. The final match in `simpa using!` unfolds `embedding` to identify the families.
/-- The evaluation of an embedded object against its right dual has the original evaluation as
its only entry. -/
@[simp↓]
theorem evaluation_rightDual_embedding_obj (X : C) [HasRightDual X] :
    ε_ ((embedding C).obj X) (((embedding C).obj X)ᘁ) = fun _ _ ↦ ε_ X Xᘁ := by
  ext ⟨⟨⟩, ⟨⟩⟩ u
  simpa only [id_apply_self, id_whiskerRight, Category.id_comp] using!
    evaluation_rightDual_apply (⟨PUnit, fun _ ↦ X⟩ : Mat_ C) (PUnit.unit, PUnit.unit) u

/-- The coevaluation of an embedded object with its right dual has the original coevaluation as
its only entry. -/
@[simp↓]
theorem coevaluation_rightDual_embedding_obj (X : C) [HasRightDual X] :
    η_ ((embedding C).obj X) (((embedding C).obj X)ᘁ) = fun _ _ ↦ η_ X Xᘁ := by
  ext u ⟨⟨⟩, ⟨⟩⟩
  simpa only [id_apply_self, rightDual_X, whiskerLeft_id, Category.comp_id] using!
    coevaluation_rightDual_apply (⟨PUnit, fun _ ↦ X⟩ : Mat_ C) u (PUnit.unit, PUnit.unit)

/-- A one-term family has a left dual when its summand does. -/
@[reducible]
noncomputable instance (priority := high) instHasLeftDualEmbeddingObj
    (X : C) [HasLeftDual X] : HasLeftDual ((embedding C).obj X) :=
  @instHasLeftDual C _ _ _ _ ((embedding C).obj X) (fun _ ↦ ‹HasLeftDual X›)

/-- The left dual of a one-term family is the embedding of the left dual of its summand. -/
@[simp]
theorem leftDual_embedding_obj (X : C) [HasLeftDual X] :
    (ᘁ((embedding C).obj X) : Mat_ C) = (embedding C).obj (ᘁX) :=
  rfl

/-- The evaluation of an embedded object against its left dual has the original evaluation as
its only entry. -/
@[simp↓]
theorem evaluation_leftDual_embedding_obj (X : C) [HasLeftDual X] :
    ε_ (ᘁ((embedding C).obj X)) ((embedding C).obj X) = fun _ _ ↦ ε_ (ᘁX : C) X := by
  ext ⟨⟨⟩, ⟨⟩⟩ u
  simpa only [id_apply_self, id_whiskerRight, Category.id_comp] using!
    evaluation_leftDual_apply (⟨PUnit, fun _ ↦ X⟩ : Mat_ C) (PUnit.unit, PUnit.unit) u

/-- The coevaluation of an embedded object with its left dual has the original coevaluation as
its only entry. -/
@[simp↓]
theorem coevaluation_leftDual_embedding_obj (X : C) [HasLeftDual X] :
    η_ (ᘁ((embedding C).obj X)) ((embedding C).obj X) = fun _ _ ↦ η_ (ᘁX : C) X := by
  ext u ⟨⟨⟩, ⟨⟩⟩
  simpa only [id_apply_self, whiskerLeft_id, Category.comp_id] using!
    coevaluation_leftDual_apply (⟨PUnit, fun _ ↦ X⟩ : Mat_ C) u (PUnit.unit, PUnit.unit)

/-- The right adjoint mate of a matrix is the transpose of the matrix of right adjoint mates of
its entries. -/
@[simp]
theorem rightAdjointMate_apply {M N : Mat_ C} [∀ i, HasRightDual (M.X i)]
    [∀ j, HasRightDual (N.X j)] (f : M ⟶ N) (j : N.ι) (i : M.ι) : (fᘁ) j i = (f i j)ᘁ := by
  let g : Nᘁ ⟶ Mᘁ := fun j i ↦ (f i j)ᘁ
  suffices h : fᘁ = g by rw [h]
  -- Both sides are determined by their evaluation against `M`. The evaluations of `Mat_ C` are
  -- diagonal, so each entry of either evaluated side has a single nonzero term, and these agree
  -- by the defining property of the right adjoint mates of the entries.
  refine rightHom_ext (X := M) (Y := Mᘁ) ?_
  rw [rightAdjointMate_comp_evaluation]
  ext ⟨j, i⟩ u
  rw [comp_apply, comp_apply]
  simp only [whiskerRight_apply, whiskerLeft_apply, evaluation_rightDual_apply]
  refine (Fintype.sum_eq_single (j, j) ?_).trans
    (Eq.trans ?_ (Fintype.sum_eq_single (i, i) ?_).symm)
  · rintro ⟨a, b⟩ h
    by_cases ha : j = a
    · subst ha
      simp [show j ≠ b by rintro rfl; exact h rfl]
    · simp [ha]
  · simp [g, rightAdjointMate_comp_evaluation]
  · rintro ⟨a, b⟩ h
    by_cases hb : i = b
    · subst hb
      simp [show a ≠ i by rintro rfl; exact h rfl]
    · simp [hb]

/-- The left adjoint mate of a matrix is the transpose of the matrix of left adjoint mates of its
entries. -/
@[simp]
theorem leftAdjointMate_apply {M N : Mat_ C} [∀ i, HasLeftDual (M.X i)]
    [∀ j, HasLeftDual (N.X j)] (f : M ⟶ N) (j : N.ι) (i : M.ι) : (ᘁf) j i = ᘁ(f i j) := by
  let g : (ᘁN : Mat_ C) ⟶ ᘁM := fun j i ↦ ᘁ(f i j)
  suffices h : leftAdjointMate f = g by rw [h]
  -- Both sides are determined by their evaluation against `M`. The evaluations of `Mat_ C` are
  -- diagonal, so each entry of either evaluated side has a single nonzero term, and these agree
  -- by the defining property of the left adjoint mates of the entries.
  refine leftDualHom_ext (X := (ᘁM : Mat_ C)) (Y := M) ?_
  rw [leftAdjointMate_comp_evaluation]
  ext ⟨i, j⟩ u
  rw [comp_apply, comp_apply]
  simp only [whiskerRight_apply, whiskerLeft_apply, evaluation_leftDual_apply]
  refine (Fintype.sum_eq_single (j, j) ?_).trans
    (Eq.trans ?_ (Fintype.sum_eq_single (i, i) ?_).symm)
  · rintro ⟨a, b⟩ h
    by_cases hb : j = b
    · subst hb
      simp [show a ≠ j by rintro rfl; exact h rfl]
    · simp [hb]
  · simp [g, leftAdjointMate_comp_evaluation]
  · rintro ⟨a, b⟩ h
    by_cases ha : i = a
    · subst ha
      simp [show i ≠ b by rintro rfl; exact h rfl]
    · simp [ha]

/-! ### The comparison of duals for the embedding

The dual of a one-term family is the one-term family on the dual of its summand, by definition
(`Mat_.rightDual_embedding_obj`, `Mat_.leftDual_embedding_obj`), and the unit of `Mat_ C` is the
one-term family on `𝟙_ C`. These objects occur in the types of the morphisms below, so rewriting
does not identify the two forms. Where a composite passes through both forms, the laws of a category
and of whiskering are therefore applied as terms. -/

/-- The image under the embedding of a morphism `f : A ⊗ B ⟶ 𝟙_ C`, composed with the comparisons
for the tensor product and for the unit, has the only entry `f`. -/
private theorem embedding_μ_comp_map_comp_η_apply {A B : C} (f : A ⊗ B ⟶ 𝟙_ C)
    (p : ((embedding C).obj A ⊗ (embedding C).obj B).ι) (u : (𝟙_ (Mat_ C)).ι) :
    (Functor.LaxMonoidal.μ (embedding C) A B ≫ (embedding C).map f ≫
      Functor.OplaxMonoidal.η (embedding C)) p u = f := by
  rw [embedding_μ, embedding_η, embeddingUnitIso_inv, comp_apply, Fintype.sum_unique,
    embeddingTensorIso_hom_apply]
  -- Both factors `𝟙` are entries of identity matrices, typed by the two forms of the unit.
  exact (Category.id_comp _).trans
    (congrFun (congrFun (Category.comp_id ((embedding C).map f)) _) _)

section HasRightDual

variable (X : C) [HasRightDual X]

/-- The comparison of right duals for the embedding of `C` in its matrix category is the identity
matrix. -/
@[simp]
theorem mapRightDualIso_embedding_hom_apply (i : ((embedding C).obj Xᘁ).ι)
    (j : (((embedding C).obj X)ᘁ).ι) : ((embedding C).mapRightDualIso X).hom i j = 𝟙 Xᘁ := by
  have h : ((embedding C).mapRightDualIso X).hom = 𝟙 ((embedding C).obj Xᘁ) := by
    refine rightHom_ext (X := (embedding C).obj X) (Y := ((embedding C).obj X)ᘁ) ?_
    rw [Functor.mapRightDualIso_hom_whiskerRight_evaluation]
    -- The identity is typed by `(embedding C).obj Xᘁ`, the evaluation by the dual of the family.
    refine Eq.trans ?_
      ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)).symm
    rw [evaluation_rightDual_embedding_obj]
    ext p u
    exact embedding_μ_comp_map_comp_η_apply _ p u
  rcases i with ⟨⟩
  rcases j with ⟨⟩
  rw [h]
  exact id_apply_self ((embedding C).obj Xᘁ) PUnit.unit

/-- The inverse comparison of right duals for the embedding of `C` in its matrix category is the
identity matrix. -/
@[simp]
theorem mapRightDualIso_embedding_inv_apply (j : (((embedding C).obj X)ᘁ).ι)
    (i : ((embedding C).obj Xᘁ).ι) : ((embedding C).mapRightDualIso X).inv j i = 𝟙 Xᘁ := by
  have h := congrFun (congrFun ((embedding C).mapRightDualIso X).hom_inv_id i) i
  -- The family has one term: its index type is `PUnit` by definition.
  have : Subsingleton (((embedding C).obj X)ᘁ).ι := inferInstanceAs (Subsingleton PUnit)
  rw [comp_apply, Fintype.sum_subsingleton _ j, mapRightDualIso_embedding_hom_apply] at h
  -- The factor `𝟙 Xᘁ` is typed by the entry of the dual family, which is `Xᘁ` by definition.
  exact (Category.id_comp _).symm.trans (h.trans (id_apply_self _ _))

end HasRightDual

section HasLeftDual

variable (X : C) [HasLeftDual X]

/-- The comparison of left duals for the embedding of `C` in its matrix category is the identity
matrix. -/
@[simp]
theorem mapLeftDualIso_embedding_hom_apply (i : ((embedding C).obj (ᘁX : C)).ι)
    (j : (ᘁ((embedding C).obj X) : Mat_ C).ι) :
    ((embedding C).mapLeftDualIso X).hom i j = 𝟙 (ᘁX : C) := by
  have h : ((embedding C).mapLeftDualIso X).hom = 𝟙 ((embedding C).obj (ᘁX : C)) := by
    refine leftDualHom_ext (X := (ᘁ((embedding C).obj X) : Mat_ C)) (Y := (embedding C).obj X) ?_
    rw [Functor.whiskerLeft_mapLeftDualIso_hom_evaluation]
    -- The identity is typed by `(embedding C).obj (ᘁX)`, the evaluation by the dual of the family.
    refine Eq.trans ?_
      ((congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.id_comp _)).symm
    rw [evaluation_leftDual_embedding_obj]
    ext p u
    exact embedding_μ_comp_map_comp_η_apply _ p u
  rcases i with ⟨⟩
  rcases j with ⟨⟩
  rw [h]
  exact id_apply_self ((embedding C).obj (ᘁX : C)) PUnit.unit

/-- The inverse comparison of left duals for the embedding of `C` in its matrix category is the
identity matrix. -/
@[simp]
theorem mapLeftDualIso_embedding_inv_apply (j : (ᘁ((embedding C).obj X) : Mat_ C).ι)
    (i : ((embedding C).obj (ᘁX : C)).ι) :
    ((embedding C).mapLeftDualIso X).inv j i = 𝟙 (ᘁX : C) := by
  have h := congrFun (congrFun ((embedding C).mapLeftDualIso X).hom_inv_id i) i
  -- The family has one term: its index type is `PUnit` by definition.
  have : Subsingleton (ᘁ((embedding C).obj X) : Mat_ C).ι := inferInstanceAs (Subsingleton PUnit)
  rw [comp_apply, Fintype.sum_subsingleton _ j, mapLeftDualIso_embedding_hom_apply] at h
  -- The factor `𝟙 (ᘁX)` is typed by the entry of the dual family, which is `ᘁX` by definition.
  exact (Category.id_comp _).symm.trans (h.trans (id_apply_self _ _))

end HasLeftDual

section RightRigid

variable [RightRigidCategory C] (X : C)

/-- The comparison of double duals for the embedding of `C` in its matrix category is the identity
matrix. -/
@[simp]
theorem mapDoubleRightDualIso_embedding_hom_apply (i : ((embedding C).obj Xᘁᘁ).ι)
    (j : ((((embedding C).obj X)ᘁ)ᘁ).ι) :
    ((embedding C).mapDoubleRightDualIso X).hom i j = 𝟙 Xᘁᘁ := by
  rw [Functor.mapDoubleRightDualIso_hom, comp_apply]
  -- The sum over the terms of `((embedding C).obj Xᘁ)ᘁ` has one summand, and the entries of this
  -- family and of `(embedding C).obj Xᘁᘁ` are `Xᘁᘁ` by definition.
  refine (Fintype.sum_subsingleton _ PUnit.unit).trans ?_
  have h : (((embedding C).mapRightDualIso X).invᘁ) PUnit.unit j = 𝟙 Xᘁᘁ :=
    (rightAdjointMate_apply _ _ _).trans
      ((congrArg (fun g : Xᘁ ⟶ Xᘁ ↦ gᘁ) (mapRightDualIso_embedding_inv_apply X _ _)).trans
        rightAdjointMate_id)
  exact (congrArg₂ (· ≫ ·) (mapRightDualIso_embedding_hom_apply Xᘁ i PUnit.unit) h).trans
    (Category.id_comp _)

/-- The inverse comparison of double duals for the embedding of `C` in its matrix category is the
identity matrix. -/
@[simp]
theorem mapDoubleRightDualIso_embedding_inv_apply (j : ((((embedding C).obj X)ᘁ)ᘁ).ι)
    (i : ((embedding C).obj Xᘁᘁ).ι) :
    ((embedding C).mapDoubleRightDualIso X).inv j i = 𝟙 Xᘁᘁ := by
  rw [Functor.mapDoubleRightDualIso_inv, comp_apply]
  -- As for the comparison itself, the sum has one summand and the entries are `Xᘁᘁ` by definition.
  refine (Fintype.sum_subsingleton _ PUnit.unit).trans ?_
  have h : (((embedding C).mapRightDualIso X).homᘁ) j PUnit.unit = 𝟙 Xᘁᘁ :=
    (rightAdjointMate_apply _ _ _).trans
      ((congrArg (fun g : Xᘁ ⟶ Xᘁ ↦ gᘁ) (mapRightDualIso_embedding_hom_apply X _ _)).trans
        rightAdjointMate_id)
  exact (congrArg₂ (· ≫ ·) h (mapRightDualIso_embedding_inv_apply Xᘁ PUnit.unit i)).trans
    (Category.id_comp _)

end RightRigid

end CategoryTheory.Mat_
