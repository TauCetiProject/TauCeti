/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomotopyCategory.ShortExact
public import TauCeti.Algebra.Homology.TotalComplex.AcyclicAssembly
public import TauCeti.CategoryTheory.GradedObject.Monoidal

/-!
# Short exact sequences of total complexes under exact coproducts

In degree `n` the total complex of a double complex is the coproduct of its terms on the
antidiagonal `n`. When coproducts of the shape of every antidiagonal are exact, as in a category
of modules, a short complex of double complexes which is short exact in each bidegree therefore
induces a short exact sequence of total complexes
(`HomologicalComplex₂.totalShortComplex_shortExact_of_hasExactColimitsOfShape`).

This complements `HomologicalComplex₂.totalShortComplex_shortExact`, which needs no exactness of
coproducts but asks for a splitting in each bidegree. Exactness of the coproducts cannot be
dropped when antidiagonals are infinite: for double complexes with zero differentials concentrated
on the antidiagonal `0`, the degree `0` map of total complexes is the coproduct of the maps in the
separate bidegrees, and in an abelian category whose countable coproducts are not exact some such
coproduct of monomorphisms is not a monomorphism.

For a short exact sequence of total complexes of double complexes `S.X₁ ⟶ S.X₂ ⟶ S.X₃` on
`ℤ × ℤ`, where `S.X₃` is concentrated in a column `c` and `S.X₁` in the column `c + 1`, the
connecting map is computed by the horizontal differential of `S.X₂` from the column `c` to the
column `c + 1`, with no sign
(`HomologicalComplex₂.totalShortComplex_δ_comp_homologyMap_shiftIsoTotalOfIsZero_inv`).
-/

public section

open CategoryTheory Limits

namespace HomologicalComplex₂

variable {C : Type*} [Category* C] [Abelian C] {I₁ I₂ I₁₂ : Type*}
  {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} (c₁₂ : ComplexShape I₁₂)
  [TotalComplexShape c₁ c₂ c₁₂] [DecidableEq I₁₂] (S : ShortComplex (HomologicalComplex₂ C c₁ c₂))
  [S.X₁.HasTotal c₁₂] [S.X₂.HasTotal c₁₂] [S.X₃.HasTotal c₁₂]

/-- With exact coproducts of the shape of every antidiagonal, a short complex of double complexes
which is short exact in each bidegree induces a short exact sequence of total complexes. -/
lemma totalShortComplex_shortExact_of_hasExactColimitsOfShape
    [∀ n, HasColimitsOfShape (Discrete (ComplexShape.π c₁ c₂ c₁₂ ⁻¹' {n})) C]
    [∀ n, HasExactColimitsOfShape (Discrete (ComplexShape.π c₁ c₂ c₁₂ ⁻¹' {n})) C]
    (hS : ∀ i₁ i₂, ((S.map (HomologicalComplex.eval _ c₁ i₁)).map
      (HomologicalComplex.eval C c₂ i₂)).ShortExact) :
    (totalShortComplex c₁₂ S).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  -- the degree `n` part is the coproduct over the antidiagonal `n` of the bidegree sequences
  let T : ShortComplex (GradedObject (I₁ × I₂) C) :=
    ShortComplex.mk (toGradedObjectMap S.f) (toGradedObjectMap S.g) (by
      ext ⟨i₁, i₂⟩
      simp [← HomologicalComplex.comp_f, S.zero])
  -- degree `n` of `total.map φ` is `GradedObject.mapMap (toGradedObjectMap φ) _ n` by definition
  -- (Mathlib's `total.forget_map`)
  exact GradedObject.shortExact_mapMap T (ComplexShape.π c₁ c₂ c₁₂) n fun ⟨i₁, i₂⟩ ↦ hS i₁ i₂

/-- Transporting the second index of a summand of the total complex along an equality does not
change the inclusion of that summand. This is Mathlib's `HomologicalComplex₂.XXIsoOfEq_hom_ιTotal`
for the isomorphism `HomologicalComplex.XIsoOfEq` of the column, the form produced by the
naturality of the vertical differentials. -/
@[reassoc (attr := simp)]
lemma XIsoOfEq_hom_ιTotal {C : Type*} [Category* C] [Preadditive C] {I₁ I₂ I₁₂ : Type*}
    {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} (c₁₂ : ComplexShape I₁₂)
    [TotalComplexShape c₁ c₂ c₁₂] [DecidableEq I₁₂] (K : HomologicalComplex₂ C c₁ c₂)
    [K.HasTotal c₁₂] (i₁ : I₁)
    {i₂ i₂' : I₂} (h : i₂ = i₂') (i₁₂ : I₁₂) (h' : ComplexShape.π c₁ c₂ c₁₂ (i₁, i₂') = i₁₂) :
    ((K.X i₁).XIsoOfEq h).hom ≫ K.ιTotal c₁₂ i₁ i₂' i₁₂ h' =
      K.ιTotal c₁₂ i₁ i₂ i₁₂ (by rw [h, h']) :=
  K.XXIsoOfEq_hom_ιTotal c₁₂ rfl h i₁₂ h'

section Columns

open HomologicalComplex

variable {C : Type*} [Category* C] [Abelian C]
  (S : ShortComplex (HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ)))
  [S.X₁.HasTotal (ComplexShape.up ℤ)] [S.X₂.HasTotal (ComplexShape.up ℤ)]
  [S.X₃.HasTotal (ComplexShape.up ℤ)] (c : ℤ)
  (h₁ : ∀ p, p ≠ c + 1 → IsZero (S.X₁.X p)) (h₃ : ∀ p, p ≠ c → IsZero (S.X₃.X p))
  [IsIso (S.f.f (c + 1))] [IsIso (S.g.f c)]

/-- The cochain map `S.X₃⟦-c⟧ ⟶ S.X₁⟦-c⟧`, read on total complexes, from the differential of the
column `c` to the column `c + 1` of `S.X₂`: this computes the connecting map of the total
complexes when `S.X₃` is concentrated in the column `c` and `S.X₁` in the column `c + 1`. -/
private noncomputable def totalShortComplexConnectingHom :
    S.X₃.total (ComplexShape.up ℤ) ⟶ (S.X₁.total (ComplexShape.up ℤ))⟦(1 : ℤ)⟧ :=
  (S.X₃.shiftIsoTotalOfIsZero c h₃).inv ≫
    (inv (S.g.f c) ≫ S.X₂.d c (c + 1) ≫ inv (S.f.f (c + 1)))⟦-c⟧' ≫
    (shiftFunctorAdd' (CochainComplex C ℤ) (-(c + 1)) 1 (-c) (by lia)).hom.app _ ≫
    (S.X₁.shiftIsoTotalOfIsZero (c + 1) h₁).hom⟦(1 : ℤ)⟧'

/-- The section of the total complex of `S.X₂ ⟶ S.X₃` in degree `n`, on the column `c`. -/
private noncomputable def totalShortComplexSection (n : ℤ) :
    (S.X₃.total (ComplexShape.up ℤ)).X n ⟶ (S.X₂.total (ComplexShape.up ℤ)).X n :=
  (S.X₃.shiftIsoTotalOfIsZero c h₃).inv.f n ≫ (inv (S.g.f c)).f (n + -c) ≫
    S.X₂.ιTotal (ComplexShape.up ℤ) c (n + -c) n (by simp)

omit [S.X₁.HasTotal (ComplexShape.up ℤ)] [IsIso (S.f.f (c + 1))] in
private lemma totalShortComplexSection_comp_g (n : ℤ) :
    totalShortComplexSection S c h₃ n ≫ (total.map S.g (ComplexShape.up ℤ)).f n = 𝟙 _ := by
  rw [totalShortComplexSection, Category.assoc, Category.assoc, ιTotal_map, ← comp_f_assoc,
    IsIso.inv_hom_id, id_f, Category.id_comp, ← shiftIsoTotalOfIsZero_hom_f S.X₃ c h₃, ← comp_f,
    Iso.inv_hom_id, id_f]

private lemma totalShortComplexSection_d (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    totalShortComplexSection S c h₃ n₀ ≫ (S.X₂.total (ComplexShape.up ℤ)).d n₀ n₁ =
      (S.X₃.total (ComplexShape.up ℤ)).d n₀ n₁ ≫ totalShortComplexSection S c h₃ n₁ +
        (totalShortComplexConnectingHom S c h₁ h₃).f n₀ ≫
          (CochainComplex.shiftFunctorObjXIso (S.X₁.total (ComplexShape.up ℤ)) 1 n₀ n₁
            (by lia)).hom ≫
            (total.map S.f (ComplexShape.up ℤ)).f n₁ := by
  subst h
  rw [← cancel_epi ((S.X₃.shiftIsoTotalOfIsZero c h₃).hom.f n₀)]
  have h₁' : (ComplexShape.up ℤ).Rel c (c + 1) := rfl
  have h₂ : (ComplexShape.up ℤ).Rel (n₀ + -c) (n₀ + 1 + -c) := by
    simp only [ComplexShape.up_Rel]; lia
  have e (n : ℤ) : (S.X₃.shiftIsoTotalOfIsZero c h₃).hom.f n ≫
      (S.X₃.shiftIsoTotalOfIsZero c h₃).inv.f n = 𝟙 _ := by
    rw [← comp_f, Iso.hom_inv_id, id_f]
  have h₁'' : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (c + 1, n₀ + -c) = n₀ + 1 := by simp only [ComplexShape.π_def]; lia
  have h₂' : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (c, n₀ + 1 + -c) = n₀ + 1 := by simp only [ComplexShape.π_def]; lia
  simp only [totalShortComplexSection, totalShortComplexConnectingHom, Preadditive.comp_add,
    Category.assoc, reassoc_of% e, Hom.comm_assoc, comp_f]
  have hc := (inv (S.g.f c)).comm (n₀ + -c) (n₀ + 1 + -c)
  rw [Hom.inv_f_apply, Hom.inv_f_apply] at hc
  simp [total_d, d₁_eq S.X₂ _ h₁' (n₀ + -c) (n₀ + 1) h₁'', d₂_eq S.X₂ _ c h₂ (n₀ + 1) h₂',
    CochainComplex.shiftFunctorAdd'_hom_app_f',
    ← XIsoOfEq_hom_naturality_assoc, reassoc_of% hc, add_comm]

/-- **The connecting map of two adjacent columns.** Let `S` be a short complex of double complexes,
with short exact sequence of total complexes, such that `S.X₃` is concentrated in the column `c`,
`S.X₁` in the column `c + 1`, and `S.X₂ ⟶ S.X₃` on the column `c` and `S.X₁ ⟶ S.X₂` on the column
`c + 1` are isomorphisms. Identify the total complexes of `S.X₃` and `S.X₁` with these columns,
shifted (`HomologicalComplex₂.shiftIsoTotalOfIsZero`), so that both cohomologies in the degrees
`n₀ = c + m` and `n₁ = n₀ + 1` become cohomologies of columns in the degree `m`. Then the
connecting map `H^{n₀}(Tot S.X₃) ⟶ H^{n₁}(Tot S.X₁)` is the map induced on `H^m` by the
horizontal differential `S.X₂.X c ⟶ S.X₂.X (c + 1)` of the middle term, with no sign. -/
theorem totalShortComplex_δ_comp_homologyMap_shiftIsoTotalOfIsZero_inv
    (hS : (totalShortComplex (ComplexShape.up ℤ) S).ShortExact) (n₀ n₁ m : ℤ) (h : n₀ + 1 = n₁)
    (hm : c + m = n₀) :
    hS.δ n₀ n₁ (by simpa using h) ≫
        homologyMap (S.X₁.shiftIsoTotalOfIsZero (c + 1) h₁).inv n₁ ≫
          ((homologyFunctor C (ComplexShape.up ℤ) 0).shiftIso (-(c + 1)) n₁ m
            (by lia)).hom.app _ =
      homologyMap (S.X₃.shiftIsoTotalOfIsZero c h₃).inv n₀ ≫
        ((homologyFunctor C (ComplexShape.up ℤ) 0).shiftIso (-c) n₀ m (by lia)).hom.app _ ≫
          homologyMap (inv (S.g.f c) ≫ S.X₂.d c (c + 1) ≫ inv (S.f.f (c + 1))) m := by
  rw [hS.δ_eq_homologyMap_comp_shiftIso_hom_app (totalShortComplexConnectingHom S c h₁ h₃) n₀ n₁ h
    (totalShortComplexSection S c h₃ n₀) (totalShortComplexSection S c h₃ n₁)
    (totalShortComplexSection_comp_g S c h₃ n₀) (totalShortComplexSection_d S c h₁ h₃ n₀ n₁ h)]
  have key := (homologyFunctor C (ComplexShape.up ℤ) 0).shiftIso_add'_hom_app 1 (-(c + 1)) (-c)
    (by lia) n₀ n₁ m (by lia) (by lia) (S.X₁.X (c + 1))
  rw [totalShortComplexConnectingHom]
  generalize inv (S.g.f c) ≫ S.X₂.d c (c + 1) ≫ inv (S.f.f (c + 1)) = dk
  simp only [homologyMap_comp, Category.assoc,
    CochainComplex.homologyMap_shift_comp_homologyFunctor_shiftIso_hom_app_assoc]
  rw [← homologyMap_comp_assoc (S.X₁.shiftIsoTotalOfIsZero (c + 1) h₁).hom, Iso.hom_inv_id,
    homologyMap_id, Category.id_comp,
    ← CochainComplex.homologyMap_shift_comp_homologyFunctor_shiftIso_hom_app, key]
  -- `(homologyFunctor C (up ℤ) 0).shift n₀` maps a morphism to its `homologyMap` in degree `n₀`
  rfl

end Columns

end HomologicalComplex₂
