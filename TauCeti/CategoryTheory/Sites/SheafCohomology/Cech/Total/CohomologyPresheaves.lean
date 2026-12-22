/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.TruncGEHomology
public import TauCeti.Algebra.Homology.Embedding.CochainComplex
public import TauCeti.Algebra.Homology.Embedding.TruncLE
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.Concentrated
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.LongExactSequence
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.QuasiIso

/-!
# Čech hypercohomology and the cohomology presheaves

Let `M` be a presheaf of integer-graded complexes whose values all vanish below a common degree.
Its cohomology presheaves are the presheaves `M ⋙ homologyFunctor q` of objectwise cohomology.
If every cohomology presheaf has zero Čech cohomology in every degree for a system of families,
then `M` has zero Čech hypercohomology in every degree for that system
(`TauCeti.CategoryTheory.isZero_cechHypercohomology_obj_of_isZero_cechCohomology`).

The proof inducts over canonical truncations, taken object by object. If the values of `M` vanish
below `c`, the truncation `τ_{≤ c} M` is concentrated in degree `c`, where it is the lowest
cohomology presheaf of `M`, so its hypercohomology is Čech cohomology of that presheaf by
`TauCeti.CategoryTheory.cechHypercohomologyIsoOfIsZero`. The cokernel of `τ_{≤ c} M ⟶ M` is
objectwise quasi-isomorphic to `τ_{≥ c + 1} M`, which vanishes below `c + 1` and has the higher
cohomology presheaves of `M`. The long exact sequence of Čech hypercohomology and its invariance
under objectwise quasi-isomorphisms complete the induction.

On a compact normal space this applies to presheaves of complexes of modules whose cohomology
presheaves vanish on the empty open and have zero sheafification, which is how locally acyclic
complexes are seen to have no Čech hypercohomology.

## References

* The Stacks Project, Cohomology of Sheaves, §20.25: Čech cohomology of bounded-below complexes
  of presheaves, which is filtered by the cohomology presheaves.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

universe w t v v' u u'

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] {A : Type u'} [Category.{v'} A] [Abelian A]

/-- The objectwise sequences `τ_{≤ c} M ⟶ M ⟶ cokernel`, as a short complex of presheaves of
complexes. At each object it is Mathlib's `HomologicalComplex.shortComplexTruncLE`. -/
private abbrev truncLEShortComplex (M : Cᵒᵖ ⥤ CochainComplex A ℤ) (c : ℤ) :
    ShortComplex (Cᵒᵖ ⥤ CochainComplex A ℤ) :=
  (ShortComplex.FunctorEquivalence.inverse _ _).obj
    (M ⋙ (ComplexShape.embeddingUpIntLE c).shortComplexTruncLEFunctor A)

variable [HasFiniteProducts C] [HasProducts.{w} A]
  {J : Type t} [Preorder J] (E : J → FormalCoproduct.{w} C)
  (hE : ∀ ⦃i j : J⦄, i ≤ j → Nonempty (E j ⟶ E i)) [HasColimitsOfShape J A]

/-- The truncation `τ_{≥ c + 1}` of the cokernel of `τ_{≤ c} M ⟶ M` has Čech-acyclic cohomology
presheaves when `M` does. -/
private lemma isZero_cechCohomology_obj_truncGE_truncLEShortComplex_X₃
    (M : Cᵒᵖ ⥤ CochainComplex A ℤ) (c : ℤ)
    (hH : ∀ (q : ℤ) (m : ℕ), IsZero ((cechCohomology A E hE m).obj
      (M ⋙ HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) q))) (q : ℤ) (m : ℕ) :
    IsZero ((cechCohomology A E hE m).obj ((truncLEShortComplex M c).X₃ ⋙
      (ComplexShape.embeddingUpIntGE (c + 1)).truncGEFunctor A ⋙
        HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) q)) := by
  let S := truncLEShortComplex M c
  have (X : Cᵒᵖ) : (S.X₃.obj X).IsGE (c + 1) := (M.obj X).isGE_shortComplexTruncLE_X₃ c
  let π := Functor.whiskerRight (Functor.whiskerLeft S.X₃
    ((ComplexShape.embeddingUpIntGE (c + 1)).πTruncGENatTrans A))
      (HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) q)
  -- the cokernel is exact in degrees at most `c`, so its truncation is a quasi-isomorphism
  have (X : Cᵒᵖ) : IsIso (π.app X) := by
    simp only [π, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      ComplexShape.Embedding.πTruncGENatTrans_app, HomologicalComplex.homologyFunctor_map]
    have := ((S.X₃.obj X).quasiIso_πTruncGE_iff_isSupported
      (ComplexShape.embeddingUpIntGE (c + 1))).2 inferInstance
    infer_instance
  have := NatIso.isIso_of_isIso_app π
  refine IsZero.of_iso ?_ ((cechCohomology A E hE m).mapIso (asIso π).symm)
  by_cases hqc : c < q
  · -- above `c`, the cokernel has the cohomology presheaves of `M`
    have (X : Cᵒᵖ) : IsIso ((Functor.whiskerRight S.g
        (HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) q)).app X) :=
      (M.obj X).isIso_homologyMap_shortComplexTruncLE_g _ q
        ((ComplexShape.notMem_range_embeddingUpIntLE_iff c q).2 hqc)
    have := NatIso.isIso_of_isIso_app (Functor.whiskerRight S.g
      (HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) q))
    exact (hH q m).of_iso ((cechCohomology A E hE m).mapIso
      (asIso (Functor.whiskerRight S.g _)).symm)
  · exact (cechCohomology A E hE m).map_isZero (Functor.isZero _ fun X ↦
      ((S.X₃.obj X).exactAt_of_isGE (c + 1) q (by omega)).isZero_homology)

variable [HasCoproducts.{0} A]

/-- If the values of `M` are strictly bounded below by `c` and its degree `c` cohomology presheaf
has zero Čech cohomology, then the truncation `τ_{≤ c} M`, concentrated in degree `c`, has zero
Čech hypercohomology. -/
private lemma isZero_cechHypercohomology_obj_truncLEShortComplex_X₁
    (M : Cᵒᵖ ⥤ CochainComplex A ℤ) (c : ℤ) (hM : ∀ X, (M.obj X).IsStrictlyGE c)
    (hH : ∀ m : ℕ, IsZero ((cechCohomology A E hE m).obj
      (M ⋙ HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) c))) (n : ℤ) :
    IsZero ((cechHypercohomology A E hE n).obj (truncLEShortComplex M c).X₁) := by
  have hX₁ (X : Cᵒᵖ) (q : ℤ) (hq : q ≠ c) :
      IsZero (((truncLEShortComplex M c).X₁.obj X).X q) :=
    (M.obj X).isZero_truncLE_X_of_ne c q hq
  by_cases hnc : n < c
  · exact isZero_cechHypercohomology_obj_of_lt E hE _ c (fun X q hq ↦ hX₁ X q (by omega)) n hnc
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 (not_lt.1 hnc))
    -- in degree `c`, the truncation is the lowest cohomology presheaf of `M`
    exact (hH m).of_iso (cechHypercohomologyIsoOfIsZero E hE _ c hX₁ n m (by omega) ≪≫
      (cechCohomology A E hE m).mapIso (NatIso.ofComponents
        (fun X ↦ (M.obj X).truncLEXIsoHomology c)
        (fun f ↦ CochainComplex.truncLEXIsoHomology_hom_naturality _ (M.map f) c)))

variable [AB4OfSize.{0} A] [HasExactColimitsOfShape J A]
  [∀ (j : J) (n : ℕ), HasExactLimitsOfShape (Discrete (Fin (n + 1) → (E j).I)) A]

/-- Čech hypercohomology vanishes in degrees `n < c + d` for presheaves of complexes vanishing
below `c` whose cohomology presheaves have zero Čech cohomology. -/
private lemma isZero_cechHypercohomology_obj_of_lt_add (d : ℕ) :
    ∀ (M : Cᵒᵖ ⥤ CochainComplex A ℤ) (c : ℤ), (∀ X q, q < c → IsZero ((M.obj X).X q)) →
      (∀ (q : ℤ) (m : ℕ), IsZero ((cechCohomology A E hE m).obj
        (M ⋙ HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) q))) →
      ∀ n, n < c + d → IsZero ((cechHypercohomology A E hE n).obj M) := by
  induction d with
  | zero =>
    intro M c hM _ n hn
    exact isZero_cechHypercohomology_obj_of_lt E hE M c hM n (by omega)
  | succ d ih =>
    intro M c hM hH n hn
    have hM' (X : Cᵒᵖ) : (M.obj X).IsStrictlyGE c := (CochainComplex.isStrictlyGE_iff _ c).2 (hM X)
    let S := truncLEShortComplex M c
    have hS (j : J) : (S.map (cechTotalComplexFunctor (E j).obj)).ShortExact :=
      shortExact_map_cechTotalComplexFunctor _ S fun _ _ ↦
        (M.obj _).shortComplexTruncLE_shortExact _
    -- the cokernel is replaced by its truncation in degrees at least `c + 1`, to which the
    -- induction hypothesis applies
    have (X : Cᵒᵖ) : (S.X₃.obj X).IsGE (c + 1) := (M.obj X).isGE_shortComplexTruncLE_X₃ c
    have (X : Cᵒᵖ) : (S.X₃.obj X).IsStrictlyGE c :=
      (M.obj X).isStrictlyGE_shortComplexTruncLE_X₃ c c
    let π := Functor.whiskerLeft S.X₃
      ((ComplexShape.embeddingUpIntGE (c + 1)).πTruncGENatTrans A)
    have hge (X : Cᵒᵖ) (q : ℤ) (hq : q < c + 1) :
        IsZero (((S.X₃ ⋙ (ComplexShape.embeddingUpIntGE (c + 1)).truncGEFunctor A).obj X).X q) :=
      ((S.X₃.obj X).truncGE (c + 1)).isZero_of_isStrictlyGE (c + 1) q hq
    have := isIso_cechHypercohomology_map_of_quasiIso E hE π c
      (fun X q hq ↦ (S.X₃.obj X).isZero_of_isStrictlyGE c q hq) (fun X q hq ↦ hge X q (by omega))
      (fun X ↦ by
        simp only [π, Functor.whiskerLeft_app, ComplexShape.Embedding.πTruncGENatTrans_app]
        exact ((S.X₃.obj X).quasiIso_πTruncGE_iff_isSupported _).2 inferInstance) n
    have h₃ : IsZero ((cechHypercohomology A E hE n).obj S.X₃) :=
      (ih _ (c + 1) hge (isZero_cechCohomology_obj_truncGE_truncLEShortComplex_X₃ E hE M c hH)
        n (by omega)).of_iso (asIso ((cechHypercohomology A E hE n).map π))
    exact (cechHypercohomology_exact₂ E hE hS n).isZero_X₂
      ((isZero_cechHypercohomology_obj_truncLEShortComplex_X₁ E hE M c hM' (hH c) n).eq_of_src
        _ _)
      (h₃.eq_of_tgt _ _)

/-- **Čech-acyclic cohomology presheaves give zero Čech hypercohomology.** Let `M` be a presheaf
of complexes whose values all vanish below a common degree `b`. If each of its cohomology
presheaves `M ⋙ homologyFunctor q` has zero Čech cohomology in every degree for a system of
families, then `M` has zero Čech hypercohomology in every degree for that system. The coefficient
category needs exact products of the Čech shapes, exact coproducts indexed by types in `Type` and
exact colimits over the system, as categories of modules have for directed systems. -/
theorem isZero_cechHypercohomology_obj_of_isZero_cechCohomology
    (M : Cᵒᵖ ⥤ CochainComplex A ℤ) (b : ℤ) (hM : ∀ X q, q < b → IsZero ((M.obj X).X q))
    (hH : ∀ (q : ℤ) (m : ℕ), IsZero ((cechCohomology A E hE m).obj
      (M ⋙ HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) q))) (n : ℤ) :
    IsZero ((cechHypercohomology A E hE n).obj M) :=
  isZero_cechHypercohomology_obj_of_lt_add E hE (n - b + 1).toNat M b hM hH n (by omega)

end TauCeti.CategoryTheory
