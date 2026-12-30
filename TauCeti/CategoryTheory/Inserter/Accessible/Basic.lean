/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Inserter.Accessible
public import Mathlib.CategoryTheory.Presentable.Dense

import all Mathlib.CategoryTheory.Inserter.Accessible

/-!
# The canonical diagram of an object of an inserter

Let `F G : K ⥤ L` be `κ`-accessible functors on a `κ`-accessible category `K`, such that `F`
preserves `κ`-presentable objects, and suppose that `K` has and `F` and `G` preserve colimits of
chains indexed by a nonempty well-ordered type `Λ` without maximum and with fewer than `κ`
elements. For an object `E` of `Inserter F G`, consider the category of inserter objects over `E`
whose underlying object is `κ`-presentable. This file shows that it is `κ`-filtered
(`isCardinalFiltered_costructuredArrow`), and that its projection to the category of
`κ`-presentable objects of `K` over `E.obj` is final (`final_presentableProjection`).

The main ingredient is the chain construction of Positselski's Lemma 4.5, formalized by Robin
Carlier as `exists_Δ_of_pentagon` in `Mathlib/CategoryTheory/Inserter/Accessible.lean`. It is
private there, hence the `import all`. The canonical-diagram argument is also modelled on Joël
Riou's proof for comma categories in `Mathlib/CategoryTheory/Presentable/Comma.lean`.

## References

* L. Positselski, *Notes on limits of accessible categories*, Propositions 4.3 and 4.4.
-/

public section

namespace CategoryTheory.Inserter.Accessible

open Limits

universe w

variable {K L : Type*} [Category* K] [Category* L] {F G : K ⥤ L} (κ : Cardinal.{w})
  [Fact κ.IsRegular]

/-- The functor from the objects of the inserter over `E` with `κ`-presentable underlying object to
the `κ`-presentable objects of `K` over `E.obj`. It forgets the structure maps. -/
@[expose]
def presentableProjection (E : Inserter F G) :
    CostructuredArrow ((isCardinalPresentable K κ).inverseImage (Inserter.proj F G)).ι E ⥤
      CostructuredArrow (isCardinalPresentable K κ).ι E.obj :=
  letI Q := (isCardinalPresentable K κ).inverseImage (Inserter.proj F G)
  CostructuredArrow.post Q.ι (Inserter.proj F G) E ⋙
    CostructuredArrow.pre ((isCardinalPresentable K κ).lift (Q.ι ⋙ Inserter.proj F G)
      fun X ↦ X.property) (isCardinalPresentable K κ).ι E.obj

@[simp]
lemma presentableProjection_obj_left_obj {E : Inserter F G}
    (X : CostructuredArrow
      ((isCardinalPresentable K κ).inverseImage (Inserter.proj F G)).ι E) :
    ((presentableProjection κ E).obj X).left.obj = X.left.obj.obj :=
  rfl

@[simp]
lemma presentableProjection_obj_hom {E : Inserter F G}
    (X : CostructuredArrow
      ((isCardinalPresentable K κ).inverseImage (Inserter.proj F G)).ι E) :
    ((presentableProjection κ E).obj X).hom = X.hom.hom :=
  rfl

@[simp]
lemma presentableProjection_map_left_hom {E : Inserter F G}
    {X Y : CostructuredArrow
      ((isCardinalPresentable K κ).inverseImage (Inserter.proj F G)).ι E} (f : X ⟶ Y) :
    ((presentableProjection κ E).map f).left.hom = f.left.hom.hom :=
  rfl

section CommonPentagon

variable [IsCardinalAccessibleCategory K κ] [G.IsCardinalAccessible κ]
  [F.PreservesCardinalPresentable κ]

/-- Let `X i` be fewer than `κ` objects of the diagram over `E`, with maps `f i` over `E.obj` from
their projections to `T`. Then at some later stage `T ⟶ T'` there is one map `F T ⟶ G T'`
that is compatible with the structure map of `E` and with those of all `X i`. -/
private lemma exists_common_pentagon {ι : Type w} (hι : HasCardinalLT ι κ)
    (E : Inserter F G) (X : ι → Δ κ E)
    (T : CostructuredArrow (isCardinalPresentable K κ).ι E.obj)
    (f : ∀ i, (presentableProjection κ E).obj (X i) ⟶ T) :
    ∃ (T' : CostructuredArrow (isCardinalPresentable K κ).ι E.obj) (u : T ⟶ T')
      (σ : F.obj T.left.obj ⟶ G.obj T'.left.obj),
      σ ≫ G.map T'.hom = F.map T.hom ≫ E.hom ∧
      ∀ i, (X i).left.obj.hom ≫ G.map (f i).left.hom ≫ G.map u.left.hom =
        F.map (f i).left.hom ≫ σ := by
  have := G.preservesColimitsOfShape_of_isCardinalAccessible_of_essentiallySmall κ
    (CostructuredArrow (isCardinalPresentable K κ).ι E.obj)
  obtain ⟨T₁, u₀, σ₀, hσ₀⟩ := IsCardinalPresentable.exists_hom_above_of_isColimit κ
    (isColimitOfPreserves G ((isCardinalPresentable K κ).ι.denseAt E.obj)) (F.map T.hom ≫ E.hom) T
  dsimp at u₀ σ₀ hσ₀
  simp only [Category.id_comp] at hσ₀
  let p (i : ι) : (X i).left.obj.obj ⟶ T.left.obj := (f i).left.hom
  have hp (i : ι) : p i ≫ T.hom = (X i).hom.hom :=
    ObjectProperty.CostructuredArrow.left_hom_comp_hom (f i)
  -- For every `i`, both composites agree over `E.obj`, hence at a later stage `T₂ i`.
  have heq (i : ι) : (F.map (p i) ≫ σ₀) ≫ G.map T₁.hom =
      ((X i).left.obj.hom ≫ G.map (p i) ≫ G.map u₀.left.hom) ≫ G.map T₁.hom := by
    simp only [Category.assoc]
    rw [hσ₀, ← F.map_comp_assoc, hp, (X i).hom.comm, ← G.map_comp, ← G.map_comp,
      ObjectProperty.CostructuredArrow.left_hom_comp_hom u₀, hp]
    -- Both sides are now `(X i).left.obj.hom` followed by the image of `(X i).hom.hom`.
    rfl
  have (i : ι) : IsCardinalPresentable (X i).left.obj.obj κ := (X i).left.property
  choose T₂ a ha using fun i ↦ IsCardinalPresentable.exists_eq_of_isColimit' κ
    (isColimitOfPreserves G ((isCardinalPresentable K κ).ι.denseAt E.obj)) (i := T₁)
    (F.map (p i) ≫ σ₀) ((X i).left.obj.hom ≫ G.map (p i) ≫ G.map u₀.left.hom) (by
      dsimp
      simpa only [Category.id_comp] using heq i)
  dsimp at a ha
  obtain ⟨U, b, c, hc⟩ := IsCardinalFiltered.wideSpan a hι
  refine ⟨U, u₀ ≫ c, σ₀ ≫ G.map c.left.hom, ?_, fun i ↦ ?_⟩
  · rw [Category.assoc, ← G.map_comp, ObjectProperty.CostructuredArrow.left_hom_comp_hom c]
    exact hσ₀
  · have h := congrArg (· ≫ G.map (b i).left.hom) (ha i)
    simp only [Category.assoc, ← G.map_comp] at h
    rw [← hc i]
    -- `p i` is the map underlying `f i`.
    change (X i).left.obj.hom ≫ G.map (p i) ≫ _ = F.map (p i) ≫ _
    simpa only [CostructuredArrow.comp_left, ObjectProperty.FullSubcategory.comp_hom,
      G.map_comp, Category.assoc] using h.symm

end CommonPentagon

section Constructions

variable (Λ : Type*) [LinearOrder Λ] [OrderBot Λ] [SuccOrder Λ] [NoMaxOrder Λ]
  [WellFoundedLT Λ] [IsCardinalAccessibleCategory K κ]
  [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ] [F.PreservesCardinalPresentable κ]
  [HasColimitsOfShape Λ K] [PreservesColimitsOfShape Λ F] [PreservesColimitsOfShape Λ G]

/-- Let `X i` be fewer than `κ` objects of the diagram over `E`, with maps `f i` from their
projections to `T`. Then there are an object `U` of the diagram, a map `q` from `T` to its
projection, and maps `X i ⟶ U` whose projections are the composites `f i ≫ q`. -/
private lemma exists_family_maps {ι : Type w} (hι : HasCardinalLT ι κ)
    (hΛ : HasCardinalLT Λ κ) (E : Inserter F G) (X : ι → Δ κ E)
    (T : CostructuredArrow (isCardinalPresentable K κ).ι E.obj)
    (f : ∀ i, (presentableProjection κ E).obj (X i) ⟶ T) :
    ∃ (U : Δ κ E) (q : T ⟶ (presentableProjection κ E).obj U) (g : ∀ i, X i ⟶ U),
      ∀ i, (presentableProjection κ E).map (g i) = f i ≫ q := by
  obtain ⟨T', u, σ, hσ, hcomm⟩ := exists_common_pentagon κ hι E X T f
  obtain ⟨U, q, hq, hq'⟩ := exists_Δ_of_pentagon κ Λ hΛ E T.left.obj T'.left.obj σ
    u.left.hom T'.hom (by
      rw [hσ, ← F.map_comp_assoc, ObjectProperty.CostructuredArrow.left_hom_comp_hom u])
  let Q : T ⟶ (presentableProjection κ E).obj U :=
    u ≫ CostructuredArrow.homMk (ObjectProperty.homMk q) hq'
  let p (i : ι) : (X i).left.obj.obj ⟶ T.left.obj := (f i).left.hom
  have h (i : ι) : F.map (p i ≫ u.left.hom ≫ q) ≫ U.left.obj.hom =
      (X i).left.obj.hom ≫ G.map (p i ≫ u.left.hom ≫ q) := by
    calc
      _ = F.map (p i) ≫ (F.map u.left.hom ≫ F.map q ≫ U.left.obj.hom) := by
        simp only [F.map_comp, Category.assoc]
      _ = (F.map (p i) ≫ σ) ≫ G.map q := by rw [← hq, Category.assoc]
      _ = ((X i).left.obj.hom ≫ G.map (p i) ≫ G.map u.left.hom) ≫ G.map q :=
        congrArg (· ≫ G.map q) (hcomm i).symm
      _ = _ := by simp only [G.map_comp, Category.assoc]
  exact ⟨U, Q, fun i ↦ CostructuredArrow.homMk (ObjectProperty.homMk ⟨(f i ≫ Q).left.hom, h i⟩)
    (Inserter.hom_ext (ObjectProperty.CostructuredArrow.left_hom_comp_hom (f i ≫ Q))),
    fun i ↦ rfl⟩

private lemma exists_join {ι : Type w} (hι : HasCardinalLT ι κ) (hΛ : HasCardinalLT Λ κ)
    (E : Inserter F G) (X : ι → Δ κ E) :
    ∃ U : Δ κ E, ∀ i, Nonempty (X i ⟶ U) := by
  obtain ⟨U, -, g, -⟩ := exists_family_maps κ Λ hι hΛ E X _
    (IsCardinalFiltered.toMax (fun i ↦ (presentableProjection κ E).obj (X i)) hι)
  exact ⟨U, fun i ↦ ⟨g i⟩⟩

/-- Fewer than `κ` maps `f i` from `d` to the projection of `X` become equal after composition with
the projection of one map `a : X ⟶ U`. -/
private lemma exists_coequalize_underlying {ι : Type w}
    (hι : HasCardinalLT ι κ) (hΛ : HasCardinalLT Λ κ) (E : Inserter F G) (X : Δ κ E)
    (d : CostructuredArrow (isCardinalPresentable K κ).ι E.obj)
    (f : ι → (d ⟶ (presentableProjection κ E).obj X)) :
    ∃ (U : Δ κ E) (a : X ⟶ U), ∀ i j,
      f i ≫ (presentableProjection κ E).map a = f j ≫ (presentableProjection κ E).map a := by
  obtain ⟨U, q, a, ha⟩ := exists_family_maps κ Λ (ι := PUnit)
    (hasCardinalLT_of_finite _ _ (Cardinal.IsRegular.aleph0_le Fact.out)) hΛ E (fun _ ↦ X) _
    (fun _ ↦ IsCardinalFiltered.coeqHom f hι)
  refine ⟨U, a ⟨⟩, fun i j ↦ ?_⟩
  rw [ha, ← Category.assoc, ← Category.assoc, IsCardinalFiltered.coeq_condition f hι i,
    IsCardinalFiltered.coeq_condition f hι j]

end Constructions

section Main

variable (Λ : Type*) [LinearOrder Λ] [Nonempty Λ] [NoMaxOrder Λ] [WellFoundedLT Λ]
  [IsCardinalAccessibleCategory K κ]
  [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ] [F.PreservesCardinalPresentable κ]
  [HasColimitsOfShape Λ K] [PreservesColimitsOfShape Λ F] [PreservesColimitsOfShape Λ G]

/-- Let `K` be `κ`-accessible, let `F` and `G` be `κ`-accessible and let `F` preserve
`κ`-presentable objects. Suppose that `K` has and `F` and `G` preserve colimits of chains indexed by
a nonempty well-ordered type `Λ` without maximum and with fewer than `κ` elements. Then the objects
over `E` of the inserter of `F` and `G` with `κ`-presentable underlying object form a `κ`-filtered
category. -/
lemma isCardinalFiltered_costructuredArrow (hΛ : HasCardinalLT Λ κ)
    (E : Inserter F G) :
    IsCardinalFiltered
      (CostructuredArrow
        ((isCardinalPresentable K κ).inverseImage (Inserter.proj F G)).ι E) κ := by
  let _ : OrderBot Λ := WellFoundedLT.toOrderBot _
  let _ : SuccOrder Λ := SuccOrder.ofLinearWellFoundedLT Λ
  rw [isCardinalFiltered_iff']
  refine ⟨fun ι X hι ↦ exists_join κ Λ hι hΛ E X, fun ι j k f hι hι' ↦ ?_⟩
  let _ := hι'
  obtain ⟨U, a, ha⟩ := exists_coequalize_underlying κ Λ hι hΛ E k _
    (fun i ↦ (presentableProjection κ E).map (f i))
  let i₀ : ι := Classical.arbitrary _
  refine ⟨U, a, f i₀ ≫ a, fun i ↦ ?_⟩
  ext
  exact congrArg (·.left.hom) (ha i i₀)

/-- Under the hypotheses of `isCardinalFiltered_costructuredArrow`, the functor from the objects of
the inserter over `E` with `κ`-presentable underlying object to the `κ`-presentable objects of `K`
over `E.obj` is final. -/
lemma final_presentableProjection (hΛ : HasCardinalLT Λ κ) (E : Inserter F G) :
    (presentableProjection κ E).Final := by
  let _ : OrderBot Λ := WellFoundedLT.toOrderBot _
  let _ : SuccOrder Λ := SuccOrder.ofLinearWellFoundedLT Λ
  let _ : IsCardinalFiltered
      (CostructuredArrow ((isCardinalPresentable K κ).inverseImage (Inserter.proj F G)).ι E) κ :=
    isCardinalFiltered_costructuredArrow κ Λ hΛ E
  let _ : IsFiltered
      (CostructuredArrow ((isCardinalPresentable K κ).inverseImage (Inserter.proj F G)).ι E) :=
    isFiltered_of_isCardinalFiltered _ κ
  apply Functor.final_of_exists_of_isFiltered
  · intro d
    obtain ⟨U, q, -⟩ := exists_family_maps κ Λ (ι := PEmpty)
      (hasCardinalLT_of_finite _ _ (Cardinal.IsRegular.aleph0_le Fact.out))
      hΛ E (fun i ↦ i.elim) d (fun i ↦ i.elim)
    exact ⟨U, ⟨q⟩⟩
  · intro d X s s'
    have hBool : HasCardinalLT (ULift.{w} Bool) κ :=
      hasCardinalLT_of_finite _ _ (Cardinal.IsRegular.aleph0_le Fact.out)
    obtain ⟨U, a, ha⟩ := exists_coequalize_underlying κ Λ hBool hΛ E X d
      (fun b ↦ cond b.down s s')
    exact ⟨U, a, ha ⟨true⟩ ⟨false⟩⟩

end Main

end CategoryTheory.Inserter.Accessible
