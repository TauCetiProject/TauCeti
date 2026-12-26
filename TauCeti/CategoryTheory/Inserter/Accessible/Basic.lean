/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Inserter.Accessible
public import TauCeti.CategoryTheory.Presentable.Dense

import all Mathlib.CategoryTheory.Inserter.Accessible
import Mathlib.CategoryTheory.Presentable.Dense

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
      CostructuredArrow (isCardinalPresentable K κ).ι E.obj where
  obj X := CostructuredArrow.mk
    (Y := (⟨X.left.obj.obj, X.left.property⟩ : (isCardinalPresentable K κ).FullSubcategory))
    X.hom.hom
  map f := CostructuredArrow.homMk (ObjectProperty.homMk f.left.hom.hom) (by
    simpa only [Inserter.comp_hom, ObjectProperty.ι_map, ObjectProperty.homMk_hom,
      CostructuredArrow.mk_left, CostructuredArrow.mk_hom_eq_self] using
      congrArg Inserter.Hom.hom (ObjectProperty.CostructuredArrow.left_hom_comp_hom f))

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

private lemma left_hom_hom_comp {E : Inserter F G}
    {X Y : CostructuredArrow
      ((isCardinalPresentable K κ).inverseImage (Inserter.proj F G)).ι E} (f : X ⟶ Y) :
    f.left.hom.hom ≫ Y.hom.hom = X.hom.hom := by
  have h := ObjectProperty.CostructuredArrow.left_hom_comp_hom
    ((presentableProjection κ E).map f)
  simpa only [presentableProjection_obj_left_obj, presentableProjection_obj_hom,
    presentableProjection_map_left_hom] using h

section CommonPentagon

variable [IsCardinalAccessibleCategory K κ] [G.IsCardinalAccessible κ]
  [F.PreservesCardinalPresentable κ]

/-- One step: given `T ⟶ T₁` over `E.obj` and a map `f : X ⟶ T` from the underlying object of an
object of the diagram, the structure maps of `X` and of `E` are compatible with a map `F T ⟶ G T'`
after passing to a further stage `T₁ ⟶ T'`. -/
private lemma exists_pentagon (E : Inserter F G) (X : Δ κ E)
    {T T₁ : CostructuredArrow (isCardinalPresentable K κ).ι E.obj}
    (u₀ : T ⟶ T₁) (f : X.left.obj.obj ⟶ T.left.obj) (hf : f ≫ T.hom = X.hom.hom) :
    ∃ (T' : CostructuredArrow (isCardinalPresentable K κ).ι E.obj) (u : T₁ ⟶ T')
      (σ : F.obj T.left.obj ⟶ G.obj T'.left.obj),
      F.map f ≫ σ = X.left.obj.hom ≫ G.map f ≫ G.map u₀.left.hom ≫ G.map u.left.hom ∧
      F.map T.hom ≫ E.hom = σ ≫ G.map T'.hom := by
  let O₀ := isCardinalPresentable K κ
  have : IsFiltered (CostructuredArrow O₀.ι E.obj) := isFiltered_of_isCardinalFiltered _ κ
  have : PreservesColimitsOfShape (CostructuredArrow O₀.ι E.obj) G :=
    G.preservesColimitsOfShape_of_isCardinalAccessible_of_essentiallySmall κ _
  let hG := isColimitOfPreserves G (O₀.ι.denseAt E.obj)
  obtain ⟨T', u, σ, hσ, hσ'⟩ := IsCardinalPresentable.exists_of_square κ hG
    (F.map f) (F.map T.hom ≫ E.hom) (X.left.obj.hom ≫ G.map f ≫ G.map u₀.left.hom) (by
      dsimp
      simp only [Category.id_comp]
      rw [← F.map_comp_assoc, hf, X.hom.comm]
      simp only [Category.assoc, ← G.map_comp,
        ObjectProperty.CostructuredArrow.left_hom_comp_hom u₀, hf, ObjectProperty.ι_obj])
  dsimp at u σ hσ hσ'
  simp only [Category.id_comp] at hσ'
  exact ⟨T', u, σ, by simpa only [Category.assoc] using hσ, hσ'⟩

/-- Let `X i` be fewer than `κ` objects of the diagram over `E`, with maps `f i` over `E.obj` from
their underlying objects to `T`. Then at some later stage `T ⟶ T'` there is one map `F T ⟶ G T'`
that is compatible with the structure map of `E` and with those of all `X i`. -/
private lemma exists_common_pentagon {ι : Type w} (hι : HasCardinalLT ι κ)
    (E : Inserter F G) (X : ι → Δ κ E)
    (T : CostructuredArrow (isCardinalPresentable K κ).ι E.obj)
    (f : ∀ i, (X i).left.obj.obj ⟶ T.left.obj)
    (hf : ∀ i, f i ≫ T.hom = (X i).hom.hom) :
    ∃ (T' : CostructuredArrow (isCardinalPresentable K κ).ι E.obj) (u : T ⟶ T')
      (σ : F.obj T.left.obj ⟶ G.obj T'.left.obj),
      σ ≫ G.map T'.hom = F.map T.hom ≫ E.hom ∧
      ∀ i, (X i).left.obj.hom ≫ G.map (f i) ≫ G.map u.left.hom = F.map (f i) ≫ σ := by
  have := G.preservesColimitsOfShape_of_isCardinalAccessible_of_essentiallySmall κ
    (CostructuredArrow (isCardinalPresentable K κ).ι E.obj)
  have : IsFiltered (CostructuredArrow (isCardinalPresentable K κ).ι E.obj) :=
    isFiltered_of_isCardinalFiltered _ κ
  obtain ⟨T₁, u₀, σ₀, hσ₀⟩ := IsCardinalPresentable.exists_hom_above_of_isColimit κ
    (isColimitOfPreserves G ((isCardinalPresentable K κ).ι.denseAt E.obj)) (F.map T.hom ≫ E.hom) T
  dsimp at u₀ σ₀ hσ₀
  simp only [Category.id_comp] at hσ₀
  choose T₁' u₁ σ₁ hσ₁ hσ₁' using fun i ↦ exists_pentagon κ E (X i) u₀ (f i) (hf i)
  -- The index `none` stands for the first map `σ₀`; it is needed when `ι` is empty.
  let T₂ : Option ι → CostructuredArrow (isCardinalPresentable K κ).ι E.obj
    | none => T₁
    | some i => T₁' i
  let ν : ∀ j, T ⟶ T₂ j
    | none => u₀
    | some i => u₀ ≫ u₁ i
  let σ₂ : ∀ j, F.obj T.left.obj ⟶ G.obj (T₂ j).left.obj
    | none => σ₀
    | some i => σ₁ i
  have hσ₂ : ∀ j, σ₂ j ≫ G.map (T₂ j).hom = F.map T.hom ≫ E.hom
    | none => hσ₀
    | some i => (hσ₁' i).symm
  have hJ : HasCardinalLT (Option ι) κ := by
    rwa [hasCardinalLT_option_iff _ _ (Cardinal.IsRegular.aleph0_le Fact.out)]
  obtain ⟨U, u, a, ha, h⟩ := G.exists_common_stage κ hJ E.obj ν σ₂ hσ₂
  refine ⟨U, u, σ₀ ≫ G.map (a none).left.hom, ?_, fun i ↦ ?_⟩
  · rw [Category.assoc, ← G.map_comp, ObjectProperty.CostructuredArrow.left_hom_comp_hom (a none)]
    exact hσ₀
  · have hu : u.left.hom = u₀.left.hom ≫ (u₁ i).left.hom ≫ (a (some i)).left.hom := by
      have := congrArg (fun q : T ⟶ U ↦ q.left.hom) (ha (some i))
      simpa only [CostructuredArrow.comp_left, ObjectProperty.FullSubcategory.comp_hom, ν,
        Category.assoc] using this.symm
    have h' : σ₀ ≫ G.map (a none).left.hom = σ₁ i ≫ G.map (a (some i)).left.hom := h none (some i)
    have h'' := congrArg (· ≫ G.map (a (some i)).left.hom) (hσ₁ i)
    simp only [Category.assoc] at h''
    rw [h', h'', hu, G.map_comp, G.map_comp]

end CommonPentagon

section Constructions

variable (Λ : Type*) [LinearOrder Λ] [OrderBot Λ] [SuccOrder Λ] [NoMaxOrder Λ]
  [WellFoundedLT Λ] [IsCardinalAccessibleCategory K κ]
  [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ] [F.PreservesCardinalPresentable κ]
  [HasColimitsOfShape Λ K] [PreservesColimitsOfShape Λ F] [PreservesColimitsOfShape Λ G]

private lemma exists_family_maps {ι : Type w} (hι : HasCardinalLT ι κ)
    (hΛ : HasCardinalLT Λ κ) (E : Inserter F G) (X : ι → Δ κ E)
    (T : CostructuredArrow (isCardinalPresentable K κ).ι E.obj)
    (f : ∀ i, (X i).left.obj.obj ⟶ T.left.obj)
    (hf : ∀ i, f i ≫ T.hom = (X i).hom.hom) :
    ∃ (U : Δ κ E) (q : T.left.obj ⟶ U.left.obj.obj) (g : ∀ i, X i ⟶ U),
      q ≫ U.hom.hom = T.hom ∧ ∀ i, (g i).left.hom.hom = f i ≫ q := by
  obtain ⟨T', u, σ, hσ, hcomm⟩ := exists_common_pentagon κ hι E X T f hf
  obtain ⟨U, q, hq, hq'⟩ := exists_Δ_of_pentagon κ Λ hΛ E T.left.obj T'.left.obj σ
    u.left.hom T'.hom (by
      rw [hσ, ← F.map_comp_assoc, ObjectProperty.CostructuredArrow.left_hom_comp_hom u])
  let Q := u.left.hom ≫ q
  let g (i : ι) : X i ⟶ U := CostructuredArrow.homMk
    (ObjectProperty.homMk ⟨f i ≫ Q, by
      calc
        F.map (f i ≫ Q) ≫ U.left.obj.hom =
            F.map (f i) ≫ (F.map u.left.hom ≫ F.map q ≫ U.left.obj.hom) := by
          simp only [Q, F.map_comp, Category.assoc]
        _ = F.map (f i) ≫ (σ ≫ G.map q) := by rw [hq]
        _ = (X i).left.obj.hom ≫ G.map (f i) ≫ G.map u.left.hom ≫ G.map q := by
          simp only [← Category.assoc, hcomm i]
        _ = (X i).left.obj.hom ≫ G.map (f i ≫ Q) := by
          simp only [Q, G.map_comp]⟩) (by
      apply Inserter.hom_ext
      simp only [Inserter.comp_hom, ObjectProperty.ι_map, ObjectProperty.homMk_hom,
        Q, Category.assoc, hq', ObjectProperty.CostructuredArrow.left_hom_comp_hom u, hf i])
  refine ⟨U, Q, g, ?_, fun i ↦ rfl⟩
  simp only [Q, Category.assoc, hq', ObjectProperty.CostructuredArrow.left_hom_comp_hom u]

private lemma exists_join {ι : Type w} (hι : HasCardinalLT ι κ) (hΛ : HasCardinalLT Λ κ)
    (E : Inserter F G) (X : ι → Δ κ E) :
    ∃ U : Δ κ E, ∀ i, Nonempty (X i ⟶ U) := by
  let Y := fun i ↦ (presentableProjection κ E).obj (X i)
  let T := IsCardinalFiltered.max Y hι
  let f (i : ι) := (IsCardinalFiltered.toMax Y hι i).left.hom
  have hf (i : ι) : f i ≫ T.hom = (X i).hom.hom :=
    ObjectProperty.CostructuredArrow.left_hom_comp_hom (IsCardinalFiltered.toMax Y hι i)
  obtain ⟨U, -, g, -, -⟩ := exists_family_maps κ Λ hι hΛ E X T f hf
  exact ⟨U, fun i ↦ ⟨g i⟩⟩

private lemma exists_coequalize_underlying {ι : Type w} [Nonempty ι]
    (hι : HasCardinalLT ι κ) (hΛ : HasCardinalLT Λ κ) (E : Inserter F G) (X : Δ κ E)
    (d : CostructuredArrow (isCardinalPresentable K κ).ι E.obj)
    (f : ι → (d.left.obj ⟶ X.left.obj.obj))
    (hf : ∀ i, f i ≫ X.hom.hom = d.hom) :
    ∃ (U : Δ κ E) (a : X ⟶ U), ∀ i j,
      f i ≫ a.left.hom.hom = f j ≫ a.left.hom.hom := by
  let g (i : ι) : d ⟶ (presentableProjection κ E).obj X :=
    CostructuredArrow.homMk (ObjectProperty.homMk (f i)) (hf i)
  let T' := IsCardinalFiltered.coeq g hι
  let u := IsCardinalFiltered.coeqHom g hι
  let u' : X.left.obj.obj ⟶ T'.left.obj := u.left.hom
  let Y : ι → Δ κ E := fun _ ↦ X
  have hu (i : ι) : u' ≫ T'.hom = (Y i).hom.hom := by
    simpa only [u', T', Y, presentableProjection_obj_left_obj,
      presentableProjection_obj_hom] using
      ObjectProperty.CostructuredArrow.left_hom_comp_hom u
  obtain ⟨U, q, a, -, ha⟩ := exists_family_maps κ Λ hι hΛ E Y T'
    (fun _ ↦ u') (fun i ↦ hu i)
  simp only [Y] at ha
  let i₀ : ι := Classical.arbitrary _
  refine ⟨U, a i₀, fun i j ↦ ?_⟩
  have h (i : ι) : f i ≫ u' =
      (IsCardinalFiltered.toCoeq g hι).left.hom := by
    exact congrArg (fun q : d ⟶ T' ↦ q.left.hom)
      (IsCardinalFiltered.coeq_condition g hι i)
  calc
    f i ≫ (a i₀).left.hom.hom = (f i ≫ u') ≫ q := by rw [ha i₀, Category.assoc]
    _ = (IsCardinalFiltered.toCoeq g hι).left.hom ≫ q := by rw [h i]
    _ = (f j ≫ u') ≫ q := by rw [h j]
    _ = f j ≫ (a i₀).left.hom.hom := by rw [ha i₀, Category.assoc]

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
  have hf (i : ι) : (f i).left.hom.hom ≫ k.hom.hom =
      ((presentableProjection κ E).obj j).hom := by
    simpa only [presentableProjection_obj_hom] using left_hom_hom_comp κ (f i)
  obtain ⟨U, a, ha⟩ := exists_coequalize_underlying κ Λ hι hΛ E k
    ((presentableProjection κ E).obj j) (fun i ↦ (f i).left.hom.hom) hf
  let i₀ : ι := Classical.arbitrary _
  refine ⟨U, a, f i₀ ≫ a, fun i ↦ ?_⟩
  ext
  exact ha i i₀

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
    obtain ⟨U, q, -, hq, -⟩ := exists_family_maps κ Λ (ι := PEmpty)
      (hasCardinalLT_of_finite _ _ (Cardinal.IsRegular.aleph0_le Fact.out))
      hΛ E (fun i ↦ i.elim) d (fun i ↦ i.elim) (fun i ↦ i.elim)
    exact ⟨U, ⟨CostructuredArrow.homMk (ObjectProperty.homMk q) hq⟩⟩
  · intro d X s s'
    let f : ULift.{w} Bool → (d.left.obj ⟶ X.left.obj.obj)
      | ⟨false⟩ => s.left.hom
      | ⟨true⟩ => s'.left.hom
    have hf : ∀ i, f i ≫ X.hom.hom = d.hom := by
      rintro ⟨(_ | _)⟩
      · exact ObjectProperty.CostructuredArrow.left_hom_comp_hom s
      · exact ObjectProperty.CostructuredArrow.left_hom_comp_hom s'
    have hBool : HasCardinalLT (ULift.{w} Bool) κ :=
      hasCardinalLT_of_finite _ _ (Cardinal.IsRegular.aleph0_le Fact.out)
    obtain ⟨U, a, ha⟩ := exists_coequalize_underlying κ Λ hBool hΛ E X d f hf
    refine ⟨U, a, ?_⟩
    ext
    exact ha ⟨false⟩ ⟨true⟩

end Main

end CategoryTheory.Inserter.Accessible
