/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Presentable.StrongGenerator
public import TauCeti.CategoryTheory.Functor.LocallySmall
public import TauCeti.CategoryTheory.Preadditive.ModCat.Evaluation
public import TauCeti.SetTheory.Cardinal.AlephOne

import TauCeti.CategoryTheory.Generator.Basic
import TauCeti.CategoryTheory.Preadditive.ModCat.FiniteFree

/-!
# Presentability of modules over a preadditive category

A representable module is finitely presentable because maps from it are computed by evaluation,
which preserves filtered colimits. The representables of an essentially small preadditive
category form a small strong generating family. This gives local finite presentability and
identifies presentability with a presentation by sums of representables.

The finite case extends the functor-category theorem of Crawley-Boevey
(*Locally finitely presented additive categories*, §1.2, p. 1645) from additive to preadditive
source categories. A colimit of presented modules uses the generators and relations at each
object, together with one relation per arrow and source generator. This construction works with
size bounds at any regular cardinal, including the first uncountable cardinal.
-/

public section

universe v u

open CategoryTheory Limits Opposite

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Representable modules preserve filtered colimits under covariant Hom in the
morphism universe of the source category. -/
instance (X : C) : IsFinitelyPresentable.{v} ((yoneda C).obj X) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  exact ⟨fun J _ _ ↦ preservesColimitsOfShape_of_natIso (coyonedaYonedaIsoEvaluation X).symm⟩

private lemma isSeparating_ofObj_yoneda [EssentiallySmall.{v} C] :
    (ObjectProperty.ofObj ((equivSmallModel.{v} C).inverse ⋙ yoneda C).obj).IsSeparating := by
  apply (isSeparating_yoneda (C := C)).of_le_isoClosure
  rintro _ ⟨Y⟩
  let e := equivSmallModel.{v} C
  exact ⟨_, ⟨e.functor.obj Y⟩, ⟨(yoneda C).mapIso (e.unitIso.app Y)⟩⟩

/-- The representable modules indexed by a small model of `C` form a strong generating family. -/
lemma isStrongGenerator_ofObj_yoneda [EssentiallySmall.{v} C] :
    (ObjectProperty.ofObj ((equivSmallModel.{v} C).inverse ⋙ yoneda C).obj).IsStrongGenerator := by
  have h := isSeparating_ofObj_yoneda (C := C)
  exact ObjectProperty.isStrongGenerator_iff.2
    ⟨h, fun _ _ i _ hi ↦ (h.isDetecting.isIso_iff_of_mono i).2 hi⟩

local instance : HasColimitsOfSize.{v, v} (ModCat.{v} C) where
  has_colimits_of_shape _ := inferInstance

/-- The representable modules of a small model are `κ`-presentable for every regular `κ`. -/
lemma ofObj_smallModel_yoneda_le_isCardinalPresentable [EssentiallySmall.{v} C]
    (κ : Cardinal.{v}) [Fact κ.IsRegular] :
    ObjectProperty.ofObj ((equivSmallModel.{v} C).inverse ⋙ yoneda C).obj ≤
      isCardinalPresentable (ModCat.{v} C) κ := by
  have := Cardinal.fact_isRegular_aleph0.{v}
  rintro _ ⟨X⟩
  refine isCardinalPresentable_monotone _ (Cardinal.IsRegular.aleph0_le Fact.out) _ ?_
  exact inferInstanceAs (IsFinitelyPresentable.{v} ((yoneda C).obj
    ((equivSmallModel.{v} C).inverse.obj X)))

/-- Over an essentially small preadditive category, the module category is locally
`κ`-presentable for every regular cardinal `κ` in the morphism universe. -/
instance [EssentiallySmall.{v} C] (κ : Cardinal.{v}) [Fact κ.IsRegular] :
    IsCardinalLocallyPresentable (ModCat.{v} C) κ :=
  (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator _ κ).2
    ⟨_, inferInstance, isStrongGenerator_ofObj_yoneda,
      ofObj_smallModel_yoneda_le_isCardinalPresentable κ⟩

section Cardinal

open Cardinal

variable (κ : Cardinal.{v}) [Fact κ.IsRegular]

/-- A coproduct of fewer than `κ` representable modules is `κ`-presentable. -/
lemma isCardinalPresentable_sigma_yoneda {I : Type*} (hI : HasCardinalLT I κ) (X : I → C)
    [HasCoproduct fun i ↦ (yoneda C).obj (X i)] :
    IsCardinalPresentable (∐ fun i ↦ (yoneda C).obj (X i)) κ := by
  have := hI.small
  let e := (equivShrink.{v} I).symm
  let f := (yoneda C).obj ∘ X
  have := Cardinal.fact_isRegular_aleph0.{v}
  have (i : Discrete (Shrink.{v} I)) :
      IsCardinalPresentable ((Discrete.functor (f ∘ e)).obj i) κ :=
    isCardinalPresentable_monotone _ (IsRegular.aleph0_le Fact.out) _
      (inferInstanceAs (IsFinitelyPresentable.{v} ((yoneda C).obj (X (e i.as)))))
  have : IsCardinalPresentable (∐ (f ∘ e)) κ :=
    isCardinalPresentable_of_isColimit' _ (coproductIsCoproduct _) κ
      ((hasCardinalLT_arrow_discrete_iff κ).2 ((hasCardinalLT_iff_of_equiv e κ).2 hI))
  exact isCardinalPresentable_of_iso (Sigma.reindex e f) κ

private structure Presentation (F : ModCat.{v} C) where
  I : Type v
  J : Type v
  X : I → C
  Y : J → C
  relation : (∐ fun j ↦ (yoneda C).obj (Y j)) ⟶ ∐ fun i ↦ (yoneda C).obj (X i)
  π : (∐ fun i ↦ (yoneda C).obj (X i)) ⟶ F
  zero : relation ≫ π = 0
  isCokernel : IsColimit (CokernelCofork.ofπ π zero)

private instance {F : ModCat.{v} C} (P : Presentation F) : Epi P.π :=
  Cofork.IsColimit.epi P.isCokernel

/-- A presentation whose generator and relation families each have cardinality below `κ`. -/
private def hasPresentationLT : ObjectProperty (ModCat.{v} C) :=
  fun F ↦ ∃ P : Presentation F, HasCardinalLT P.I κ ∧ HasCardinalLT P.J κ

private instance : (hasPresentationLT (C := C) κ).IsClosedUnderIsomorphisms where
  of_iso e := by
    rintro ⟨⟨I, J, X, Y, d, p, hp, hc⟩, hI, hJ⟩
    exact ⟨⟨I, J, X, Y, d, p ≫ e.hom, by simp [reassoc_of% hp],
      IsCokernel.cokernelIso d (p ≫ e.hom) hc e rfl⟩, hI, hJ⟩

private lemma hasPresentationLT_yoneda (X : C) :
    hasPresentationLT κ ((yoneda C).obj X) := by
  let e := coproductUniqueIso (fun _ : PUnit.{v + 1} ↦ (yoneda C).obj X)
  refine (hasPresentationLT κ).prop_of_iso e ?_
  exact ⟨⟨PUnit.{v + 1}, PEmpty, fun _ ↦ X, PEmpty.elim, 0, 𝟙 _, zero_comp,
      CokernelCofork.IsColimit.ofId _ rfl⟩,
    hasCardinalLT_of_finite _ _ (IsRegular.aleph0_le Fact.out),
    hasCardinalLT_of_finite _ _ (IsRegular.aleph0_le Fact.out)⟩

namespace Presentation

noncomputable section

variable {K : Type v} [SmallCategory K] {D : K ⥤ ModCat.{v} C}

private abbrev generator (P : ∀ k : K, Presentation (D.obj k)) (i : Σ k : K, (P k).I) : C :=
  (P i.1).X i.2

private abbrev relationGenerator (P : ∀ k : K, Presentation (D.obj k))
    (j : (Σ k : K, (P k).J) ⊕ (Σ a : Arrow K, (P a.left).I)) : C :=
  match j with
  | .inl ⟨k, j⟩ => (P k).Y j
  | .inr ⟨a, i⟩ => (P a.left).X i

private def ι (P : ∀ k : K, Presentation (D.obj k)) (k : K) :
    (∐ fun i ↦ (yoneda C).obj ((P k).X i)) ⟶ ∐ fun i ↦ (yoneda C).obj (generator P i) :=
  Sigma.ι (fun k ↦ ∐ fun i ↦ (yoneda C).obj ((P k).X i)) k ≫
    (sigmaSigmaIso (fun k ↦ (P k).I) fun k i ↦ (yoneda C).obj ((P k).X i)).hom

@[reassoc]
private lemma ι_ι (P : ∀ k : K, Presentation (D.obj k)) (k : K) (i : (P k).I) :
    Sigma.ι (fun i ↦ (yoneda C).obj ((P k).X i)) i ≫ ι P k =
      Sigma.ι (fun j ↦ (yoneda C).obj (generator P j)) ⟨k, i⟩ := by
  simp only [ι, sigmaSigmaIso_hom, Sigma.ι_comp_desc]

private def projection (P : ∀ k : K, Presentation (D.obj k)) (c : Cocone D) :
    (∐ fun i ↦ (yoneda C).obj (generator P i)) ⟶ c.pt :=
  (sigmaSigmaIso (fun k ↦ (P k).I) fun k i ↦ (yoneda C).obj ((P k).X i)).inv ≫
    Sigma.desc fun k ↦ (P k).π ≫ c.ι.app k

@[reassoc]
private lemma ι_projection (P : ∀ k : K, Presentation (D.obj k)) (c : Cocone D) (k : K) :
    ι P k ≫ projection P c = (P k).π ≫ c.ι.app k := by
  simp only [ι, projection, Category.assoc, Iso.hom_inv_id_assoc, Sigma.ι_comp_desc]

@[reassoc]
private lemma ι_generator_projection (P : ∀ k : K, Presentation (D.obj k)) (c : Cocone D)
    (k : K) (i : (P k).I) :
    Sigma.ι (fun j ↦ (yoneda C).obj (generator P j)) ⟨k, i⟩ ≫ projection P c =
      Sigma.ι (fun j ↦ (yoneda C).obj ((P k).X j)) i ≫ (P k).π ≫ c.ι.app k := by
  rw [← ι_ι, Category.assoc, ι_projection]

private def lift (P : ∀ k : K, Presentation (D.obj k)) (a : Arrow K) :
    (∐ fun i ↦ (yoneda C).obj ((P a.left).X i)) ⟶
      ∐ fun i ↦ (yoneda C).obj ((P a.right).X i) :=
  Projective.factorThru ((P a.left).π ≫ D.map a.hom) (P a.right).π

@[reassoc]
private lemma lift_π (P : ∀ k : K, Presentation (D.obj k)) (a : Arrow K) :
    lift P a ≫ (P a.right).π = (P a.left).π ≫ D.map a.hom :=
  Projective.factorThru_comp _ _

-- The first family gives the relations of the individual modules. The second imposes
-- compatibility along each arrow of the diagram, on each generator of its source.
private def relations (P : ∀ k : K, Presentation (D.obj k)) :
    (∐ fun j ↦ (yoneda C).obj (relationGenerator P j)) ⟶
      ∐ fun i ↦ (yoneda C).obj (generator P i) :=
  Sigma.desc fun j ↦ by
    rcases j with (⟨k, j⟩ | ⟨a, i⟩)
    · exact Sigma.ι (fun j ↦ (yoneda C).obj ((P k).Y j)) j ≫ (P k).relation ≫ ι P k
    · exact Sigma.ι (fun j ↦ (yoneda C).obj ((P a.left).X j)) i ≫
        (ι P a.left - lift P a ≫ ι P a.right)

/-- A map kills the relations exactly when it kills the relations of each module and
identifies each generator with its chosen lift along each arrow. -/
private lemma relations_comp_eq_zero_iff (P : ∀ k : K, Presentation (D.obj k)) {Z : ModCat.{v} C}
    (t : (∐ fun i ↦ (yoneda C).obj (generator P i)) ⟶ Z) :
    relations P ≫ t = 0 ↔ (∀ k : K, (P k).relation ≫ ι P k ≫ t = 0) ∧
      ∀ a : Arrow K, ι P a.left ≫ t = lift P a ≫ ι P a.right ≫ t := by
  constructor
  · intro ht
    refine ⟨fun k ↦ Sigma.hom_ext _ _ fun j ↦ ?_, fun a ↦ sub_eq_zero.mp ?_⟩
    · have e := congrArg (Sigma.ι (fun j ↦ (yoneda C).obj (relationGenerator P j))
        (Sum.inl ⟨k, j⟩) ≫ ·) ht
      rw [relations, Sigma.ι_comp_desc_assoc, comp_zero] at e
      -- `relationGenerator P (Sum.inl ⟨k, j⟩)` unfolds to `(P k).Y j`.
      simpa only [Category.assoc, comp_zero] using! e
    · apply Sigma.hom_ext
      intro i
      have e := congrArg (Sigma.ι (fun j ↦ (yoneda C).obj (relationGenerator P j))
        (Sum.inr ⟨a, i⟩) ≫ ·) ht
      rw [relations, Sigma.ι_comp_desc_assoc, comp_zero] at e
      -- `relationGenerator P (Sum.inr ⟨a, i⟩)` unfolds to `(P a.left).X i`.
      simpa only [Category.assoc, Preadditive.sub_comp, Preadditive.comp_sub, comp_zero] using! e
  · rintro ⟨h₁, h₂⟩
    apply Sigma.hom_ext
    rintro (⟨k, j⟩ | ⟨a, i⟩)
    · simp only [relations, Sigma.ι_comp_desc_assoc, Category.assoc, h₁ k, comp_zero]
    · simp only [relations, Sigma.ι_comp_desc_assoc, Preadditive.sub_comp, Category.assoc,
        h₂ a, sub_self, comp_zero]

private lemma relations_projection (P : ∀ k : K, Presentation (D.obj k)) (c : Cocone D) :
    relations P ≫ projection P c = 0 :=
  (relations_comp_eq_zero_iff P _).2
    ⟨fun k ↦ by simp only [ι_projection, reassoc_of% (P k).zero, zero_comp],
      fun a ↦ by simp only [ι_projection, lift_π_assoc, c.w]⟩

private lemma epi_projection (P : ∀ k : K, Presentation (D.obj k)) {c : Cocone D}
    (hc : IsColimit c) : Epi (projection P c) := by
  constructor
  intro Z f g h
  apply hc.hom_ext
  intro k
  apply (cancel_epi (P k).π).1
  simpa only [ι_projection_assoc] using congrArg (ι P k ≫ ·) h

private def isCokernelOfDiagram (P : ∀ k : K, Presentation (D.obj k)) {c : Cocone D}
    (hc : IsColimit c) :
    IsColimit (CokernelCofork.ofπ (projection P c) (relations_projection P c)) := by
  have := epi_projection P hc
  refine CokernelCofork.IsColimit.ofπ' _ _ fun t ht ↦ ?_
  obtain ⟨ht₁, ht₂⟩ := (relations_comp_eq_zero_iff P t).1 ht
  let s (k : K) := (CokernelCofork.IsColimit.desc' (P k).isCokernel (ι P k ≫ t) (ht₁ k)).val
  have hs (k : K) : (P k).π ≫ s k = ι P k ≫ t :=
    (CokernelCofork.IsColimit.desc' (P k).isCokernel (ι P k ≫ t) (ht₁ k)).property
  have hs' (a : Arrow K) : s a.left = D.map a.hom ≫ s a.right := by
    apply (cancel_epi (P a.left).π).1
    rw [hs a.left, ← lift_π_assoc, hs a.right]
    exact ht₂ a
  let c' : Cocone D :=
    Cocone.mk _ {
      app := s
      naturality := fun _ _ f ↦ by simpa using (hs' (Arrow.mk f)).symm }
  refine ⟨hc.desc c', ?_⟩
  apply Sigma.hom_ext
  rintro ⟨k, i⟩
  rw [ι_generator_projection_assoc]
  simp only [hc.fac c' k]
  simpa only [Category.assoc, ι_ι_assoc] using
    congrArg (Sigma.ι (fun j ↦ (yoneda C).obj ((P k).X j)) i ≫ ·) (hs k)

end

end Presentation

private theorem hasPresentationLT_of_isColimit {K : Type v} [SmallCategory K]
    (hK : HasCardinalLT (Arrow K) κ) {D : K ⥤ ModCat.{v} C} {c : Cocone D} (hc : IsColimit c)
    (hD : ∀ k, hasPresentationLT κ (D.obj k)) :
    hasPresentationLT κ c.pt := by
  classical
  simp only [hasPresentationLT] at hD
  choose P hI hJ using hD
  have hK' := hasCardinalLT_of_hasCardinalLT_arrow hK
  exact ⟨⟨_, _, _, _, _, _, _, Presentation.isCokernelOfDiagram P hc⟩,
    hasCardinalLT_sigma _ κ hK' hI,
    (hasCardinalLT_sum_iff _ _ _ (IsRegular.aleph0_le Fact.out)).2
      ⟨hasCardinalLT_sigma _ κ hK' hJ, hasCardinalLT_sigma _ κ hK (fun a ↦ hI a.left)⟩⟩

private theorem hasPresentationLT_of_isCardinalPresentable [EssentiallySmall.{v} C]
    (F : ModCat.{v} C) (hF : IsCardinalPresentable F κ) : hasPresentationLT κ F := by
  have := Cardinal.fact_isRegular_aleph0.{v}
  have hgen := isStrongGenerator_ofObj_yoneda (C := C)
  have hpres := ofObj_smallModel_yoneda_le_isCardinalPresentable (C := C) κ
  rw [← isCardinalPresentable_iff,
    IsStrongGenerator.colimitsCardinalClosure_eq_isCardinalPresentable hgen hpres] at hF
  refine ObjectProperty.colimitsCardinalClosure_le _ _ (fun K _ hK ↦ ?_) ?_ _ hF
  · exact ⟨fun _ ⟨h⟩ ↦ hasPresentationLT_of_isColimit κ hK h.isColimit h.prop_diag_obj⟩
  · rintro _ ⟨X⟩
    exact hasPresentationLT_yoneda κ _

/-- A cokernel of a map between coproducts of fewer than `κ` representables is
`κ`-presentable over any preadditive category. -/
theorem isCardinalPresentable_of_cokernel_of_representables {I : Type*} {J : Type*}
    (hI : HasCardinalLT I κ) (hJ : HasCardinalLT J κ) {X : I → C} {Y : J → C}
    [HasCoproduct fun i ↦ (yoneda C).obj (X i)] [HasCoproduct fun j ↦ (yoneda C).obj (Y j)]
    {d : (∐ fun j ↦ (yoneda C).obj (Y j)) ⟶ ∐ fun i ↦ (yoneda C).obj (X i)}
    {F : ModCat.{v} C} (e : cokernel d ≅ F) : IsCardinalPresentable F κ := by
  have (i : WalkingParallelPair) : IsCardinalPresentable ((parallelPair d 0).obj i) κ := by
    cases i
    · exact isCardinalPresentable_sigma_yoneda κ hJ Y
    · exact isCardinalPresentable_sigma_yoneda κ hI X
  have : IsCardinalPresentable (cokernel d) κ :=
    isCardinalPresentable_of_isColimit' _ (cokernelIsCokernel d) κ
      (hasCardinalLT_of_finite _ _ (IsRegular.aleph0_le Fact.out))
  exact isCardinalPresentable_of_iso e κ

/-- Over an essentially small preadditive category, a module is `κ`-presentable if and only if
it is a cokernel between coproducts of representable modules indexed by types of size below
the regular cardinal `κ`. -/
theorem isCardinalPresentable_iff_cokernel_of_representables [EssentiallySmall.{v} C]
    (F : ModCat.{v} C) :
    IsCardinalPresentable F κ ↔
      ∃ (I J : Type v), HasCardinalLT I κ ∧ HasCardinalLT J κ ∧
        ∃ (X : I → C) (Y : J → C)
          (d : (∐ fun j ↦ (yoneda C).obj (Y j)) ⟶ ∐ fun i ↦ (yoneda C).obj (X i)),
          Nonempty (cokernel d ≅ F) := by
  constructor
  · intro hF
    obtain ⟨P, hI, hJ⟩ := hasPresentationLT_of_isCardinalPresentable κ F hF
    exact ⟨P.I, P.J, hI, hJ, P.X, P.Y, P.relation,
      ⟨(cokernelIsCokernel P.relation).coconePointUniqueUpToIso P.isCokernel⟩⟩
  · rintro ⟨I, J, hI, hJ, X, Y, d, ⟨e⟩⟩
    exact isCardinalPresentable_of_cokernel_of_representables κ hI hJ e

attribute [local instance] Cardinal.fact_isRegular_aleph_one

/-- A cokernel of a map between countable coproducts of representables is `ℵ₁`-presentable. -/
theorem isCardinalPresentable_aleph_one_of_cokernel_of_representables
    {I : Type*} {J : Type*} [Countable I] [Countable J] {X : I → C} {Y : J → C}
    [HasCoproduct fun i ↦ (yoneda C).obj (X i)] [HasCoproduct fun j ↦ (yoneda C).obj (Y j)]
    {d : (∐ fun j ↦ (yoneda C).obj (Y j)) ⟶ ∐ fun i ↦ (yoneda C).obj (X i)}
    {F : ModCat.{v} C} (e : cokernel d ≅ F) : IsCardinalPresentable F (ℵ₁ : Cardinal.{v}) :=
  isCardinalPresentable_of_cokernel_of_representables ℵ₁
    (by simp [HasCardinalLT, lt_aleph_one_iff]) (by simp [HasCardinalLT, lt_aleph_one_iff]) e

/-- The `ℵ₁`-presentable modules are precisely the cokernels of maps between countable sums
of representables. -/
theorem isCardinalPresentable_aleph_one_iff [EssentiallySmall.{v} C] (F : ModCat.{v} C) :
    IsCardinalPresentable F (ℵ₁ : Cardinal.{v}) ↔
      ∃ (I J : Type v) (_ : Countable I) (_ : Countable J) (X : I → C) (Y : J → C)
        (d : (∐ fun j ↦ (yoneda C).obj (Y j)) ⟶ ∐ fun i ↦ (yoneda C).obj (X i)),
        Nonempty (cokernel d ≅ F) := by
  constructor
  · intro hF
    obtain ⟨I, J, hI, hJ, X, Y, d, h⟩ :=
      (isCardinalPresentable_iff_cokernel_of_representables ℵ₁ F).1 hF
    simp only [hasCardinalLT_iff_cardinal_mk_lt, lt_aleph_one_iff, mk_le_aleph0_iff] at hI hJ
    exact ⟨I, J, hI, hJ, X, Y, d, h⟩
  · rintro ⟨I, J, hI, hJ, X, Y, d, ⟨e⟩⟩
    exact isCardinalPresentable_aleph_one_of_cokernel_of_representables e

/-- A finite presentation of a module by representables makes it finitely presentable. -/
theorem isFinitelyPresentable_of_isFinitelyPresentedFunctor {F : ModCat.{v} C}
    (hF : IsFinitelyPresentedFunctor F.obj) : IsFinitelyPresentable.{v} F := by
  have := Cardinal.fact_isRegular_aleph0.{v}
  obtain ⟨U, V, hU, hV, d, p, hp, ⟨hc⟩⟩ :=
    isFinitelyPresentedFunctor_iff_exists_finiteFree_presentation.1 hF
  obtain ⟨J, hJ, Y, ⟨eY⟩⟩ := isFiniteFree_iff_exists_iso_coproduct.1 hU
  obtain ⟨I, hI, X, ⟨eX⟩⟩ := isFiniteFree_iff_exists_iso_coproduct.1 hV
  let g := eY.inv ≫ d ≫ eX.hom
  let e := cokernel.mapIso d g eY eX (by simp [g])
  exact isCardinalPresentable_of_cokernel_of_representables ℵ₀
    ((hasCardinalLT_aleph0_iff I).2 hI) ((hasCardinalLT_aleph0_iff J).2 hJ)
    (e.symm ≪≫ (cokernelIsCokernel d).coconePointUniqueUpToIso hc)

/-- A module is finitely presentable exactly when its underlying functor has a finite
presentation by representables. -/
theorem isFinitelyPresentable_iff_isFinitelyPresentedFunctor [EssentiallySmall.{v} C]
    (F : ModCat.{v} C) : IsFinitelyPresentable.{v} F ↔ IsFinitelyPresentedFunctor F.obj := by
  have := Cardinal.fact_isRegular_aleph0.{v}
  refine ⟨fun hF ↦ ?_, isFinitelyPresentable_of_isFinitelyPresentedFunctor⟩
  obtain ⟨I, J, hI, hJ, X, Y, d, ⟨e⟩⟩ :=
    (isCardinalPresentable_iff_cokernel_of_representables ℵ₀ F).1 hF
  let p := cokernel.π d ≫ e.hom
  have hY := isFiniteFree_iff_exists_iso_coproduct.2
    ⟨J, (hasCardinalLT_aleph0_iff J).1 hJ, Y, ⟨Iso.refl _⟩⟩
  have hX := isFiniteFree_iff_exists_iso_coproduct.2
    ⟨I, (hasCardinalLT_aleph0_iff I).1 hI, X, ⟨Iso.refl _⟩⟩
  exact isFinitelyPresentedFunctor_iff_exists_finiteFree_presentation.2
    ⟨_, _, hY, hX, d, p, by simp [p], ⟨cokernel.cokernelIso d p e rfl⟩⟩

end Cardinal

end TauCeti.ModCat
