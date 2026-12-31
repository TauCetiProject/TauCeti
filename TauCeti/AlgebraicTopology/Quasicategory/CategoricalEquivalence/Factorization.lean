/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Lifting
import TauCeti.CategoryTheory.SmallObject.LocallyPresentable
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner
import TauCeti.AlgebraicTopology.SimplicialSet.Factorization

/-!
# Small generation and the minimality of categorical equivalences

Factoring a graph using the small object argument for categorical anodyne generators
gives a common resolution. This only uses the comparison with isofibrations over
quasicategories, so the argument does not require the Joyal model structure.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty MonoidalClosed

namespace SSet

instance : IsSmall.{u} categoricalAnodyneGenerators.{u} := by
  unfold categoricalAnodyneGenerators
  have aux (P Q : MorphismProperty SSet.{u}) [IsSmall.{u} P] [IsSmall.{u} Q] :
      IsSmall.{u} (P ⊔ Q) := by
    constructor
    change Small.{u} (P.toSet ∪ Q.toSet : Set _)
    infer_instance
  apply aux

instance : HasFunctorialFactorization categoricalAnodyneExtensions.{u}
    categoricalAnodyneExtensions.rlp := by
  rw [categoricalAnodyneExtensions_rlp, categoricalAnodyneExtensions]
  infer_instance

variable {X Y : SSet.{u}}

/-- An equivalence of quasicategories admits a common resolution by trivial Kan
fibrations, with a section recovering the given map. -/
theorem categoricalEquivalences.exists_span [Quasicategory X] [Quasicategory Y]
    {f : X ⟶ Y} (hf : categoricalEquivalences f) :
    ∃ (Z : SSet.{u}) (_ : Quasicategory Z) (i : X ⟶ Z) (p : Z ⟶ X) (q : Z ⟶ Y),
      (monomorphisms SSet).rlp p ∧ (monomorphisms SSet).rlp q ∧ i ≫ p = 𝟙 X ∧ i ≫ q = f := by
  let R := categoricalAnodyneExtensions.{u}.rlp
  let d := factorizationData categoricalAnodyneExtensions R (prod.lift (𝟙 X) f)
  have hX : R (terminal.from X) :=
    (rlp_categoricalAnodyneExtensions_iff_of_isTerminal _ terminalIsTerminal).mpr inferInstance
  have hY : R (terminal.from Y) :=
    (rlp_categoricalAnodyneExtensions_iff_of_isTerminal _ terminalIsTerminal).mpr inferInstance
  have hp := R.comp_mem d.p _ d.hp (of_isPullback (IsPullback.of_hasBinaryProduct' X Y).flip hY)
  have hq := R.comp_mem d.p _ d.hp (of_isPullback (IsPullback.of_hasBinaryProduct' X Y) hX)
  have hi := categoricalAnodyneExtensions_le_categoricalEquivalences _ d.hi
  have h₁ : d.i ≫ d.p ≫ prod.fst = 𝟙 X := by rw [← Category.assoc, d.fac, prod.lift_fst]
  have h₂ : d.i ≫ d.p ≫ prod.snd = f := by rw [← Category.assoc, d.fac, prod.lift_snd]
  refine ⟨_, (rlp_categoricalAnodyneExtensions_iff_of_isTerminal _ terminalIsTerminal).mp
    (R.comp_mem _ _ hp hX), d.i, _, _, ?_, ?_, h₁, h₂⟩
  · exact (rlp_monomorphisms_iff_isofibrations_and_categoricalEquivalences _).mpr
      ⟨(isofibrations_iff_rlp_categoricalAnodyneExtensions _).mpr hp,
        categoricalEquivalences.of_precomp _ _ hi
          (by rw [h₁]; exact categoricalEquivalences.id_mem _)⟩
  · exact (rlp_monomorphisms_iff_isofibrations_and_categoricalEquivalences _).mpr
      ⟨(isofibrations_iff_rlp_categoricalAnodyneExtensions _).mpr hq,
        categoricalEquivalences.of_precomp _ _ hi (by rwa [h₂])⟩

/-- Categorical equivalences form the least two-out-of-three class containing inner
anodyne maps and trivial Kan fibrations between quasicategories (Cisinski, Prop. 3.6.2). -/
theorem categoricalEquivalences_le (W : MorphismProperty SSet.{u})
    [W.HasTwoOutOfThreeProperty] (hi : innerAnodyneExtensions ≤ W)
    (ht : ∀ ⦃A B : SSet.{u}⦄ [Quasicategory A] [Quasicategory B] (p : A ⟶ B),
      (monomorphisms SSet).rlp p → W p) : categoricalEquivalences ≤ W := by
  intro X Y f hf
  have he (A : SSet.{u}) :=
    innerAnodyneExtensions_le_categoricalEquivalences _
      (innerAnodyneExtensions_innerFibrantReplacementι_app A)
  have h : categoricalEquivalences (innerFibrantReplacement.map f) :=
    categoricalEquivalences.of_precomp _ _ (he X)
      (by rw [← innerFibrantReplacementι.naturality]; exact hf.comp (he Y))
  obtain ⟨Z, hZ, i, p, q, hp, hq, h₁, h₂⟩ := h.exists_span
  have hw : W i := W.of_postcomp i p (ht p hp) (by
    rw [h₁]
    exact ht _ ((monomorphisms SSet).rlp.id_mem _))
  apply W.of_postcomp f _ (hi _ (innerAnodyneExtensions_innerFibrantReplacementι_app Y))
  change W ((𝟭 _).map f ≫ innerFibrantReplacementι.app Y)
  rw [innerFibrantReplacementι.naturality, ← h₂]
  exact W.comp_mem _ _ (hi _ (innerAnodyneExtensions_innerFibrantReplacementι_app X))
    (W.comp_mem _ _ hw (ht q hq))

/-- Inner anodyne replacement of both ends detects categorical equivalences. -/
theorem categoricalEquivalences_iff_of_innerAnodyne {A B : QCat.{u}} {f : X ⟶ Y}
    {i : X ⟶ A.obj} {j : Y ⟶ B.obj} {p : A ⟶ B} (sq : CommSq i f p.hom j)
    (hi : innerAnodyneExtensions i) (hj : innerAnodyneExtensions j) :
    categoricalEquivalences f ↔ QCat.IsCategoricalEquivalence p := by
  rw [← categoricalEquivalences_iff_of_quasicategory]
  have hi' := innerAnodyneExtensions_le_categoricalEquivalences _ hi
  have hj' := innerAnodyneExtensions_le_categoricalEquivalences _ hj
  exact ⟨fun hf ↦ categoricalEquivalences.of_precomp _ _ hi' (by rw [sq.w]; exact hf.comp hj'),
    fun hp ↦ categoricalEquivalences.of_postcomp _ _ hj' (by rw [← sq.w]; exact hi'.comp hp)⟩

/-- Postcomposition by an equivalence of quasicategories induces an equivalence
on functor quasicategories with any fixed source. -/
theorem categoricalEquivalences.ihom_map (K : SSet.{u}) [Quasicategory X] [Quasicategory Y]
    {f : X ⟶ Y} (hf : categoricalEquivalences f) :
    categoricalEquivalences ((ihom K).map f) := by
  obtain ⟨Z, _, i, p, q, hp, hq, h₁, h₂⟩ := hf.exists_span
  have hi := categoricalEquivalences.of_postcomp ((ihom K).map i) _
    (categoricalEquivalences_of_rlp_monomorphisms (rlp_monomorphisms_ihom_map hp K))
    (by rw [← Functor.map_comp, h₁, (ihom K).map_id]; exact categoricalEquivalences.id_mem _)
  rw [← h₂, Functor.map_comp]
  exact hi.comp (categoricalEquivalences_of_rlp_monomorphisms (rlp_monomorphisms_ihom_map hq K))

end SSet
