/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct
import Mathlib.CategoryTheory.Monoidal.Braided.PushoutObjObj
public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Lifting
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction

/-!
# Categorical fibrations over quasicategories

Over a coherent isomorphism of boundary diagrams, the space of extensions
is left fibrant by the prism lemma. It is therefore Kan fibrant over the interval.
-/

public section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  HomotopicalAlgebra

namespace SSet

variable {X Y : SSet.{u}} [Quasicategory Y] (p : X ⟶ Y)

section
variable [CategoricalFibration p]

open Subcomplex

private lemma boundary_vertex (n : ℕ) :
    stdSimplex.const.{u} (n + 1) 0 (Opposite.op ⦋0⦌) ∈ (∂Δ[n + 1]).obj
      (Opposite.op ⦋0⦌) := by
  rw [mem_boundary_iff_notMem_range]
  exact ⟨1, by rintro ⟨_, hi⟩; exact one_ne_zero (show (0 : Fin (n + 2)) = 1 from hi).symm⟩

variable {m n : ℕ}

private lemma prism_lift (a : (unionProd Λ[m + 1, 0] ∂Δ[n + 1] : SSet.{u}) ⟶ X)
    (b : Δ[m + 1] ⊗ Δ[n + 1] ⟶ Y)
    (hab : a ≫ p = (unionProd Λ[m + 1, 0] ∂Δ[n + 1]).ι ≫ b)
    (g : Δ[m + 1] ⟶ coherentIso.{u}) (d : (∂Δ[n + 1] : SSet) ⊗ coherentIso ⟶ X)
    (hd : (unionProd.pushoutObjObj Λ[m + 1, 0] ∂Δ[n + 1]).flipTensor.inr ≫ a =
      _ ◁ g ≫ d) :
    ∃ l : Δ[m + 1] ⊗ Δ[n + 1] ⟶ X, (unionProd Λ[m + 1, 0] ∂Δ[n + 1]).ι ≫ l = a ∧
      l ≫ p = b := by
  let z : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ := ⟨_, boundary_vertex n⟩
  let e := stdSimplex.edge.{u} (m + 1) 0 1 (Fin.zero_le _)
  let t := lift (const z) (𝟙 coherentIso)
  have he := (Edge.isEquivalence_of_kanComplex (Edge.mk' (g.app _ e))).map (t ≫ d)
  let v := ((const (X := coherentIso) z).app _ (g.app _ e), e)
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app hd (Opposite.op ⦋1⦌)) v
  refine prodStdSimplex.exists_lift_unionProd_horn_zero p a b hab ?_ ?_
  · exact ((unionProd.pushoutObjObj Λ[m + 1, 0] ∂Δ[n + 1]).flipTensor.inr.app _ v).property
  · exact (he.isCoCartesian p).of_edge_eq h.symm


variable (sq : internalHom.PullbackObjObj ∂Δ[n + 1].ι p) (j : coherentIso ⟶ sq.pt)

private lemma horn_lift (φ : Arrow.mk Λ[m + 1, 0].ι ⟶ Arrow.mk sq.π)
    (g : Δ[m + 1] ⟶ coherentIso.{u}) (h : φ.right = g ≫ j) :
    Nonempty (Arrow.LiftStruct φ) := by
  let t := (unionProd.pushoutObjObj Λ[m + 1, 0] ∂Δ[n + 1]).flipTensor
  obtain ⟨α, rfl⟩ := (internalHomAdjunction₂.arrowHomEquiv t sq).surjective φ
  have hd := internalHomAdjunction₂.arrowHomEquiv_apply_right_fst t sq α
  rw [h, Category.assoc] at hd
  have he : t.inr ≫ α.left = _ ◁ g ≫ uncurry (j ≫ sq.fst) := by
    rw [← uncurry_natural_left]
    exact (internalHomAdjunction₂.homEquiv.symm_apply_eq.mpr hd).symm
  obtain ⟨l, hl, hl'⟩ := prism_lift p α.left ((β_ _ _).inv ≫ α.right)
    (by exact (Arrow.w α).trans (Category.assoc _ _ _)) g _ he
  refine ⟨internalHomAdjunction₂.liftStructEquiv t sq α
    { l := (β_ _ _).hom ≫ l, fac_left := ?_, fac_right := ?_ }⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ l)).trans hl)
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hl').trans
      (Iso.hom_inv_id_assoc _ _))

private lemma left_over_interval : LeftFibration (pullback.snd sq.π j) := by
  rw [leftFibration_iff_hasLiftingProperty]
  rintro (_ | k) i hi
  · exact absurd hi (by simp)
  by_cases h : i = 0
  · subst i
    refine ⟨fun {a g} s ↦ ?_⟩
    let φ : Arrow.mk Λ[k + 1, 0].ι ⟶ Arrow.mk sq.π :=
      Arrow.homMk (a ≫ pullback.fst _ _) (g ≫ j)
        (by simp only [Arrow.mk_hom, Category.assoc, pullback.condition, ← s.w_assoc])
    obtain ⟨l⟩ := horn_lift p sq j φ g rfl
    refine ⟨⟨{ l := pullback.lift l.l g l.fac_right, fac_left := ?_, fac_right := by simp }⟩⟩
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      exact l.fac_left
    · rw [Category.assoc, pullback.lift_snd, s.w]
  have := innerFibration_pullbackObjObjπ sq
  exact (innerFibrations.pullback_snd _ _ (mem_innerFibrations sq.π)) _
    (horn_ι_mem_innerHornInclusions (Fin.pos_iff_ne_zero.mpr h) hi)

open MonoidalCategory.Arrow.PushoutProduct modelCategoryQuillen

private lemma endpoint_lift (ε : coherentIso.{u} _⦋0⦌) :
    HasLiftingProperty (yonedaEquiv.symm ε) sq.π := by
  refine ⟨fun {a b} s ↦ ?_⟩
  have := left_over_interval p sq b
  have := LeftFibration.fibration_of_kanComplex (pullback.snd sq.π b)
  have := coherentIso.anodyneExtensions_endpoint ε _ (mem_fibrations (pullback.snd sq.π b))
  let t : CommSq (pullback.lift a _ s.w) (yonedaEquiv.symm ε)
      (pullback.snd sq.π b) (𝟙 _) := ⟨by simp⟩
  exact ⟨⟨{ l := t.lift ≫ pullback.fst _ _
            fac_left := by rw [← Category.assoc, t.fac_left, pullback.lift_fst]
            fac_right := by rw [Category.assoc, pullback.condition, t.fac_right_assoc,
              Category.id_comp] }⟩⟩

private lemma boundary_zero_lift (ε : coherentIso.{u} _⦋0⦌) :
    HasLiftingProperty (Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet)
      (yonedaEquiv.symm ε) ∂Δ[0].ι).ι p := by
  let h : IsInitial (∂Δ[0] : SSet.{u}) := isInitialOfNotNonempty (by simp [boundary_zero])
  have he : ∂Δ[0].ι = h.to Δ[0] := h.hom_ext _ _
  rw [he]
  exact (HasLiftingProperty.iff_of_arrow_iso_left
    (isInitialIsTerminalIso (Arrow.mk (yonedaEquiv.symm ε)) h stdSimplex.isTerminalObj₀) p).mpr
      (CategoricalFibration.hasLiftingProperty_endpoint p ε)

end

/-- Over a quasicategory, lifting equivalences and inner horns suffices to lift
against all categorical anodyne generators. -/
theorem rlp_categoricalAnodyneGenerators_iff :
    categoricalAnodyneGenerators.rlp p ↔ CategoricalFibration p := by
  rw [← categoricalAnodyneExtensions_rlp]
  refine ⟨categoricalFibration_of_rlp_categoricalAnodyneExtensions, ?_⟩
  intro hp
  rw [categoricalAnodyneExtensions_rlp]
  rintro A B i (hi | hi)
  · exact mem_innerFibrations p i hi
  obtain ⟨⟨_ | n, ε⟩⟩ := hi
  · exact boundary_zero_lift p ε
  let t := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet)
    (yonedaEquiv.symm ε) ∂Δ[n + 1].ι
  let s := Functor.PullbackObjObj.ofHasPullback internalHom ∂Δ[n + 1].ι p
  apply (HasLiftingProperty.iff_of_arrow_iso_left
    (show Arrow.mk t.ι ≅ Arrow.mk t.flipTensor.ι from Arrow.isoMk (Iso.refl _) (β_ _ _)) p).mpr
  exact (internalHomAdjunction₂.hasLiftingProperty_iff t.flipTensor s).mpr (endpoint_lift p s ε)


/-- A simplicial isofibration with quasicategory target is precisely a categorical fibration. -/
theorem isofibrations_iff_categoricalFibration :
    isofibrations p ↔ CategoricalFibration p := by
  rw [isofibrations_iff_rlp_categoricalAnodyneExtensions, categoricalAnodyneExtensions_rlp,
    rlp_categoricalAnodyneGenerators_iff]

/-- Restriction of diagrams along a monomorphism relative to a categorical
fibration of quasicategories is a categorical fibration. -/
theorem categoricalFibration_pullbackObjObjπ [CategoricalFibration p] {A B : SSet.{u}}
    {i : A ⟶ B} [Mono i] (s : internalHom.PullbackObjObj i p) :
    CategoricalFibration s.π := by
  have : InnerFibration s.snd := ⟨innerFibrations.of_isPullback s.isPullback
    (mem_innerFibrations ((ihom A).map p))⟩
  have : Quasicategory ((internalHom.obj (Opposite.op B)).obj Y) :=
    inferInstanceAs (Quasicategory ((ihom B).obj Y))
  have := quasicategory_of_innerFibration s.snd
  exact categoricalFibration_of_isofibrations (isofibrations_pullbackObjObjπ
    ((isofibrations_iff_categoricalFibration p).mpr inferInstance) s)

end SSet
