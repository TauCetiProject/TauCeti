/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Marked.Anodyne
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.CategoryTheory.Adhesive.PushoutProduct
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory
import TauCeti.AlgebraicTopology.SimplicialSet.Vertex

/-!
# Pushout products of marked simplicial sets

The forgetful functor carries pushout products to simplicial pushout products. This
gives the monomorphism property and the following cases of the marked anodyne
pushout product assertion.

* A minimally marked inner anodyne extension has marked anodyne pushout product
  with every monomorphism (`markedAnodyneExtensions.pushoutObjObjι_flat`). More
  generally the same holds whenever the underlying map is inner anodyne and no
  marked edges are added.
* A marked anodyne extension that is an isomorphism after forgetting markings
  has marked anodyne pushout product with every map
  (`markedAnodyneExtensions.pushoutObjObjι_of_isIso`). In this case the lift is
  determined on underlying simplicial sets. To check markings, first restrict
  along vertices, then apply the spine lifting property to diagonals of squares.

These results apply to the inner horn, spine and Kan complex families
of marked anodyne generators. The last horn family is a separate case.

## References

* J. Lurie, *Higher Topos Theory*, §3.1.2.

-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty Simplicial
  CartesianMonoidalCategory

universe u

namespace SSet

/-- An inner anodyne extension is surjective on vertices, by lifting against the
inclusion of the full subcategory on its image. -/
theorem innerAnodyneExtensions.surjective_app_zero {A B : SSet.{u}} {f : A ⟶ B}
    (hf : innerAnodyneExtensions f) : Function.Surjective (f.app (Opposite.op ⦋0⦌)) := by
  let P : B _⦋0⦌ → Prop := fun b ↦ b ∈ Set.range (f.app _)
  let C := B.fullEnhancedSubcategory P
  have h : Subcomplex.range f ≤ C :=
    (range_le_fullEnhancedSubcategory_iff P f).2 fun a ↦ ⟨a, rfl⟩
  have sq : CommSq (Subcomplex.lift f h) f C.ι (𝟙 _) := ⟨by simp⟩
  have := hf C.ι ((innerFibration_iff C.ι).1 inferInstance)
  intro x
  have hx : x ∈ C.obj _ := by
    have H := (sq.lift.app _ x).property
    change C.ι.app _ (sq.lift.app _ x) ∈ C.obj _ at H
    rw [← NatTrans.comp_app_apply, sq.fac_right] at H
    exact H
  exact (mem_fullEnhancedSubcategory_obj_zero_iff P x).1 hx

end SSet

namespace TauCeti.MarkedSSet

variable {A B C D X Y : MarkedSSet.{u}} {i : A ⟶ B} {j : C ⟶ D}

/-- Forgetting markings carries a pushout product to a simplicial pushout product
with the same underlying arrows. -/
@[expose, simps]
def forgetPushoutObjObj (sq : (curriedTensor _).PushoutObjObj i j) :
    (curriedTensor _).PushoutObjObj i.hom j.hom where
  pt := sq.pt.toSSet
  inl := sq.inl.hom
  inr := sq.inr.hom
  isPushout := sq.isPushout.map forget
  ι := sq.ι.hom
  inl_ι := congrArg Hom.hom sq.inl_ι
  inr_ι := congrArg Hom.hom sq.inr_ι

/-- The pushout product of two monomorphisms of marked simplicial sets is a
monomorphism. -/
theorem mono_pushoutObjObjι (sq : (curriedTensor _).PushoutObjObj i j) [Mono i] [Mono j] :
    Mono sq.ι := by
  have : Mono i.hom := forget.map_mono i
  have : Mono j.hom := forget.map_mono j
  let r := forgetPushoutObjObj sq
  apply forget.mono_of_mono_map
  change Mono r.ι
  let s := Functor.PushoutObjObj.ofHasPushout (curriedTensor _) i.hom j.hom
  have : Mono (Arrow.mk i.hom).hom := ‹Mono i.hom›
  have : Mono (Arrow.mk j.hom).hom := ‹Mono j.hom›
  have : Mono s.ι := inferInstanceAs (Mono ((Arrow.mk i.hom □ Arrow.mk j.hom).hom))
  let e := r.isPushout.isoPushout ≪≫ s.isPushout.isoPushout.symm
  have h : r.ι = e.hom ≫ s.ι := by
    apply r.hom_ext <;> simp [e]
  rw [h]
  infer_instance

/-- An underlying inner anodyne extension that adds no marked edges is marked
anodyne. -/
theorem markedAnodyneExtensions.of_innerAnodyneExtensions
    (hi : SSet.innerAnodyneExtensions i.hom)
    (h : ∀ b ∈ B.marked, ∃ a ∈ A.marked, i.hom.app _ a = b) :
    markedAnodyneExtensions i := by
  rw [markedAnodyneExtensions_eq_llp_rlp]
  intro X Y p hp
  rw [← rlp_markedAnodyneExtensions] at hp
  have := hi p.hom ((SSet.innerFibration_iff _).1
    (innerFibration_hom_of_rlp_markedAnodyneExtensions hp))
  refine ⟨fun {a b} sq ↦ ?_⟩
  have s : CommSq a.hom i.hom p.hom b.hom := ⟨congrArg Hom.hom sq.w⟩
  refine ⟨⟨⟨⟨s.lift, ?_⟩, hom_ext s.fac_left, hom_ext s.fac_right⟩⟩⟩
  intro e he
  obtain ⟨x, hx, rfl⟩ := h e he
  rw [← NatTrans.comp_app_apply, s.fac_left]
  exact map_mem_marked a hx

/-- The pushout product with a monomorphism preserves underlying inner anodyne
extensions which add no marked edges. -/
theorem markedAnodyneExtensions.pushoutObjObjι_of_innerAnodyneExtensions
    (sq : (curriedTensor _).PushoutObjObj i j) [Mono j]
    (hi : SSet.innerAnodyneExtensions i.hom)
    (h : ∀ b ∈ B.marked, ∃ a ∈ A.marked, i.hom.app _ a = b) :
    markedAnodyneExtensions sq.ι := by
  have : Mono j.hom := forget.map_mono j
  refine of_innerAnodyneExtensions
    (SSet.innerAnodyneExtensions_pushoutObjObjι' (forgetPushoutObjObj sq) hi) ?_
  rintro ⟨b, d⟩ ⟨hb, hd⟩
  obtain ⟨a, ha, rfl⟩ := h b hb
  refine ⟨sq.inr.hom.app _ (a, d), map_mem_marked sq.inr ⟨ha, hd⟩, ?_⟩
  erw [← NatTrans.comp_app_apply, ← hom_comp, sq.inr_ι]
  rfl

/-- In particular, a minimally marked inner anodyne extension has marked
anodyne pushout product with any monomorphism. -/
theorem markedAnodyneExtensions.pushoutObjObjι_flat {K L : SSet.{u}} {f : K ⟶ L}
    (sq : (curriedTensor _).PushoutObjObj (flat.map f) j) [Mono j]
    (hf : SSet.innerAnodyneExtensions f) : markedAnodyneExtensions sq.ι := by
  refine pushoutObjObjι_of_innerAnodyneExtensions sq hf ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, rfl⟩ := hf.surjective_app_zero x
  exact ⟨K.σ 0 y, ⟨y, rfl⟩, SSet.σ_naturality_apply f 0 y⟩

/-- Reparametrizing a marked edge by an endomorphism of the interval gives
a marked edge. -/
lemma mem_marked_map_edge {a : A.toSSet _⦋1⦌} (ha : a ∈ A.marked) (f : ⦋1⦌ ⟶ ⦋1⦌) :
    A.toSSet.map f.op a ∈ A.marked := by
  obtain ⟨k, hk⟩ | rfl := SimplexCategory.eq_of_one_to_one f
  · have h : ⦋1⦌.const ⦋0⦌ 0 = SimplexCategory.σ 0 := Subsingleton.elim _ _
    rw [hk, SimplexCategory.const_fac_thru_zero, h, op_comp, Functor.map_comp]
    exact A.σ_mem_marked _
  · simpa

open SSet in
private lemma triangle_mem_marked {a : A.toSSet _⦋1⦌} {b : B.toSSet _⦋1⦌}
    (ha : a ∈ A.marked) (hb : b ∈ B.marked) (z : Δ[2] _⦋1⦌) :
    (SSet.yonedaEquiv.symm ((A.toSSet.σ 1 a, B.toSSet.σ 0 b) : (A ⊗ B).toSSet _⦋2⦌)).app _ z
      ∈ (A ⊗ B).marked := by
  erw [SSet.yonedaEquiv_symm_app]
  refine ⟨?_, ?_⟩
  · change A.toSSet.map (stdSimplex.objEquiv z).op (A.toSSet.σ 1 a) ∈ A.marked
    rw [SimplicialObject.σ_def, ← Functor.map_comp_apply, ← op_comp]
    exact mem_marked_map_edge ha _
  · change B.toSSet.map (stdSimplex.objEquiv z).op (B.toSSet.σ 0 b) ∈ B.marked
    rw [SimplicialObject.σ_def, ← Functor.map_comp_apply, ← op_comp]
    exact mem_marked_map_edge hb _

open SSet in
/-- If a map over a marked base preserves the markings in each variable separately,
lifting against the spine ensures it preserves product markings. -/
theorem mem_marked_tensor_of_mem_marked {p : X ⟶ Y}
    (hp : HasLiftingProperty spineMarkedToSharp p)
    (l : A.toSSet ⊗ B.toSSet ⟶ X.toSSet)
    (hl : ∀ e ∈ (A ⊗ B).marked, (l ≫ p.hom).app _ e ∈ Y.marked)
    (h₁ : ∀ a ∈ A.marked, ∀ x : B.toSSet _⦋0⦌, l.app _ (a, B.toSSet.σ 0 x) ∈ X.marked)
    (h₂ : ∀ x : A.toSSet _⦋0⦌, ∀ b ∈ B.marked, l.app _ (A.toSSet.σ 0 x, b) ∈ X.marked) :
    ∀ e ∈ (A ⊗ B).marked, l.app _ e ∈ X.marked := by
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  have hh₁ := h₁ a ha (B.toSSet.δ 1 b)
  have hh₂ := h₂ (A.toSSet.δ 0 a) b hb
  let σ : (A.toSSet ⊗ B.toSSet) _⦋2⦌ := (A.toSSet.σ 1 a, B.toSSet.σ 0 b)
  have hv : (A.toSSet ⊗ B.toSSet).δ 0 σ = (A.toSSet.σ 0 (A.toSSet.δ 0 a), b) :=
    Prod.ext (δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) (by decide) a)
      (δ_comp_σ_self_apply 0 b)
  have hh : (A.toSSet ⊗ B.toSSet).δ 2 σ = (a, B.toSSet.σ 0 (B.toSSet.δ 1 b)) :=
    Prod.ext (δ_comp_σ_succ_apply 1 a)
      (δ_comp_σ_of_gt'_apply (n := 0) (i := 2) (j := 0) (by decide) b)
  have hd : (A.toSSet ⊗ B.toSSet).δ 1 σ = (a, b) :=
    Prod.ext (δ_comp_σ_self_apply 1 a) (δ_comp_σ_succ_apply 0 b)
  let t : spineMarked ⟶ X := ofEdgesHom (yonedaEquiv.symm σ ≫ l) (by
    rintro _ (rfl | rfl) <;>
      simp only [NatTrans.comp_app_apply,
        ← SSet.yonedaEquiv_comp (stdSimplex.δ _) (SSet.yonedaEquiv.symm σ),
        stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply, hh, hv] <;> assumption)
  have ht (z : Δ[2] _⦋1⦌) : p.hom.app _ (t.hom.app _ z) ∈ Y.marked := by
    simp only [t, ofEdgesHom_hom]
    exact hl _ (triangle_mem_marked ha hb z)
  have H := (hasLiftingProperty_iff_of_hom_eq_id spineMarkedToSharp spineMarkedToSharp_hom
    p).1 hp t ht (SSet.yonedaEquiv (stdSimplex.δ 1))
  simpa only [t, ofEdgesHom_hom, NatTrans.comp_app_apply,
    ← SSet.yonedaEquiv_comp (stdSimplex.δ _) (SSet.yonedaEquiv.symm σ),
    stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply, hd] using H

/-- For maps that are epimorphisms on underlying simplicial sets, lifting
controls the markings of every underlying lift by uniqueness. -/
theorem mem_marked_of_lift_of_epi [Epi i.hom] {p : X ⟶ Y} (h : HasLiftingProperty i p)
    (l : B.toSSet ⟶ X.toSSet)
    (ha : ∀ a ∈ A.marked, l.app _ (i.hom.app _ a) ∈ X.marked)
    (hb : ∀ b ∈ B.marked, (l ≫ p.hom).app _ b ∈ Y.marked) :
    ∀ b ∈ B.marked, l.app _ b ∈ X.marked := by
  let a : A ⟶ X := ⟨i.hom ≫ l, ha⟩
  let b : B ⟶ Y := ⟨l ≫ p.hom, hb⟩
  have sq : CommSq a i p b := ⟨hom_ext (Category.assoc i.hom l p.hom)⟩
  have H : l = sq.lift.hom := (cancel_epi i.hom).1 (congrArg Hom.hom sq.fac_left.symm)
  rw [H]
  exact fun _ he ↦ map_mem_marked _ he

private lemma marked_product_of_epi [Epi i.hom] {p : X ⟶ Y}
    (hi : HasLiftingProperty i p) (hp : HasLiftingProperty spineMarkedToSharp p)
    (l : B.toSSet ⊗ D.toSSet ⟶ X.toSSet)
    (ha : ∀ a ∈ A.marked, ∀ d ∈ D.marked, l.app _ (i.hom.app _ a, d) ∈ X.marked)
    (hb : ∀ b ∈ (B ⊗ D).marked, (l ≫ p.hom).app _ b ∈ Y.marked) :
    ∀ b ∈ (B ⊗ D).marked, l.app _ b ∈ X.marked := by
  refine mem_marked_tensor_of_mem_marked hp l hb ?_ ?_
  · intro b h x
    let k := lift (𝟙 B.toSSet) (SSet.const x)
    have H (e : B.toSSet _⦋1⦌) : k.app _ e = (e, D.toSSet.σ 0 x) :=
      SSet.lift_id_const_app_one x e
    rw [← H, ← NatTrans.comp_app_apply]
    apply mem_marked_of_lift_of_epi hi _ _ _ b h
    · intro a h'
      rw [NatTrans.comp_app_apply, H]
      exact ha a h' _ (D.σ_mem_marked x)
    · intro e he
      rw [Category.assoc, NatTrans.comp_app_apply, H]
      exact hb _ ⟨he, D.σ_mem_marked x⟩
  · intro x d hd
    obtain ⟨y, rfl⟩ := (epi_iff_surjective (i.hom.app _)).1 inferInstance x
    rw [← SSet.σ_naturality_apply]
    exact ha _ (A.σ_mem_marked y) d hd

/-- A marked anodyne extension that changes only markings has marked anodyne
pushout product with **any** morphism. This applies to the spine and Kan
complex generators. -/
theorem markedAnodyneExtensions.pushoutObjObjι_of_isIso
    (sq : (curriedTensor _).PushoutObjObj i j) [IsIso i.hom] (hi : markedAnodyneExtensions i) :
    markedAnodyneExtensions sq.ι := by
  let s := forgetPushoutObjObj sq
  have : IsIso s.inr := s.isPushout.isIso_inr_of_isIso (inferInstanceAs
    (IsIso ((tensorRight C.toSSet).map i.hom)))
  have : IsIso (s.inr ≫ s.ι) := by
    rw [s.inr_ι]
    exact inferInstanceAs (IsIso ((tensorRight D.toSSet).map i.hom))
  have : IsIso sq.ι.hom := IsIso.of_isIso_comp_left s.inr s.ι
  rw [markedAnodyneExtensions_eq_llp_rlp]
  intro X Y p hp
  rw [← rlp_markedAnodyneExtensions] at hp
  refine ⟨fun {a b} t ↦ ?_⟩
  have u : CommSq a.hom sq.ι.hom p.hom b.hom := ⟨congrArg Hom.hom t.w⟩
  refine ⟨⟨⟨⟨u.lift, ?_⟩, hom_ext u.fac_left, hom_ext u.fac_right⟩⟩⟩
  refine marked_product_of_epi (hp _ hi) (hp _ (markedAnodyneGenerators_le _ .spine))
    u.lift ?_ ?_
  · intro e he d hd
    have h := map_mem_marked (sq.inr ≫ a) (e := (e, d)) ⟨he, hd⟩
    rw [hom_comp, ← u.fac_left, ← Category.assoc, ← hom_comp, sq.inr_ι] at h
    exact h
  · intro e he
    erw [u.fac_right]
    exact map_mem_marked b he

end TauCeti.MarkedSSet
