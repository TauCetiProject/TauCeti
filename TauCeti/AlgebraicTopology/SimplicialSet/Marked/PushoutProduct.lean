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
  -- Express the domain as the underlying pushout object, so the composite
  -- below is typed in the simplicial category throughout.
  change Mono r.ι
  -- Use the adhesive monomorphism instance for the canonical pushout. Its
  -- arrow has underlying map `s.ι`. This avoids repeating Mathlib's proof
  -- that the square of the two whiskerings is a pullback.
  let s := Functor.PushoutObjObj.ofHasPushout (curriedTensor _) i.hom j.hom
  have : Mono (Arrow.mk i.hom).hom := ‹Mono i.hom›
  have : Mono (Arrow.mk j.hom).hom := ‹Mono j.hom›
  have : Mono s.ι := inferInstanceAs (Mono ((Arrow.mk i.hom □ Arrow.mk j.hom).hom))
  let e := r.isPushout.isoPushout ≪≫ s.isPushout.isoPushout.symm
  have h : r.ι = e.hom ≫ s.ι := by
    apply r.hom_ext <;> simp [e]
  rw [h]
  infer_instance

/-- If `i` is underlying inner anodyne and adds no marked edges, then its
pushout product with a monomorphism is marked anodyne. -/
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
  have hι : sq.inr.hom ≫ sq.ι.hom = i.hom ▷ D.toSSet :=
    congrArg Hom.hom sq.inr_ι
  exact congrArg (fun f ↦ f.app _ (a, d)) hι

/-- In particular, a minimally marked inner anodyne extension has marked
anodyne pushout product with any monomorphism. -/
theorem markedAnodyneExtensions.pushoutObjObjι_flat {K L : SSet.{u}} {f : K ⟶ L}
    (sq : (curriedTensor _).PushoutObjObj (flat.map f) j) [Mono j]
    (hf : SSet.innerAnodyneExtensions f) : markedAnodyneExtensions sq.ι := by
  refine pushoutObjObjι_of_innerAnodyneExtensions sq hf ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, rfl⟩ := hf.surjective_app_zero x
  exact ⟨K.σ 0 y, ⟨y, rfl⟩, SSet.σ_naturality_apply f 0 y⟩

open SSet in
private lemma triangle_app (a : A.toSSet _⦋1⦌) (b : B.toSSet _⦋1⦌) (z : Δ[2] _⦋1⦌) :
    ((SSet.yonedaEquiv (X := (A ⊗ B).toSSet)).symm
      ((A.toSSet.σ 1 a, B.toSSet.σ 0 b) : (A ⊗ B).toSSet _⦋2⦌)).app _ z =
      (A.toSSet.map (stdSimplex.objEquiv z).op (A.toSSet.σ 1 a),
        B.toSSet.map (stdSimplex.objEquiv z).op (B.toSSet.σ 0 b)) :=
  SSet.yonedaEquiv_symm_app (S := (A ⊗ B).toSSet) (A.toSSet.σ 1 a, B.toSSet.σ 0 b) z

open SSet in
private lemma triangle_mem_marked {a : A.toSSet _⦋1⦌} {b : B.toSSet _⦋1⦌}
    (ha : a ∈ A.marked) (hb : b ∈ B.marked) (z : Δ[2] _⦋1⦌) :
    (SSet.yonedaEquiv.symm ((A.toSSet.σ 1 a, B.toSSet.σ 0 b) : (A ⊗ B).toSSet _⦋2⦌)).app _ z
      ∈ (A ⊗ B).marked := by
  rw [triangle_app, SimplicialObject.σ_def, SimplicialObject.σ_def,
    ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
  exact ⟨toSSet_map_mem_marked ha _, toSSet_map_mem_marked hb _⟩

open SSet in
private lemma triangle_faces {K L : SSet.{u}} (a : K _⦋1⦌) (b : L _⦋1⦌) :
    let σ : (K ⊗ L) _⦋2⦌ := (K.σ 1 a, L.σ 0 b)
    (K ⊗ L).δ 0 σ = (K.σ 0 (K.δ 0 a), b) ∧ (K ⊗ L).δ 2 σ = (a, L.σ 0 (L.δ 1 b)) ∧
      (K ⊗ L).δ 1 σ = (a, b) :=
  ⟨Prod.ext (δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) (by decide) a)
      (δ_comp_σ_self_apply 0 b),
    Prod.ext (δ_comp_σ_succ_apply 1 a)
      (δ_comp_σ_of_gt'_apply (n := 0) (i := 2) (j := 0) (by decide) b),
    Prod.ext (δ_comp_σ_self_apply 1 a) (δ_comp_σ_succ_apply 0 b)⟩

open SSet in
/-- If a map over a marked base preserves the markings in each variable separately,
lifting against the spine ensures it preserves product markings. -/
theorem map_mem_marked_tensor_of_hasLiftingProperty_spine {p : X ⟶ Y}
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
  obtain ⟨hv, hh, hd⟩ := triangle_faces a b
  let t : spineMarked ⟶ X := ofEdgesHom (yonedaEquiv.symm σ ≫ l) (by
    rintro _ (rfl | rfl) <;> rw [yonedaEquiv_symm_comp_app_δ] <;>
      simp only [σ, hh, hv] <;> assumption)
  have ht_face (k : Fin 3) :
      t.hom.app _ (SSet.yonedaEquiv (stdSimplex.δ k)) = l.app _ ((A.toSSet ⊗ B.toSSet).δ k σ) := by
    simp only [t, ofEdgesHom_hom]
    exact yonedaEquiv_symm_comp_app_δ σ l k
  have ht (z : Δ[2] _⦋1⦌) : p.hom.app _ (t.hom.app _ z) ∈ Y.marked := by
    simp only [t, ofEdgesHom_hom]
    exact hl _ (triangle_mem_marked ha hb z)
  have H := (hasLiftingProperty_iff_of_hom_eq_id spineMarkedToSharp spineMarkedToSharp_hom
    p).1 hp t ht (SSet.yonedaEquiv (stdSimplex.δ 1))
  rwa [ht_face, hd] at H

private lemma marked_product_of_epi [Epi i.hom] {p : X ⟶ Y}
    (hi : HasLiftingProperty i p) (hp : HasLiftingProperty spineMarkedToSharp p)
    (l : B.toSSet ⊗ D.toSSet ⟶ X.toSSet)
    (ha : ∀ a ∈ A.marked, ∀ d ∈ D.marked, l.app _ (i.hom.app _ a, d) ∈ X.marked)
    (hb : ∀ b ∈ (B ⊗ D).marked, (l ≫ p.hom).app _ b ∈ Y.marked) :
    ∀ b ∈ (B ⊗ D).marked, l.app _ b ∈ X.marked := by
  refine map_mem_marked_tensor_of_hasLiftingProperty_spine hp l hb ?_ ?_
  · intro b h x
    let k := lift (𝟙 B.toSSet) (SSet.const x)
    have H (e : B.toSSet _⦋1⦌) : k.app _ e = (e, D.toSSet.σ 0 x) :=
      SSet.lift_id_const_app_one x e
    rw [← H, ← NatTrans.comp_app_apply]
    apply map_mem_marked_of_hasLiftingProperty_of_epi hi _ _ _ b h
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
  -- The horizontal sides of the curried tensor square are the images of
  -- `i.hom` under right tensoring by the source and target of `j.hom`.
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
  refine hasLift_of_lift_mem_marked t u ?_
  refine marked_product_of_epi (hp _ hi) (hp _ (markedAnodyneGenerators_le _ .spine))
    u.lift ?_ ?_
  · intro e he d hd
    have h := map_mem_marked (sq.inr ≫ a) (e := (e, d)) ⟨he, hd⟩
    rw [hom_comp, ← u.fac_left, ← Category.assoc, ← hom_comp, sq.inr_ι] at h
    exact h
  · intro e he
    exact (congrArg (fun f ↦ f.app _ e) u.fac_right).symm ▸ map_mem_marked b he

end TauCeti.MarkedSSet
