/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialObject.GeometricRealization.Skeleton
public import TauCeti.Topology.Homotopy.Extension.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.GraphOfSpaces.Segment.Pushout
import TauCeti.AlgebraicTopology.GraphOfSpaces.Segment.Union
import TauCeti.AlgebraicTopology.SimplicialSet.Realization.CWComplex
import TauCeti.Topology.Homotopy.Extension.Prod
import TauCeti.Topology.Homotopy.HomotopyGroup.CompactApproximation
import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence.Prod

/-!
# Thin realization preserves levelwise weak equivalences of proper simplicial spaces

Call a simplicial space `X` *proper* if its levels are `T1`, its degeneracies are closed embeddings,
and in every degree `n` the set `L_n X ⊆ X _⦋n⦌` of degenerate simplices has the homotopy extension
property. This file proves that a morphism `φ : X ⟶ Y` of proper simplicial spaces which is a weak
homotopy equivalence in every degree induces a weak homotopy equivalence of thin realizations
(`CategoryTheory.SimplicialObject.geometricRealization.isWeakHomotopyEquivalence_map`). Some
hypothesis on the degeneracies is needed, since the thin realization collapses degenerate simplices.

The proof climbs the skeletal filtration. The `(n + 1)`-skeleton is obtained from the `n`-skeleton
by attaching `X _⦋n + 1⦌ × Δⁿ⁺¹` along `L_{n+1} X × Δⁿ⁺¹ ∪ X _⦋n + 1⦌ × ∂Δⁿ⁺¹`, which is a
cofibration. By the gluing lemma for weak equivalences, it is enough to know that `φ` is a weak
equivalence on this attaching set, and hence that it is one on `L_{n+1} X`. Now `L_{n+1} X` is the
union of the images of the degeneracies `σ_0, …, σ_n`. The image of `σ_k` is a copy of `X _⦋n⦌`, and
it meets the union of the previous ones in the image under `σ_k` of the corresponding partial union
in degree `n`. So an induction on the degree, which adds one degeneracy at a time and uses the
gluing lemma again, gives the claim for all these partial unions. Finally, the realization is the
union of its skeleta, and every compact subset lies in one of them.

## Main definitions and results

* `CategoryTheory.SimplicialObject.geometricRealization.skeletonMap`: the map of skeletal
  filtrations induced by a morphism of simplicial spaces.
* `CategoryTheory.SimplicialObject.geometricRealization.isWeakHomotopyEquivalence_skeletonMap_app`:
  a levelwise weak equivalence of proper simplicial spaces is a weak equivalence on each skeleton.
* `CategoryTheory.SimplicialObject.geometricRealization.isWeakHomotopyEquivalence_map`: it is a
  weak equivalence on the thin realizations.

## References

* J. P. May, *E∞ spaces, group completions, and permutative categories*, in: New Developments in
  Topology, London Math. Soc. Lecture Note Ser. **11** (1974), 61–93, Appendix.
* G. Segal, *Categories and cohomology theories*, Topology **13** (1974), 293–312, Appendix A.
-/

public noncomputable section

open CategoryTheory Opposite Set Simplicial Topology TauCeti

universe u

namespace CategoryTheory.SimplicialObject

open SimplexCategory (toTop toTopBoundary)

variable {X Y : SimplicialObject TopCat.{u}} (φ : X ⟶ Y)

section Latching

/-- The union of the images of the degeneracies `σ_j` with `j < k` in degree `m`. -/
private def partialLatch (X : SimplicialObject TopCat.{u}) (m k : ℕ) : Set (X _⦋m⦌) :=
  match m with
  | 0 => ∅
  | n + 1 => Set.ofPred fun x ↦ ∃ j : Fin (n + 1), (j : ℕ) < k ∧ x ∈ range (X.σ j)

private theorem partialLatch_zero (m : ℕ) : partialLatch X m 0 = ∅ := by
  cases m with
  | zero => rfl
  | succ n => exact eq_empty_of_forall_notMem fun x ⟨j, hj, _⟩ ↦ absurd hj (Nat.not_lt_zero _)

private theorem partialLatch_succ (n : ℕ) (k : Fin (n + 1)) :
    partialLatch X (n + 1) (k + 1) = partialLatch X (n + 1) k ∪ range (X.σ k) := by
  ext x
  constructor
  · rintro ⟨j, hj, hx⟩
    obtain hj | hj := Nat.lt_succ_iff_lt_or_eq.1 hj
    · exact .inl ⟨j, hj, hx⟩
    · obtain rfl : j = k := Fin.ext hj
      exact .inr hx
  · rintro (⟨j, hj, hx⟩ | hx)
    exacts [⟨j, hj.trans (Nat.lt_succ_self _), hx⟩, ⟨k, Nat.lt_succ_self _, hx⟩]

private theorem partialLatch_self (m : ℕ) :
    partialLatch X m m = SSet.degenerate (X ⋙ forget TopCat) m := by
  cases m with
  | zero => exact (SSet.degenerate_zero (X ⋙ forget TopCat)).symm
  | succ n =>
    rw [SSet.degenerate_eq_iUnion_range_σ]
    ext x
    rw [mem_iUnion]
    exact ⟨fun ⟨j, _, hx⟩ ↦ ⟨j, hx⟩, fun ⟨j, hx⟩ ↦ ⟨j, j.isLt, hx⟩⟩

/-- The degeneracy `σ_k` meets the union of the images of the earlier ones in the image of the
corresponding union one degree below. -/
private theorem preimage_partialLatch (n : ℕ) (k : Fin (n + 1)) :
    X.σ k ⁻¹' partialLatch X (n + 1) k = partialLatch X n k := by
  ext x
  cases n with
  | zero =>
    exact iff_of_false (fun ⟨j, hj, _⟩ ↦ by have := k.isLt; lia) id
  | succ n =>
    constructor
    · rintro ⟨j, hj, y, hy⟩
      have hjn : (j : ℕ) < n + 1 := by have := k.isLt; lia
      obtain ⟨j, rfl⟩ : ∃ j' : Fin (n + 1), j = j'.castSucc := ⟨⟨j, hjn⟩, rfl⟩
      refine ⟨j, hj, X.δ k y, ?_⟩
      rw [← ConcreteCategory.comp_apply, ← X.δ_comp_σ_of_gt (by exact hj),
        ConcreteCategory.comp_apply, hy, ← ConcreteCategory.comp_apply, X.δ_comp_σ_succ,
        ConcreteCategory.id_apply]
    · rintro ⟨j, hj, y, rfl⟩
      obtain ⟨k, rfl⟩ : ∃ k' : Fin (n + 1), k = k'.succ :=
        ⟨k.pred (fun h ↦ by simp [h] at hj), by simp⟩
      refine ⟨j.castSucc, hj, X.σ k y, ?_⟩
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
        X.σ_comp_σ (Nat.le_of_lt_succ (by simpa using hj))]

private theorem mapsTo_partialLatch (m k : ℕ) :
    MapsTo (φ.app (op ⦋m⦌)) (partialLatch X m k) (partialLatch Y m k) := by
  cases m with
  | zero => exact fun _ h ↦ h.elim
  | succ n =>
    rintro _ ⟨j, hj, x, rfl⟩
    exact ⟨j, hj, φ.app (op ⦋n⦌) x, (NatTrans.naturality_apply φ _ x).symm⟩

variable (hσ : ∀ {n : ℕ} (j : Fin (n + 1)), IsClosedEmbedding (X.σ j))
  (hσ' : ∀ {n : ℕ} (j : Fin (n + 1)), IsClosedEmbedding (Y.σ j))
  (hX : ∀ n : ℕ, HasHomotopyExtensionProperty (X := X _⦋n⦌)
    (SSet.degenerate (X ⋙ forget TopCat) n))
  (hY : ∀ n : ℕ, HasHomotopyExtensionProperty (X := Y _⦋n⦌)
    (SSet.degenerate (Y ⋙ forget TopCat) n))

include hσ in
private theorem isClosed_partialLatch (m k : ℕ) : IsClosed (partialLatch X m k) := by
  cases m with
  | zero => exact isClosed_empty
  | succ n =>
    have h : partialLatch X (n + 1) k = ⋃ (j : Fin (n + 1)) (_ : (j : ℕ) < k), range (X.σ j) := by
      ext x
      simp [partialLatch]
    exact h ▸ isClosed_iUnion_of_finite fun j ↦ isClosed_iUnion_of_finite fun _ ↦
      (hσ j).isClosed_range

include hσ hX in
private theorem hasHomotopyExtensionProperty_partialLatch (m : ℕ) :
    ∀ k ≤ m, HasHomotopyExtensionProperty (partialLatch X m k) := by
  induction m with
  | zero => exact fun _ _ ↦ hasHomotopyExtensionProperty_empty
  | succ n ih =>
    intro k hk
    induction hk using Nat.decreasingInduction with
    | self => exact partialLatch_self (X := X) (n + 1) ▸ hX (n + 1)
    | of_succ k hk ih' =>
      let k' : Fin (n + 1) := ⟨k, hk⟩
      refine HasHomotopyExtensionProperty.of_union_range (j := (X.σ k').hom) ?_
        (isClosed_partialLatch hσ _ _) (hσ k') ?_
      · exact partialLatch_succ (X := X) n k' ▸ ih'
      · exact (preimage_partialLatch (X := X) n k').symm ▸ ih k (Nat.le_of_lt_succ hk)

/-- `RestrictsWeakly f A B` means that `f` maps `A` into `B` by a weak homotopy equivalence. -/
private def RestrictsWeakly {S T : Type u} [TopologicalSpace S] [TopologicalSpace T] (f : C(S, T))
    (A : Set S) (B : Set T) : Prop :=
  ∃ h : MapsTo f A B, (f.mapsToRestrict h).IsWeakHomotopyEquivalence

private theorem restrictsWeakly_empty {S T : Type u} [TopologicalSpace S] [TopologicalSpace T]
    (f : C(S, T)) : RestrictsWeakly f ∅ ∅ :=
  ⟨fun _ h ↦ h, fun y ↦ y.property.elim, fun _ x ↦ x.property.elim⟩

/-- The product with a fixed space preserves `RestrictsWeakly`. -/
private theorem RestrictsWeakly.prod_univ {S T : Type u} [TopologicalSpace S] [TopologicalSpace T]
    {f : C(S, T)} {A : Set S} {B : Set T} (h : RestrictsWeakly f A B) (Z : Type u)
    [TopologicalSpace Z] :
    RestrictsWeakly (f.prodMap (.id Z)) (A ×ˢ (univ : Set Z)) (B ×ˢ (univ : Set Z)) := by
  obtain ⟨hf, wf⟩ := h
  have hfZ : MapsTo (f.prodMap (.id Z)) (A ×ˢ (univ : Set Z)) (B ×ˢ (univ : Set Z)) :=
    fun p hp ↦ ⟨hf hp.1, trivial⟩
  refine ⟨hfZ, ?_⟩
  let e {R : Type u} [TopologicalSpace R] (C : Set R) : ↥(C ×ˢ (univ : Set Z)) ≃ₜ C × Z :=
    (Homeomorph.Set.prod C univ).trans ((Homeomorph.refl _).prodCongr (Homeomorph.Set.univ Z))
  refine (Homeomorph.isWeakHomotopyEquivalence_comp_comp_iff (e A).symm (e B) _).1 ?_
  convert wf.prodMap (.id (X := Z)) using 1
  ext1 p
  have hp := (f.prodMap (.id Z)).coe_mapsToRestrict_apply hfZ ((e A).symm p)
  exact _root_.Prod.ext (Subtype.ext ((congrArg _root_.Prod.fst hp).trans
    (f.coe_mapsToRestrict_apply hf p.1).symm)) (congrArg _root_.Prod.snd hp :)

/-- The inclusion `S × K → S × Z` of a subspace of the second factor. -/
private def prodVal (S : Type u) [TopologicalSpace S] {Z : Type u} [TopologicalSpace Z]
    (K : Set Z) : C(S × K, S × Z) :=
  (ContinuousMap.id S).prodMap ⟨Subtype.val, continuous_subtypeVal⟩

private theorem isClosedEmbedding_prodVal (S : Type u) [TopologicalSpace S] {Z : Type u}
    [TopologicalSpace Z] {K : Set Z} (hK : IsClosed K) : IsClosedEmbedding (prodVal S K) :=
  IsClosedEmbedding.id.prodMap hK.isClosedEmbedding_subtypeVal

private theorem range_prodVal (S : Type u) [TopologicalSpace S] {Z : Type u} [TopologicalSpace Z]
    (K : Set Z) : range (prodVal S K) = univ ×ˢ K := by
  ext ⟨s, z⟩
  exact ⟨by rintro ⟨⟨s, k⟩, h⟩; exact ⟨trivial, congrArg _root_.Prod.snd h ▸ k.property⟩,
    fun h ↦ ⟨(s, ⟨z, h.2⟩), rfl⟩⟩

/-- If `f : S → T` and its restriction `A → B` to closed cofibrations are weak equivalences, then
so is the restriction of `f × id` to `A × Z ∪ S × K` for every closed `K ⊆ Z`. -/
private theorem RestrictsWeakly.prod_univ_union_univ_prod {S T Z : Type u} [TopologicalSpace S]
    [TopologicalSpace T] [TopologicalSpace Z] {f : C(S, T)} {A : Set S} {B : Set T} {K : Set Z}
    (h : RestrictsWeakly f A B) (hf : f.IsWeakHomotopyEquivalence) (hA : IsClosed A)
    (hB : IsClosed B) (hA' : HasHomotopyExtensionProperty A) (hB' : HasHomotopyExtensionProperty B)
    (hK : IsClosed K) :
    RestrictsWeakly (f.prodMap (.id Z)) (A ×ˢ univ ∪ univ ×ˢ K) (B ×ˢ univ ∪ univ ×ˢ K) := by
  obtain ⟨h₁, w₁⟩ := h.prod_univ Z
  obtain ⟨h₂, w₂⟩ := h.prod_univ K
  have hpA := hA'.prod_univ_union_univ_prod hA
    (hasHomotopyExtensionProperty_empty (X := K)) isClosed_empty
  have hpB := hB'.prod_univ_union_univ_prod hB
    (hasHomotopyExtensionProperty_empty (X := K)) isClosed_empty
  rw [prod_empty, union_empty] at hpA hpB
  have hu : MapsTo (f.prodMap (.id Z)) (A ×ˢ univ ∪ range (prodVal S K))
      (B ×ˢ univ ∪ range (prodVal T K)) := by
    rintro _ (hp | ⟨p, rfl⟩)
    exacts [.inl (h₁ hp), .inr ⟨(f p.1, p.2), rfl⟩]
  rw [← range_prodVal S K, ← range_prodVal T K]
  exact ⟨hu, ContinuousMap.isWeakHomotopyEquivalence_mapsToRestrict_union_range (hf := h₁)
    (hg := h₂) (hA.prod isClosed_univ) (hB.prod isClosed_univ) (isClosedEmbedding_prodVal S hK)
    (isClosedEmbedding_prodVal T hK) hpA hpB rfl (hf.prodMap .id) w₁ w₂ hu⟩

variable {φ} (hφ : ∀ n : ℕ, (φ.app (op ⦋n⦌)).hom.IsWeakHomotopyEquivalence)

include hσ hσ' hX hY hφ in
/-- A levelwise weak equivalence restricts to weak equivalences of the partial unions of degeneracy
images. -/
private theorem restrictsWeakly_partialLatch (m : ℕ) :
    ∀ k ≤ m, RestrictsWeakly (φ.app (op ⦋m⦌)).hom (partialLatch X m k) (partialLatch Y m k) := by
  induction m with
  | zero => exact fun _ _ ↦ restrictsWeakly_empty _
  | succ n ih =>
    intro k hk
    induction k with
    | zero =>
      rw [partialLatch_zero, partialLatch_zero]
      exact restrictsWeakly_empty _
    | succ k ih' =>
      obtain ⟨k', rfl⟩ : ∃ k' : Fin (n + 1), (k' : ℕ) = k := ⟨⟨k, hk⟩, rfl⟩
      obtain ⟨h₁, w₁⟩ := ih' (Nat.le_of_succ_le hk)
      have h₂ := ih k' (Nat.le_of_lt_succ hk)
      have h := mapsTo_partialLatch φ (n + 1) (k' + 1)
      have hX' := hasHomotopyExtensionProperty_partialLatch hσ hX n k' (Nat.le_of_lt_succ hk)
      have hY' := hasHomotopyExtensionProperty_partialLatch hσ' hY n k' (Nat.le_of_lt_succ hk)
      rw [partialLatch_succ, partialLatch_succ] at h ⊢
      rw [← preimage_partialLatch n k', ← preimage_partialLatch n k'] at h₂
      rw [← preimage_partialLatch n k'] at hX' hY'
      obtain ⟨h₂, w₂⟩ := h₂
      refine ⟨h, ContinuousMap.isWeakHomotopyEquivalence_mapsToRestrict_union_range
        (j := (X.σ k').hom) (j' := (Y.σ k').hom) (hf := h₁) (hg := h₂)
        (isClosed_partialLatch hσ _ _) (isClosed_partialLatch hσ' _ _) (hσ k') (hσ' k') hX' hY' ?_
        (hφ n) w₁ w₂ h⟩
      ext x
      exact NatTrans.naturality_apply φ _ x

include hσ hσ' hX hY hφ in
/-- On the attaching set of the next cell stage, a levelwise weak equivalence restricts to a weak
equivalence. -/
private theorem restrictsWeakly_attachingSet (n : ℕ) :
    RestrictsWeakly ((φ.app (op ⦋n⦌)).hom.prodMap (.id (toTop.{u}.obj ⦋n⦌)))
      (geometricRealization.attachingSet X n) (geometricRealization.attachingSet Y n) := by
  have hL := restrictsWeakly_partialLatch hσ hσ' hX hY hφ n n le_rfl
  rw [partialLatch_self, partialLatch_self] at hL
  rw [geometricRealization.attachingSet_def, geometricRealization.attachingSet_def]
  exact hL.prod_univ_union_univ_prod (hφ n) (X.isClosed_degenerate n fun _ ↦ hσ)
    (Y.isClosed_degenerate n fun _ ↦ hσ') (hX n) (hY n) (SimplexCategory.isClosed_toTopBoundary _)

end Latching

namespace geometricRealization

/-- The map of `n`-skeleta induced by a morphism of simplicial spaces. -/
private def skeletonMapApp (φ : X ⟶ Y) (n : ℕ) : (skeleton X).obj n ⟶ (skeleton Y).obj n :=
  TopCat.ofHom <| skeleton.desc X n
    (fun k hk ↦ (skeleton.ι Y n hk).comp ((φ.app (op ⦋k⦌)).hom.prodMap (.id _)))
    fun _ _ hl hk f x t ↦ by
      refine Eq.trans ?_ (skeleton.ι_map Y n hl hk f _ t)
      exact congrArg (fun y ↦ skeleton.ι Y n hl (y, t)) (NatTrans.naturality_apply φ f.op x)

private theorem skeletonMapApp_ι (φ : X ⟶ Y) (n : ℕ) {k : ℕ} (hk : k ≤ n) (x : X _⦋k⦌)
    (t : toTop.{u}.obj ⦋k⦌) :
    skeletonMapApp φ n (skeleton.ι X n hk (x, t)) = skeleton.ι Y n hk (φ.app (op ⦋k⦌) x, t) :=
  skeleton.desc_ι ..

/-- The natural transformation of skeletal filtrations induced by a morphism of simplicial
spaces. -/
def skeletonMap (φ : X ⟶ Y) : skeleton X ⟶ skeleton Y where
  app := skeletonMapApp φ
  naturality m n f := by
    ext k hk x t
    simp only [TopCat.comp_app, skeleton.map_ι, skeletonMapApp_ι]

@[simp] theorem skeletonMap_app_ι (φ : X ⟶ Y) (n : ℕ) {k : ℕ} (hk : k ≤ n) (x : X _⦋k⦌)
    (t : toTop.{u}.obj ⦋k⦌) :
    (skeletonMap φ).app n (skeleton.ι X n hk (x, t)) =
      skeleton.ι Y n hk (φ.app (op ⦋k⦌) x, t) := skeletonMapApp_ι φ n hk x t

/-- The map of skeleta is the restriction of the map of geometric realizations. -/
@[reassoc] theorem skeletonMap_app_comp_toRealization (φ : X ⟶ Y) (n : ℕ) :
    (skeletonMap φ).app n ≫ skeleton.toRealization Y n = skeleton.toRealization X n ≫ map φ := by
  ext k hk x t
  simp

variable {φ}
  (hσ : ∀ {n : ℕ} (j : Fin (n + 1)), IsClosedEmbedding (X.σ j))
  (hσ' : ∀ {n : ℕ} (j : Fin (n + 1)), IsClosedEmbedding (Y.σ j))
  (hX : ∀ n : ℕ, HasHomotopyExtensionProperty (X := X _⦋n⦌)
    (SSet.degenerate (X ⋙ forget TopCat) n))
  (hY : ∀ n : ℕ, HasHomotopyExtensionProperty (X := Y _⦋n⦌)
    (SSet.degenerate (Y ⋙ forget TopCat) n))
  (hφ : ∀ n : ℕ, (φ.app (op ⦋n⦌)).hom.IsWeakHomotopyEquivalence)

include hσ hX in
/-- The attaching set of a proper simplicial space is a cofibration. -/
theorem hasHomotopyExtensionProperty_attachingSet (n : ℕ) :
    HasHomotopyExtensionProperty (attachingSet X n) := by
  rw [attachingSet_def]
  exact (hX n).prod_univ_union_univ_prod (X.isClosed_degenerate n fun _ ↦ hσ)
    (SimplexCategory.hasHomotopyExtensionProperty_toTopBoundary n)
    (SimplexCategory.isClosed_toTopBoundary _)

include hσ hσ' hX hY hφ in
/-- A levelwise weak homotopy equivalence of proper simplicial spaces is a weak homotopy
equivalence on every skeleton of the thin realization. -/
theorem isWeakHomotopyEquivalence_skeletonMap_app (n : ℕ) :
    ((skeletonMap φ).app n).hom.IsWeakHomotopyEquivalence := by
  induction n with
  | zero =>
    have h : (skeletonMap φ).app 0 =
        (skeletonZeroIso X).hom ≫ φ.app (op ⦋0⦌) ≫ (skeletonZeroIso Y).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv]
      ext k hk x t
      obtain rfl := Nat.eq_zero_of_le_zero hk
      simp
    rw [h]
    exact (Homeomorph.isWeakHomotopyEquivalence_comp_comp_iff
      (TopCat.homeoOfIso (skeletonZeroIso X)) (TopCat.homeoOfIso (skeletonZeroIso Y).symm) _).2
        (hφ 0)
  | succ n ih =>
    obtain ⟨h, w⟩ := restrictsWeakly_attachingSet hσ hσ' hX hY hφ (n + 1)
    have hsk := ConcreteCategory.congr_hom ((skeletonMap φ).naturality (homOfLE n.le_succ))
    refine (isPushout_skeleton_succ X n hσ).flip.isWeakHomotopyEquivalence_of_commSq
      (isPushout_skeleton_succ Y n hσ').flip .subtypeVal .subtypeVal
      (Subtype.range_coe.symm ▸ hasHomotopyExtensionProperty_attachingSet hσ hX (n + 1))
      (Subtype.range_coe.symm ▸ hasHomotopyExtensionProperty_attachingSet hσ' hY (n + 1))
      (γ := TopCat.ofHom (ContinuousMap.mapsToRestrict _ h))
      (β := TopCat.ofHom ((φ.app (op ⦋n + 1⦌)).hom.prodMap (.id _)))
      (α := (skeletonMap φ).app n) ⟨?_⟩ ⟨?_⟩ ⟨?_⟩ ⟨(skeletonMap φ).naturality _⟩ w
      ((hφ _).prodMap .id) ih
    · refine TopCat.ext fun a ↦ ?_
      exact (ContinuousMap.coe_mapsToRestrict_apply _ h a).symm
    · refine TopCat.ext fun a ↦ skeleton_map_injective Y n.le_succ ?_
      have hw := ContinuousMap.coe_mapsToRestrict_apply _ h a
      refine (hsk _).symm.trans ?_
      refine (congrArg _ (skeleton_map_attachingMap_apply X hσ a)).trans ?_
      refine Eq.trans ?_ (skeleton_map_attachingMap_apply Y hσ' _).symm
      exact (skeletonMap_app_ι φ (n + 1) le_rfl a.val.1 a.val.2).trans
        (congrArg (skeleton.ι Y (n + 1) le_rfl) hw.symm)
    · refine TopCat.ext fun p ↦ ?_
      rw [TopCat.comp_app, TopCat.comp_app, skeleton.ιHom_apply, skeleton.ιHom_apply]
      exact skeletonMap_app_ι φ (n + 1) le_rfl p.1 p.2

include hσ hσ' hX hY hφ in
/-- **Thin realization preserves levelwise weak equivalences of proper simplicial spaces.** Let
`X` and `Y` be simplicial spaces with `T1` levels whose degeneracies are closed embeddings, and
suppose that in every degree the set of degenerate simplices has the homotopy extension property.
Then every morphism `φ : X ⟶ Y` which is a weak homotopy equivalence in every degree induces a weak
homotopy equivalence `|X| ⟶ |Y|` of thin realizations. -/
theorem isWeakHomotopyEquivalence_map [∀ n : ℕ, T1Space (X _⦋n⦌)] [∀ n : ℕ, T1Space (Y _⦋n⦌)] :
    (map φ).hom.IsWeakHomotopyEquivalence := by
  have hcX := TauCeti.TopCat.isCoherentCompactApprox_of_isColimit (isColimitSkeletonCocone X)
    fun n ↦ (isClosedEmbedding_skeleton_toRealization X hσ n).isEmbedding
  have hcY := TauCeti.TopCat.isCoherentCompactApprox_of_isColimit (isColimitSkeletonCocone Y)
    fun n ↦ (isClosedEmbedding_skeleton_toRealization Y hσ' n).isEmbedding
  exact hcX.isWeakHomotopyEquivalence_of_natTrans hcY (α := skeletonMap φ) (φ := map φ)
    (isWeakHomotopyEquivalence_skeletonMap_app hσ hσ' hX hY hφ)
    fun n ↦ (skeletonMap_app_comp_toRealization φ n).symm

end geometricRealization

end CategoryTheory.SimplicialObject
