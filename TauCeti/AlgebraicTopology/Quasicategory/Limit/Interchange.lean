/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HasLimits
import Mathlib.CategoryTheory.Adhesive.PushoutProduct
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ConeExtension
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.DeformationRetract
import TauCeti.AlgebraicTopology.SimplicialSet.RelativeExtension

/-!
# Interchange of colimits in a quasicategory

Colimits in a quasicategory commute with colimits, so the functors that preserve colimits are
closed under objectwise colimits.

* `SSet.coslice.isColimit_of_forall_isColimit`: let `c` be a cocone under a diagram `p` of
  diagrams of shape `L ⋆ Δ[0]` in a quasicategory, all of whose values are colimit cocones. If
  `p k` is a colimit cocone for every vertex `k`, then so is the cone point of `c`.
* `SSet.coslice.isColimit_map_of_forall_isColimit`: if each functor in a diagram sends a specified
  cocone to a colimit cocone, then so does the cone point of a pointwise colimit cocone.
* `SSet.preservesColimitsOfSize_of_forall_isColimit`: if a cocone under a diagram of functors to a
  quasicategory has colimit cocones as values, and every functor in the diagram preserves colimits
  of size `w`, then so does its cone point.

## References

* J. Lurie, *Higher Topos Theory*, Lemma 5.5.2.3.
-/

public section

universe w u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  MorphismProperty Opposite

namespace SSet

section Cells

variable {A B : SSet.{u}} (i : A ⟶ B)

/-- The pushout-product of `i` with a boundary inclusion. This is an abbreviation, so that
the lemmas on `Functor.PushoutObjObj` apply to it. -/
private noncomputable abbrev boundaryProd (d : ℕ) :
    (curriedTensor SSet.{u}).PushoutObjObj i (∂Δ[d] : SSet.Subcomplex _).ι :=
  .ofHasPushout _ _ _

private instance [Mono i] (d : ℕ) : Mono (boundaryProd i d).ι :=
  have : Mono (CategoryTheory.Arrow.mk i).hom := ‹Mono i›
  have : Mono (CategoryTheory.Arrow.mk (∂Δ[d] : SSet.Subcomplex _).ι).hom :=
    inferInstanceAs (Mono (∂Δ[d] : SSet.Subcomplex _).ι)
  inferInstanceAs (Mono (CategoryTheory.Arrow.mk i □
    CategoryTheory.Arrow.mk (∂Δ[d] : SSet.Subcomplex _).ι).hom)

end Cells

namespace coslice

variable {K L M C : SSet.{u}}

/-- Restriction of cocones under `p` along `k` is a trivial fibration. -/
private def IsTrivial (k : L ⟶ K) (p : K ⟶ C) : Prop :=
  ∀ (q : L ⟶ C) (h : k ≫ p ≫ 𝟙 C = q), (monomorphisms SSet.{u}).rlp (map k (𝟙 C) h)

private lemma IsTrivial.of_rlp {k : L ⟶ K} {p : K ⟶ C} {q : L ⟶ C} (h : k ≫ p ≫ 𝟙 C = q)
    (hk : (monomorphisms SSet.{u}).rlp (map k (𝟙 C) h)) : IsTrivial k p := by
  rintro _ rfl
  subst h
  exact hk

private lemma IsTrivial.of_isIso (k : L ⟶ K) [IsIso k] (p : K ⟶ C) : IsTrivial k p :=
  fun _ _ ↦ rlp_of_isIso _ _

private lemma IsTrivial.comp {k : L ⟶ K} {j : M ⟶ L} {p : K ⟶ C} (hk : IsTrivial k p)
    (hj : IsTrivial j (k ≫ p)) : IsTrivial (j ≫ k) p := fun _ h ↦
  rlp_map_comp (q := k ≫ p) (by simp) (by simpa using h) (hk _ _) (hj _ _)

private lemma IsTrivial.of_comp_left {k : L ⟶ K} {j : M ⟶ L} {p : K ⟶ C} (hk : IsTrivial k p)
    (h : IsTrivial (j ≫ k) p) : IsTrivial j (k ≫ p) := fun _ hq ↦
  rlp_map_of_comp_left (p := p) (by simp) hq (hk _ _) (h _ _)

private lemma IsTrivial.of_comp_right [C.Quasicategory] {k : L ⟶ K} [Mono k] {j : M ⟶ L}
    {p : K ⟶ C} (hj : IsTrivial j (k ≫ p)) (h : IsTrivial (j ≫ k) p) : IsTrivial k p := fun q hq ↦
  rlp_map_of_comp_right (r := j ≫ q) hq (by simp) (by
    obtain rfl : k ≫ p = q := by simpa using hq
    exact hj _ _) (h _ _)

private lemma IsTrivial.of_rightAnodyne [C.Quasicategory] {k : L ⟶ K}
    (hk : rightAnodyneExtensions k) (p : K ⟶ C) : IsTrivial k p :=
  .of_rlp (q := k ≫ p) (by simp) (rlp_map_of_rightAnodyneExtensions p hk)

/-- A lifting problem against a map of slices is one against a restriction of cocones. -/
private lemma IsTrivial.exists_lift {k : L ⟶ K} {p : K ⟶ C} (h : IsTrivial k p) {S T : SSet.{u}}
    (j : S ⟶ T) [Mono j] {t : T ⟶ C} (a : L ⟶ slice t) (b : K ⟶ slice (j ≫ t))
    (w : a ≫ slice.map j (𝟙 C) (by simp) = k ≫ b) (hb : b ≫ slice.π _ = p) :
    ∃ l : K ⟶ slice t, k ≫ l = a ∧ l ≫ slice.map j (𝟙 C) (by simp) = b := by
  have ha : a ≫ slice.π t = k ≫ p := by
    rw [← hb, ← reassoc_of% w, slice.map_π, Category.comp_id]
  let f : S ⟶ coslice p := homEquiv.symm ⟨(slice.homEquiv b).val, by rw [← slice.comp_π, hb]⟩
  let g : T ⟶ coslice (k ≫ p) :=
    homEquiv.symm ⟨(slice.homEquiv a).val, by rw [← slice.comp_π, ha]⟩
  have w' := congr((slice.homEquiv $w).val)
  rw [slice.homEquiv_comp_map_coe, slice.homEquiv_comp_coe, Category.comp_id] at w'
  have sq : CommSq f j (map k (𝟙 C) (by simp)) g := ⟨hom_ext (by simp [f, g, w'])⟩
  have := h (k ≫ p) (by simp) j (monomorphisms.infer_property j)
  have hg := congr((homEquiv $sq.fac_right).val)
  have hf := congr((homEquiv $sq.fac_left).val)
  rw [homEquiv_comp_map_coe, Category.comp_id, Equiv.apply_symm_apply] at hg
  rw [homEquiv_comp_coe, Equiv.apply_symm_apply] at hf
  refine ⟨slice.homEquiv.symm ⟨(homEquiv sq.lift).val, ?_⟩, slice.hom_ext ?_, slice.hom_ext ?_⟩
  · rw [← (slice.homEquiv a).property, ← hg, join.inr_map_assoc, Category.id_comp]
  · rw [slice.homEquiv_comp_coe, Equiv.apply_symm_apply, hg]
  · rw [slice.homEquiv_comp_map_coe, Equiv.apply_symm_apply, Category.comp_id, hf]

private lemma IsTrivial.of_exists_lift {k : L ⟶ K} {p : K ⟶ C}
    (h : ∀ ⦃S T : SSet.{u}⦄ (j : S ⟶ T) [Mono j] (t : T ⟶ C) (a : L ⟶ slice t)
      (b : K ⟶ slice (j ≫ t)), a ≫ slice.map j (𝟙 C) (by simp) = k ≫ b → b ≫ slice.π _ = p →
        ∃ l : K ⟶ slice t, k ≫ l = a ∧ l ≫ slice.map j (𝟙 C) (by simp) = b) :
    IsTrivial k p := by
  refine .of_rlp (q := k ≫ p) (by simp) fun S T j (_ : Mono j) ↦ ⟨fun {f g} sq ↦ ?_⟩
  have w := congr((homEquiv $sq.w).val)
  rw [homEquiv_comp_map_coe, homEquiv_comp_coe, Category.comp_id] at w
  let t := join.inr _ _ ≫ (homEquiv g).val
  have hf : join.inr _ _ ≫ (homEquiv f).val = j ≫ t := by
    simpa [t] using congr(join.inr _ _ ≫ $w)
  let a : L ⟶ slice t := slice.homEquiv.symm ⟨(homEquiv g).val, rfl⟩
  let b : K ⟶ slice (j ≫ t) := slice.homEquiv.symm ⟨(homEquiv f).val, hf⟩
  obtain ⟨l, h₁, h₂⟩ := h j t a b (slice.hom_ext (by
      rw [slice.homEquiv_comp_map_coe, slice.homEquiv_comp_coe]; simp [a, b, w])) (by
      rw [slice.comp_π, Equiv.apply_symm_apply, (homEquiv f).property])
  have h₁' := congr((slice.homEquiv $h₁).val)
  have h₂' := congr((slice.homEquiv $h₂).val)
  rw [slice.homEquiv_comp_coe, Equiv.apply_symm_apply] at h₁'
  rw [slice.homEquiv_comp_map_coe, Equiv.apply_symm_apply, Category.comp_id] at h₂'
  have hl : join.inl _ _ ≫ (slice.homEquiv l).val = p := by
    rw [← (homEquiv f).property, ← h₂', join.inl_map_assoc, Category.id_comp]
  exact ⟨⟨⟨homEquiv.symm ⟨_, hl⟩, hom_ext (by rw [homEquiv_comp_coe]; simp [h₂']),
    hom_ext (by rw [homEquiv_comp_map_coe]; simp [h₁'])⟩⟩⟩

section Product

variable {A B Y : SSet.{u}} {i : A ⟶ B}

/-- Reduction of `A ⊗ Y ⟶ B ⊗ Y` to the cells of `Y`. -/
private lemma isTrivial_whiskerRight_of_cells (G : B ⊗ Y ⟶ C)
    (hG : ∀ y : Y _⦋0⦌, IsTrivial i (lift (𝟙 B) (const y) ≫ G))
    (h : ∀ d, (Y.nonDegenerate d).Nonempty → ∀ G' : B ⊗ Δ[d] ⟶ C,
      (∀ y, IsTrivial i (lift (𝟙 B) (const y) ≫ G')) → IsTrivial (boundaryProd i d).ι G') :
    IsTrivial (i ▷ Y) G := by
  refine .of_exists_lift fun S T j _ t a b w hb ↦ ?_
  refine exists_lift_whiskerRight_of_forall_stdSimplex (boundaryProd i) _ a b w fun d hd y e he ↦ ?_
  refine (h d hd (B ◁ y ≫ G) fun v ↦ ?_).exists_lift j e (B ◁ y ≫ b) he
    (by rw [Category.assoc, hb])
  rw [lift_whiskerLeft_assoc, const_comp]
  exact hG _

variable [Mono i] [C.Quasicategory]

private lemma isTrivial_boundaryProd (d : ℕ) (G : B ⊗ Δ[d] ⟶ C)
    (hG : ∀ y, IsTrivial i (lift (𝟙 B) (const y) ≫ G)) : IsTrivial (boundaryProd i d).ι G := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  let P := boundaryProd i d
  -- The two components of the pushout-product.
  have hl : P.inl ≫ P.ι = B ◁ (∂Δ[d] : SSet.Subcomplex _).ι := by
    rw [P.inl_ι, curriedTensor_obj_map]
  have hr : P.inr ≫ P.ι = i ▷ Δ[d] := by rw [P.inr_ι, curriedTensor_map_app]
  -- On the boundary, all cells have smaller dimension.
  have h₁ : IsTrivial (i ▷ (∂Δ[d] : SSet.{u})) (B ◁ (∂Δ[d] : SSet.Subcomplex _).ι ≫ G) := by
    refine isTrivial_whiskerRight_of_cells _ (fun y ↦ ?_) fun m ⟨x, hx⟩ G' hG' ↦ ih m ?_ G' hG'
    · rw [lift_whiskerLeft_assoc, const_comp]
      exact hG _
    · exact SSet.dim_lt_of_nonDegenerate _ ⟨x, hx⟩ d
  -- Restriction to the last vertex is a trivial fibration.
  let v : (Δ[d] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm (Fin.last d)
  have hv := rightAnodyneExtensions_const_last.{u} d
  have : Mono (i ▷ Δ[d]) := (tensorRight _).map_mono i
  have h₂ : IsTrivial (i ▷ Δ[d]) G := by
    refine .of_comp_right (j := lift (𝟙 A) (const v))
      (.of_rightAnodyne (hv.lift_const A) _) ?_
    have : lift (𝟙 A) (const v) ≫ i ▷ Δ[d] = i ≫ lift (𝟙 B) (const v) := by
      ext : 1 <;> simp
    rw [this]
    exact (IsTrivial.of_rightAnodyne (hv.lift_const B) _).comp (hG v)
  have h₃ : IsTrivial P.inr (P.ι ≫ G) := by
    refine .of_rlp (q := i ▷ Δ[d] ≫ G) (by rw [Category.comp_id, reassoc_of% hr]) ?_
    exact (monomorphisms SSet.{u}).rlp.of_isPullback
      (isPullback_map_of_isPushout P.isPushout (p := P.ι ≫ G)
        (pA := i ▷ _ ≫ B ◁ (∂Δ[d] : SSet.Subcomplex _).ι ≫ G)
        (pB := B ◁ (∂Δ[d] : SSet.Subcomplex _).ι ≫ G) (pD := i ▷ Δ[d] ≫ G)
        (by rw [Category.comp_id, reassoc_of% hl])
        (by rw [Category.comp_id, reassoc_of% hr])
        (by rw [Category.comp_id, curriedTensor_map_app])
        (by rw [Category.comp_id, curriedTensor_obj_map, whisker_exchange_assoc])) (h₁ _ _)
  exact .of_comp_right h₃ (by rwa [hr])

private lemma isTrivial_whiskerRight (G : B ⊗ Y ⟶ C)
    (hG : ∀ y : Y _⦋0⦌, IsTrivial i (lift (𝟙 B) (const y) ≫ G)) : IsTrivial (i ▷ Y) G :=
  isTrivial_whiskerRight_of_cells G hG fun d _ ↦ isTrivial_boundaryProd d

private lemma isTrivial_whiskerLeft (G : Y ⊗ B ⟶ C)
    (hG : ∀ y : Y _⦋0⦌, IsTrivial i (lift (const y) (𝟙 B) ≫ G)) : IsTrivial (Y ◁ i) G := by
  have h : (β_ A Y).inv ≫ i ▷ Y ≫ (β_ B Y).hom = Y ◁ i := by simp
  rw [← h, ← Category.assoc]
  refine (IsTrivial.of_isIso _ _).comp ((isTrivial_whiskerRight _ fun y ↦ ?_).comp (.of_isIso _ _))
  have : lift (𝟙 B) (const y) ≫ (β_ B Y).hom = lift (const y) (𝟙 B) := by ext : 1 <;> simp
  rw [reassoc_of% this]
  exact hG y

end Product

variable [C.Quasicategory]

omit [C.Quasicategory] in
private lemma isColimit_iff_isTrivial (F : join K Δ[0] ⟶ C) :
    IsColimit (join.inl _ _ ≫ F) (objEquiv.symm ⟨F, rfl⟩) ↔ IsTrivial (join.inl _ _) F := by
  rw [isColimit_iff_rlp_map_inl]
  have h : (objEquiv (objEquiv.symm (⟨F, rfl⟩ :
    {τ : join K Δ[0] ⟶ C // join.inl _ _ ≫ τ = join.inl _ _ ≫ F}))).val = F := by simp
  rw [rlp_map_iff_of_eq (q' := join.inl K Δ[0] ≫ F) _ _ h _ (by simp)]
  exact ⟨.of_rlp _, fun h ↦ h _ _⟩

/-- **Interchange**, for a map `G` of two variables. If all `G(s, -)` and, for the vertices `k` of
`K`, all `G(-, k)` are colimit cocones, then so is the value of `G` at the cone point of `K ⋆ Δ[0]`,
that is at a vertex `v` with right anodyne inclusion. -/
private lemma isTrivial_lift_const_comp {v : (join K Δ[0]) _⦋0⦌}
    (hv : rightAnodyneExtensions (const v : Δ[0] ⟶ _)) (G : join L Δ[0] ⊗ join K Δ[0] ⟶ C)
    (hK : ∀ s, IsTrivial (join.inl K Δ[0]) (lift (const s) (𝟙 _) ≫ G))
    (hL : ∀ k, IsTrivial (join.inl L Δ[0])
      (lift (𝟙 _) (const k) ≫ join L Δ[0] ◁ join.inl K Δ[0] ≫ G)) :
    IsTrivial (join.inl L Δ[0]) (lift (𝟙 _) (const v) ≫ G) := by
  have h₁ : IsTrivial (join L Δ[0] ◁ join.inl K Δ[0]) G := isTrivial_whiskerLeft _ hK
  have h₂ : IsTrivial (L ◁ join.inl K Δ[0]) (join.inl L Δ[0] ▷ _ ≫ G) := by
    refine isTrivial_whiskerLeft _ fun l ↦ ?_
    rw [lift_whiskerRight_assoc, const_comp]
    exact hK _
  have h₃ : IsTrivial (join.inl L Δ[0] ▷ K) (join L Δ[0] ◁ join.inl K Δ[0] ≫ G) :=
    isTrivial_whiskerRight _ hL
  have h₄ : IsTrivial (join.inl L Δ[0] ▷ join K Δ[0]) G := by
    have : Mono (join.inl L Δ[0] ▷ join K Δ[0]) := (tensorRight _).map_mono _
    refine h₂.of_comp_right ?_
    rw [whisker_exchange]
    exact h₁.comp h₃
  refine IsTrivial.of_comp_left (.of_rightAnodyne (hv.lift_const _) G) ?_
  have : join.inl L Δ[0] ≫ lift (𝟙 _) (const v) = lift (𝟙 _) (const v) ≫ join.inl L Δ[0] ▷ _ := by
    ext : 1 <;> simp
  rw [this]
  exact h₄.comp (.of_rightAnodyne (hv.lift_const _) _)

/-- **Colimits commute with colimits** (HTT Lemma 5.5.2.3). Let `C` be a quasicategory and `c` a
cocone under a diagram `p : K ⟶ Fun(L ⋆ Δ[0], C)` whose value at every vertex of `L ⋆ Δ[0]` is a
colimit cocone. If the cocone `p k : L ⋆ Δ[0] ⟶ C` is a colimit cocone for every vertex `k` of `K`,
then the cone point of `c` is a colimit cocone. -/
theorem isColimit_of_forall_isColimit {p : K ⟶ (ihom (join L Δ[0])).obj C} (c : (coslice p) _⦋0⦌)
    (hc : ∀ s, IsColimit (p ≫ evalAt s C)
      ((map (𝟙 K) (evalAt s C) (Category.id_comp _)).app _ c))
    (hp : ∀ k : K _⦋0⦌, IsColimit (join.inl _ _ ≫ ihomObj₀Equiv _ C (p.app _ k))
      (objEquiv.symm ⟨_, rfl⟩)) :
    IsColimit (join.inl _ _ ≫ ihomObj₀Equiv _ C ((π p).app _ c)) (objEquiv.symm ⟨_, rfl⟩) := by
  let F := (objEquiv c).val
  let G : join L Δ[0] ⊗ join K Δ[0] ⟶ C := uncurry F
  let v : (join K Δ[0]) _⦋0⦌ := yonedaEquiv (join.inr K Δ[0])
  have hv : rightAnodyneExtensions (const v : Δ[0] ⟶ _) := by
    rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    exact join.rightAnodyneExtensions_inr K
  have hcv : (π p).app _ c = F.app _ v := by rw [π_app, yonedaEquiv_comp]
  rw [isColimit_iff_isTrivial, hcv, ihomObj₀Equiv_app]
  -- For each value of the first variable, the cocone in the second variable is a colimit.
  have hK (s) : IsTrivial (join.inl K Δ[0]) (lift (const s) (𝟙 _) ≫ G) := by
    rw [← isColimit_iff_isTrivial]
    refine (isColimit_iff_of_val_eq ?_).1 (hc s)
    rw [objEquiv_map_app_coe, join.map_id, Category.id_comp, Equiv.apply_symm_apply,
      ← curry_evalAt, curry_uncurry]
  refine isTrivial_lift_const_comp hv G hK fun k ↦ ?_
  rw [lift_whiskerLeft_assoc, const_comp, ← ihomObj₀Equiv_app, ← ConcreteCategory.comp_apply,
    ← NatTrans.comp_app, (objEquiv c).property, ← isColimit_iff_isTrivial]
  exact hp k

end coslice

/-- Let `c` be a pointwise colimit cocone of a diagram of functors into a quasicategory.
If every vertex functor sends the cocone `e` to a colimit cocone, then so does the cone point
of `c`. -/
theorem coslice.isColimit_map_of_forall_isColimit {C D K L : SSet.{u}} [D.Quasicategory]
    {p : K ⟶ (ihom C).obj D} (c : (coslice p) _⦋0⦌)
    (hc : ∀ x, coslice.IsColimit (p ≫ evalAt x D)
      ((coslice.map (𝟙 K) (evalAt x D) (Category.id_comp _)).app _ c))
    {q : L ⟶ C} (e : (coslice q) _⦋0⦌)
    (hp : ∀ k : K _⦋0⦌, coslice.IsColimit (q ≫ ihomObj₀Equiv C D (p.app _ k))
      ((coslice.map (𝟙 L) (ihomObj₀Equiv C D (p.app _ k)) (Category.id_comp _)).app _ e)) :
    coslice.IsColimit (q ≫ ihomObj₀Equiv C D ((coslice.π p).app _ c))
      ((coslice.map (𝟙 L) (ihomObj₀Equiv C D ((coslice.π p).app _ c))
        (Category.id_comp _)).app _ e) := by
  let E := (coslice.objEquiv e).val
  have hpre (x) : ihomObj₀Equiv _ D (((pre E).app D).app _ x) = E ≫ ihomObj₀Equiv _ D x := by
    rw [← Equiv.eq_symm_apply, ← pre_app_app_ihomObj₀Equiv_symm, Equiv.symm_apply_apply]
  -- Restrict the family of functors to the cocone `e`.
  have h' := coslice.isColimit_of_forall_isColimit (p := p ≫ (pre E).app D)
    ((coslice.map (𝟙 K) ((pre E).app D) (Category.id_comp _)).app _ c) (fun s ↦ by
      refine (coslice.isColimit_iff_of_val_eq ?_).1 (hc (E.app _ s))
      rw [coslice.objEquiv_map_app_coe, coslice.objEquiv_map_app_coe,
        coslice.objEquiv_map_app_coe]
      simp only [join.map_id, Category.id_comp, Category.assoc, pre_app_comp_evalAt])
    (fun k ↦ by
      refine (coslice.isColimit_iff_of_val_eq ?_).1 (hp k)
      rw [Equiv.apply_symm_apply, coslice.objEquiv_map_app_coe]
      simp only [join.map_id, Category.id_comp, NatTrans.comp_app_apply, hpre, E])
  have hπ := congrArg (fun f ↦ f.app _ c)
    (coslice.map_π (𝟙 K) ((pre E).app D) (Category.id_comp (p ≫ (pre E).app D)))
  simp only [NatTrans.comp_app_apply] at hπ
  refine (coslice.isColimit_iff_of_val_eq ?_).1 h'
  rw [Equiv.apply_symm_apply, coslice.objEquiv_map_app_coe]
  simp only [join.map_id, Category.id_comp, hπ, hpre, E]

section Size

variable {C D K : SSet.{max w u}} [D.Quasicategory]

/-- **Colimit-preserving functors are closed under objectwise colimits.** Let `D` be a quasicategory
and `c` a cocone under a diagram `p : K ⟶ Fun(C, D)` whose value at every vertex of `C` is a colimit
cocone. If the functor `p k` preserves colimits of size `w` for every vertex `k` of `K`, then so
does the cone point of `c`. -/
theorem preservesColimitsOfSize_of_forall_isColimit {p : K ⟶ (ihom C).obj D}
    (c : (coslice p) _⦋0⦌)
    (hc : ∀ x, coslice.IsColimit (p ≫ evalAt x D)
      ((coslice.map (𝟙 K) (evalAt x D) (Category.id_comp _)).app _ c))
    (hp : ∀ k : K _⦋0⦌, PreservesColimitsOfSize.{w} (ihomObj₀Equiv C D (p.app _ k))) :
    PreservesColimitsOfSize.{w} (ihomObj₀Equiv C D ((coslice.π p).app _ c)) where
  isColimit_map L q r h e he := by
    have hr : q ≫ ihomObj₀Equiv C D ((coslice.π p).app _ c) = r := by
      simpa only [Category.id_comp] using h
    subst hr
    exact coslice.isColimit_map_of_forall_isColimit c hc e fun k ↦
      (hp k).isColimit_map (Category.id_comp _) he

end Size

end SSet
