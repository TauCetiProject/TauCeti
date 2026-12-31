/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Etale
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Flat
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.FinitePresentation
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Points.Surjective
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Smooth
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Unramified
public import TauCeti.CategoryTheory.Sites.GroupoidObject
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Pullback
import TauCeti.AlgebraicGeometry.Morphisms.Etale.FlatDescent
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Slice
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Mono
import TauCeti.CategoryTheory.Sites.GroupoidObject.Translate

/-!
# Étale slices of a groupoid in algebraic spaces

Let `G` be a groupoid object in presheaves on schemes whose presheaf of objects is a scheme `U`, for
instance the groupoid `U ×_𝒳 U` of an atlas `U ⟶ 𝒳` of a stack, and let `i : W ⟶ U` be a morphism of
schemes. The presheaf `W ×_U G.R` of arrows starting at `W` maps to `U` by their end points. This
file shows that this map is étale if it is étale on a part of `W ×_U G.R` that covers `W`
(`TauCeti.AlgebraicGeometry.Spaces.isEtaleSpace_snd_comp_t`): composition with arrows of `G` moves
the given part over all of `W ×_U G.R`.

If `G` is smooth and `G.R ⟶ U × U` is unramified, such a `W` exists: étale slices of the source of
`G` provide it. This is how a smooth atlas of a stack with unramified diagonal is replaced by an
étale one.

## Main results

* `TauCeti.AlgebraicGeometry.Spaces.isEtaleSpace_snd_comp_t`: `W ×_U G.R ⟶ U` is étale if it is so
  on a part that covers `W`.
* `TauCeti.AlgebraicGeometry.Spaces.exists_isEtaleSpace_snd_comp_t`: étale slices of a smooth
  groupoid.

## References

* [Stacks Project, Theorem 101.21.6](https://stacks.math.columbia.edu/tag/06N3): the criterion for
  Deligne-Mumford stacks, for which these slices are used.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.Spaces

open TauCeti.CategoryTheory

/-- Let `e : X ⟶ h_U` be a monomorphism of presheaves on schemes, and let `f : h_A ⟶ X` and
`g : h_B ⟶ X` correspond to morphisms of schemes `a : A ⟶ U` and `b : B ⟶ U`. The fibre product
`A ×_U B` represents the fibre product of `f` and `g`. -/
private theorem isPullback_yoneda_of_comp_mono {X : SchemePresheaf.{u}} {A B U : Scheme.{u}}
    (e : X ⟶ yoneda.obj U) [Mono e] (a : A ⟶ U) (b : B ⟶ U) {f : yoneda.obj A ⟶ X}
    {g : yoneda.obj B ⟶ X} (ha : f ≫ e = yoneda.map a) (hb : g ≫ e = yoneda.map b) :
    IsPullback (yoneda.map (pullback.fst a b)) (yoneda.map (pullback.snd a b)) f g := by
  have h := (IsPullback.of_hasPullback a b).map yoneda
  rw [← ha, ← hb] at h
  exact .of_comp_mono e h

section Translate

variable {G : GroupoidObject.{u} Scheme.{u}} {U W L Y R M N : Scheme.{u}}
  {i : yoneda.obj W ⟶ G.X} {p : L ⟶ W} {w : Y ⟶ W} {α : yoneda.obj L ⟶ G.R}
  {y : yoneda.obj Y ⟶ pullback i G.s} {r : yoneda.obj R ⟶ G.R} {mL : M ⟶ L} {mY : M ⟶ Y}
  {nM : N ⟶ M} {nR : N ⟶ R}

/-- Let `N` parametrize points `l` of `L` and `γ` of `Y` over the same point of `W`, and a lift of
the arrow `α(l)⁻¹ γ` to `R`. If the end point `h : L ⟶ U` of `α` is étale and `y : Y ⟶ W ×_U G.R` is
an étale atlas, then `N ⟶ R` is étale. -/
private theorem etale_of_isPullback_comp (e : G.X ⟶ yoneda.obj U) [Mono e]
    (hα : α ≫ G.s = yoneda.map p ≫ i) (hy : EtaleAtlas y)
    (hw : y ≫ pullback.fst i G.s = yoneda.map w)
    (hyR : (y ≫ pullback.snd i G.s) ≫ G.s = yoneda.map w ≫ i)
    (hM : IsPullback (yoneda.map mL) (yoneda.map mY) (yoneda.map p) (yoneda.map w))
    (hN : IsPullback (yoneda.map nR) (yoneda.map nM) r
      (G.comp (yoneda.map mL ≫ α ≫ G.i) (yoneda.map mY ≫ y ≫ pullback.snd i G.s)
        (by simp [hα, hyR, hM.w_assoc])))
    (h : L ⟶ U) [Etale h] (hh : α ≫ G.t ≫ e = yoneda.map h) (s : R ⟶ U)
    (hs : r ≫ G.s ≫ e = yoneda.map s) : Etale nR := by
  have hNs : yoneda.map nR ≫ r ≫ G.s = yoneda.map nM ≫ yoneda.map mL ≫ α ≫ G.t := by
    simpa using hN.w =≫ G.s
  have hQ := isPullback_yoneda_of_comp_mono e h s (f := α ≫ G.t) (g := r ≫ G.s)
    (by simp [hh]) (by simp [hs])
  let q : N ⟶ pullback h s := pullback.lift (nM ≫ mL) nR <|
    yoneda.map_injective <| by simp [← hh, ← hs, reassoc_of% hNs]
  have sq := GroupoidObject.isPullback_comp hα hyR hM hN (.of_hasPullback i G.s) hw rfl hQ
    (n := yoneda.map q)
    (by rw [← Functor.map_comp, pullback.lift_fst, Functor.map_comp])
    (by rw [← Functor.map_comp, pullback.lift_snd])
    (c := pullback.lift (yoneda.map (pullback.fst h s) ≫ yoneda.map p)
      (G.comp (yoneda.map (pullback.fst h s) ≫ α) (yoneda.map (pullback.snd h s) ≫ r)
        (by simpa using hQ.w)) (by simp [hα]))
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have hq : Etale q := hy.etale.property _ _ _ (by simpa only [← Functor.map_comp] using sq)
  rw [show nR = q ≫ pullback.snd h s from (pullback.lift_snd _ _ _).symm]
  infer_instance

/-- In the situation of `etale_of_isPullback_comp`, if instead `(p, α) : L ⟶ W ×_U G.R` is étale,
then `N ⟶ Y ×_U R` is étale, where the fibre product is formed with the end points of the arrows. -/
private theorem etale_of_isPullback_comp_inv (e : G.X ⟶ yoneda.obj U) [Mono e]
    (hα : α ≫ G.s = yoneda.map p ≫ i)
    (hj : IsEtaleSpace (pullback.lift (yoneda.map p) α hα.symm))
    (hyR : (y ≫ pullback.snd i G.s) ≫ G.s = yoneda.map w ≫ i)
    (hM : IsPullback (yoneda.map mL) (yoneda.map mY) (yoneda.map p) (yoneda.map w))
    (hN : IsPullback (yoneda.map nR) (yoneda.map nM) r
      (G.comp (yoneda.map mL ≫ α ≫ G.i) (yoneda.map mY ≫ y ≫ pullback.snd i G.s)
        (by simp [hα, hyR, hM.w_assoc])))
    {θ : Y ⟶ U} (hθ : y ≫ pullback.snd i G.s ≫ G.t ≫ e = yoneda.map θ) {t : R ⟶ U}
    (ht : r ≫ G.t ≫ e = yoneda.map t) {g : N ⟶ pullback θ t}
    (hg₁ : g ≫ pullback.fst θ t = nM ≫ mY) (hg₂ : g ≫ pullback.snd θ t = nR) : Etale g := by
  have hQ := isPullback_yoneda_of_comp_mono e θ t (f := (y ≫ pullback.snd i G.s) ≫ G.t)
    (g := r ≫ G.t) (by simp [hθ]) (by simp [ht])
  have sq := GroupoidObject.isPullback_comp_inv hα hyR hM hN (.of_hasPullback i G.s)
    (pullback.lift_fst _ _ hα.symm) (pullback.lift_snd _ _ _) hQ (n := yoneda.map g)
    (by rw [← Functor.map_comp, hg₁, Functor.map_comp]) (by rw [← Functor.map_comp, hg₂])
    (c := pullback.lift (yoneda.map (pullback.fst θ t) ≫ yoneda.map w)
      (G.comp (yoneda.map (pullback.fst θ t) ≫ y ≫ pullback.snd i G.s)
        (yoneda.map (pullback.snd θ t) ≫ r ≫ G.i) (by simpa using hQ.w)) (by simp [hyR]))
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  exact IsEtaleSpace.yoneda_map_iff.1 (hj.of_isPullback sq ⟨_, 𝟙 _, .of_isIso _⟩)

end Translate

/-- Let `G` be a groupoid object in presheaves on schemes whose presheaf of objects is a subpresheaf
of a scheme `U`, with target flat over `U`, and let `i : W ⟶ U`. Let `L` be a scheme with a
surjective morphism `p : L ⟶ W` and a family `α` of arrows of `G`, starting at the points `i (p l)`
and ending at the points `h l`, such that `h : L ⟶ U` is étale and `(p, α) : L ⟶ W ×_U G.R` is
étale. If `W ×_U G.R ⟶ U`, sending an arrow to its target, is locally of finite presentation, it is
étale. -/
theorem isEtaleSpace_snd_comp_t {G : GroupoidObject.{u} Scheme.{u}} {U W L : Scheme.{u}}
    (e : G.X ⟶ yoneda.obj U) [Mono e] (ht : FlatSpace (G.t ≫ e)) {i : yoneda.obj W ⟶ G.X}
    (hfp : LocallyOfFinitePresentationSpace (pullback.snd i G.s ≫ G.t ≫ e))
    (p : L ⟶ W) [Surjective p] (α : yoneda.obj L ⟶ G.R) (hα : α ≫ G.s = yoneda.map p ≫ i)
    (hj : IsEtaleSpace (pullback.lift (yoneda.map p) α hα.symm))
    (h : L ⟶ U) [Etale h] (hh : α ≫ G.t ≫ e = yoneda.map h) :
    IsEtaleSpace (pullback.snd i G.s ≫ G.t ≫ e) := by
  obtain ⟨Y, y, hy⟩ := (locallyOfFinitePresentationSpace_def ▸ hfp).exists_etaleAtlas
  obtain ⟨R, r, hr⟩ := (flatSpace_def ▸ ht).exists_etaleAtlas
  have hid : MorphismProperty.presheaf @Etale (𝟙 (yoneda.obj U)) := (EtaleAtlas.of_isIso _).etale
  obtain ⟨θ, hθ⟩ := yoneda.map_surjective (y ≫ pullback.snd i G.s ≫ G.t ≫ e)
  obtain ⟨w, hw⟩ := yoneda.map_surjective (y ≫ pullback.fst i G.s)
  obtain ⟨s₁, hs₁⟩ := yoneda.map_surjective (r ≫ G.s ≫ e)
  obtain ⟨t₁, ht₁⟩ := yoneda.map_surjective (r ≫ G.t ≫ e)
  have : LocallyOfFinitePresentation θ :=
    (LocallyOfFinitePresentationSpace.iff_of_etaleAtlas hy hid (by simp [hθ])).1 hfp
  have : Flat t₁ := (FlatSpace.iff_of_etaleAtlas hr hid (by simp [ht₁])).1 ht
  -- `N` parametrizes points `l` of `L` and `γ` of `Y` over the same point of `W`, and a lift of the
  -- arrow `α(l)⁻¹ γ` to `R`.
  have hM := (IsPullback.of_hasPullback p w).map yoneda
  have hyR : (y ≫ pullback.snd i G.s) ≫ G.s = yoneda.map w ≫ i := by
    rw [hw, Category.assoc, Category.assoc, pullback.condition]
  let δ : yoneda.obj (pullback p w) ⟶ G.R :=
    G.comp (yoneda.map (pullback.fst p w) ≫ α ≫ G.i)
      (yoneda.map (pullback.snd p w) ≫ y ≫ pullback.snd i G.s) (by simp [hα, hyR, hM.w_assoc])
  let nM := hr.relativelyRepresentable.snd δ
  let nR := hr.relativelyRepresentable.fst' δ
  have hN : IsPullback (yoneda.map nR) (yoneda.map nM) r δ :=
    hr.relativelyRepresentable.isPullback' δ
  have : Etale nM := hr.etale_snd δ
  have : Surjective nM := hr.surjective_snd δ
  have hNt : yoneda.map nR ≫ r ≫ G.t =
      yoneda.map nM ≫ yoneda.map (pullback.snd p w) ≫ y ≫ pullback.snd i G.s ≫ G.t := by
    simpa [δ] using hN.w =≫ G.t
  let g : _ ⟶ pullback θ t₁ := pullback.lift (nM ≫ pullback.snd p w) nR <|
    yoneda.map_injective <| by simp [hθ, ht₁, reassoc_of% hNt]
  have : Etale g := etale_of_isPullback_comp_inv e hα hj hyR hM hN hθ.symm ht₁.symm
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have : Etale (g ≫ pullback.snd θ t₁) := by
    rw [pullback.lift_snd]
    exact etale_of_isPullback_comp e hα hy hw.symm hyR hM hN h hh s₁ hs₁.symm
  have : Surjective (g ≫ pullback.fst θ t₁) := by
    rw [pullback.lift_fst]
    infer_instance
  exact (IsEtaleSpace.iff_of_etaleAtlas hy hid (by simp [hθ])).2 (.of_comp_pullback_snd θ t₁ g)

/-- Let `w : h_R ⟶ G` be an étale atlas, `f : G ⟶ X` and `i : h_W ⟶ X`, such that `X` is a scheme
`U` and `w ≫ f` corresponds to `s : R ⟶ U` and `i` to `i' : W ⟶ U`. The morphism from the scheme
`R ×_U W` to `h_W ×_X G` is étale. -/
private theorem isEtaleSpace_pullback_lift {G X : SchemePresheaf.{u}} {R U W : Scheme.{u}}
    (e : X ⟶ yoneda.obj U) [Mono e] {w : yoneda.obj R ⟶ G} (hw : EtaleAtlas w) {f : G ⟶ X}
    {i : yoneda.obj W ⟶ X}
    (hW : ∃ (Y : Scheme.{u}) (y : yoneda.obj Y ⟶ pullback i f), EtaleAtlas y)
    (s : R ⟶ U) (i' : W ⟶ U)
    (hs : (w ≫ f) ≫ e = yoneda.map s) (hi : i ≫ e = yoneda.map i')
    (h : yoneda.map (pullback.snd s i') ≫ i = (yoneda.map (pullback.fst s i') ≫ w) ≫ f) :
    IsEtaleSpace (pullback.lift (yoneda.map (pullback.snd s i'))
      (yoneda.map (pullback.fst s i') ≫ w) h) := by
  have sq := isPullback_yoneda_of_comp_mono e s i' hs hi
  rw [← pullback.lift_fst _ _ h] at sq
  exact (IsEtaleSpace.of_etale hw.etale).of_isPullback
    (.of_bot sq (pullback.lift_snd _ _ _).symm (IsPullback.of_hasPullback i f).flip) hW

section Atlas

variable {G : GroupoidObject.{u} Scheme.{u}} {R U : Scheme.{u}} (e : G.X ≅ yoneda.obj U)
  {w : yoneda.obj R ⟶ G.R}

/-- The source and the target of a smooth groupoid with unramified `(s, t)`, on an étale atlas of
the space of arrows. -/
private theorem exists_smooth_formallyUnramified (hw : EtaleAtlas w)
    (hs : SmoothSpace (G.s ≫ e.hom)) (ht : SmoothSpace (G.t ≫ e.hom))
    {β : G.R ⟶ yoneda.obj (U ⨯ U)} (h₁ : β ≫ yoneda.map prod.fst = G.s ≫ e.hom)
    (h₂ : β ≫ yoneda.map prod.snd = G.t ≫ e.hom) (hβ : UnramifiedSpace β) :
    ∃ s t : R ⟶ U, (w ≫ G.s) ≫ e.hom = yoneda.map s ∧ (w ≫ G.t) ≫ e.hom = yoneda.map t ∧
      Smooth s ∧ Smooth t ∧ FormallyUnramified (prod.lift t s) := by
  have hid (V : Scheme.{u}) : MorphismProperty.presheaf @Etale (𝟙 (yoneda.obj V)) :=
    (EtaleAtlas.of_isIso _).etale
  obtain ⟨r, hr⟩ := yoneda.map_surjective (w ≫ β)
  have hs' : (w ≫ G.s) ≫ e.hom = yoneda.map (r ≫ prod.fst) := by simp [hr, h₁]
  have ht' : (w ≫ G.t) ≫ e.hom = yoneda.map (r ≫ prod.snd) := by simp [hr, h₂]
  have : Unramified r := (UnramifiedSpace.iff_of_etaleAtlas hw (hid _) (by simp [hr])).1 hβ
  have h : prod.lift (r ≫ prod.snd) (r ≫ prod.fst) = r ≫ (prod.braiding U U).hom := by
    ext <;> simp
  refine ⟨_, _, hs', ht', (SmoothSpace.iff_of_etaleAtlas hw (hid U) (by simpa using hs')).1 hs,
    (SmoothSpace.iff_of_etaleAtlas hw (hid U) (by simpa using ht')).1 ht, ?_⟩
  rw [h]
  infer_instance

/-- The target of a groupoid is surjective, since it has a section. -/
private theorem surjective_of_comp_t_eq (hw : EtaleAtlas w) {t : R ⟶ U}
    (ht : (w ≫ G.t) ≫ e.hom = yoneda.map t) : Surjective t := by
  have hGt : SurjectiveOnPoints G.t :=
    MorphismProperty.of_precomp SurjectiveOnPoints (W' := ⊤) G.e G.t trivial
      (G.e_comp_t ▸ SurjectiveOnPoints.id_mem _)
  exact SurjectiveOnPoints.yoneda_map_iff.1 (ht ▸
    (SurjectiveOnPoints.cancel_right_of_respectsIso _ _).2
      (SurjectiveOnPoints.comp_mem _ _ hw.surjectiveOnPoints hGt))

end Atlas

/-- **Étale slices of a smooth groupoid.** Let `G` be a groupoid object in presheaves on schemes
whose presheaf of objects is a scheme `U`. Assume that the source `s : G.R ⟶ U` is smooth, so that
the target `t : G.R ⟶ U` is smooth as well, and that `(s, t) : G.R ⟶ U × U` is unramified.
There is a scheme `W` over `U` such that the space `W ×_U G.R` of arrows starting at `W` is étale
and surjective over `U`, by the target. -/
theorem exists_isEtaleSpace_snd_comp_t {G : GroupoidObject.{u} Scheme.{u}} {U : Scheme.{u}}
    (e : G.X ≅ yoneda.obj U) (hs : SmoothSpace G.s) {β : G.R ⟶ yoneda.obj (U ⨯ U)}
    (h₁ : β ≫ yoneda.map prod.fst = G.s ≫ e.hom) (h₂ : β ≫ yoneda.map prod.snd = G.t ≫ e.hom)
    (hβ : UnramifiedSpace β) :
    ∃ (W : Scheme.{u}) (i : yoneda.obj W ⟶ G.X), IsEtaleSpace (pullback.snd i G.s ≫ G.t ≫ e.hom) ∧
      SurjectiveOnPoints (pullback.snd i G.s ≫ G.t ≫ e.hom) := by
  replace hs : SmoothSpace (G.s ≫ e.hom) := (SmoothSpace.cancel_right_of_respectsIso _ _).2 hs
  have ht : SmoothSpace (G.t ≫ e.hom) := by
    rw [← G.i_comp_s, Category.assoc]
    exact (SmoothSpace.cancel_left_of_respectsIso _ _).2 hs
  obtain ⟨R, w, hw⟩ := (smoothSpace_def ▸ hs).exists_etaleAtlas
  obtain ⟨s, t, hs', ht', _, _, _⟩ := exists_smooth_formallyUnramified e hw hs ht h₁ h₂ hβ
  obtain ⟨W, i₀, L, j, _, _, _, _, hj⟩ := exists_etale_slice_surjective t s
  let i : yoneda.obj W ⟶ G.X := yoneda.map i₀ ≫ e.inv
  have hi : i ≫ e.hom = yoneda.map i₀ := by simp [i]
  have hX : IsAlgebraicSpace G.X := (IsAlgebraicSpace.yoneda_obj U).of_iso e.symm
  have hW := hX.representableDiagonal.exists_etaleAtlas_pullback
    (IsAlgebraicSpace.yoneda_obj W).exists_etaleAtlas ⟨R, w, hw⟩ i G.s
  have h : yoneda.map (pullback.snd s i₀) ≫ i = (yoneda.map (pullback.fst s i₀) ≫ w) ≫ G.s := by
    rw [← cancel_mono e.hom, Category.assoc, hi, Category.assoc, Category.assoc,
      ← Category.assoc w, hs', ← Functor.map_comp, ← Functor.map_comp, pullback.condition]
  -- The arrows parametrized by `L`.
  let α : yoneda.obj L ⟶ G.R := yoneda.map (j ≫ pullback.fst s i₀) ≫ w
  have hα : α ≫ G.s = yoneda.map (j ≫ pullback.snd s i₀) ≫ i := by simp [α, h]
  have hh : α ≫ G.t ≫ e.hom = yoneda.map (j ≫ pullback.fst s i₀ ≫ t) := by
    simp [α, ← ht']
  have hj' : IsEtaleSpace (pullback.lift (yoneda.map (j ≫ pullback.snd s i₀)) α hα.symm) := by
    have hlift : pullback.lift (yoneda.map (j ≫ pullback.snd s i₀)) α hα.symm = yoneda.map j ≫
        pullback.lift (yoneda.map (pullback.snd s i₀)) (yoneda.map (pullback.fst s i₀) ≫ w) h := by
      apply pullback.hom_ext <;> simp [α]
    rw [hlift]
    exact (IsEtaleSpace.yoneda_map_iff.2 inferInstance).comp
      (isEtaleSpace_pullback_lift e.hom hw hW s i₀ hs' hi h)
  refine ⟨W, i, isEtaleSpace_snd_comp_t e.hom ht.flatSpace ?_ (j ≫ pullback.snd s i₀) α hα
    hj' _ hh, ?_⟩
  · have : LocallyOfFinitePresentationSpace i :=
      (LocallyOfFinitePresentationSpace.cancel_right_of_respectsIso _ _).2
        (LocallyOfFinitePresentationSpace.yoneda_map_iff.2 inferInstance)
    exact (this.pullback_snd ⟨R, w, hw⟩ _).comp ht.locallyOfFinitePresentationSpace
  · have : Surjective t := surjective_of_comp_t_eq e hw ht'
    have : Surjective (j ≫ pullback.fst s i₀ ≫ t) :=
      ⟨Set.range_eq_univ.1 (hj.trans (Set.range_eq_univ.2 this.surj))⟩
    refine MorphismProperty.of_precomp SurjectiveOnPoints (W' := ⊤)
      (pullback.lift _ α hα.symm) _ trivial ?_
    rw [pullback.lift_snd_assoc, hh]
    exact SurjectiveOnPoints.yoneda_map_iff.2 inferInstance

end TauCeti.AlgebraicGeometry.Spaces
