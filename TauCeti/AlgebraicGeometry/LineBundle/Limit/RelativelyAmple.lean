/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
import TauCeti.AlgebraicGeometry.LineBundle.Limit.Basic
import TauCeti.AlgebraicGeometry.Limits.BaseChange
import TauCeti.AlgebraicGeometry.Limits.Descent
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Cofiltered

/-!
# Relative ampleness at a finite stage of a limit

Let `F : I ⥤ Scheme` be a cofiltered diagram with affine transition morphisms and limit cone `c`,
and let `p : X ⟶ Fᵢ` be a quasi-compact quasi-separated morphism to a quasi-compact stage. For a
line-bundle class `a` on `X` whose pullback to `X ×_{Fᵢ} lim F` is relatively ample over the limit,
the pullback of `a` to `X ×_{Fᵢ} Fⱼ` is relatively ample over `Fⱼ` for some `j ⟶ i`
(`CategoryTheory.Limits.IsLimit.exists_isRelativelyAmple_pullback`). This is the relative form of
the descent of ampleness to a finite stage
(`CategoryTheory.Limits.IsLimit.exists_isAmple_pullback`, Stacks 09MT).

Together with the descent of finitely presented schemes
(`CategoryTheory.Limits.IsLimit.exists_isPullback_of_finitePresentation`, Stacks 01ZM) and of line
bundles (`CategoryTheory.Limits.IsLimit.exists_lineBundleClass_pullback_eq`, Stacks 01ZR), it
spreads out polarised schemes: a scheme locally of finite presentation over the limit with a
relatively ample class is the base change of a finitely presented scheme over a stage with a
relatively ample class pulling back to the given one
(`CategoryTheory.Limits.IsLimit.exists_isPullback_isRelativelyAmple_of_finitePresentation`).

The proof reduces relative ampleness at a finite stage to the absolute statement. Throughout,
relative ampleness of a pulled-back class is read on whichever pullback square is convenient
(`TauCeti.AlgebraicGeometry.LineBundleClass.IsRelativelyAmple.of_isPullback_comp`).

* Over an affine stage `Fᵢ`, the scheme `X` is quasi-compact and quasi-separated, and so is each
  `Fⱼ ×_{Fᵢ} X`, being affine over `X`. Relative ampleness over the affine schemes `lim F` and `Fⱼ`
  is ampleness, and the base change `j ↦ Fⱼ ×_{Fᵢ} X` of the diagram has limit `lim F ×_{Fᵢ} X`
  (`CategoryTheory.Limits.IsLimit.pullbackOver`), so the absolute statement applies.
* For a general quasi-compact stage, cover `Fᵢ` by finitely many affine opens `U`. The preimages
  of `U` in the stages form a diagram of affine schemes with limit the preimage of `U` in the limit
  (Mathlib's `AlgebraicGeometry.opensDiagram` and `AlgebraicGeometry.isLimitOpensCone`), to which
  the affine case applies, and relative ampleness is local on the base
  (`TauCeti.AlgebraicGeometry.LineBundleClass.isRelativelyAmple_iff_of_iSup_eq_top`).

## Main results

* `CategoryTheory.Limits.IsLimit.exists_isRelativelyAmple_pullback`: **relative ampleness
  descends to a finite stage of a limit**.
* `CategoryTheory.Limits.IsLimit.exists_isPullback_isRelativelyAmple_of_finitePresentation`:
  **polarised schemes spread out to a finite stage of a limit**.

## References

* The Stacks Project, Lemma 32.4.15 ([Tag 09MT](https://stacks.math.columbia.edu/tag/09MT)), for
  the absolute statement, and Lemmas 32.10.1 and 32.10.2
  ([Tag 01ZM](https://stacks.math.columbia.edu/tag/01ZM),
  [Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR)) for the descent of finitely presented
  schemes and of invertible modules.
* A. Grothendieck, *EGA IV*, Troisième partie, §8.10, for descent of relatively ample invertible
  sheaves to a finite stage.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace CategoryTheory.Limits.IsLimit

open TauCeti.AlgebraicGeometry

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {F : I ⥤ Scheme.{u}}
  [∀ {i j} (f : i ⟶ j), IsAffineHom (F.map f)] {c : Cone F}

/-- The affine case: over an affine stage `Fᵢ` and for `p : X ⟶ Y` with `s : Fᵢ ⟶ Y`, relative
ampleness over the limit of a class pulled back to a base change of `p` along `c.π.app i ≫ s`
holds over a stage `Fⱼ` for every base change of `p` along `F.map f ≫ s`. The bases of the pullback
squares are given as morphisms `r` and `r'` equal to these composites. -/
private theorem exists_isRelativelyAmple_of_isAffine (hc : IsLimit c) {i : I}
    [IsAffine (F.obj i)] {X Y : Scheme.{u}} (p : X ⟶ Y) [QuasiCompact p] [QuasiSeparated p]
    (s : F.obj i ⟶ Y) {a : LineBundleClass X} {Z : Scheme.{u}} {g : Z ⟶ X} {q : Z ⟶ c.pt}
    {r : c.pt ⟶ Y} (hr : c.π.app i ≫ s = r) (h : IsPullback g q p r)
    (ha : (LineBundleClass.pullback g a).IsRelativelyAmple q) :
    ∃ (j : I) (f : j ⟶ i), ∀ {Z' : Scheme.{u}} {g' : Z' ⟶ X} {q' : Z' ⟶ F.obj j}
      {r' : F.obj j ⟶ Y}, F.map f ≫ s = r' → IsPullback g' q' p r' →
        (LineBundleClass.pullback g' a).IsRelativelyAmple q' := by
  subst hr
  let p₀ := pullback.snd p s
  let a₀ := LineBundleClass.pullback (pullback.fst p s) a
  have : IsAffineHom (c.π.app i) := isAffineHom_π_app _ _ hc i
  have : IsAffine c.pt := isAffine_of_isAffineHom (c.π.app i)
  -- The base change of `F` along `p₀` consists of quasi-compact quasi-separated schemes.
  have : CompactSpace (pullback p s : Scheme.{u}) := QuasiCompact.compactSpace_of_compactSpace p₀
  have : QuasiSeparatedSpace (pullback p s : Scheme.{u}) :=
    quasiSeparatedSpace_of_quasiSeparated p₀
  let G := F.pullbackOver p₀
  have (j : Over i) : CompactSpace (G.obj j) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd (F.map j.hom) p₀)
  have (j : Over i) : QuasiSeparatedSpace (G.obj j) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.snd (F.map j.hom) p₀)
  -- Base changes of `p` along `π ≫ s` and along `F.map f ≫ s`, through `p₀`.
  have sq {T : Scheme.{u}} (t : T ⟶ F.obj i) :
      IsPullback (pullback.snd t p₀ ≫ pullback.fst p s) (pullback.fst t p₀) p (𝟙 T ≫ t ≫ s) := by
    rw [Category.id_comp]
    exact (IsPullback.of_hasPullback t p₀).flip.paste_horiz (IsPullback.of_hasPullback p s)
  let e₀ : Over i := Over.mk (𝟙 i)
  -- Over the affine limit, relative ampleness is ampleness.
  have hlim : (LineBundleClass.pullback ((c.pullbackOver p₀).π.app e₀)
      (LineBundleClass.pullback (pullback.snd (F.map e₀.hom) p₀) a₀)).IsAmple := by
    rw [LineBundleClass.pullback_comp, Cone.pullbackOver_π_app_snd, LineBundleClass.pullback_comp]
    exact (LineBundleClass.IsRelativelyAmple.of_isPullback_comp h
      (sq (T := c.pt) (c.π.app i)) ha).isAmple
  obtain ⟨j, f, hj⟩ := (hc.pullbackOver p₀).exists_isAmple_pullback hlim
  rw [LineBundleClass.pullback_comp, Functor.pullbackOver_map_snd] at hj
  have : IsAffine (F.obj j.left) := isAffine_of_isAffineHom (F.map j.hom)
  have hj' : (LineBundleClass.pullback (pullback.snd (F.map j.hom) p₀ ≫ pullback.fst p s)
      a).IsRelativelyAmple (pullback.fst (F.map j.hom) p₀) := by
    rw [← LineBundleClass.pullback_comp]
    exact hj.isRelativelyAmple _
  refine ⟨j.left, j.hom, fun hr' h' ↦ hj'.of_isPullback_comp (t := 𝟙 _) (sq (F.map j.hom)) ?_⟩
  rwa [Category.id_comp, Category.id_comp, hr']

/-- Over an affine open `U` of the stage `Fᵢ`, relative ampleness over the limit of the pullback of
`a` to `X ×_{Fᵢ} lim F` gives relative ampleness, over the preimage of `U` in some stage `Fⱼ`, of
the pullback of `a` to every base change of `p` along that preimage. -/
private theorem exists_isRelativelyAmple_of_isAffineOpen (hc : IsLimit c) {i : I}
    {X : Scheme.{u}} (p : X ⟶ F.obj i) [QuasiCompact p] [QuasiSeparated p] {a : LineBundleClass X}
    (ha : (LineBundleClass.pullback (pullback.fst p (c.π.app i)) a).IsRelativelyAmple
      (pullback.snd p (c.π.app i)))
    {U : (F.obj i).Opens} (hU : IsAffineOpen U) :
    ∃ (j : I) (f : j ⟶ i), ∀ {Z : Scheme.{u}} {g : Z ⟶ X} {q : Z ⟶ F.map f ⁻¹ᵁ U},
      IsPullback g q p ((F.map f ⁻¹ᵁ U).ι ≫ F.map f) →
        (LineBundleClass.pullback g a).IsRelativelyAmple q := by
  let e₀ : Over i := Over.mk (𝟙 i)
  -- The preimages of `U` form a diagram of affine schemes with limit the preimage in `lim F`.
  have : IsAffine ((opensDiagram F i U).obj e₀) := hU.preimage (F.map e₀.hom)
  let s : (opensDiagram F i U).obj e₀ ⟶ F.obj i := (F.map e₀.hom ⁻¹ᵁ U).ι ≫ F.map e₀.hom
  let W := c.π.app i ⁻¹ᵁ U
  let Q := pullback.snd p (c.π.app i)
  have hW : (opensCone F c i U).π.app e₀ ≫ s = W.ι ≫ c.π.app i :=
    (Scheme.Hom.resLE_comp_ι_assoc _ _ _).trans (congrArg _ (c.w _))
  have hsq : IsPullback ((Q ⁻¹ᵁ W).ι ≫ pullback.fst p (c.π.app i)) (Q ∣_ W) p (W.ι ≫ c.π.app i) :=
    (isPullback_morphismRestrict Q W).flip.paste_horiz (IsPullback.of_hasPullback _ _)
  obtain ⟨j, f, hj⟩ := exists_isRelativelyAmple_of_isAffine (isLimitOpensCone F c hc i U) p s hW
    hsq (by rw [← LineBundleClass.pullback_comp]; exact ha.morphismRestrict W)
  have hf : (opensDiagram F i U).map f ≫ s = (F.map j.hom ⁻¹ᵁ U).ι ≫ F.map j.hom :=
    (Scheme.Hom.resLE_comp_ι_assoc _ _ _).trans (congrArg _ (by rw [← F.map_comp, Over.w f]))
  exact ⟨j.left, j.hom, hj hf⟩

/-- **Relative ampleness descends to a finite stage of a limit.** Let `F` be a cofiltered diagram
of schemes with affine transition morphisms and limit cone `c`, and let `p : X ⟶ Fᵢ` be a
quasi-compact quasi-separated morphism to a quasi-compact stage. If the pullback of a line-bundle
class `a` on `X` to `X ×_{Fᵢ} lim F` is relatively ample over the limit, then its pullback to
`X ×_{Fᵢ} Fⱼ` is relatively ample over `Fⱼ` for some `f : j ⟶ i`. -/
theorem exists_isRelativelyAmple_pullback (hc : IsLimit c) {i : I} [CompactSpace (F.obj i)]
    {X : Scheme.{u}} (p : X ⟶ F.obj i) [QuasiCompact p] [QuasiSeparated p] {a : LineBundleClass X}
    (ha : (LineBundleClass.pullback (pullback.fst p (c.π.app i)) a).IsRelativelyAmple
      (pullback.snd p (c.π.app i))) :
    ∃ (j : I) (f : j ⟶ i),
      (LineBundleClass.pullback (pullback.fst p (F.map f)) a).IsRelativelyAmple
        (pullback.snd p (F.map f)) := by
  -- Finitely many affine opens `U x` cover the quasi-compact stage `Fᵢ`.
  have hnb (x : F.obj i) : ∃ U : (F.obj i).Opens, IsAffineOpen U ∧ x ∈ U := by
    obtain ⟨U, hU, hx, -⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp (F.obj i).isBasis_affineOpens
        (TopologicalSpace.Opens.mem_top x)
    exact ⟨U, hU, hx⟩
  choose U hU hxU using hnb
  obtain ⟨σ, hσ⟩ := CompactSpace.elim_nhds_subcover (fun x ↦ (U x : Set (F.obj i)))
    fun x ↦ (U x).isOpen.mem_nhds (hxU x)
  -- Over each `U x` the class is relatively ample at some stage; pass to a common stage `k`.
  choose j f hf using fun x : σ ↦ exists_isRelativelyAmple_of_isAffineOpen hc p ha (hU x.val)
  obtain ⟨k, t, g, hg⟩ := IsCofiltered.wideCospan f
  refine ⟨k, t, (LineBundleClass.isRelativelyAmple_iff_of_iSup_eq_top
    (fun x : σ ↦ F.map t ⁻¹ᵁ U x.val) (top_unique fun y _ ↦ ?_)).mpr fun x ↦ ?_⟩
  · obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.mp (hσ.ge (Set.mem_univ (F.map t y)))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hy⟩
  -- The preimage of `U x` in `F k` maps to its preimage in `F (j x)`, over `F.map (g x)`.
  let Q := pullback.snd p (F.map t)
  let V := F.map t ⁻¹ᵁ U x.val
  let Q' := pullback.snd p (F.map (f x))
  let V' := F.map (f x) ⁻¹ᵁ U x.val
  have hV : V ≤ F.map (g x) ⁻¹ᵁ V' := by
    rw [← Scheme.Hom.comp_preimage, ← F.map_comp, hg]
  have hτ : V.ι ≫ F.map t = (F.map (g x)).resLE V' V hV ≫ V'.ι ≫ F.map (f x) := by
    rw [Scheme.Hom.resLE_comp_ι_assoc, ← F.map_comp, hg]
  have h₁ : IsPullback ((Q' ⁻¹ᵁ V').ι ≫ pullback.fst p (F.map (f x))) (Q' ∣_ V') p
      (V'.ι ≫ F.map (f x)) :=
    (isPullback_morphismRestrict Q' V').flip.paste_horiz (IsPullback.of_hasPullback _ _)
  have h₂ : IsPullback ((Q ⁻¹ᵁ V).ι ≫ pullback.fst p (F.map t)) (Q ∣_ V) p
      ((F.map (g x)).resLE V' V hV ≫ V'.ι ≫ F.map (f x)) := by
    rw [← hτ]
    exact (isPullback_morphismRestrict Q V).flip.paste_horiz (IsPullback.of_hasPullback _ _)
  rw [LineBundleClass.pullback_comp]
  exact (hf x h₁).of_isPullback_comp h₁ h₂

/-- **Polarised schemes spread out to a finite stage of a limit.** Let `F` be a cofiltered diagram
of schemes with affine transition morphisms and limit cone `c`, with a quasi-compact
quasi-separated stage `F i₀`. A morphism `f : X ⟶ lim F` locally of finite presentation with a
relatively ample line-bundle class `a` is the base change, along `c.π.app i` for some `i ⟶ i₀`, of
a quasi-compact quasi-separated morphism `p : Y ⟶ Fᵢ` locally of finite presentation carrying a
relatively ample class `b` whose pullback to `X` is `a`. -/
theorem exists_isPullback_isRelativelyAmple_of_finitePresentation (hc : IsLimit c) (i₀ : I)
    [CompactSpace (F.obj i₀)] [QuasiSeparatedSpace (F.obj i₀)] {X : Scheme.{u}} (f : X ⟶ c.pt)
    [LocallyOfFinitePresentation f] {a : LineBundleClass X} (ha : a.IsRelativelyAmple f) :
    ∃ (i : I) (_ : i ⟶ i₀) (Y : Scheme.{u}) (p : Y ⟶ F.obj i)
      (_ : LocallyOfFinitePresentation p) (_ : QuasiCompact p) (_ : QuasiSeparated p)
      (g : X ⟶ Y) (b : LineBundleClass Y), IsPullback g f p (c.π.app i) ∧
        LineBundleClass.pullback g b = a ∧ b.IsRelativelyAmple p := by
  have := ha.quasiCompact
  have := ha.quasiSeparated
  -- A finitely presented model `p : Y ⟶ Fᵢ` of `f`.
  obtain ⟨i, ii₀, Y, p, hfp, hqc, hqs, g, H⟩ := hc.exists_isPullback_of_finitePresentation i₀ f
  have : CompactSpace (F.obj i) := QuasiCompact.compactSpace_of_compactSpace (F.map ii₀)
  have : QuasiSeparatedSpace (F.obj i) := quasiSeparatedSpace_of_quasiSeparated (F.map ii₀)
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace p
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated p
  -- The class `a` on `X ≅ lim F ×_{Fᵢ} Y` comes from a stage `j` of the base change of `F` along
  -- `p`.
  let e₀ : Over i := Over.mk (𝟙 i)
  have : CompactSpace ((F.pullbackOver p).obj e₀) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd (F.map e₀.hom) p)
  have : QuasiSeparatedSpace ((F.pullbackOver p).obj e₀) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.snd (F.map e₀.hom) p)
  let φ := H.flip.isoPullback
  obtain ⟨j, b₁, hb₁⟩ := (hc.pullbackOver p).exists_lineBundleClass_pullback_eq e₀
    (LineBundleClass.pullback φ.inv a)
  -- The model `Y₁ = Fⱼ ×_{Fᵢ} Y` over `Fⱼ`, of which `f` is the base change along `l`.
  let p₁ := pullback.fst (F.map j.hom) p
  let l : X ⟶ pullback (F.map j.hom) p :=
    pullback.lift (f ≫ c.π.app j.left) g (by rw [Category.assoc, c.w, H.w])
  have h₁ : IsPullback l f p₁ (c.π.app j.left) :=
    IsPullback.of_right (by rw [pullback.lift_snd, c.w]; exact H) (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback (F.map j.hom) p).flip
  have hg₁ : LineBundleClass.pullback l b₁ = a := by
    have : l = φ.hom ≫ (c.pullbackOver p).π.app j := by
      apply pullback.hom_ext <;> simp [l, φ]
    rw [this, ← LineBundleClass.pullback_comp, hb₁, LineBundleClass.pullback_comp, φ.hom_inv_id,
      LineBundleClass.pullback_id]
  -- Relative ampleness passes from the limit to a stage `k ⟶ j`.
  have : CompactSpace (F.obj j.left) := QuasiCompact.compactSpace_of_compactSpace (F.map j.hom)
  obtain ⟨k, t, hk⟩ := hc.exists_isRelativelyAmple_pullback (i := j.left) p₁ (a := b₁)
    ((hg₁ ▸ ha).of_isPullback_comp (t := 𝟙 _) h₁
      (by rw [Category.id_comp]; exact IsPullback.of_hasPullback _ _))
  have h₂ := (show IsPullback _ f p₁ (c.π.app k ≫ F.map t) by rwa [c.w]).of_right'
    (IsPullback.of_hasPullback p₁ (F.map t))
  refine ⟨k, t ≫ j.hom ≫ ii₀, _, pullback.snd p₁ (F.map t), inferInstance, inferInstance,
    inferInstance, _, _, h₂, ?_, hk⟩
  rw [LineBundleClass.pullback_comp, IsPullback.lift_fst, hg₁]

end CategoryTheory.Limits.IsLimit
