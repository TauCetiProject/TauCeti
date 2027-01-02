/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.QConstruction.RankFiltration
public import TauCeti.Order.Interval.Proper
import TauCeti.CategoryTheory.Exact.Cancellation
import TauCeti.CategoryTheory.Exact.QConstruction.Opposite

/-!
# Comma categories of the Q-construction and admissible layers

Let `E` be an exact structure on `C` and `Y` an object of `C`. A morphism `X ⟶ Y` of Quillen's
category `Q(E)` is a span `X ↞ M ↣ Y`. If `K` is the kernel of `M ↠ X`, it gives two admissible
subobjects `K ≤ M` of `Y`, and `X` is the quotient `M / K`. This interval `[K, M]` of admissible
subobjects is the *layer* of the morphism. A morphism over `Y` corresponds to an inclusion of
layers, where `[K, M]` is contained in `[K', M']` if `K' ≤ K` and `M ≤ M'`. So the comma category of
`Q(E)` over `Y` is the partially ordered set of admissible layers of `Y`, as Quillen observed.

This needs an assumption on `E`. If `K ≤ M` are admissible subobjects of `Y`, the inclusion `K ⟶ M`
has to be an inflation. We assume that inflations can be cancelled: if `f ≫ g` and `g` are
inflations, then so is `f`. This holds if `C` is idempotent complete, by
`TauCeti/CategoryTheory/Exact/Cancellation.lean`. Without the assumption the functor to
layers is still faithful.

For the exact category of all short exact sequences in an abelian category,
`TauCeti/CategoryTheory/Exact/QConstruction/Layer.lean` describes the objects of such a comma
category whose source lies in a given subcategory by pairs of arbitrary subobjects. Here `E` is any
exact structure, and the subobjects have to be admissible.

Let `ρ` be a rank function on `E` and let `Y` have rank `m + 1`. A Q-morphism `X ⟶ Y` which is not
an isomorphism has a source of rank at most `m`. So the comma category over `Y` of the `m`-th stage
of the rank filtration is the partially ordered set of the *proper* layers, those other than
`[0, Y]`. This is the local input to Quillen's comparison of two consecutive stages of the rank
filtration.

## Main definitions

* `TauCeti.ExactStructure.QConstruction.mapAdmissibleSubobject f`: the action of a Q-morphism
  `f : X ⟶ Y` on admissible subobjects, a monotone map from those of `X` to those of `Y`.
* `TauCeti.ExactStructure.QConstruction.layer f`: the layer of a Q-morphism `f : X ⟶ Y`.
* `TauCeti.ExactStructure.QConstruction.layerFunctor E Y`: the functor from the comma category over
  `Y` to the partial order of intervals of admissible subobjects of `Y`.
* `TauCeti.ExactStructure.QConstruction.properLayerFunctor ρ hY`: the same for the comma category of
  a stage of the rank filtration, with values in the proper intervals.

## Main results

* `TauCeti.ExactStructure.QConstruction.layer_le_layer_iff`: a Q-morphism to `Y` factors through
  another exactly when its layer is contained in that of the other.
* `TauCeti.ExactStructure.QConstruction.layer_surjective`: every interval of admissible subobjects
  is a layer.
* `TauCeti.ExactStructure.QConstruction.layer_eq_top_iff`: a Q-morphism is an isomorphism exactly
  when its layer is the whole interval.
* `TauCeti.ExactStructure.QConstruction.isEquivalence_layerFunctor` and
  `TauCeti.ExactStructure.QConstruction.isEquivalence_properLayerFunctor`: both functors are
  equivalences of categories.

## References

* Daniel Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in
  Mathematics **341** (1973), 85--147, §2.
* Daniel Quillen, *Finite generation of the groups `K_i` of rings of algebraic integers*, in
  *Algebraic K-theory I*, Lecture Notes in Mathematics **341** (1973), 179--198, §1.
* Bruno Kahn, *Around Quillen's theorem A*, <https://arxiv.org/abs/1108.2441>, §4.2.
-/

public section

open CategoryTheory Limits ZeroObject

universe v u

namespace TauCeti.ExactStructure.QConstruction

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C}

/-! ### The action of Q-morphisms on admissible subobjects -/

/-- The admissible subobject of a composite `0 ⟶ X ⟶ Y`. If `0 ⟶ X` corresponds to the admissible
subobject `L ↣ X` and `X ⟶ Y` is given by the span `X ↞ M ↣ Y`, then the composite corresponds to
the preimage `N` of `L` in `M`, as a subobject of `Y`. -/
theorem homFromZeroEquiv_homMk_comp_homMk {X Y L M N : C} {p₀ : L ⟶ 0} {hp₀ : E.IsDeflation p₀}
    {l : L ⟶ X} {hl : E.IsInflation l} {p : M ⟶ X} {hp : E.IsDeflation p} {i : M ⟶ Y}
    {hi : E.IsInflation i} {j : N ⟶ M} {q : N ⟶ L} (sq : IsPullback j q p l) :
    homFromZeroEquiv Y (homMk p₀ hp₀ l hl ≫ homMk p hp i hi) =
      .mk (j ≫ i) (E.isInflation_comp _ _ (E.isInflation_of_isPullback sq hl hp) hi) := by
  rw [homMk_comp_homMk _ _ _ _ sq.flip, homFromZeroEquiv_homMk]

/-- A Q-morphism `f : X ⟶ Y` acts on admissible subobjects: for a span `X ↞ M ↣ Y`, a subobject of
`X` goes to its preimage in `M`, as a subobject of `Y`. In terms of `homFromZeroEquiv`, this is the
composition of Q-morphisms `0 ⟶ X` with `f`. -/
noncomputable def mapAdmissibleSubobject {X Y : C} (f : mk E X ⟶ mk E Y) :
    E.AdmissibleSubobject X →o E.AdmissibleSubobject Y where
  toFun P := homFromZeroEquiv Y ((homFromZeroEquiv X).symm P ≫ f)
  monotone' P Q h := by
    obtain ⟨M, p, hp, i, hi, rfl⟩ := homMk_surjective f
    have := E.hasPullbacks_deflations.hasPullback P.val.arrow hp
    have := E.hasPullbacks_deflations.hasPullback Q.val.arrow hp
    simp only [homFromZeroEquiv_symm_apply]
    rw [homFromZeroEquiv_homMk_comp_homMk (IsPullback.of_hasPullback p P.val.arrow),
      homFromZeroEquiv_homMk_comp_homMk (IsPullback.of_hasPullback p Q.val.arrow)]
    exact AdmissibleSubobject.mk_le_mk_iff.2 ⟨pullback.lift (pullback.fst _ _)
      (pullback.snd _ _ ≫ Subobject.ofLE P.val Q.val h) (by simp [pullback.condition]), by simp⟩

/-- Composition of Q-morphisms `0 ⟶ X` with `f` corresponds to the action of `f` on admissible
subobjects. -/
theorem homFromZeroEquiv_comp {X Y : C} (g : mk E 0 ⟶ mk E X) (f : mk E X ⟶ mk E Y) :
    homFromZeroEquiv Y (g ≫ f) = mapAdmissibleSubobject f (homFromZeroEquiv X g) :=
  congrArg (fun g ↦ homFromZeroEquiv Y (g ≫ f)) ((homFromZeroEquiv X).symm_apply_apply g).symm

@[simp]
theorem mapAdmissibleSubobject_id (X : C) :
    mapAdmissibleSubobject (𝟙 (mk E X)) = OrderHom.id := by
  refine OrderHom.ext _ _ (funext fun P ↦ ?_)
  obtain ⟨g, rfl⟩ := (homFromZeroEquiv X).surjective P
  simp [← homFromZeroEquiv_comp]

@[simp]
theorem mapAdmissibleSubobject_comp {X Y Z : C} (f : mk E X ⟶ mk E Y) (g : mk E Y ⟶ mk E Z) :
    mapAdmissibleSubobject (f ≫ g) =
      (mapAdmissibleSubobject g).comp (mapAdmissibleSubobject f) := by
  refine OrderHom.ext _ _ (funext fun P ↦ ?_)
  obtain ⟨h, rfl⟩ := (homFromZeroEquiv X).surjective P
  simp [← homFromZeroEquiv_comp]

/-- The action of the Q-morphism of a span `X ↞ M ↣ Y` on a represented admissible subobject
`L ↣ X`, in terms of the pullback `N` of `L` and `M` over `X`. -/
theorem mapAdmissibleSubobject_homMk_mk {X Y L M N : C} {l : L ⟶ X} {hl : E.IsInflation l}
    {p : M ⟶ X} {hp : E.IsDeflation p} {i : M ⟶ Y} {hi : E.IsInflation i} {j : N ⟶ M} {q : N ⟶ L}
    (sq : IsPullback j q p l) :
    mapAdmissibleSubobject (homMk p hp i hi) (.mk l hl) =
      .mk (j ≫ i) (E.isInflation_comp _ _ (E.isInflation_of_isPullback sq hl hp) hi) := by
  rw [← homFromZeroEquiv_homMk_comp_homMk (p₀ := 0) (hp₀ := E.isDeflation_zero L) sq,
    homFromZeroEquiv_comp, homFromZeroEquiv_homMk]

/-- The Q-morphism of an inflation `i` acts by composition with `i`. -/
@[simp]
theorem mapAdmissibleSubobject_ofInflation_mk {X Y L : C} {l : L ⟶ X} {hl : E.IsInflation l}
    {i : X ⟶ Y} {hi : E.IsInflation i} :
    mapAdmissibleSubobject (ofInflation i hi) (.mk l hl) =
      .mk (l ≫ i) (E.isInflation_comp _ _ hl hi) := by
  rw [← homMk_id_left (E.isDeflation_id X)]
  exact mapAdmissibleSubobject_homMk_mk (q := 𝟙 L) (.of_vert_isIso ⟨by simp⟩)

/-- The reversed Q-morphism of a deflation `p : Y ↠ X` acts by pullback along `p`. -/
theorem mapAdmissibleSubobject_ofDeflation_mk {X Y L N : C} {l : L ⟶ X} {hl : E.IsInflation l}
    {p : Y ⟶ X} {hp : E.IsDeflation p} {j : N ⟶ Y} {q : N ⟶ L} (sq : IsPullback j q p l) :
    mapAdmissibleSubobject (ofDeflation p hp) (.mk l hl) =
      .mk j (E.isInflation_of_isPullback sq hl hp) := by
  rw [← homMk_id_right p hp (E.isInflation_id Y), mapAdmissibleSubobject_homMk_mk sq]
  simp only [Category.comp_id]

/-- The Q-morphism of a span `X ↞ M ↣ Y` sends the whole subobject of `X` to `M`. -/
@[simp]
theorem mapAdmissibleSubobject_homMk_top {X Y M : C} {p : M ⟶ X} {hp : E.IsDeflation p}
    {i : M ⟶ Y} {hi : E.IsInflation i} :
    mapAdmissibleSubobject (homMk p hp i hi) ⊤ = .mk i hi := by
  rw [← homFromZeroEquiv_ofDeflation (hp := E.isDeflation_zero X), ← homFromZeroEquiv_comp,
    ofDeflation_comp_homMk, homFromZeroEquiv_homMk]

/-- The Q-morphism of a span `X ↞ M ↣ Y` sends the zero subobject of `X` to the kernel of
`M ↠ X`. -/
theorem mapAdmissibleSubobject_homMk_bot {X Y K M : C} {k : K ⟶ M} {p : M ⟶ X} {hkp : k ≫ p = 0}
    (h : E.Conflation (ShortComplex.mk k p hkp)) {i : M ⟶ Y} {hi : E.IsInflation i} :
    mapAdmissibleSubobject (homMk p (E.isDeflation_g h) i hi) ⊥ =
      .mk (k ≫ i) (E.isInflation_comp _ _ (E.isInflation_f h) hi) := by
  rw [← homFromZeroEquiv_ofInflation (hi := E.isInflation_zero X), ← homFromZeroEquiv_comp,
    ← ofDeflation_comp_ofInflation, ← Category.assoc, ofInflation_zero_comp_ofDeflation h,
    homMk_comp_ofInflation, homFromZeroEquiv_homMk]

/-- The Q-morphism of an inflation `i : X ↣ Y` sends the whole subobject of `X` to `X`. -/
@[simp]
theorem mapAdmissibleSubobject_ofInflation_top {X Y : C} {i : X ⟶ Y} {hi : E.IsInflation i} :
    mapAdmissibleSubobject (ofInflation i hi) ⊤ = .mk i hi := by
  rw [← homMk_id_left (E.isDeflation_id X), mapAdmissibleSubobject_homMk_top]

/-- The Q-morphism of an inflation preserves the zero subobject. -/
@[simp]
theorem mapAdmissibleSubobject_ofInflation_bot {X Y : C} {i : X ⟶ Y} {hi : E.IsInflation i} :
    mapAdmissibleSubobject (ofInflation i hi) ⊥ = ⊥ := by
  rw [← homFromZeroEquiv_ofInflation (hi := E.isInflation_zero X), ← homFromZeroEquiv_comp,
    ← ofInflation_comp, homFromZeroEquiv_ofInflation]

/-- The reversed Q-morphism of a deflation preserves the whole subobject. -/
@[simp]
theorem mapAdmissibleSubobject_ofDeflation_top {X Y : C} {p : Y ⟶ X} {hp : E.IsDeflation p} :
    mapAdmissibleSubobject (ofDeflation p hp) ⊤ = ⊤ := by
  rw [← homFromZeroEquiv_ofDeflation (hp := E.isDeflation_zero X), ← homFromZeroEquiv_comp,
    ← ofDeflation_comp, homFromZeroEquiv_ofDeflation]

/-- The reversed Q-morphism of a deflation `p` sends the zero subobject to the kernel of `p`. -/
theorem mapAdmissibleSubobject_ofDeflation_bot {X Y K : C} {k : K ⟶ Y} {p : Y ⟶ X}
    {hkp : k ≫ p = 0} (h : E.Conflation (ShortComplex.mk k p hkp)) :
    mapAdmissibleSubobject (ofDeflation p (E.isDeflation_g h)) ⊥ = .mk k (E.isInflation_f h) := by
  rw [← homMk_id_right p (E.isDeflation_g h) (E.isInflation_id Y),
    mapAdmissibleSubobject_homMk_bot h]
  simp only [Category.comp_id]

/-! ### The layer of a Q-morphism -/

/-- **The admissible layer of a Q-morphism.** For a Q-morphism `X ⟶ Y` given by a span `X ↞ M ↣ Y`,
with `K` the kernel of `M ↠ X`, this is the interval `[K, M]` of admissible subobjects of `Y`. It is
the image of the whole interval `[0, X]`. -/
noncomputable def layer {X Y : C} (f : mk E X ⟶ mk E Y) :
    NonemptyInterval (E.AdmissibleSubobject Y) :=
  NonemptyInterval.map (mapAdmissibleSubobject f) ⊤

@[simp]
theorem layer_fst {X Y : C} (f : mk E X ⟶ mk E Y) : (layer f).fst = mapAdmissibleSubobject f ⊥ :=
  (rfl)

@[simp]
theorem layer_snd {X Y : C} (f : mk E X ⟶ mk E Y) : (layer f).snd = mapAdmissibleSubobject f ⊤ :=
  (rfl)

@[simp]
theorem layer_id (X : C) : layer (𝟙 (mk E X)) = ⊤ := by
  ext1
  simp [Prod.ext_iff]

/-- The layer of a composite `X ⟶ Y ⟶ Z` is the image of the layer of `X ⟶ Y`. -/
theorem layer_comp {X Y Z : C} (f : mk E X ⟶ mk E Y) (g : mk E Y ⟶ mk E Z) :
    layer (f ≫ g) = (layer f).map (mapAdmissibleSubobject g) := by
  rw [layer, layer, mapAdmissibleSubobject_comp, NonemptyInterval.map_map]

/-- The layer of a composite `X ⟶ Y ⟶ Z` is contained in the layer of `Y ⟶ Z`. -/
theorem layer_comp_le {X Y Z : C} (f : mk E X ⟶ mk E Y) (g : mk E Y ⟶ mk E Z) :
    layer (f ≫ g) ≤ layer g := by
  simp only [NonemptyInterval.le_def, layer_fst, layer_snd, mapAdmissibleSubobject_comp,
    OrderHom.comp_coe, Function.comp_apply]
  exact ⟨OrderHom.monotone _ bot_le, OrderHom.monotone _ le_top⟩

/-- The layer of a Q-morphism `X ⟶ Y` is all of `Y` exactly when the Q-morphism is an
isomorphism. -/
@[simp]
theorem layer_eq_top_iff {X Y : C} (f : mk E X ⟶ mk E Y) : layer f = ⊤ ↔ IsIso f := by
  obtain ⟨M, p, hp, i, hi, rfl⟩ := homMk_surjective f
  obtain ⟨K, k, hkp, h⟩ := (E.isDeflation_iff p).1 hp
  have := hi.mono
  have hpair := E.isKernelCokernelPair _ h
  simp only [isIso_homMk_iff, NonemptyInterval.ext_iff, Prod.ext_iff, layer_fst, layer_snd,
    mapAdmissibleSubobject_homMk_top, mapAdmissibleSubobject_homMk_bot h,
    NonemptyInterval.fst_top, NonemptyInterval.snd_top, AdmissibleSubobject.mk_eq_top_iff,
    AdmissibleSubobject.mk_eq_bot_iff]
  refine and_congr_left fun _ ↦ ⟨fun hk ↦ ?_, fun _ ↦ ?_⟩
  · have hk : k = 0 := (cancel_mono i).1 (hk.trans zero_comp.symm)
    exact CokernelCofork.IsColimit.isIso_π _ hpair.gIsCokernel hk
  · rw [(cancel_mono p).1 (hkp.trans zero_comp.symm), zero_comp]

/-- Every interval of admissible subobjects of `Y` is a layer, if inflations can be cancelled. -/
theorem layer_surjective [E.inflations.HasOfPostcompProperty E.inflations] {Y : C}
    (I : NonemptyInterval (E.AdmissibleSubobject Y)) :
    ∃ (X : C) (f : mk E X ⟶ mk E Y), layer f = I := by
  obtain ⟨X, p, hkp, h⟩ :=
    (E.isInflation_iff _).1 (AdmissibleSubobject.isInflation_ofLE I.fst_le_snd)
  refine ⟨X, homMk p (E.isDeflation_g h) _ I.snd.property, ?_⟩
  ext1
  refine Prod.ext ?_ ?_
  · rw [layer_fst, mapAdmissibleSubobject_homMk_bot h]
    simp
  · simp

/-- **Inclusions of layers are factorizations.** If inflations can be cancelled, a Q-morphism
`f : X ⟶ Y` factors through `f' : X' ⟶ Y` exactly when the layer of `f` is contained in the layer of
`f'`. -/
theorem layer_le_layer_iff [E.inflations.HasOfPostcompProperty E.inflations] {X X' Y : C}
    {f : mk E X ⟶ mk E Y} {f' : mk E X' ⟶ mk E Y} :
    layer f ≤ layer f' ↔ ∃ g : mk E X ⟶ mk E X', g ≫ f' = f := by
  refine ⟨fun hle ↦ ?_, fun ⟨g, hg⟩ ↦ hg ▸ layer_comp_le g f'⟩
  obtain ⟨M, p, hp, i, hi, rfl⟩ := homMk_surjective f
  obtain ⟨M', p', hp', i', hi', rfl⟩ := homMk_surjective f'
  obtain ⟨K, k, hkp, h⟩ := (E.isDeflation_iff p).1 hp
  obtain ⟨K', k', hkp', h'⟩ := (E.isDeflation_iff p').1 hp'
  simp only [NonemptyInterval.le_def, layer_fst, layer_snd, mapAdmissibleSubobject_homMk_top,
    mapAdmissibleSubobject_homMk_bot h, mapAdmissibleSubobject_homMk_bot h',
    AdmissibleSubobject.mk_le_mk_iff] at hle
  obtain ⟨⟨w, hw⟩, t, rfl⟩ := hle
  have := hi'.mono
  have ht : E.IsInflation t := E.inflations.of_postcomp (W' := E.inflations) t i' hi' hi
  -- The pushout `P` of `X ↞ M ↣ M'` is a quotient of `M'` by a subobject containing `K'`, so
  -- `M' ↠ P` factors through `M' ↠ X'`.
  have := E.hasPushouts_inflations.hasPushout p ht
  have sq := IsPushout.of_hasPushout t p
  have hq := E.isDeflation_of_isPushout sq ht hp
  have hkq : k' ≫ pushout.inl t p = 0 := by
    have : k' = (w ≫ k) ≫ t := by simpa [← cancel_mono i'] using hw.symm
    rw [this, Category.assoc, Category.assoc, pushout.condition, reassoc_of% hkp, zero_comp,
      comp_zero]
  have hpair := E.isKernelCokernelPair _ h'
  obtain ⟨c, hc⟩ : ∃ c : X' ⟶ pushout t p, p' ≫ c = pushout.inl t p :=
    ⟨hpair.desc _ hkq, hpair.g_desc _ _⟩
  have hc' : E.IsDeflation c :=
    E.deflations.of_precomp (W' := E.deflations) p' c hp' (hc ▸ hq)
  have hcp : ofDeflation c hc' ≫ ofDeflation p' hp' = ofDeflation (pushout.inl t p) hq := by
    simp only [← ofDeflation_comp hp' hc', hc]
  refine ⟨ofInflation _ (E.isStableUnderCobaseChange_inflations.of_isPushout sq.flip ht) ≫
    ofDeflation c hc', ?_⟩
  simp only [← ofDeflation_comp_ofInflation, Category.assoc, reassoc_of% hcp,
    ofInflation_comp ht hi',
    ofInflation_comp_ofDeflation_assoc _ _ (E.isPullback_of_isPushout_of_isInflation ht sq).flip]

/-! ### The comma category -/

/-- The functor from the comma category of `Q(E)` over `Y` to the partial order of intervals of
admissible subobjects of `Y`, which sends a Q-morphism to its layer. -/
noncomputable def layerFunctor (E : ExactStructure C) (Y : C) :
    Over (mk E Y) ⥤ NonemptyInterval (E.AdmissibleSubobject Y) where
  obj f := layer (X := f.left.obj) f.hom
  map {f f'} g := homOfLE <|
    (congrArg (layer (X := f.left.obj)) (Over.w g).symm).trans_le
      (layer_comp_le (X := f.left.obj) (Y := f'.left.obj) g.left f'.hom)

@[simp]
theorem layerFunctor_obj {Y : C} (f : Over (mk E Y)) :
    (layerFunctor E Y).obj f = layer (X := f.left.obj) f.hom :=
  (rfl)

/-- A Q-morphism `g : Y ⟶ Z` carries the layers of `Y` to layers of `Z`, compatibly with the functor
of comma categories given by composition with `g`. -/
theorem layerFunctor_obj_map_obj {Y Z : C} (g : mk E Y ⟶ mk E Z) (f : Over (mk E Y)) :
    (layerFunctor E Z).obj ((Over.map g).obj f) =
      ((layerFunctor E Y).obj f).map (mapAdmissibleSubobject g) :=
  layer_comp (X := f.left.obj) f.hom g

instance faithful_layerFunctor (Y : C) : (layerFunctor E Y).Faithful where
  map_injective {f f'} g g' _ := by
    ext1
    -- Every Q-morphism is a monomorphism, by an instance in `QConstruction/Opposite.lean`.
    rw [← cancel_mono f'.hom, Over.w, Over.w]

instance full_layerFunctor [E.inflations.HasOfPostcompProperty E.inflations] (Y : C) :
    (layerFunctor E Y).Full where
  map_surjective {f f'} h := by
    obtain ⟨g, hg⟩ := (layer_le_layer_iff (X := f.left.obj) (X' := f'.left.obj)).1 (leOfHom h)
    exact ⟨Over.homMk g hg, Subsingleton.elim _ _⟩

instance essSurj_layerFunctor [E.inflations.HasOfPostcompProperty E.inflations] (Y : C) :
    (layerFunctor E Y).EssSurj where
  mem_essImage I := by
    obtain ⟨X, f, rfl⟩ := layer_surjective I
    exact (layerFunctor E Y).obj_mem_essImage (Over.mk f)

/-- **The comma category of `Q(E)` over `Y` is the partial order of admissible layers of `Y`**, if
inflations can be cancelled: sending a Q-morphism to its layer is an equivalence of categories. -/
instance isEquivalence_layerFunctor [E.inflations.HasOfPostcompProperty E.inflations] (Y : C) :
    (layerFunctor E Y).IsEquivalence where

/-! ### The comma category of a stage of the rank filtration -/

/-- The layer of a Q-morphism `X ⟶ Y` is proper exactly when the rank of `X` is less than that of
`Y`. -/
theorem layer_ne_top_iff (ρ : E.RankFunction) {X Y : C} (f : mk E X ⟶ mk E Y) :
    layer f ≠ ⊤ ↔ ρ X < ρ Y := by
  rw [Ne, layer_eq_top_iff, isIso_iff_rank_eq ρ, obj_mk, obj_mk]
  exact (rank_le_of_hom ρ f).lt_iff_ne.symm

/-- Let `Y` have rank `m + 1`. The source of a Q-morphism to `Y` has rank at most `m` exactly when
the layer of the Q-morphism is proper. -/
theorem rankFiltration_iff_layer_ne_top (ρ : E.RankFunction) {m : ℕ} {X Y : C} (hY : ρ Y = m + 1)
    (f : mk E X ⟶ mk E Y) : rankFiltration ρ m (mk E X) ↔ layer f ≠ ⊤ := by
  rw [rankFiltration_iff, layer_ne_top_iff ρ, hY, Nat.lt_succ_iff, obj_mk]

/-- Let `Y` have rank `m + 1`. The functor from the comma category over `Y` of the `m`-th stage of
the rank filtration to the partial order of proper intervals of admissible subobjects of `Y`, which
sends a Q-morphism to its layer. -/
noncomputable def properLayerFunctor (ρ : E.RankFunction) {m : ℕ} {Y : C} (hY : ρ Y = m + 1) :
    CostructuredArrow (rankFiltration ρ m).ι (mk E Y) ⥤
      ProperInterval (E.AdmissibleSubobject Y) where
  obj A := ⟨(layerFunctor E Y).obj ((CostructuredArrow.toOver _ _).obj A),
    (rankFiltration_iff_layer_ne_top ρ hY (X := A.left.obj.obj) A.hom).1 A.left.property⟩
  map g := homOfLE (leOfHom ((CostructuredArrow.toOver _ _ ⋙ layerFunctor E Y).map g))

variable (ρ : E.RankFunction) {m : ℕ} {Y : C} (hY : ρ Y = m + 1)

@[simp]
theorem coe_properLayerFunctor_obj (A : CostructuredArrow (rankFiltration ρ m).ι (mk E Y)) :
    ((properLayerFunctor ρ hY).obj A : NonemptyInterval (E.AdmissibleSubobject Y)) =
      layer (X := A.left.obj.obj) A.hom :=
  (rfl)

instance faithful_properLayerFunctor : (properLayerFunctor ρ hY).Faithful where
  map_injective {_ _} _ _ _ :=
    (CostructuredArrow.toOver _ _ ⋙ layerFunctor E Y).map_injective (Subsingleton.elim _ _)

instance full_properLayerFunctor [E.inflations.HasOfPostcompProperty E.inflations] :
    (properLayerFunctor ρ hY).Full where
  map_surjective {_ _} h :=
    ⟨(CostructuredArrow.toOver _ _ ⋙ layerFunctor E Y).preimage (homOfLE (leOfHom h)),
      Subsingleton.elim _ _⟩

instance essSurj_properLayerFunctor [E.inflations.HasOfPostcompProperty E.inflations] :
    (properLayerFunctor ρ hY).EssSurj where
  mem_essImage := by
    rintro ⟨I, hI⟩
    obtain ⟨X, f, rfl⟩ := layer_surjective I
    have hX : rankFiltration ρ m (mk E X) := (rankFiltration_iff_layer_ne_top ρ hY f).2 hI
    exact (properLayerFunctor ρ hY).obj_mem_essImage
      (CostructuredArrow.mk (Y := (⟨mk E X, hX⟩ : (rankFiltration ρ m).FullSubcategory)) f)

/-- **The comma category of the rank filtration is the partial order of proper layers.** Let `Y`
have rank `m + 1`. If inflations can be cancelled, the comma category over `Y` of the objects of
rank at most `m` in `Q(E)` is equivalent to the partial order of the proper intervals of admissible
subobjects of `Y`. -/
instance isEquivalence_properLayerFunctor [E.inflations.HasOfPostcompProperty E.inflations] :
    (properLayerFunctor ρ hY).IsEquivalence where

end TauCeti.ExactStructure.QConstruction
