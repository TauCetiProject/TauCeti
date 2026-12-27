/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Persistence.Bottleneck
public import TauCeti.AlgebraicTopology.Persistence.Interleaving
import TauCeti.AlgebraicTopology.Persistence.Decomposition
import TauCeti.Basic.PEquiv
public import Mathlib.Data.EReal.Operations
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Approximating a `q`-tame module by its images

For a persistence module `V` and `δ ≥ 0`, the image module `imageModule V δ` has at `t` the image
of the structure map `V_{t-δ} → V_t`, with the structure maps of `V` restricted to these images.
It approximates `V` in three ways:

* it is `δ`-interleaved with `V`;
* its rank invariant is that of `V` with the first argument lowered by `δ`, so for `δ > 0` and
  `V` `q`-tame over a division ring it is pointwise finite-dimensional;
* for `q`-tame `V` over a field, its diagram is the diagram of `V` with every point `(p, q)` moved
  to `(p + δ, q)`, the points with `q ≤ p + δ` dropped. So the two diagrams are within `δ` in
  bottleneck distance.

A pointwise finite-dimensional module over a field has an interval decomposition by
Crawley-Boevey's theorem, while a `q`-tame module need not. The image modules therefore carry
results proved for decomposable modules over to `q`-tame modules (Chazal–de Silva–Glisse–Oudot,
*The Structure and Stability of Persistence Modules*, which defines diagrams of `q`-tame modules
through rectangle measures), up to an error `δ` that can be taken arbitrarily small. In this file
they give the monotonicity of the rectangle measures of a `q`-tame module, which the diagram
computation uses; the inequality `d_I ≤ d_B` of the isometry theorem uses them to pass from
decomposable to `q`-tame modules.

## Main definitions

* `TauCeti.imageModule V δ`: the module `t ↦ Im(V_{t-δ} → V_t)`.
* `TauCeti.imageModule.ι V δ`: its inclusion into `V`.

## Main results

* `TauCeti.isInterleaved_imageModule`: `imageModule V δ` and `V` are `δ`-interleaved.
* `TauCeti.rankInv_imageModule`: `rankInv (imageModule V δ) s t = rankInv V (s - δ) t` for
  `s ≤ t`.
* `TauCeti.IsQTame.isPFD_imageModule`: over a division ring, the image module of a `q`-tame module
  for `δ > 0` is pointwise finite-dimensional.
* `TauCeti.IsQTame.rectMeasure_le_rectMeasure`: over a field, the rectangle measures of a `q`-tame
  module shrink with the rectangle.
* `TauCeti.rankDiagram_imageModule`: over a field, for `q`-tame `V` the multiplicity of `(p, q)` in
  the diagram of `imageModule V δ` is that of `(p - δ, q)` in the diagram of `V`.
* `TauCeti.bottleneckDist_rankDiagram_imageModule_le`: over a field, for `q`-tame `V` the diagrams
  of `V` and `imageModule V δ` are within `δ` in bottleneck distance.
-/

public section

noncomputable section

open CategoryTheory
open scoped NNReal ENNReal

namespace TauCeti

universe u

section Ring

variable {R : Type u} [Ring R] (V : PersistenceModule R) (δ : ℝ≥0)

/-- Two composable structure maps of a persistence module compose to the structure map across. -/
private theorem map_hom_map_hom_apply {r s t : ℝ} (f : r ⟶ s) (g : s ⟶ t) (h : r ⟶ t)
    (x : V.obj r) : (V.map g).hom ((V.map f).hom x) = (V.map h).hom x := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← V.map_comp, Subsingleton.elim (f ≫ g) h]

/-- Two composites of structure maps of a persistence module with the same ends agree. -/
private theorem map_hom_map_hom_apply_eq {r s s' t : ℝ} (f : r ⟶ s) (g : s ⟶ t) (f' : r ⟶ s')
    (g' : s' ⟶ t) (x : V.obj r) :
    (V.map g).hom ((V.map f).hom x) = (V.map g').hom ((V.map f').hom x) := by
  rw [map_hom_map_hom_apply V f g (f ≫ g), map_hom_map_hom_apply V f' g' (f ≫ g)]

/-- The structure maps of `V` carry the image of `V_{s-δ} → V_s` into the image of
`V_{t-δ} → V_t`. -/
private theorem map_mem_range {s t : ℝ} (f : s ⟶ t) {x : V.obj s}
    (hx : x ∈ LinearMap.range (V.map (homOfLE (sub_le_self s δ.coe_nonneg))).hom) :
    (V.map f).hom x ∈ LinearMap.range (V.map (homOfLE (sub_le_self t δ.coe_nonneg))).hom := by
  obtain ⟨y, rfl⟩ := hx
  have hst : s - δ ≤ t - δ := sub_le_sub_right (leOfHom f) _
  refine ⟨(V.map (homOfLE hst)).hom y, ?_⟩
  rw [map_hom_map_hom_apply V _ _ (homOfLE (hst.trans (sub_le_self t δ.coe_nonneg))),
    map_hom_map_hom_apply V _ _ (homOfLE (hst.trans (sub_le_self t δ.coe_nonneg)))]

/-- The image module of `V` at the scale `δ`: its space at `t` is the image of the structure map
`V_{t-δ} → V_t`, and its structure maps are those of `V` restricted to these images. -/
def imageModule : PersistenceModule R where
  obj t := ModuleCat.of R (LinearMap.range (V.map (homOfLE (sub_le_self t δ.coe_nonneg))).hom)
  map f := ModuleCat.ofHom ((V.map f).hom.restrict fun _ hx ↦ map_mem_range V δ f hx)
  map_id t := by
    ext x
    exact congrArg (fun g ↦ g.hom x.val) (V.map_id t)
  map_comp f g := by
    ext x
    exact congrArg (fun h ↦ h.hom x.val) (V.map_comp f g)

/-- The inclusion of the image module into `V`. -/
def imageModule.ι : imageModule V δ ⟶ V where
  app t := ModuleCat.ofHom (Submodule.subtype _)
  naturality _ _ _ := by
    ext x
    -- the structure maps of the image module are restrictions of those of `V`
    rfl

/-- The inclusion of the image module into `V` is injective at every `t`. -/
theorem imageModule.ι_app_injective (t : ℝ) :
    Function.Injective ((imageModule.ι V δ).app t).hom :=
  Subtype.val_injective

/-- At `t`, the image module is the image of the structure map `V_{t-δ} → V_t`. -/
theorem imageModule.range_ι_app (t : ℝ) :
    LinearMap.range ((imageModule.ι V δ).app t).hom =
      LinearMap.range (V.map (homOfLE (sub_le_self t δ.coe_nonneg))).hom :=
  Submodule.range_subtype _

/-- The inclusion of the image module into `V` is a monomorphism. -/
instance imageModule.mono_ι : Mono (imageModule.ι V δ) := by
  have (t : ℝ) : Mono ((imageModule.ι V δ).app t) :=
    (ModuleCat.mono_iff_injective _).2 (imageModule.ι_app_injective V δ t)
  exact NatTrans.mono_of_mono_app _

/-- The `δ`-interleaving of the image module with `V`: from the image module, include into `V`
and move up by `δ`; from `V`, move up by `δ`, which lands in the image. -/
private def imageModuleInterleaving : Interleaving (imageModule V δ) V δ where
  φ t := (imageModule.ι V δ).app t ≫ V.map (homOfLE (le_add_of_nonneg_right δ.coe_nonneg))
  ψ t := ModuleCat.ofHom <| LinearMap.codRestrict _
    (V.map (homOfLE (le_add_of_nonneg_right δ.coe_nonneg) : t ⟶ t + δ)).hom fun x ↦
      ⟨(V.map (homOfLE (by simp) : t ⟶ t + δ - δ)).hom x, map_hom_map_hom_apply V _ _ _ x⟩
  -- after evaluating at an element and including into `V`, each law compares two composites of
  -- structure maps of `V` with the same ends
  map_comp_φ f := by
    ext x
    exact map_hom_map_hom_apply_eq V _ _ _ _ _
  map_comp_ψ f := by
    ext x
    apply imageModule.ι_app_injective V δ
    exact map_hom_map_hom_apply_eq V _ _ _ _ x
  φ_comp_ψ t := by
    ext x
    apply imageModule.ι_app_injective V δ
    exact map_hom_map_hom_apply V _ _ _ _
  ψ_comp_φ t := by
    ext x
    exact map_hom_map_hom_apply V _ _ _ x

/-- **The image module approximates the module.** The image module of `V` at the scale `δ` is
`δ`-interleaved with `V`. -/
theorem isInterleaved_imageModule : IsInterleaved (imageModule V δ) V δ :=
  (imageModuleInterleaving V δ).isInterleaved

/-- The image module of `V` at the scale `δ` is at interleaving distance at most `δ` from `V`. -/
theorem interleavingDist_imageModule_le : interleavingDist (imageModule V δ) V ≤ δ :=
  (isInterleaved_imageModule V δ).interleavingDist_le

/-- **The rank invariant of the image module.** For `s ≤ t`, the rank of the structure map of the
image module from `s` to `t` is the rank of the structure map `V_{s-δ} → V_t`. -/
theorem rankInv_imageModule {s t : ℝ} (h : s ≤ t) :
    rankInv (imageModule V δ) s t = rankInv V (s - δ) t := by
  rw [rankInv_of_le _ h, rankInv_of_le V ((sub_le_self s δ.coe_nonneg).trans h)]
  congr 1
  -- the inclusion into `V` carries the range of the structure map of the image module onto the
  -- range of `V_{s-δ} → V_t`
  have key : (LinearMap.range ((imageModule V δ).map (homOfLE h)).hom).map
      ((imageModule.ι V δ).app t).hom =
        LinearMap.range (V.map (homOfLE ((sub_le_self s δ.coe_nonneg).trans h))).hom := by
    rw [← LinearMap.range_comp, ← ModuleCat.hom_comp, (imageModule.ι V δ).naturality,
      ModuleCat.hom_comp, LinearMap.range_comp, imageModule.range_ι_app, ← LinearMap.range_comp,
      ← ModuleCat.hom_comp, ← V.map_comp]
    -- morphisms of `ℝ` with the same ends are equal
    rfl
  rw [LinearMap.rank, LinearMap.rank, ← key]
  exact (Submodule.equivMapOfInjective _ (imageModule.ι_app_injective V δ t) _).rank_eq

/-- The extended rank invariant of the image module is that of `V` with the first argument lowered
by `δ`, for `s ≤ t`. -/
theorem rankE_imageModule {s t : EReal} (h : s ≤ t) :
    rankE (imageModule V δ) s t = rankE V (s - ((δ : ℝ) : EReal)) t := by
  induction s using EReal.rec with
  | bot => simp [EReal.bot_sub]
  | top => simp
  | coe s =>
    induction t using EReal.rec with
    | bot => simp
    | top => simp
    | coe t =>
      rw [← EReal.coe_sub, rankE_coe_coe, rankE_coe_coe,
        rankInv_imageModule V δ (EReal.coe_le_coe_iff.1 h)]

/-- The rectangle measures of the image module are those of `V` with the first coordinates
lowered by `δ`. -/
theorem rectMeasure_imageModule {a b c d : EReal} (hac : a ≤ c) (hbc : b ≤ c) (hcd : c ≤ d) :
    rectMeasure (imageModule V δ) a b c d =
      rectMeasure V (a - ((δ : ℝ) : EReal)) (b - ((δ : ℝ) : EReal)) c d := by
  rw [rectMeasure_def, rectMeasure_def, rankE_imageModule V δ hbc,
    rankE_imageModule V δ (hac.trans hcd), rankE_imageModule V δ hac,
    rankE_imageModule V δ (hbc.trans hcd)]

end Ring

/-- Over a division ring, the image module of a `q`-tame module at a positive scale is pointwise
finite-dimensional: its space at `t` is the image of `V_{t-δ} → V_t`, which has finite rank. -/
theorem IsQTame.isPFD_imageModule {K : Type u} [DivisionRing K] {V : PersistenceModule K}
    (hV : IsQTame V) {δ : ℝ≥0} (hδ : 0 < δ) : IsPFD (imageModule V δ) := isPFD_iff.2 fun t ↦ by
  have h := isQTame_iff.1 hV (t - δ) t (sub_lt_self t hδ)
  rw [rankInv_of_le V (sub_le_self t δ.coe_nonneg), Cardinal.toENat_lt_top] at h
  -- the space of the image module at `t` is the range of `V_{t-δ} → V_t`
  exact Module.rank_lt_aleph0_iff.1 h

/-! ### Rectangle measures and diagrams of `q`-tame modules -/

section Field

variable {K : Type} [Field K] {V : PersistenceModule K}

/-- For a real `r`, subtracting `r` is strictly monotone on `EReal`. -/
private theorem sub_coe_lt_sub_coe {x y : EReal} (h : x < y) (r : ℝ) :
    x - (r : EReal) < y - (r : EReal) := by
  simpa only [sub_eq_add_neg, ← EReal.coe_neg] using EReal.add_lt_add_right_coe h (-r)

/-- Subtracting a nonnegative `δ` does not increase an extended real. -/
private theorem sub_coe_le_self (x : EReal) (δ : ℝ≥0) : x - ((δ : ℝ) : EReal) ≤ x :=
  EReal.sub_le_of_le_add (le_add_of_nonneg_right (EReal.coe_nonneg.2 δ.coe_nonneg))

/-- A rectangle whose second coordinate is `⊥` or whose third coordinate is `⊤` has measure
`0`. -/
private theorem rectMeasure_eq_zero_of_eq_bot_or_eq_top {a b c d : EReal} (hab : a ≤ b)
    (hcd : c ≤ d) (h : b = ⊥ ∨ c = ⊤) : rectMeasure V a b c d = 0 := by
  rcases h with rfl | rfl
  · simp [rectMeasure_def, le_bot_iff.1 hab]
  · simp [rectMeasure_def, top_le_iff.1 hcd]

/-- **Rectangle measures shrink with the rectangle.** Over a field, the measure of a rectangle
`[a', b'] × [c', d']` inside `[a, b] × [c, d]`, with `b < c`, is at most the measure of the larger
rectangle, for every `q`-tame module. -/
theorem IsQTame.rectMeasure_le_rectMeasure (hV : IsQTame V) {a b c d a' b' c' d' : EReal}
    (ha : a ≤ a') (hab : a' ≤ b') (hb : b' ≤ b) (hbc : b < c) (hc : c ≤ c') (hcd : c' ≤ d')
    (hd : d' ≤ d) : rectMeasure V a' b' c' d' ≤ rectMeasure V a b c d := by
  by_cases hbot : b = ⊥ ∨ c = ⊤
  · have h : b' = ⊥ ∨ c' = ⊤ := hbot.imp (fun h ↦ le_bot_iff.1 (hb.trans h.le))
      fun h ↦ top_le_iff.1 (h.ge.trans hc)
    rw [rectMeasure_eq_zero_of_eq_bot_or_eq_top hab hcd h]
    exact zero_le
  push Not at hbot
  -- the second and third coordinates of the large rectangle are real
  lift b to ℝ using ⟨hbc.ne_top, hbot.1⟩
  lift c to ℝ using ⟨hbot.2, hbc.ne_bot⟩
  have hbc' := EReal.coe_lt_coe_iff.1 hbc
  -- transfer both measures to the image module at the scale `η = (c - b) / 2`, which decomposes
  set η : ℝ≥0 := ((c - b) / 2).toNNReal
  have hη : (η : ℝ) = (c - b) / 2 := Real.coe_toNNReal _ (by linarith)
  have hηpos : 0 < η := Real.toNNReal_pos.2 (by linarith)
  obtain ⟨D⟩ := exists_intervalDecomposition_of_isPFD _ (hV.isPFD_imageModule hηpos)
  have hmeas {a b c d : EReal} (hab : a ≤ b) (hbc : b + ((η : ℝ) : EReal) ≤ c) (hcd : c ≤ d) :
      rectMeasure V a b c d =
        rectMeasure (imageModule V η) (a + ((η : ℝ) : EReal)) (b + ((η : ℝ) : EReal)) c d := by
    rw [rectMeasure_imageModule V η ((add_le_add hab le_rfl).trans hbc) hbc hcd,
      EReal.add_sub_cancel_right, EReal.add_sub_cancel_right]
  have hlt : (b : EReal) + ((η : ℝ) : EReal) < c := by
    rw [← EReal.coe_add, EReal.coe_lt_coe_iff, hη]
    linarith
  rw [hmeas (ha.trans (hab.trans hb)) hlt.le (hc.trans (hcd.trans hd)),
    hmeas hab ((add_le_add hb le_rfl).trans (hlt.le.trans hc)) hcd]
  exact D.rectMeasure_le_rectMeasure (hV.isPFD_imageModule hηpos).isQTame
    (add_le_add ha le_rfl) (add_le_add hab le_rfl) (add_le_add hb le_rfl) hlt hc hcd hd

/-- Every rectangle around `(p - δ, q)`, with `p < q`, contains a rectangle around `(p - δ, q)`
whose shift by `δ` to the right is a rectangle around `(p, q)`. Over a field, for a `q`-tame
module, the measure of the shifted rectangle for the image module at the scale `δ` is at most the
measure of the original rectangle for `V`. -/
private theorem exists_rectMeasure_imageModule_le (hV : IsQTame V) (δ : ℝ≥0) {p q a b c d : EReal}
    (hpq : p < q) (ha : a < p - ((δ : ℝ) : EReal) ∨ a = ⊥) (hb : p - ((δ : ℝ) : EReal) < b)
    (hbc : b < c) (hc : c < q) (hd : q < d ∨ d = ⊤) :
    ∃ a' b' c' d' : EReal, ((a' < p ∨ a' = ⊥) ∧ p < b' ∧ b' < c' ∧ c' < q ∧ (q < d' ∨ d' = ⊤)) ∧
      rectMeasure (imageModule V δ) a' b' c' d' ≤ rectMeasure V a b c d := by
  -- shrink the rectangle so that its second and third coordinates are more than `δ` apart
  obtain ⟨b', hpb', hb'⟩ := exists_between (lt_min hb (sub_coe_lt_sub_coe hpq δ))
  have hb'q : b' + ((δ : ℝ) : EReal) < q :=
    (EReal.lt_sub_iff_add_lt (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).1
      (hb'.trans_le (min_le_right _ _))
  obtain ⟨c', hc', hc'q⟩ := exists_between (max_lt hc hb'q)
  have hab' : a ≤ b' := by
    rcases ha with ha | rfl
    · exact (ha.trans hpb').le
    · exact bot_le
  have hcd' : c' ≤ d := by
    rcases hd with hd | rfl
    · exact (hc'q.trans hd).le
    · exact le_top
  refine ⟨a + ((δ : ℝ) : EReal), b' + ((δ : ℝ) : EReal), c', d,
    ⟨?_, ?_, (le_max_right _ _).trans_lt hc', hc'q, hd⟩, ?_⟩
  · rcases ha with ha | rfl
    · exact .inl ((EReal.lt_sub_iff_add_lt (.inl (EReal.coe_ne_bot _))
        (.inl (EReal.coe_ne_top _))).1 ha)
    · exact .inr (EReal.bot_add _)
  · exact (EReal.sub_lt_iff (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).1 hpb'
  · have hbc' : b' + ((δ : ℝ) : EReal) ≤ c' := (le_max_right _ _).trans hc'.le
    rw [rectMeasure_imageModule V δ ((add_le_add hab' le_rfl).trans hbc') hbc' hcd',
      EReal.add_sub_cancel_right, EReal.add_sub_cancel_right]
    exact hV.rectMeasure_le_rectMeasure le_rfl hab' (hb'.le.trans (min_le_left _ _)) hbc
      ((le_max_left _ _).trans hc'.le) hcd' le_rfl

/-- **The diagram of the image module.** Over a field, for a `q`-tame module `V`, the multiplicity
of a point `(p, q)` in the diagram of the image module at the scale `δ` is the multiplicity of
`(p - δ, q)` in the diagram of `V`. -/
theorem rankDiagram_imageModule (hV : IsQTame V) (δ : ℝ≥0) {x y : OffDiag}
    (h : y.val = (x.val.1 - ((δ : ℝ) : EReal), x.val.2)) :
    rankDiagram (imageModule V δ) x = rankDiagram V y := by
  obtain ⟨⟨p, q⟩, hpq⟩ := x
  have hy₁ : y.val.1 = p - ((δ : ℝ) : EReal) := congrArg Prod.fst h
  have hy₂ : y.val.2 = q := congrArg Prod.snd h
  rw [rankDiagram_apply, rankDiagram_apply, hy₁, hy₂]
  refine le_antisymm ?_ ?_
  · -- every rectangle around `(p - δ, q)` bounds a rectangle around `(p, q)` for the image module
    simp only [le_iInf_iff]
    rintro a b c d ⟨ha, hb, hbc, hc, hd⟩
    obtain ⟨a', b', c', d', ⟨ha', hb', hbc', hc', hd'⟩, hle⟩ :=
      exists_rectMeasure_imageModule_le hV δ hpq ha hb hbc hc hd
    exact (iInf_le_of_le a' <| iInf_le_of_le b' <| iInf_le_of_le c' <| iInf_le_of_le d' <|
      iInf_le_of_le ⟨ha', hb', hbc', hc', hd'⟩ le_rfl).trans hle
  · -- every rectangle around `(p, q)` moves by `δ` to the left to a rectangle around `(p - δ, q)`
    simp only [le_iInf_iff]
    rintro a b c d ⟨ha, hb, hbc, hc, hd⟩
    have hab : a ≤ b := by
      rcases ha with ha | rfl
      · exact (ha.trans hb).le
      · exact bot_le
    have hcd : c ≤ d := by
      rcases hd with hd | rfl
      · exact (hc.trans hd).le
      · exact le_top
    rw [rectMeasure_imageModule V δ (hab.trans hbc.le) hbc.le hcd]
    refine iInf_le_of_le (a - ((δ : ℝ) : EReal)) <| iInf_le_of_le (b - ((δ : ℝ) : EReal)) <|
      iInf_le_of_le c <| iInf_le_of_le d <| iInf_le_of_le ⟨?_, sub_coe_lt_sub_coe hb _,
        (sub_coe_le_self b δ).trans_lt hbc, hc, hd⟩ le_rfl
    rcases ha with ha | rfl
    · exact .inl (sub_coe_lt_sub_coe ha _)
    · exact .inr (EReal.bot_sub _)

/-- Moving the first coordinate of a point of the extended plane down by `δ` moves it by at most
`δ`. -/
private theorem edist_sub_coe_le (e : EReal) (δ : ℝ≥0) : edist (e - ((δ : ℝ) : EReal)) e ≤ δ := by
  induction e using EReal.rec with
  | bot => simp [EReal.bot_sub]
  | top => simp
  | coe e => simp [← EReal.coe_sub, ENNReal.ofReal_coe_nnreal]

/-- A point `(b, d)` of the extended plane with `d ≤ b + δ` is within `δ` of the diagonal. -/
private theorem diagDist_le_of_le_add {x : OffDiag} {δ : ℝ≥0}
    (h : x.val.2 ≤ x.val.1 + ((δ : ℝ) : EReal)) : diagDist x ≤ δ := by
  obtain ⟨⟨b, d⟩, hbd⟩ := x
  dsimp only at h hbd
  have hb : b ≠ ⊥ := by
    rintro rfl
    rw [EReal.bot_add, le_bot_iff] at h
    exact hbd.ne_bot h
  lift b to ℝ using ⟨hbd.ne_top, hb⟩
  have hd : d ≠ ⊤ := ne_top_of_le_ne_top (by simp [← EReal.coe_add]) h
  lift d to ℝ using ⟨hd, hbd.ne_bot⟩
  rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h
  rw [diagDist_eq_ofReal rfl rfl, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (by linarith [EReal.coe_lt_coe_iff.1 hbd, δ.coe_nonneg])

/-- **The image module is close to the module in bottleneck distance.** Over a field, the diagrams
of a `q`-tame module and of its image module at the scale `δ` are within `δ` in bottleneck
distance: each point `(p, q)` of the diagram of `V` with `p + δ < q` is matched with the point
`(p + δ, q)` of the diagram of the image module, and every other point of the diagram of `V` is
within `δ` of the diagonal. -/
theorem bottleneckDist_rankDiagram_imageModule_le (hV : IsQTame V) (δ : ℝ≥0) :
    bottleneckDist (rankDiagram V) (rankDiagram (imageModule V δ)) ≤ δ := by
  -- the point of the diagram of `V` corresponding to a point of the diagram of the image module
  let sh (x : OffDiag) : OffDiag :=
    ⟨(x.val.1 - ((δ : ℝ) : EReal), x.val.2), (sub_coe_le_self _ δ).trans_lt x.property⟩
  have hsh (x : OffDiag) : rankDiagram (imageModule V δ) x = rankDiagram V (sh x) :=
    rankDiagram_imageModule hV δ rfl
  have hinj : Function.Injective sh := fun x x' hxx' ↦ by
    have h := congrArg (fun y : OffDiag ↦ (y.val.1 + ((δ : ℝ) : EReal), y.val.2)) hxx'
    simp only [sh, EReal.sub_add_cancel] at h
    exact Subtype.ext h
  let r (y : (rankDiagram V).Pt) (x : (rankDiagram (imageModule V δ)).Pt) : Prop :=
    y.point = sh x.point ∧ y.index = x.index
  let M : Matching (rankDiagram V) (rankDiagram (imageModule V δ)) :=
    PEquiv.ofRel r
      (fun _ _ _ h h' ↦ Diagram.Pt.ext (hinj (h.1.symm.trans h'.1)) (h.2.symm.trans h'.2))
      (fun _ _ _ h h' ↦ Diagram.Pt.ext (h.1.trans h'.1.symm) (h.2.trans h'.2.symm))
  refine (bottleneckDist_le_cost M).trans (Matching.cost_le_iff.2 ⟨fun y x hyx ↦ ?_,
    fun y hy ↦ ?_, fun x hx ↦ ?_⟩)
  · -- matched points differ by `δ` in the first coordinate
    obtain ⟨hyx, -⟩ := PEquiv.ofRel_eq_some_iff.1 hyx
    rw [hyx, pointDist_def]
    exact max_le (edist_sub_coe_le _ δ) (by simp [sh])
  · -- an unmatched point of the diagram of `V` is within `δ` of the diagonal
    refine diagDist_le_of_le_add (not_lt.1 fun hlt ↦ ?_)
    let x' : OffDiag := ⟨(y.point.val.1 + ((δ : ℝ) : EReal), y.point.val.2), hlt⟩
    have hx' : sh x' = y.point := Subtype.ext (by simp [sh, x', EReal.add_sub_cancel_right])
    exact PEquiv.ofRel_eq_none_iff.1 hy ⟨x', y.index, by rw [hsh, hx']; exact y.index_lt⟩
      ⟨hx'.symm, rfl⟩
  · -- every point of the diagram of the image module is matched
    rw [PEquiv.symm_ofRel, PEquiv.ofRel_eq_none_iff] at hx
    exact (hx ⟨sh x.point, x.index, by rw [← hsh]; exact x.index_lt⟩ ⟨rfl, rfl⟩).elim

end Field

end TauCeti
