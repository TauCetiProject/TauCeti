/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.BorderedHolomorphic.Glue.ReversingSeam
public import TauCeti.Geometry.Manifold.Complex.ClosedUpperHalfPlane
public import TauCeti.Topology.Category.TopCat.ClosedEmbedding

/-!
# Local complex charts on a boundary pushout

Choose upper half-plane charts on the original pieces of a topological pushout. If the
identification of their real chart boundaries reverses orientation and is real analytic, then
`exists_analytic_seam_chart` constructs one complex chart on the actual pushout near the chosen seam
point. Its two inverse formulas use the original sheet inclusions and the holomorphic extension of
the given seam identification.
-/

public section

noncomputable section

open CategoryTheory Complex Filter Function Limits Set Topology TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.BorderedHolomorphicGlue

variable {S X Y P : TopCat} {f : S ⟶ X} {g : S ⟶ Y} {j : X ⟶ P} {k : Y ⟶ P}

section Pushout

variable (W : TopologicalSpace.Opens ℂ)

/-- The closed upper portion of the common complex seam chart. -/
private abbrev seamUpper : Set W := {z | 0 ≤ (z : ℂ).im}

/-- The closed lower portion of the common complex seam chart. -/
private abbrev seamLower : Set W := {z | (z : ℂ).im ≤ 0}

/-- The two native half-chart inverses, read in a common complex coordinate, define a map to
one actual topological pushout. -/
private def sewnMap (l : seamUpper W → X) (r : seamLower W → Y) (z : W) : P :=
  if hz : 0 ≤ (z : ℂ).im then j (l ⟨z, hz⟩) else k (r ⟨z, (le_of_not_ge hz)⟩)

private theorem sewnMap_upper {W : TopologicalSpace.Opens ℂ}
    (l : seamUpper W → X) (r : seamLower W → Y) (a : seamUpper W) :
    sewnMap (j := j) (k := k) W l r a.val = j (l a) := dite_eq_left a.property

private theorem sewnMap_lower {W : TopologicalSpace.Opens ℂ}
    (l : seamUpper W → X) (r : seamLower W → Y)
    (he : ∀ z : W, (z : ℂ).im = 0 → ∀ (a : seamUpper W) (b : seamLower W),
      a.val = z → b.val = z → j (l a) = k (r b)) (b : seamLower W) :
    sewnMap (j := j) (k := k) W l r b.val = k (r b) := by
  have hle := b.property
  unfold sewnMap
  split
  next hz => exact he b.val (le_antisymm hle hz) ⟨b.val, hz⟩ b rfl rfl
  next => rfl

private theorem preimage_sewnMap_image_left (hj : Injective j)
    (l : seamUpper W → X) (r : seamLower W → Y)
    (hR : ∀ b : seamLower W, k (r b) ∈ range j ↔ (b.val : ℂ).im = 0)
    (he : ∀ z : W, (z : ℂ).im = 0 → ∀ (a : seamUpper W) (b : seamLower W),
      a.val = z → b.val = z → j (l a) = k (r b)) (U : Set W) :
    j ⁻¹' (sewnMap (j := j) (k := k) W l r '' U) = l '' (Subtype.val ⁻¹' U) := by
  ext x
  constructor
  · rintro ⟨a, ha, ha'⟩
    rcases le_or_gt 0 (a : ℂ).im with hz | hz
    · have hh := sewnMap_upper (j := j) (k := k) l r ⟨a, hz⟩
      exact ⟨⟨a, hz⟩, ha, hj (hh.symm.trans ha')⟩
    · have hh := sewnMap_lower l r he ⟨a, hz.le⟩
      exact (hz.ne ((hR ⟨a, hz.le⟩).1 ⟨x, ha'.symm.trans hh⟩)).elim
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a.val, ha, sewnMap_upper l r a⟩

private theorem preimage_sewnMap_image_right (hk : Injective k)
    (l : seamUpper W → X) (r : seamLower W → Y)
    (hL : ∀ a : seamUpper W, j (l a) ∈ range k ↔ (a.val : ℂ).im = 0)
    (he : ∀ z : W, (z : ℂ).im = 0 → ∀ (a : seamUpper W) (b : seamLower W),
      a.val = z → b.val = z → j (l a) = k (r b)) (U : Set W) :
    k ⁻¹' (sewnMap (j := j) (k := k) W l r '' U) = r '' (Subtype.val ⁻¹' U) := by
  ext x
  constructor
  · rintro ⟨a, ha, ha'⟩
    rcases le_or_gt (a : ℂ).im 0 with hz | hz
    · have hh := sewnMap_lower l r he ⟨a, hz⟩
      exact ⟨⟨a, hz⟩, ha, hk (hh.symm.trans ha')⟩
    · have hh := sewnMap_upper (j := j) (k := k) l r ⟨a, hz.le⟩
      exact (hz.ne' ((hL ⟨a, hz.le⟩).1 ⟨x, ha'.symm.trans hh⟩)).elim
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a.val, ha, sewnMap_lower l r he a⟩

/-- Sewing two compatible half-chart inverses gives an actual open complex chart patch in
`P`. The seam conditions ensure the neighbourhood is saturated for the topological pushout. -/
private theorem isOpenEmbedding_sewnMap (p : IsPushout f g j k)
    (hj : Function.Injective j) (hk : Function.Injective k)
    (l : seamUpper W → X) (r : seamLower W → Y)
    (hl : IsOpenEmbedding l) (hr : IsOpenEmbedding r)
    (hL : ∀ a : seamUpper W, j (l a) ∈ range k ↔ (a.val : ℂ).im = 0)
    (hR : ∀ b : seamLower W, k (r b) ∈ range j ↔ (b.val : ℂ).im = 0)
    (he : ∀ z : W, (z : ℂ).im = 0 → ∀ (a : seamUpper W) (b : seamLower W),
      a.val = z → b.val = z → j (l a) = k (r b)) :
    IsOpenEmbedding (sewnMap (j := j) (k := k) W l r) := by
  let F := sewnMap (j := j) (k := k) W l r
  have hFu (a : seamUpper W) : F a.val = j (l a) := sewnMap_upper l r a
  have hFd (b : seamLower W) : F b.val = k (r b) := sewnMap_lower l r he b
  have him : Continuous (fun z : W ↦ (z : ℂ).im) :=
    Complex.continuous_im.comp continuous_subtypeVal
  have hu : IsClosed (seamUpper W) := isClosed_le continuous_const him
  have hd : IsClosed (seamLower W) := isClosed_le him continuous_const
  have hFu' : ContinuousOn F (seamUpper W) := continuousOn_iff_continuous_domRestrict.2
    ((j.hom.continuous.comp hl.continuous).congr fun a ↦ (hFu a).symm)
  have hFd' : ContinuousOn F (seamLower W) := continuousOn_iff_continuous_domRestrict.2
    ((k.hom.continuous.comp hr.continuous).congr fun a ↦ (hFd a).symm)
  have hcover : seamUpper W ∪ seamLower W = univ := eq_univ_of_forall fun z ↦ le_total 0 (z : ℂ).im
  have hFcont : Continuous F := continuousOn_univ.1 (hcover ▸ hFu'.union_of_isClosed hFd' hu hd)
  have preL := preimage_sewnMap_image_left W hj l r hR he
  have preR := preimage_sewnMap_image_right W hk l r hL he
  have hFinj : Function.Injective F := by
    intro a b hab
    have hab' : F b ∈ F '' ({a} : Set W) := ⟨a, rfl, hab⟩
    rcases le_total 0 (b : ℂ).im with hb | hb
    · rw [hFu ⟨b, hb⟩] at hab'
      have hh : l ⟨b, hb⟩ ∈ j ⁻¹' (F '' ({a} : Set W)) := hab'
      rw [preL] at hh
      obtain ⟨t, ht, hEq⟩ := hh
      have hta : t.val = a := ht
      exact hta.symm.trans (congrArg Subtype.val (hl.injective hEq))
    · rw [hFd ⟨b, hb⟩] at hab'
      have hh : r ⟨b, hb⟩ ∈ k ⁻¹' (F '' ({a} : Set W)) := hab'
      rw [preR] at hh
      obtain ⟨t, ht, hEq⟩ := hh
      have hta : t.val = a := ht
      exact hta.symm.trans (congrArg Subtype.val (hr.injective hEq))
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hFcont hFinj fun U hU ↦ ?_
  rw [← isClosed_compl_iff, TauCeti.TopCat.isClosed_iff_of_isPushout p, preimage_compl,
    preimage_compl, preL U, preR U]
  exact ⟨(hl.isOpenMap _ (hU.preimage continuous_subtypeVal)).isClosed_compl,
    (hr.isOpenMap _ (hU.preimage continuous_subtypeVal)).isClosed_compl⟩

end Pushout

section Coordinates

variable {W : Opens ℂ}

/-- On the first sheet the common seam coordinate is the original upper half-plane coordinate. -/
private def leftSeamCoordinate (z : seamUpper W) : ClosedUpperHalfPlane := ⟨z.val, z.property⟩

private theorem isOpenEmbedding_leftSeamCoordinate :
    IsOpenEmbedding (leftSeamCoordinate (W := W)) := by
  have h₁ : IsEmbedding (fun z : seamUpper W ↦ ((z.val : W) : ℂ)) :=
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  refine ⟨h₁.codRestrict {z : ℂ | 0 ≤ z.im} (fun z ↦ z.property), ?_⟩
  have he : range (leftSeamCoordinate (W := W)) =
      (Subtype.val : ClosedUpperHalfPlane → ℂ) ⁻¹' W := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      exact w.val.property
    · intro hz
      exact ⟨⟨⟨z.val, hz⟩, z.property⟩, Subtype.ext rfl⟩
  rw [he]
  exact W.isOpen.preimage continuous_subtypeVal

variable (E : OpenPartialHomeomorph ℂ ℂ) (hW : (W : Set ℂ) ⊆ E.target)
  (hflip : ∀ z ∈ E.source, 0 < (E z).im ↔ z.im < 0)

/-- On the strict lower side the original coordinate of the second sheet is the inverse of the
actual reversing holomorphic chart. At the seam the inverse is the original real identification. -/
private def rightSeamCoordinate (z : seamLower W) : ClosedUpperHalfPlane :=
  ⟨E.symm z.val, by
    have hz := hW z.val.property
    have hh := hflip _ (E.map_target hz)
    rw [E.right_inv hz] at hh
    exact le_of_not_gt (fun h ↦ (not_lt_of_ge z.property) (hh.2 h))⟩

private theorem isOpenEmbedding_rightSeamCoordinate :
    IsOpenEmbedding (rightSeamCoordinate E hW hflip) := by
  let w : seamLower W → E.target := fun z ↦ ⟨z.val, hW z.val.property⟩
  have h₁ : IsEmbedding (fun z : seamLower W ↦ ((z.val : W) : ℂ)) :=
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hw : IsEmbedding w := h₁.codRestrict _ _
  have h₂ : IsEmbedding (fun z : seamLower W ↦ E.symm (z.val : ℂ)) :=
    E.symm.isEmbedding_restrict.comp hw
  have hnonneg (z : seamLower W) : 0 ≤ (E.symm (z.val : ℂ)).im :=
    (rightSeamCoordinate E hW hflip z).property
  refine ⟨h₂.codRestrict {z : ℂ | 0 ≤ z.im} hnonneg, ?_⟩
  have he : range (rightSeamCoordinate E hW hflip) =
      (Subtype.val : ClosedUpperHalfPlane → ℂ) ⁻¹' (E.source ∩ E ⁻¹' W) := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      have ht := hW w.val.property
      have hsource := E.map_target ht
      refine ⟨hsource, ?_⟩
      -- The preimage defining the target reads the original coordinate through E.
      change E (E.symm (w.val : ℂ)) ∈ (W : Set ℂ)
      rw [E.right_inv ht]
      exact w.val.property
    · intro hz
      have hzle : (E z).im ≤ 0 := le_of_not_gt
        (fun h ↦ (not_lt_of_ge z.property) ((hflip _ hz.1).1 h))
      exact ⟨⟨⟨E z, hz.2⟩, hzle⟩, Subtype.ext (E.left_inv hz.1)⟩
  rw [he]
  exact (E.continuousOn.isOpen_inter_preimage E.open_source W.isOpen).preimage continuous_subtypeVal

private theorem isOpenEmbedding_comp_chart_inverse {T A : Type*} [TopologicalSpace T]
    [TopologicalSpace A] (φ : OpenPartialHomeomorph T ClosedUpperHalfPlane)
    (c : A → ClosedUpperHalfPlane) (hc : IsOpenEmbedding c) (ht : ∀ a, c a ∈ φ.target) :
    IsOpenEmbedding (φ.symm ∘ c) := by
  have hc' : IsOpenEmbedding fun a ↦ (⟨c a, ht a⟩ : φ.target) :=
    IsOpenEmbedding.of_comp _ φ.open_target.isOpenEmbedding_subtypeVal hc
  exact φ.symm.isOpenEmbedding_restrict.comp hc'

/-- From the original half-plane charts and one reversing holomorphic reading, build the complex
chart on the actual topological pushout. The two strict sides are the actual input sheet maps;
only the common seam points are identified. -/
private theorem exists_seam_complex_chart [Nonempty W] (p : IsPushout f g j k)
    (hj : Injective j) (hk : Injective k) (φ : OpenPartialHomeomorph X ClosedUpperHalfPlane)
    (ψ : OpenPartialHomeomorph Y ClosedUpperHalfPlane)
    (hφ : ∀ a : seamUpper W, leftSeamCoordinate a ∈ φ.target)
    (hψ : ∀ b : seamLower W, rightSeamCoordinate E hW hflip b ∈ ψ.target)
    (hL : ∀ a : seamUpper W, j (φ.symm (leftSeamCoordinate a)) ∈ range k ↔ (a.val : ℂ).im = 0)
    (hR : ∀ b : seamLower W, k (ψ.symm (rightSeamCoordinate E hW hflip b)) ∈ range j ↔
      (b.val : ℂ).im = 0)
    (he : ∀ z : W, (z : ℂ).im = 0 → ∀ (a : seamUpper W) (b : seamLower W),
      a.val = z → b.val = z → j (φ.symm (leftSeamCoordinate a)) =
        k (ψ.symm (rightSeamCoordinate E hW hflip b))) :
    ∃ c : OpenPartialHomeomorph P ℂ, c.target = (W : Set ℂ) ∧
      (∀ a : seamUpper W, c.symm (a.val : ℂ) = j (φ.symm (leftSeamCoordinate a))) ∧
      ∀ b : seamLower W, c.symm (b.val : ℂ) = k (ψ.symm (rightSeamCoordinate E hW hflip b)) := by
  let l := φ.symm ∘ leftSeamCoordinate (W := W)
  let r := ψ.symm ∘ rightSeamCoordinate E hW hflip
  have hl : IsOpenEmbedding l :=
    isOpenEmbedding_comp_chart_inverse φ _ isOpenEmbedding_leftSeamCoordinate hφ
  have hr : IsOpenEmbedding r := isOpenEmbedding_comp_chart_inverse ψ _
    (isOpenEmbedding_rightSeamCoordinate E hW hflip) hψ
  let F := sewnMap (j := j) (k := k) W l r
  have hF : IsOpenEmbedding F := isOpenEmbedding_sewnMap W p hj hk l r hl hr hL hR he
  let F' := hF.toOpenPartialHomeomorph F
  let W' := W.openPartialHomeomorphSubtypeCoe (by infer_instance)
  let c := F'.symm.trans W'
  have htar : c.target = (W : Set ℂ) := by
    simp [c, F', W']
  have hval (z : W) : c.symm (z : ℂ) = F z := by
    -- Compute the inverse composite using the two actual open embeddings.
    change F' ((W').symm (z : ℂ)) = F z
    have h := W'.left_inv (x := z) (by simp [W'])
    -- The open-set chart of W is its subtype inclusion.
    change (W').symm (z : ℂ) = z at h
    rw [h, IsOpenEmbedding.toOpenPartialHomeomorph_apply]
  refine ⟨c, htar, fun a ↦ (hval a.val).trans ?_, fun b ↦ (hval b.val).trans ?_⟩
  · exact sewnMap_upper l r a
  · exact sewnMap_lower l r he b

end Coordinates

open ClosedUpperHalfPlane

private structure SeamChartConditions
    (φ : OpenPartialHomeomorph X ClosedUpperHalfPlane)
    (ψ : OpenPartialHomeomorph Y ClosedUpperHalfPlane) (E : OpenPartialHomeomorph ℂ ℂ)
    (z : ℂ) : Prop where
  mem_target : z ∈ E.target
  left_mem : fold z ∈ φ.target
  right_mem : fold (E.symm z) ∈ ψ.target
  left_range : j (φ.symm (fold z)) ∈ range k ↔ (fold z : ℂ).im = 0
  right_range :
    k (ψ.symm (fold (E.symm z))) ∈ range j ↔ (fold (E.symm z) : ℂ).im = 0
  seam_eq : z.im = 0 → j (φ.symm (fold z)) = k (ψ.symm (fold (E.symm z)))

private theorem eventually_seam_chart_conditions
    (φ : OpenPartialHomeomorph X ClosedUpperHalfPlane)
    (ψ : OpenPartialHomeomorph Y ClosedUpperHalfPlane)
    (q : OpenPartialHomeomorph ℝ ℝ) {a : ℝ} (ha : a ∈ q.source)
    (E : OpenPartialHomeomorph ℂ ℂ) (hEb : (q a : ℂ) ∈ E.target)
    (hEba : E.symm (q a : ℂ) = (a : ℂ))
    (hEinv : ∀ᶠ (y : ℝ) in 𝓝 (q a), E.symm (y : ℂ) = (q.symm y : ℂ))
    (hφ : ClosedUpperHalfPlane.ofReal (q a) ∈ φ.target)
    (hψ : ClosedUpperHalfPlane.ofReal a ∈ ψ.target)
    (hL : ∀ᶠ u in 𝓝 (ClosedUpperHalfPlane.ofReal (q a)),
      j (φ.symm u) ∈ range k ↔ (u : ℂ).im = 0)
    (hR : ∀ᶠ u in 𝓝 (ClosedUpperHalfPlane.ofReal a),
      k (ψ.symm u) ∈ range j ↔ (u : ℂ).im = 0)
    (hreal : ∀ᶠ (x : ℝ) in 𝓝 a,
      j (φ.symm (ClosedUpperHalfPlane.ofReal (q x))) = k (ψ.symm (ClosedUpperHalfPlane.ofReal x))) :
    ∀ᶠ z in 𝓝 (q a : ℂ), SeamChartConditions (j := j) (k := k) φ ψ E z := by
  let b := q a
  have hQcont : Tendsto (q.symm : ℝ → ℝ) (𝓝 b) (𝓝 a) := by
    simpa only [b, q.left_inv ha] using (q.continuousAt_symm (q.map_source ha)).tendsto
  have hreal' : ∀ᶠ (y : ℝ) in 𝓝 b,
      j (φ.symm (ClosedUpperHalfPlane.ofReal y)) =
        k (ψ.symm (ClosedUpperHalfPlane.ofReal (q.symm y))) := by
    filter_upwards [hQcont.eventually hreal, q.eventually_right_inverse' ha] with y hy hqRy
    simpa only [hqRy] using hy
  have hfL : Tendsto fold (𝓝 (b : ℂ)) (𝓝 (ClosedUpperHalfPlane.ofReal b)) := by
    simpa only [fold_ofReal] using (continuous_fold.continuousAt (x := (b : ℂ))).tendsto
  have hEba' : E.symm (b : ℂ) = (a : ℂ) := hEba
  have hfR : Tendsto (fold ∘ E.symm) (𝓝 (b : ℂ)) (𝓝 (ClosedUpperHalfPlane.ofReal a)) := by
    have h : Tendsto (fold ∘ E.symm) (𝓝 (b : ℂ)) (𝓝 (fold (E.symm (b : ℂ)))) :=
      continuous_fold.continuousAt.tendsto.comp (E.continuousAt_symm hEb).tendsto
    simpa only [hEba', fold_ofReal] using h
  have hRe : Tendsto re (𝓝 (b : ℂ)) (𝓝 b) := by
    simpa only [ofReal_re] using (continuous_re.continuousAt (x := (b : ℂ))).tendsto
  filter_upwards [E.open_target.mem_nhds hEb, hfL.eventually (φ.open_target.mem_nhds hφ),
    hfR.eventually (ψ.open_target.mem_nhds hψ), hfL.eventually hL, hfR.eventually hR,
    hRe.eventually hreal', hRe.eventually hEinv] with z hz hzt hzt' hzL hzR hzr hzi
  refine ⟨hz, hzt, hzt', hzL, hzR, fun hzero ↦ ?_⟩
  have hEq : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [hzero])
  rw [← hEq, fold_ofReal, hzi, fold_ofReal]
  exact hzr

private theorem exists_seam_chart_on (p : IsPushout f g j k)
    (hj : Injective j) (hk : Injective k) (W : Opens ℂ) [Nonempty W]
    (φ : OpenPartialHomeomorph X ClosedUpperHalfPlane)
    (ψ : OpenPartialHomeomorph Y ClosedUpperHalfPlane) (E : OpenPartialHomeomorph ℂ ℂ)
    (hsign : ∀ z ∈ E.source, (0 < (E z).im ↔ z.im < 0) ∧ ((E z).im = 0 ↔ z.im = 0))
    (hU : ∀ z ∈ (W : Set ℂ), SeamChartConditions (j := j) (k := k) φ ψ E z) :
    ∃ c : OpenPartialHomeomorph P ℂ, c.target = (W : Set ℂ) ∧ c.target ⊆ E.target ∧
      (∀ z ∈ c.target, 0 ≤ z.im → c.symm z = j (φ.symm (fold z))) ∧
      ∀ z ∈ c.target, z.im ≤ 0 → c.symm z = k (ψ.symm (fold (E.symm z))) := by
  have hW : (W : Set ℂ) ⊆ E.target := fun z hz ↦ (hU z hz).mem_target
  have hflip' : ∀ z ∈ E.source, 0 < (E z).im ↔ z.im < 0 := fun z hz ↦ (hsign z hz).1
  have hLdef (z : seamUpper W) : leftSeamCoordinate z = fold (z.val : ℂ) :=
    Subtype.ext (coe_fold_of_im_nonneg z.property).symm
  have hRdef (z : seamLower W) : rightSeamCoordinate E hW hflip' z = fold (E.symm (z.val : ℂ)) :=
    Subtype.ext (coe_fold_of_im_nonneg (rightSeamCoordinate E hW hflip' z).property).symm
  have hφ' (z : seamUpper W) : leftSeamCoordinate z ∈ φ.target := by
    rw [hLdef]
    exact (hU _ z.val.property).left_mem
  have hψ' (z : seamLower W) : rightSeamCoordinate E hW hflip' z ∈ ψ.target := by
    rw [hRdef]
    exact (hU _ z.val.property).right_mem
  have hleft (z : seamUpper W) :
      j (φ.symm (leftSeamCoordinate z)) ∈ range k ↔ (z.val : ℂ).im = 0 := by
    rw [hLdef]
    simpa only [coe_fold_of_im_nonneg z.property] using (hU _ z.val.property).left_range
  have hright (z : seamLower W) :
      k (ψ.symm (rightSeamCoordinate E hW hflip' z)) ∈ range j ↔ (z.val : ℂ).im = 0 := by
    rw [hRdef]
    have hsource := E.map_target (hW z.val.property)
    have hzero := (hsign _ hsource).2
    rw [E.right_inv (hW z.val.property)] at hzero
    have hRz := (hU _ z.val.property).right_range
    have hnonneg : 0 ≤ (E.symm (z.val : ℂ)).im := (rightSeamCoordinate E hW hflip' z).property
    rw [coe_fold_of_im_nonneg hnonneg] at hRz
    exact hRz.trans hzero.symm
  obtain ⟨c, hct, hcL, hcR⟩ := exists_seam_complex_chart
    E hW hflip' p hj hk φ ψ hφ' hψ' hleft hright
    (fun z hz zL zR hLz hRz ↦ by
      rw [hLdef, hRdef, hLz, hRz]
      exact (hU _ z.property).seam_eq hz)
  have hChartL (z : ℂ) (hz : z ∈ c.target) (hzpos : 0 ≤ z.im) :
      c.symm z = j (φ.symm (fold z)) := by
    have hWz : z ∈ (W : Set ℂ) := hct ▸ hz
    let w : seamUpper W := ⟨⟨z, hWz⟩, hzpos⟩
    exact (hcL w).trans (congrArg (fun u ↦ j (φ.symm u)) (hLdef w))
  have hChartR (z : ℂ) (hz : z ∈ c.target) (hzneg : z.im ≤ 0) :
      c.symm z = k (ψ.symm (fold (E.symm z))) := by
    have hWz : z ∈ (W : Set ℂ) := hct ▸ hz
    let w : seamLower W := ⟨⟨z, hWz⟩, hzneg⟩
    exact (hcR w).trans (congrArg (fun u ↦ k (ψ.symm u)) (hRdef w))
  exact ⟨c, hct, hct.symm ▸ hW, hChartL, hChartR⟩

/-- The native half-plane charts of an actual topological pushout sew to a complex chart near
any selected seam point. The hypotheses read the two actual sheet images near their common
boundary and express the original seam identification as a real analytic inverse reading `q`.
The resulting chart exhibits both branch formulas on its entire target. -/
theorem exists_analytic_seam_chart (p : IsPushout f g j k)
    (hj : Injective j) (hk : Injective k)
    (φ : OpenPartialHomeomorph X ClosedUpperHalfPlane)
    (ψ : OpenPartialHomeomorph Y ClosedUpperHalfPlane)
    (q : OpenPartialHomeomorph ℝ ℝ) {a : ℝ} (ha : a ∈ q.source)
    (hq : AnalyticAt ℝ q a) (hs : deriv q a < 0)
    (hφ : ClosedUpperHalfPlane.ofReal (q a) ∈ φ.target)
    (hψ : ClosedUpperHalfPlane.ofReal a ∈ ψ.target)
    (hL : ∀ᶠ u in 𝓝 (ClosedUpperHalfPlane.ofReal (q a)),
      j (φ.symm u) ∈ range k ↔ (u : ℂ).im = 0)
    (hR : ∀ᶠ u in 𝓝 (ClosedUpperHalfPlane.ofReal a),
      k (ψ.symm u) ∈ range j ↔ (u : ℂ).im = 0)
    (hreal : ∀ᶠ (x : ℝ) in 𝓝 a,
      j (φ.symm (ClosedUpperHalfPlane.ofReal (q x))) = k (ψ.symm (ClosedUpperHalfPlane.ofReal x))) :
    ∃ (c : OpenPartialHomeomorph P ℂ) (E : OpenPartialHomeomorph ℂ ℂ),
      E ∈ contDiffGroupoid ω 𝓘(ℂ) ∧ (q a : ℂ) ∈ c.target ∧ c.target ⊆ E.target ∧
      c.symm (q a : ℂ) = j (φ.symm (ClosedUpperHalfPlane.ofReal (q a))) ∧
      (∀ z ∈ c.target, 0 ≤ z.im → c.symm z = j (φ.symm (fold z))) ∧
      (∀ z ∈ c.target, z.im ≤ 0 → ∃ h : 0 ≤ (E.symm z).im,
        c.symm z = k (ψ.symm ⟨E.symm z, h⟩)) ∧
      (∀ᶠ (x : ℝ) in 𝓝 a, E (x : ℂ) = (q x : ℂ)) ∧
      ∀ᶠ (y : ℝ) in 𝓝 (q a), E.symm (y : ℂ) = (q.symm y : ℂ) := by
  obtain ⟨E, hEa, hEab, hE, hEreal, hEinv, -, -, hflip⟩ :=
    exists_biholomorphic_reversing_seam_chart q ha hq hs
  let b := q a
  have hEb : (b : ℂ) ∈ E.target := hEab ▸ E.map_source hEa
  have hEba : E.symm (b : ℂ) = (a : ℂ) := by rw [← hEab, E.left_inv hEa]
  have hevent := eventually_seam_chart_conditions φ ψ q ha E hEb hEba hEinv hφ hψ hL hR hreal
  obtain ⟨U, hU, hoU, hbU⟩ := _root_.eventually_nhds_iff.1 hevent
  let W : Opens ℂ := ⟨U, hoU⟩
  let : Nonempty W := ⟨⟨b, hbU⟩⟩
  obtain ⟨c, hct, hsub, hChartL, hChartR⟩ := exists_seam_chart_on p hj hk W φ ψ E
    (fun z hz ↦ ⟨(hflip z hz).1, (hflip z hz).2.1⟩) hU
  have hcmem : (b : ℂ) ∈ c.target := hct.symm ▸ hbU
  refine ⟨c, E, hE, hcmem, hsub, ?_, hChartL, ?_, hEreal, hEinv⟩
  · simpa only [fold_ofReal] using hChartL _ hcmem (by simp)
  · intro z hz hzneg
    have hzt := hsub hz
    have hs' := (hflip _ (E.map_target hzt)).1
    rw [E.right_inv hzt] at hs'
    have hnonneg : 0 ≤ (E.symm z).im := le_of_not_gt (not_lt_of_ge hzneg ∘ hs'.2)
    refine ⟨hnonneg, ?_⟩
    have hf : fold (E.symm z) = ⟨E.symm z, hnonneg⟩ :=
      Subtype.ext (coe_fold_of_im_nonneg hnonneg)
    simpa only [hf] using hChartR z hz hzneg

end TauCeti.BorderedHolomorphicGlue
