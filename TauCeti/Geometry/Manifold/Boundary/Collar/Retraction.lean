/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Equiv
public import TauCeti.Geometry.Manifold.Boundary.Collar.Global
public import TauCeti.Topology.Homotopy.DeformationRetract
import Mathlib.Topology.UrysohnsLemma

/-!
# Homotopy equivalences of a collar

Let `c : N × [0, 1) → M` be a collar of `f : N → M` (`TauCeti.IsCollar`). Its image is an open
neighbourhood of the image of `f`, and it deformation retracts onto it: the homotopy
`c (x, t) ↦ c (x, s t)`, `s ∈ [0, 1]`, runs from the projection `c (x, t) ↦ f x` to the identity.
So `f`, read as a map into the image of the collar, is a homotopy equivalence
(`TauCeti.IsCollar.homotopyEquivRange`), with homotopy inverse `c (x, t) ↦ x`.

This is how an open collar neighbourhood replaces the boundary of a manifold in homology: for
`N ⊆ M`, the inclusion of pairs `(M, N) → (M, c (N × [0, 1)))` induces isomorphisms on relative
homology, by the five lemma.

If moreover `N` is compact and `M` is Hausdorff, then pushing every point of the collar inward
along its collar line, by an amount that vanishes from depth `1 / 2` on, moves the whole space off
`f(N)`. Concretely, the depth `t` of a point `c (x, t)` is pushed at time `s ∈ [0, 1]` to
`max t (s (1/2 - t))`. This is `t` at time `0` and for `t ≥ 1/2`, never smaller than `t`, and at
time `1` at least `1/4`, so the homotopy sending depth `t` at time `s` to `max t (s (1/2 - t))`
connects the push to the identity without ever moving a point onto `f(N)`. Hence the inclusion of
the complement `M \ f(N)` into `M` is a homotopy equivalence
(`TauCeti.IsCollar.complHomotopyEquiv`), whose homotopy inverse is the push at time `1` and fixes
every point of depth at least `1 / 2`. The push is extended by the identity outside the collar. It
is continuous there because the compact band `c(N × [0, 1/2])` contains every point that can
move and is closed in `M`. That is where compactness of `N` and the Hausdorff property of `M`
are used.

For a closed boundary image in a normal space, the complement inclusion is also a homotopy
equivalence without compactness of `N` (`TauCeti.IsCollar.complHomotopyEquivOfClosedRange`).
Both cases run through one construction: the push with a continuous, spatially varying amount
`ρ`, which is continuous whenever all points it can move lie in a closed set inside the collar, by
extending the push of collar coordinates along the open embedding
(`Topology.IsOpenEmbedding.exists_continuousMap_extend_id`), and which gives the equivalence
through `ContinuousMap.HomotopyEquiv.ofWeakDeformationRetraction`. The compact case is the
constant amount `1`, with the compact band `c (N × [0, 1/2])` as a closed bound on the moved
points; the normal case is a Urysohn cutoff, with its topological support as such a closed bound.
Neither bound need equal the set of points actually moved.

## Main definitions

* `TauCeti.IsCollar.homotopyEquivRange`: the zero slice of a collar is a homotopy equivalence onto
  the image of the collar.
* `TauCeti.IsCollar.complHomotopyEquiv`: the inclusion `M \ f(N) → M` of the complement of a
  collared compact set, as a homotopy equivalence.
* `TauCeti.IsCollar.complHomotopyEquivOfClosedRange`: the complement inclusion for a closed
  collared set in a normal space, without a compact parameter space.
* `TauCeti.IsCollar.homotopyEquivOfRangeEq`: an embedding onto `M \ f(N)`, such as the interior
  of a compact manifold with collared boundary, as a homotopy equivalence.

## Main results

* `TauCeti.IsCollar.coe_complHomotopyEquiv`: the homotopy equivalence `M \ f(N) ≃ₕ M` is the
  inclusion.
* `TauCeti.IsCollar.coe_complHomotopyEquiv_symm_apply`: its homotopy inverse sends `c (x, t)` to
  `c (x, max t (1/2 - t))`, so it fixes the points of the collar of depth at least `1 / 2`
  (`TauCeti.IsCollar.coe_complHomotopyEquiv_symm_apply_of_le`), and
  `TauCeti.IsCollar.coe_complHomotopyEquiv_symm_apply_of_notMem_range`: it fixes the points outside
  the collar.
* `TauCeti.IsCollar.coe_complHomotopyEquivOfClosedRange`: the closed-range equivalence is the
  inclusion, and its homotopy inverse fixes the points outside the collar
  (`TauCeti.IsCollar.coe_complHomotopyEquivOfClosedRange_symm_apply_of_notMem_range`) and the
  points of the collar of depth at least `1 / 2`
  (`TauCeti.IsCollar.coe_complHomotopyEquivOfClosedRange_symm_apply_of_le`), whatever cutoff the
  construction chose. On the boundary the inverse sends `f x` to depth `1 / 2`
  (`TauCeti.IsCollar.coe_complHomotopyEquivOfClosedRange_symm_apply`), also independently of the
  cutoff.
-/

public section

open Set Topology unitInterval

namespace TauCeti

namespace IsCollar

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {f : N → M}
  {c : N × Ico (0 : ℝ) 1 → M}

/-- Scaling the depth of a point of `N × [0, 1)` by a time `s ∈ [0, 1]`:
`(s, (x, t)) ↦ (x, s t)`. -/
private def scaleDepth : C(unitInterval × (N × Ico (0 : ℝ) 1), N × Ico (0 : ℝ) 1) :=
  ⟨fun q ↦ (q.2.1, ⟨q.1 * q.2.2, mul_nonneg q.1.property.1 q.2.2.property.1,
    (mul_le_of_le_one_left q.2.2.property.1 q.1.property.2).trans_lt q.2.2.property.2⟩),
        by fun_prop⟩

variable (h : IsCollar f c)
include h

/-- A collar is a homeomorphism onto its image. -/
private noncomputable def rangeHomeomorph : N × Ico (0 : ℝ) 1 ≃ₜ range c :=
  h.isOpenEmbedding.isEmbedding.toHomeomorph

private theorem rangeHomeomorph_apply (p : N × Ico (0 : ℝ) 1) :
    h.rangeHomeomorph p = ⟨c p, p, rfl⟩ :=
  Subtype.ext (h.isOpenEmbedding.isEmbedding.toHomeomorph_apply_coe p)

/-- The zero slice of a collar, as a map into the image of the collar. -/
private def toRange : C(N, range c) :=
  ⟨fun x ↦ ⟨f x, h.range_subset_range ⟨x, rfl⟩⟩, h.continuous.subtype_mk _⟩

/-- The projection of the image of a collar onto the first coordinate, `c (x, t) ↦ x`. -/
private noncomputable def ofRange : C(range c, N) :=
  ⟨fun z ↦ (h.rangeHomeomorph.symm z).1, by fun_prop⟩

/-- The projection `c (x, t) ↦ x` undoes the zero slice. -/
private theorem ofRange_toRange (x : N) : h.ofRange (h.toRange x) = x := by
  have hx : h.toRange x = h.rangeHomeomorph (x, ⟨0, by norm_num⟩) := by
    rw [h.rangeHomeomorph_apply]
    exact Subtype.ext (h.apply_zero x).symm
  simp [ofRange, hx]

/-- The homotopy of the image of a collar that pushes `c (x, t)` to `c (x, s t)`, from the
projection onto the zero slice at `s = 0` to the identity at `s = 1`. -/
private noncomputable def rangeHomotopy :
    (h.toRange.comp h.ofRange).Homotopy (ContinuousMap.id (range c)) where
  toFun p := h.rangeHomeomorph (scaleDepth (p.1, h.rangeHomeomorph.symm p.2))
  continuous_toFun := by fun_prop
  map_zero_left z := Subtype.ext <| by
    simp [rangeHomeomorph_apply, toRange, ofRange, scaleDepth, ← h.apply_zero]
  map_one_left z := by simp [scaleDepth]

/-- **The image of a collar deformation retracts onto its zero slice.** The zero slice `f`, read
as a map into the image of the collar, is a homotopy equivalence. Its homotopy inverse sends
`c (x, t)` to `x`, and the homotopy to the identity pushes `c (x, t)` to `c (x, s t)`. -/
noncomputable def homotopyEquivRange : ContinuousMap.HomotopyEquiv N (range c) where
  toFun := h.toRange
  invFun := h.ofRange
  left_inv := by
    have hid : h.ofRange.comp h.toRange = ContinuousMap.id N :=
      ContinuousMap.ext h.ofRange_toRange
    rw [hid]
  right_inv := ⟨h.rangeHomotopy⟩

/-- The homotopy equivalence of a collar is its zero slice. -/
@[simp]
theorem coe_homotopyEquivRange_apply (x : N) : (h.homotopyEquivRange x : M) = f x :=
  (rfl)

/-- The homotopy inverse of the homotopy equivalence of a collar sends `c (x, t)` to `x`. -/
@[simp]
theorem homotopyEquivRange_symm_apply (p : N × Ico (0 : ℝ) 1) :
    h.homotopyEquivRange.symm ⟨c p, p, rfl⟩ = p.1 := by
  rw [← h.rangeHomeomorph_apply]
  exact congrArg Prod.fst (h.rangeHomeomorph.symm_apply_apply p)

end IsCollar


namespace IsCollar

section PushCoord

variable {N : Type*}

/-- The inward push of collar coordinates at time `s`: the depth `t` becomes `max t (s (1/2 - t))`,
which is `t` at time `0` and from depth `1/2` on, and at least `1/4` at time `1`. -/
private noncomputable def pushCoord (s : I) (p : N × Ico (0 : ℝ) 1) : N × Ico (0 : ℝ) 1 :=
  (p.1, ⟨max p.2 (s * (1 / 2 - p.2)), le_max_of_le_left p.2.property.1, max_lt p.2.property.2 (by
    nlinarith [mul_nonneg s.property.1 p.2.property.1, s.property.2])⟩)

private theorem continuous_pushCoord [TopologicalSpace N] :
    Continuous fun q : I × (N × Ico (0 : ℝ) 1) ↦ pushCoord q.1 q.2 := by
  unfold pushCoord
  fun_prop

private theorem coe_pushCoord_snd (s : I) (p : N × Ico (0 : ℝ) 1) :
    ((pushCoord s p).2 : ℝ) = max (p.2 : ℝ) (s * (1 / 2 - (p.2 : ℝ))) :=
  rfl

private theorem pushCoord_zero (p : N × Ico (0 : ℝ) 1) : pushCoord 0 p = p :=
  Prod.ext rfl (Subtype.ext (by simp [coe_pushCoord_snd, p.2.property.1]))

private theorem pushCoord_of_le (s : I) {p : N × Ico (0 : ℝ) 1} (hp : 1 / 2 ≤ (p.2 : ℝ)) :
    pushCoord s p = p :=
  Prod.ext rfl (Subtype.ext (max_eq_left (by
    nlinarith [s.property.1, p.2.property.1])))

private theorem le_pushCoord (s : I) (p : N × Ico (0 : ℝ) 1) :
    (p.2 : ℝ) ≤ (pushCoord s p).2 :=
  le_max_left _ _

/-- At time `1` the push leaves depth `0`. -/
private theorem pos_pushCoord_one (p : N × Ico (0 : ℝ) 1) : 0 < ((pushCoord 1 p).2 : ℝ) := by
  have h₁ := le_max_left (p.2 : ℝ) (1 * (1 / 2 - p.2))
  have h₂ := le_max_right (p.2 : ℝ) (1 * (1 / 2 - p.2))
  rw [coe_pushCoord_snd]
  push_cast at h₁ h₂ ⊢
  linarith

end PushCoord

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {f : N → M}
  {c : N × Ico (0 : ℝ) 1 → M}

/-- The inward push of the whole space at time `s`: the push of collar coordinates on the image of
the collar, extended by the identity. -/
private noncomputable def push (c : N × Ico (0 : ℝ) 1 → M) (q : I × M) : M :=
  Function.extend c (fun p ↦ c (pushCoord q.1 p)) id q.2

omit [TopologicalSpace M] [TopologicalSpace N] in
private theorem push_of_notMem_range (s : I) {x : M} (hx : x ∉ range c) : push c (s, x) = x :=
  Function.extend_apply' _ _ _ fun ⟨p, hp⟩ ↦ hx ⟨p, hp⟩

variable (hc : IsCollar f c)
include hc

private theorem push_apply (s : I) (p : N × Ico (0 : ℝ) 1) :
    push c (s, c p) = c (pushCoord s p) :=
  hc.isOpenEmbedding.injective.extend_apply _ _ p

private theorem push_zero (x : M) : push c (0, x) = x := by
  by_cases hx : x ∈ range c
  · obtain ⟨p, rfl⟩ := hx
    rw [hc.push_apply, pushCoord_zero]
  · exact push_of_notMem_range 0 hx

/-- Outside the part `c(N × [0, 1/2])` of the collar, the push is the identity. -/
private theorem push_of_notMem_image (s : I) {x : M}
    (hx : x ∉ c '' {p | (p.2 : ℝ) ≤ 1 / 2}) : push c (s, x) = x := by
  by_cases hxc : x ∈ range c
  · obtain ⟨p, rfl⟩ := hxc
    rw [hc.push_apply, pushCoord_of_le s (le_of_lt (not_le.1 fun h ↦ hx ⟨p, h, rfl⟩))]
  · exact push_of_notMem_range s hxc

/-- A point outside the collar is not on the boundary `f(N)`. -/
private theorem notMem_range_of_notMem_range_collar {x : M} (hx : x ∉ range c) : x ∉ range f :=
  fun h ↦ hx (hc.range_subset_range h)

/-- The push never moves a point onto the boundary `f(N)`. -/
private theorem push_notMem_range (s : I) {x : M} (hx : x ∉ range f) :
    push c (s, x) ∉ range f := by
  by_cases hxc : x ∈ range c
  · obtain ⟨p, rfl⟩ := hxc
    rw [hc.push_apply]
    intro hmem
    have hp : (p.2 : ℝ) = 0 := le_antisymm
      ((le_pushCoord s p).trans ((hc.apply_mem_range_iff).1 hmem).le) p.2.property.1
    refine hx ⟨p.1, ?_⟩
    rw [← hc.apply_zero]
    exact congrArg c (Prod.ext rfl (Subtype.ext hp.symm))
  · rw [push_of_notMem_range s hxc]
    exact hc.notMem_range_of_notMem_range_collar hxc

/-- At time `1` the push moves every point off the boundary `f(N)`. -/
private theorem push_one_notMem_range (x : M) : push c (1, x) ∉ range f := by
  by_cases hxc : x ∈ range c
  · obtain ⟨p, rfl⟩ := hxc
    rw [hc.push_apply]
    exact fun hmem ↦ (pos_pushCoord_one p).ne' ((hc.apply_mem_range_iff).1 hmem)
  · rw [push_of_notMem_range 1 hxc]
    exact hc.notMem_range_of_notMem_range_collar hxc

/-! ### The weighted push -/

/-- The inward push with a continuous, spatially varying amount. -/
private noncomputable def weightedPush (ρ : C(M, I)) (q : I × M) : M :=
  push c (q.1 * ρ q.2, q.2)

private theorem weightedPush_zero (ρ : C(M, I)) (x : M) :
    weightedPush (c := c) ρ (0, x) = x := by
  simp only [weightedPush, zero_mul, hc.push_zero]

/-- At time one the weighted push leaves the collared set, provided the amount is one there. -/
private theorem weightedPush_one_notMem_range (ρ : C(M, I)) (hρ₁ : EqOn ρ 1 (range f)) (x : M) :
    weightedPush (c := c) ρ (1, x) ∉ range f := by
  by_cases hx : x ∈ range f
  · simp only [weightedPush, hρ₁ hx, one_mul]
    exact hc.push_one_notMem_range x
  · exact hc.push_notMem_range _ hx

/-- **The weighted push is continuous when all moved points lie in a closed set inside the
collar.** The closed set `K` bounds the moved points and may also contain fixed points.
The push of collar coordinates extends by the identity along the open embedding
(`Topology.IsOpenEmbedding.exists_continuousMap_extend_id`), and that extension is the weighted
push: on the collar by `push_apply`, and off `K` because the push fixes those points. -/
private theorem continuous_weightedPush (ρ : C(M, I)) {K : Set M} (hK : IsClosed K)
    (hKc : K ⊆ range c)
    (hfix : ∀ (s : I) (x : M), x ∉ K → weightedPush (c := c) ρ (s, x) = x) :
    Continuous (weightedPush (c := c) ρ) := by
  obtain ⟨Φ, hΦc, hΦV⟩ := hc.isOpenEmbedding.exists_continuousMap_extend_id
    hK.isOpen_compl (compl_subset_compl.2 hKc)
    (⟨fun q ↦ pushCoord (q.1 * ρ (c q.2)) q.2, continuous_pushCoord.comp
      ((continuous_fst.mul (ρ.continuous.comp
        (hc.isOpenEmbedding.continuous.comp continuous_snd))).prodMk continuous_snd)⟩ :
      C(I × (N × Ico (0 : ℝ) 1), N × Ico (0 : ℝ) 1))
    (fun s p hp ↦ hc.isOpenEmbedding.injective
      (((hc.push_apply _ p).symm.trans (hfix s (c p) hp))))
  have heq : weightedPush (c := c) ρ = fun q ↦ Φ (q.1, q.2) := by
    funext q
    obtain ⟨s, x⟩ := q
    by_cases hx : x ∈ range c
    · obtain ⟨p, rfl⟩ := hx
      rw [hΦc s p]
      exact hc.push_apply _ _
    · rw [hΦV s x (fun h ↦ hx (hKc h)), hfix s x (fun h ↦ hx (hKc h))]
  rw [heq]
  exact Φ.continuous.comp (continuous_fst.prodMk continuous_snd)

/-- **The complement of the collared set is a weak deformation retract of the whole space**,
along any weighted push that is continuous and equal to one on the collared set. -/
private noncomputable def complHomotopyEquivOfPush (ρ : C(M, I)) {K : Set M} (hK : IsClosed K)
    (hKc : K ⊆ range c)
    (hfix : ∀ (s : I) (x : M), x ∉ K → weightedPush (c := c) ρ (s, x) = x)
    (hρ₁ : EqOn ρ 1 (range f)) :
    ContinuousMap.HomotopyEquiv ((range f)ᶜ : Set M) M :=
  (ContinuousMap.HomotopyEquiv.ofWeakDeformationRetraction (subset_univ ((range f)ᶜ : Set M))
    (fun q : I × (univ : Set M) ↦ weightedPush (c := c) ρ (q.1, q.2))
    ((hc.continuous_weightedPush ρ hK hKc hfix).comp
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)))
    (fun _ ↦ mem_univ _) (fun _ ↦ hc.weightedPush_zero ρ _)
    (fun x ↦ hc.weightedPush_one_notMem_range ρ hρ₁ x)
    (fun _ _ hx ↦ hc.push_notMem_range _ hx)).trans
      (Homeomorph.Set.univ M).toHomotopyEquiv

private theorem coe_complHomotopyEquivOfPush (ρ : C(M, I)) {K : Set M} (hK : IsClosed K)
    (hKc : K ⊆ range c)
    (hfix : ∀ (s : I) (x : M), x ∉ K → weightedPush (c := c) ρ (s, x) = x)
    (hρ₁ : EqOn ρ 1 (range f)) :
    ⇑(hc.complHomotopyEquivOfPush ρ hK hKc hfix hρ₁) = Subtype.val := by
  funext x
  -- `trans` composes the forward maps, and the forward map of `Homeomorph.Set.univ M` is the
  -- subtype coercion, so this is the constructor's own coercion equation at `x`.
  simpa [complHomotopyEquivOfPush, ContinuousMap.HomotopyEquiv.trans] using
    ContinuousMap.HomotopyEquiv.coe_ofWeakDeformationRetraction_apply
      (subset_univ ((range f)ᶜ : Set M))
      (fun q : I × (univ : Set M) ↦ weightedPush (c := c) ρ (q.1, q.2)) _ _ _ _ _ x

/-- The homotopy inverse of `complHomotopyEquivOfPush` is the weighted push at time one. -/
private theorem coe_complHomotopyEquivOfPush_symm_apply (ρ : C(M, I)) {K : Set M}
    (hK : IsClosed K) (hKc : K ⊆ range c)
    (hfix : ∀ (s : I) (x : M), x ∉ K → weightedPush (c := c) ρ (s, x) = x)
    (hρ₁ : EqOn ρ 1 (range f)) (x : M) :
    ((hc.complHomotopyEquivOfPush ρ hK hKc hfix hρ₁).symm x : M) =
      weightedPush (c := c) ρ (1, x) :=
  -- `(e.trans u).symm` is `u.symm` followed by `e.symm`, and `(Homeomorph.Set.univ M).symm x`
  -- is `⟨x, mem_univ x⟩` by definition, so this is the constructor's own inverse equation at
  -- that point; no other definitional equality is used.
  ContinuousMap.HomotopyEquiv.coe_ofWeakDeformationRetraction_symm_apply
    (subset_univ ((range f)ᶜ : Set M))
    (fun q : I × (univ : Set M) ↦ weightedPush (c := c) ρ (q.1, q.2)) _ _ _ _ _
    ⟨x, mem_univ x⟩

variable [CompactSpace N] [T2Space M]

/-- **The complement of a collared compact set is homotopy equivalent to the whole space.** If `c`
is a collar of `f : N → M` with `N` compact and `M` Hausdorff, the inclusion `M \ f(N) → M` is a
homotopy equivalence. Its homotopy inverse pushes every point of the collar inward along its collar
line, by an amount vanishing from depth `1 / 2` on.  This is the constant cutoff `1` of
`TauCeti.IsCollar.complHomotopyEquivOfPush`, for which the compact band
`c (N × [0, 1/2])` is a closed set containing all moved points. -/
noncomputable def complHomotopyEquiv : ContinuousMap.HomotopyEquiv ((range f)ᶜ : Set M) M :=
  hc.complHomotopyEquivOfPush (ContinuousMap.const M 1)
    (hc.isCompact_image_le (by norm_num : (1 : ℝ) / 2 < 1)).isClosed (image_subset_range _ _)
    (fun s x hx ↦ hc.push_of_notMem_image _ hx) (fun _ _ ↦ rfl)

/-- The homotopy equivalence `M \ f(N) ≃ₕ M` of a collar is the inclusion. -/
@[simp]
theorem coe_complHomotopyEquiv : ⇑hc.complHomotopyEquiv = Subtype.val :=
  hc.coe_complHomotopyEquivOfPush _ _ _ _ _

/-- **An embedding onto the complement of a collared boundary is a homotopy equivalence**, for a
compact boundary parameter space in a Hausdorff space: the interior of a compact manifold with
collared boundary is homotopy equivalent to the manifold. -/
noncomputable def homotopyEquivOfRangeEq {P : Type*} [TopologicalSpace P] {ι : P → M}
    (hι : IsEmbedding ι) (hιf : range ι = (range f)ᶜ) : ContinuousMap.HomotopyEquiv P M :=
  ((hι.toHomeomorph.trans (Homeomorph.setCongr hιf)).toHomotopyEquiv).trans hc.complHomotopyEquiv

/-- The homotopy equivalence of an embedding onto the complement of the boundary is the
embedding. -/
@[simp]
theorem coe_homotopyEquivOfRangeEq {P : Type*} [TopologicalSpace P] {ι : P → M}
    (hι : IsEmbedding ι) (hιf : range ι = (range f)ᶜ) :
    ⇑(hc.homotopyEquivOfRangeEq hι hιf) = ι := by
  rw [homotopyEquivOfRangeEq]
  exact funext fun x ↦ congrFun hc.coe_complHomotopyEquiv _

/-- The homotopy inverse of the inclusion `M \ f(N) → M` is the push at time `1`. -/
private theorem coe_complHomotopyEquiv_symm_eq_push (x : M) :
    (hc.complHomotopyEquiv.symm x : M) = push c (1, x) := by
  have h := hc.coe_complHomotopyEquivOfPush_symm_apply (ContinuousMap.const M 1)
    (hc.isCompact_image_le (by norm_num : (1 : ℝ) / 2 < 1)).isClosed (image_subset_range _ _)
    (fun s x hx ↦ hc.push_of_notMem_image _ hx) (fun _ _ ↦ rfl) x
  simpa [complHomotopyEquiv, weightedPush] using h

/-- The homotopy inverse of the inclusion `M \ f(N) → M` sends the point `c (x, t)` of the collar
to `c (x, max t (1/2 - t))`. -/
@[simp]
theorem coe_complHomotopyEquiv_symm_apply (p : N × Ico (0 : ℝ) 1) :
    (hc.complHomotopyEquiv.symm (c p) : M) =
      c (p.1, ⟨max (p.2 : ℝ) (1 / 2 - p.2), le_max_of_le_left p.2.property.1,
        max_lt p.2.property.2 (by linarith [p.2.property.1])⟩) := by
  rw [hc.coe_complHomotopyEquiv_symm_eq_push, hc.push_apply]
  exact congrArg c (Prod.ext rfl (Subtype.ext (by simp [coe_pushCoord_snd])))

/-- The homotopy inverse of the inclusion `M \ f(N) → M` fixes the points of the collar of depth at
least `1 / 2`. -/
theorem coe_complHomotopyEquiv_symm_apply_of_le {p : N × Ico (0 : ℝ) 1}
    (hp : 1 / 2 ≤ (p.2 : ℝ)) : (hc.complHomotopyEquiv.symm (c p) : M) = c p := by
  rw [hc.coe_complHomotopyEquiv_symm_apply]
  exact congrArg c (Prod.ext rfl (Subtype.ext (max_eq_left (by linarith))))

/-- The homotopy inverse of the inclusion `M \ f(N) → M` fixes the points outside the collar. -/
@[simp]
theorem coe_complHomotopyEquiv_symm_apply_of_notMem_range {x : M} (hx : x ∉ range c) :
    (hc.complHomotopyEquiv.symm x : M) = x := by
  rw [hc.coe_complHomotopyEquiv_symm_eq_push, push_of_notMem_range 1 hx]


end IsCollar
namespace IsCollar

section ClosedRange

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {f : N → M} {c : N × Ico (0 : ℝ) 1 → M}

variable (hc : IsCollar f c)
include hc

variable [NormalSpace M]

/-- Urysohn's lemma supplies a cutoff that is one on the closed collared set and supported
inside the collar. -/
private theorem exists_cutoff (hf : IsClosed (range f)) :
    ∃ ρ : C(M, I), tsupport (fun x ↦ (ρ x : ℝ)) ⊆ range c ∧ EqOn ρ 1 (range f) := by
  classical
  obtain ⟨W, hWopen, hWsub, hWclosure⟩ := normal_exists_closure_subset hf
    hc.isOpenEmbedding.isOpen_range hc.range_subset_range
  obtain ⟨ρ, hρW, hρf, hρmem⟩ := exists_continuous_zero_one_of_isClosed
    hWopen.isClosed_compl hf (disjoint_compl_left.mono_right hWsub)
  exact ⟨⟨fun x ↦ ⟨ρ x, hρmem x⟩, ρ.continuous.subtype_mk _⟩,
    (closure_mono (Function.support_subset_iff'.mpr hρW)).trans hWclosure,
    fun x hx ↦ Subtype.ext (hρf hx)⟩

/-- The inclusion of the complement of a closed collared set in a normal space is a homotopy
equivalence. The boundary parameter space need not be compact. -/
noncomputable def complHomotopyEquivOfClosedRange (hf : IsClosed (range f)) :
    ContinuousMap.HomotopyEquiv ((range f)ᶜ : Set M) M :=
  hc.complHomotopyEquivOfPush (hc.exists_cutoff hf).choose
    (isClosed_tsupport fun x ↦ ((hc.exists_cutoff hf).choose x : ℝ))
    (hc.exists_cutoff hf).choose_spec.1
    (fun s x hx ↦ by
      have hz : (hc.exists_cutoff hf).choose x = 0 := Subtype.ext
        (image_eq_zero_of_notMem_tsupport
          (f := fun y : M ↦ ((hc.exists_cutoff hf).choose y : ℝ)) hx)
      rw [weightedPush, hz, mul_zero, hc.push_zero])
    (hc.exists_cutoff hf).choose_spec.2

/-- The homotopy equivalence of a closed collar complement is its inclusion. -/
@[simp]
theorem coe_complHomotopyEquivOfClosedRange (hf : IsClosed (range f)) :
    ⇑(hc.complHomotopyEquivOfClosedRange hf) = Subtype.val := by
  exact hc.coe_complHomotopyEquivOfPush _ _ _ _ _

/-- The homotopy inverse of the closed-range collar complement equivalence sends a boundary
point to depth `1 / 2`, independently of the cutoff used to build it. -/
@[simp]
theorem coe_complHomotopyEquivOfClosedRange_symm_apply (hf : IsClosed (range f)) (x : N) :
    ((hc.complHomotopyEquivOfClosedRange hf).symm (f x) : M) =
      c (x, ⟨1 / 2, by norm_num⟩) := by
  rw [complHomotopyEquivOfClosedRange]
  rw [hc.coe_complHomotopyEquivOfPush_symm_apply (K := tsupport
    fun y ↦ ((hc.exists_cutoff hf).choose y : ℝ))]
  have hρ : (hc.exists_cutoff hf).choose (f x) = 1 :=
    (hc.exists_cutoff hf).choose_spec.2 (mem_range_self x)
  rw [weightedPush, hρ, one_mul, ← hc.apply_zero x, hc.push_apply]
  exact congrArg c (Prod.ext rfl (Subtype.ext (by norm_num [coe_pushCoord_snd])))

/-- The homotopy inverse of the closed-range collar complement equivalence fixes the points
outside the collar.  This is independent of the cutoff used to build it. -/
@[simp]
theorem coe_complHomotopyEquivOfClosedRange_symm_apply_of_notMem_range (hf : IsClosed (range f))
    {x : M} (hx : x ∉ range c) :
    ((hc.complHomotopyEquivOfClosedRange hf).symm x : M) = x := by
  rw [complHomotopyEquivOfClosedRange]
  rw [hc.coe_complHomotopyEquivOfPush_symm_apply (K := tsupport
    fun y ↦ ((hc.exists_cutoff hf).choose y : ℝ))]
  exact push_of_notMem_range _ hx

/-- The homotopy inverse of the closed-range collar complement equivalence fixes the points of
the collar of depth at least `1 / 2`, whatever the cutoff. -/
theorem coe_complHomotopyEquivOfClosedRange_symm_apply_of_le (hf : IsClosed (range f))
    {p : N × Ico (0 : ℝ) 1} (hp : 1 / 2 ≤ (p.2 : ℝ)) :
    ((hc.complHomotopyEquivOfClosedRange hf).symm (c p) : M) = c p := by
  rw [complHomotopyEquivOfClosedRange]
  rw [hc.coe_complHomotopyEquivOfPush_symm_apply (K := tsupport
    fun y ↦ ((hc.exists_cutoff hf).choose y : ℝ)), weightedPush, hc.push_apply,
    pushCoord_of_le _ hp]

end ClosedRange

end IsCollar

end TauCeti
