/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.SignedDistance
import TauCeti.Geometry.Manifold.Riemannian.Gradient.RegularValue

/-!
# The normalized defining function of a regular domain

Let `D = {f ≤ a}` be a regular domain in a boundaryless Riemannian manifold `N`, and `c` a normal
tube (`TauCeti.Manifold.IsNormalTube`) of radius `ε` around `∂D = f⁻¹(a)` for the unit normal
pointing into `D`, with target `W` and signed distance `r : W → ℝ`
(`TauCeti.Manifold.signedDistance`). The function `r` is defined only on the tube. A **normalized
defining function** `ρ` (`TauCeti.Manifold.IsNormalizedDefiningFunction`) extends it to all of `N`:
it is smooth, equals `r` on a neighbourhood `W₁` of `∂D`, is `1` on `D ∖ W` and `-1` outside
`D ∪ W`, and in the rest of the tube lies between `r` and `1` on `D` and between `r` and `-1`
outside `D`.

* **Existence** (`TauCeti.Manifold.IsNormalTube.exists_isNormalizedDefiningFunction`): for a
  continuous radius `0 < ε₁ < ε` whose closed tube `E '' {|r| ≤ ε₁}` is closed in `N` there is one
  with `W₁ = E '' {|r| < ε₁}`. Such a radius exists
  (`TauCeti.Manifold.IsNormalTube.exists_isClosed_image`).
* A normalized defining function satisfies `D = {ρ ≥ 0}`, `∂D = {ρ = 0}` and `N ∖ D = {ρ < 0}`
  (`TauCeti.Manifold.IsNormalizedDefiningFunction.nonneg_iff`,
  `TauCeti.Manifold.IsNormalizedDefiningFunction.eq_zero_iff`,
  `TauCeti.Manifold.IsNormalizedDefiningFunction.neg_iff`), and `grad ρ` is the unit normal `ν`
  along `∂D` (`TauCeti.Manifold.IsNormalizedDefiningFunction.mgradient_eq`).
* For `δ < 1`, the points outside `D` with `ρ ≥ -δ` lie in the tube, with `r ≥ -δ`
  (`TauCeti.Manifold.IsNormalizedDefiningFunction.neg_le_signedDistance`).

The function is `ρ = ψ r + (1 - ψ) s` for a smooth cutoff `ψ` equal to `1` on the closed `ε₁`-tube
and to `0` off an open set `W₂` with closure in `W`, and a smooth `s` equal to `1` on `D ∖ W₁` and
to `-1` outside `D ∪ W₁`. It is not enough that `ψ` vanishes off `W`: it has to vanish near the
frontier of `W`, where `r` need not extend smoothly.

## References

* G. P. Paternain, M. Salo, G. Uhlmann, *Geometric Inverse Problems, with Emphasis on Two
  Dimensions*, Cambridge University Press (2023), Lemma 3.1.10.
-/

public section

noncomputable section

open Bundle Function Manifold Module Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E H M V G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace G] {J : ModelWithCorners ℝ V G}
  [TopologicalSpace N] [ChartedSpace G N]

/-- A **normalized defining function** of the domain `D = {f ≤ a}` relative to a tube `c` around
`∂D`, with target `W` and signed distance `r`, and to a set `W₁`: a smooth function `ρ` on the
ambient manifold which equals `r` on `W₁`, is `1` on `D ∖ W` and `-1` outside `D ∪ W`, and in the
tube lies between `r` and `1` on `D`, and between `r` and `-1` outside `D`. -/
structure IsNormalizedDefiningFunction (f : N → ℝ) (a : ℝ)
    (c : PartialDiffeomorph (I.prod 𝓘(ℝ, ℝ)) J (M × ℝ) N ∞) (W₁ : Set N) (ρ : N → ℝ) : Prop where
  /-- A normalized defining function is smooth. -/
  contMDiff : ContMDiff J 𝓘(ℝ) ∞ ρ
  /-- A normalized defining function is the signed distance on `W₁`. -/
  eqOn : EqOn ρ (signedDistance c) W₁
  /-- A normalized defining function is `1` at the points of the domain outside the tube. -/
  eq_one : ∀ y ∉ c.target, f y ≤ a → ρ y = 1
  /-- A normalized defining function is `-1` outside the domain and the tube. -/
  eq_neg_one : ∀ y ∉ c.target, a < f y → ρ y = -1
  /-- In the tube, the values at points of the domain lie between the signed distance and `1`. -/
  mem_uIcc_one : ∀ y ∈ c.target, f y ≤ a → ρ y ∈ uIcc (signedDistance c y) 1
  /-- In the tube, the values outside the domain lie between the signed distance and `-1`. -/
  mem_uIcc_neg_one : ∀ y ∈ c.target, a < f y → ρ y ∈ uIcc (signedDistance c y) (-1)

/-- For `δ < 1`, a point outside the domain at which a normalized defining function is at least `-δ`
lies in the tube, and its signed distance is at least `-δ`. -/
theorem IsNormalizedDefiningFunction.neg_le_signedDistance {f : N → ℝ} {a : ℝ}
    {c : PartialDiffeomorph (I.prod 𝓘(ℝ, ℝ)) J (M × ℝ) N ∞} {W₁ : Set N} {ρ : N → ℝ}
    (hρ : IsNormalizedDefiningFunction f a c W₁ ρ) {δ : ℝ} (hδ : δ < 1)
    {y : N} (hy : a < f y) (hyδ : -δ ≤ ρ y) : y ∈ c.target ∧ -δ ≤ signedDistance c y := by
  have hyc : y ∈ c.target := by
    by_contra hyc
    rw [hρ.eq_neg_one y hyc hy] at hyδ
    linarith
  exact ⟨hyc, (le_max_iff.1 (hyδ.trans (hρ.mem_uIcc_neg_one y hyc hy).2)).resolve_right
    (by linarith)⟩

variable [FiniteDimensional ℝ V] [J.Boundaryless] [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ V (fun y : N ↦ TangentSpace J y)]
  {i : M → N} {ν : (x : M) → TangentSpace J (i x)} {ε : M → ℝ}
  {c : PartialDiffeomorph (I.prod 𝓘(ℝ, ℝ)) J (M × ℝ) N ∞} {f : N → ℝ} {a : ℝ}

namespace IsNormalizedDefiningFunction

variable {W₁ : Set N} {ρ : N → ℝ}

/-- A normalized defining function is negative outside the domain. -/
theorem neg_of_lt (hρ : IsNormalizedDefiningFunction f a c W₁ ρ) (h : IsNormalTube i ν ε c)
    (hf : MDifferentiable J 𝓘(ℝ) f) (hi : range i = f ⁻¹' {a})
    (hν : ∀ x, mvfderiv J f (i x) (ν x) < 0) {y : N} (hy : a < f y) : ρ y < 0 := by
  by_cases hyc : y ∈ c.target
  · have hr : signedDistance c y < 0 :=
      not_le.1 fun hr ↦ hy.not_ge ((h.signedDistance_nonneg_iff hf hi hν hyc).1 hr)
    exact (hρ.mem_uIcc_neg_one y hyc hy).2.trans_lt (max_lt hr (by norm_num))
  · rw [hρ.eq_neg_one y hyc hy]
    norm_num

/-- A normalized defining function is nonnegative exactly on the domain. -/
theorem nonneg_iff (hρ : IsNormalizedDefiningFunction f a c W₁ ρ) (h : IsNormalTube i ν ε c)
    (hf : MDifferentiable J 𝓘(ℝ) f) (hi : range i = f ⁻¹' {a})
    (hν : ∀ x, mvfderiv J f (i x) (ν x) < 0) {y : N} : 0 ≤ ρ y ↔ f y ≤ a := by
  refine ⟨fun h0 ↦ not_lt.1 fun hy ↦ (hρ.neg_of_lt h hf hi hν hy).not_ge h0, fun hy ↦ ?_⟩
  by_cases hyc : y ∈ c.target
  · exact (le_min ((h.signedDistance_nonneg_iff hf hi hν hyc).2 hy) zero_le_one).trans
      (hρ.mem_uIcc_one y hyc hy).1
  · rw [hρ.eq_one y hyc hy]
    exact zero_le_one

/-- A normalized defining function is negative exactly outside the domain. -/
theorem neg_iff (hρ : IsNormalizedDefiningFunction f a c W₁ ρ) (h : IsNormalTube i ν ε c)
    (hf : MDifferentiable J 𝓘(ℝ) f) (hi : range i = f ⁻¹' {a})
    (hν : ∀ x, mvfderiv J f (i x) (ν x) < 0) {y : N} : ρ y < 0 ↔ a < f y := by
  rw [← not_le, hρ.nonneg_iff h hf hi hν, not_le]

/-- A normalized defining function vanishes exactly on the boundary of the domain. -/
theorem eq_zero_iff (hρ : IsNormalizedDefiningFunction f a c W₁ ρ) (h : IsNormalTube i ν ε c)
    (hf : MDifferentiable J 𝓘(ℝ) f) (hi : range i = f ⁻¹' {a})
    (hν : ∀ x, mvfderiv J f (i x) (ν x) < 0) (hW₁ : range i ⊆ W₁) {y : N} :
    ρ y = 0 ↔ f y = a := by
  constructor
  · intro h0
    have hy : f y ≤ a := (hρ.nonneg_iff h hf hi hν).1 h0.ge
    by_cases hyc : y ∈ c.target
    · have hmem := (hρ.mem_uIcc_one y hyc hy).1
      rw [h0] at hmem
      have hr : signedDistance c y ≤ 0 := (min_le_iff.1 hmem).resolve_right (by norm_num)
      exact hi.subset ((h.signedDistance_eq_zero_iff hyc).1
        (hr.antisymm ((h.signedDistance_nonneg_iff hf hi hν hyc).2 hy)))
    · exact absurd (h0.symm.trans (hρ.eq_one y hyc hy)) zero_ne_one
  · intro hy
    obtain ⟨x, rfl⟩ := hi.superset hy
    rw [hρ.eqOn (hW₁ (mem_range_self x)), h.signedDistance_apply_eq_zero]

/-- The gradient of a normalized defining function along the boundary of the domain is the unit
normal `ν`. -/
theorem mgradient_eq [BoundarylessManifold I M] (hρ : IsNormalizedDefiningFunction f a c W₁ ρ)
    (h : IsNormalTube i ν ε c) (hW₁o : IsOpen W₁) (hW₁ : range i ⊆ W₁) (x : M) :
    mgradient J ρ (i x) = ν x := by
  rw [(hρ.eqOn.eventuallyEq_of_mem (hW₁o.mem_nhds (hW₁ (mem_range_self x)))).mgradient_eq,
    h.mgradient_signedDistance_apply]

end IsNormalizedDefiningFunction

omit [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ V (fun y : N ↦ TangentSpace J y)] [J.Boundaryless] in
/-- A smooth function equal to `1` on `{f ≤ a}` and to `-1` on `{a < f}`, away from an open
neighbourhood of `f⁻¹(a)`. -/
private theorem exists_contMDiff_eq_one_eq_neg_one [SigmaCompactSpace N] {W₁ : Set N}
    (hf : Continuous f) (hW₁ : IsOpen W₁) (hsub : f ⁻¹' {a} ⊆ W₁) :
    ∃ s : N → ℝ, ContMDiff J 𝓘(ℝ) ∞ s ∧ (∀ y ∉ W₁, f y ≤ a → s y = 1) ∧
      ∀ y ∉ W₁, a < f y → s y = -1 := by
  obtain ⟨s, hs, -, hs0, hs1⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed (n := (⊤ : ℕ∞)) J
    ((isClosed_le continuous_const hf).sdiff hW₁) ((isClosed_le hf continuous_const).sdiff hW₁)
    (disjoint_left.2 fun y hy hy' ↦
      hy.2 (hsub (le_antisymm (mem_ofPred.1 hy'.1) (mem_ofPred.1 hy.1))))
  refine ⟨fun y ↦ 2 * s y - 1, (contMDiff_const.mul hs).sub contMDiff_const,
    fun y hy hya ↦ ?_, fun y hy hya ↦ ?_⟩
  · norm_num [(hs1 y).1 ⟨hya, hy⟩]
  · norm_num [(hs0 y).1 ⟨hya.le, hy⟩]

omit [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ V (fun y : N ↦ TangentSpace J y)] [J.Boundaryless] in
/-- For a closed set `K₁` in the tube on which the signed distance `r` is defined there is a smooth
cutoff `ψ`, equal to `1` on `K₁` and to `0` off the tube, for which `ψ r` is smooth on the whole
manifold. -/
private theorem exists_contMDiff_mul_signedDistance [SigmaCompactSpace N] {K₁ : Set N}
    (hK₁ : IsClosed K₁) (hKc : K₁ ⊆ c.target) :
    ∃ ψ : N → ℝ, ContMDiff J 𝓘(ℝ) ∞ ψ ∧ (∀ y, ψ y ∈ Icc 0 1) ∧ (∀ y ∈ K₁, ψ y = 1) ∧
      (∀ y ∉ c.target, ψ y = 0) ∧ ContMDiff J 𝓘(ℝ) ∞ fun y ↦ ψ y * signedDistance c y := by
  have : LocallyCompactSpace G := J.locallyCompactSpace
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace G N
  obtain ⟨W₂, hW₂, hKW, hWc⟩ := normal_exists_closure_subset hK₁ c.open_target hKc
  obtain ⟨ψ, hψ, hψ01, hψ0, hψ1⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed (n := (⊤ : ℕ∞)) J
    hW₂.isClosed_compl hK₁ (disjoint_left.2 fun y hy hy' ↦ hy (hKW hy'))
  refine ⟨ψ, hψ, fun y ↦ hψ01 (mem_range_self y), fun y ↦ (hψ1 y).1,
    fun y hy ↦ (hψ0 y).1 fun hy' ↦ hy (hWc (subset_closure hy')), fun y ↦ ?_⟩
  by_cases hy : y ∈ closure W₂
  · exact (hψ y).mul (contMDiffAt_signedDistance c (hWc hy))
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hy] with z hz
    rw [(hψ0 z).1 fun hz' ↦ hz (subset_closure hz'), zero_mul]

/-- **Existence of normalized defining functions.** Let `c` be a normal tube of radius `ε` around
the boundary `f⁻¹(a)` of the domain `D = {f ≤ a}`, and let `0 < ε₁ < ε` be a continuous radius
whose closed tube is closed in `N`. There is a normalized defining function of `D` which is the
signed distance on the open tube of radius `ε₁`. The unit normal has to point into `D` for the
values of this function to have the expected signs
(`TauCeti.Manifold.IsNormalizedDefiningFunction.nonneg_iff`). -/
theorem IsNormalTube.exists_isNormalizedDefiningFunction [SigmaCompactSpace N]
    (h : IsNormalTube i ν ε c) (hf : Continuous f) (hi : range i = f ⁻¹' {a})
    {ε₁ : M → ℝ} (hε₁ : Continuous ε₁) (hpos : ∀ x, 0 < ε₁ x) (h1 : ∀ x, ε₁ x < ε x)
    (hcl₁ : IsClosed (riemannianExpAlong J i ν '' {p | |p.2| ≤ ε₁ p.1})) :
    ∃ ρ : N → ℝ, IsNormalizedDefiningFunction f a c
      (riemannianExpAlong J i ν '' {p | |p.2| < ε₁ p.1}) ρ := by
  have hopen : IsOpen (riemannianExpAlong J i ν '' {p | |p.2| < ε₁ p.1}) :=
    h.isOpen_image (isOpen_lt continuous_snd.abs (hε₁.comp continuous_fst)) fun p hp ↦
      h.mem_source_iff.2 (lt_trans hp (h1 p.1))
  have hWK : riemannianExpAlong J i ν '' {p | |p.2| < ε₁ p.1} ⊆
      riemannianExpAlong J i ν '' {p | |p.2| ≤ ε₁ p.1} :=
    image_mono fun p hp ↦ le_of_lt (mem_ofPred.1 hp)
  set W₁ := riemannianExpAlong J i ν '' {p | |p.2| < ε₁ p.1}
  have hKc : riemannianExpAlong J i ν '' {p | |p.2| ≤ ε₁ p.1} ⊆ c.target := by
    rintro _ ⟨p, hp, rfl⟩
    exact h.riemannianExpAlong_mem_target (h.mem_source_iff.2 (lt_of_le_of_lt hp (h1 p.1)))
  have hiW₁ : f ⁻¹' {a} ⊆ W₁ := by
    rintro y hy
    obtain ⟨x, rfl⟩ := hi.superset hy
    exact ⟨(x, 0), by simpa using hpos x, riemannianExpAlong_mk_zero x⟩
  obtain ⟨ψ, hψ, hψ01, hψ1, hψ0, hψr⟩ := exists_contMDiff_mul_signedDistance hcl₁ hKc
  obtain ⟨s, hs, hs1, hs0⟩ := exists_contMDiff_eq_one_eq_neg_one (J := J) hf hopen hiW₁
  have hρ₁ {y : N} (hy : y ∈ W₁) :
      ψ y * signedDistance c y + (1 - ψ y) * s y = signedDistance c y := by
    rw [hψ1 y (hWK hy)]
    ring
  have hoff {y : N} (hy : y ∉ c.target) : ψ y * signedDistance c y + (1 - ψ y) * s y = s y := by
    rw [hψ0 y hy]
    ring
  have hoff₁ {y : N} (hy : y ∉ c.target) : y ∉ W₁ := fun hy' ↦ hy (hKc (hWK hy'))
  -- A convex combination of `r` and `s` lies between them.
  have hconv (y : N) :
      ψ y * signedDistance c y + (1 - ψ y) * s y ∈ uIcc (signedDistance c y) (s y) := by
    rw [← segment_eq_uIcc]
    exact ⟨ψ y, 1 - ψ y, (hψ01 y).1, sub_nonneg.2 (hψ01 y).2, by ring, by simp⟩
  have huIcc (y : N) (z : ℝ) (hz : y ∉ W₁ → s y = z) :
      ψ y * signedDistance c y + (1 - ψ y) * s y ∈ uIcc (signedDistance c y) z := by
    by_cases hy : y ∈ W₁
    · rw [hρ₁ hy]
      exact left_mem_uIcc
    · exact hz hy ▸ hconv y
  exact ⟨fun y ↦ ψ y * signedDistance c y + (1 - ψ y) * s y,
    hψr.add ((contMDiff_const.sub hψ).mul hs), fun y hy ↦ hρ₁ hy,
    fun y hy hya ↦ (hoff hy).trans (hs1 y (hoff₁ hy) hya),
    fun y hy hya ↦ (hoff hy).trans (hs0 y (hoff₁ hy) hya),
    fun y _ hya ↦ huIcc y 1 fun hy ↦ hs1 y hy hya,
    fun y _ hya ↦ huIcc y (-1) fun hy ↦ hs0 y hy hya⟩

/-- **A constant radius for a compact boundary.** If the hypersurface is compact, the radius of
`TauCeti.Manifold.IsNormalTube.exists_isNormalizedDefiningFunction` can be taken constant. -/
theorem IsNormalTube.exists_isNormalizedDefiningFunction_of_compactSpace [SigmaCompactSpace N]
    [CompactSpace M] (h : IsNormalTube i ν ε c) (hf : Continuous f) (hi : range i = f ⁻¹' {a}) :
    ∃ δ > 0, (∀ x, δ < ε x) ∧ IsClosed (riemannianExpAlong J i ν '' {p | |p.2| ≤ δ}) ∧
      ∃ ρ : N → ℝ, IsNormalizedDefiningFunction f a c
        (riemannianExpAlong J i ν '' {p | |p.2| < δ}) ρ := by
  obtain ⟨δ, hδ, hδε⟩ := h.exists_pos_forall_lt
  have hcl := (h.isCompact_image (continuous_const (y := δ)) hδε).isClosed
  exact ⟨δ, hδ, hδε, hcl,
    h.exists_isNormalizedDefiningFunction hf hi continuous_const (fun _ ↦ hδ) hδε hcl⟩

/-- **The normalized defining function of a regular domain.** Let `D = {f ≤ a}` be a regular domain
with nonempty boundary in a boundaryless second countable Riemannian manifold `N`. There are a
normal tube `c` of `f⁻¹(a)` of smooth radius `ε`, for the unit normal pointing into `D`, a smooth
radius `0 < ε₁ < ε` with closed tube, and a normalized defining function of `D` which is the signed
distance on the open tube of radius `ε₁`. -/
theorem exists_isNormalizedDefiningFunction_regularSublevel [SecondCountableTopology N]
    [Nonempty {y : N // f y = a}] {n : ℕ} (hf : ContMDiff J 𝓘(ℝ) ∞ f)
    (hreg : IsRegularValue J 𝓘(ℝ) f a) (hn : finrank ℝ V - finrank ℝ ℝ = n) :
    letI := regularLevelChartedSpace (fun x _ ↦ (hf x).of_le (by simp)) hreg hn
    ∃ (ε ε₁ : C^∞⟮𝓘(ℝ, Fin n → ℝ), {y : N // f y = a}; 𝓘(ℝ), ℝ⟯)
      (c : PartialDiffeomorph (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, ℝ)) J ({y : N // f y = a} × ℝ) N ∞)
      (ρ : N → ℝ),
      let ν : (q : {y : N // f y = a}) → TangentSpace J (q : N) :=
        fun q ↦ -NormedSpace.normalize (mgradient J f q)
      IsNormalTube Subtype.val ν ε c ∧ (∀ q, 0 < ε₁ q) ∧ (∀ q, ε₁ q < ε q) ∧
      IsClosed (riemannianExpAlong J Subtype.val ν '' {p | |p.2| ≤ ε₁ p.1}) ∧
      IsNormalizedDefiningFunction f a c
        (riemannianExpAlong J Subtype.val ν '' {p | |p.2| < ε₁ p.1}) ρ := by
  let := regularLevelChartedSpace (fun x _ ↦ (hf x).of_le (by simp)) hreg hn
  have := isManifold_regularLevel (by simp) (fun x _ ↦ hf x) hreg hn
  have : LocallyCompactSpace G := J.locallyCompactSpace
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace G N
  have hclosed : IsClosed {y | f y = a} := isClosed_eq hf.continuous continuous_const
  have : SigmaCompactSpace {y : N // f y = a} :=
    hclosed.isClosedEmbedding_subtypeVal.sigmaCompactSpace
  have hi : range (Subtype.val : {y : N // f y = a} → N) = f ⁻¹' {a} := by ext; simp
  obtain ⟨ε, c, h, -⟩ :=
    exists_isNormalTube_neg_normalize_mgradient hf hreg hn isOpen_univ (subset_univ _)
  obtain ⟨ε₁, hpos, h1, hcl⟩ := h.exists_isClosed_image (hi ▸ hclosed)
  obtain ⟨ρ, hρ⟩ := h.exists_isNormalizedDefiningFunction hf.continuous hi
    ε₁.contMDiff.continuous hpos h1 hcl
  exact ⟨ε, ε₁, c, ρ, h, hpos, h1, hcl, hρ⟩

end TauCeti.Manifold

end
