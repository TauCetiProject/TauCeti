/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.SignedDistance
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension

/-!
# The normalized defining function of a regular domain

Let `D = {f ≤ a}` be a regular domain in a boundaryless Riemannian manifold `N`, and `c` a normal
tube (`TauCeti.Manifold.IsNormalTube`) of radius `ε` around `∂D = f⁻¹(a)` for the unit normal
pointing into `D`, with target `W` and signed distance `r : W → ℝ`
(`TauCeti.NormalCollar.coordinate`). The function `r` is defined only on the tube. A **normalized
defining function** `ρ` (`TauCeti.Manifold.IsNormalizedDefiningFunction`) extends it to all of `N`:
it is smooth, equals `r` on a given set `W₁`, is `1` on `D ∖ W` and `-1` outside `D ∪ W`, and in the
tube lies between `r` and `1` on `D` and between `r` and `-1` outside `D`. The definition allows any
set `W₁ ⊆ W`; in the existence statement it is an open neighbourhood of `∂D`.

* **Existence** (`TauCeti.Manifold.IsNormalTube.exists_isNormalizedDefiningFunction`): for a
  continuous radius `0 < ε₁ < ε` whose closed tube `E '' {|r| ≤ ε₁}` is closed in `N` there is one
  with `W₁ = E '' {|r| < ε₁}`. Such a radius exists
  (`TauCeti.Manifold.IsNormalTube.exists_isClosed_image`). If `∂D` is compact, both radii can be
  constant (`TauCeti.Manifold.IsNormalTube.exists_isNormalizedDefiningFunction_of_compactSpace`).
* On normal segments in the inner tube, `ρ` returns the height
  (`TauCeti.Manifold.IsNormalizedDefiningFunction.apply_riemannianExpAlong`).
* A normalized defining function satisfies `D = {ρ ≥ 0}` and `N ∖ D = {ρ < 0}`
  (`TauCeti.Manifold.IsNormalizedDefiningFunction.nonneg_iff`,
  `TauCeti.Manifold.IsNormalizedDefiningFunction.neg_iff`). If `W₁` contains `∂D`, then
  `∂D = {ρ = 0}` (`TauCeti.Manifold.IsNormalizedDefiningFunction.eq_zero_iff`) and
  `{f < a} = {ρ > 0}` (`TauCeti.Manifold.IsNormalizedDefiningFunction.pos_iff`), and if `W₁` is also
  open, then `grad ρ` is the unit normal `ν` along `∂D`
  (`TauCeti.Manifold.IsNormalizedDefiningFunction.mgradient_eq`) and `ρ` restricts to a global
  boundary defining function of `D`
  (`TauCeti.Manifold.IsNormalizedDefiningFunction.isBoundaryDefiningFunctionOn`).
* For `δ < 1`, the points outside `D` with `ρ ≥ -δ` lie in the tube, with `r ≥ -δ`
  (`TauCeti.Manifold.IsNormalizedDefiningFunction.neg_le_coordinate`).

The function is `ρ = ψ r + (1 - ψ) s` for a smooth cutoff `ψ` equal to `1` on the closed `ε₁`-tube
and with topological support in `W`, and a smooth `s` equal to `1` on `D ∖ W₁` and to `-1` outside
`D ∪ W₁`. It is not enough that `ψ` vanishes off `W`: it has to vanish near the frontier of `W`,
where `r` need not extend smoothly.

## References

* G. P. Paternain, M. Salo, G. Uhlmann, *Geometric Inverse Problems, with Emphasis on Two
  Dimensions*, Cambridge University Press (2023), Lemma 3.1.10.
-/

public section

noncomputable section

open Bundle Function Manifold Module Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

open NormalCollar (coordinate contMDiffOn_coordinate)

variable {E H M V G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace G] {J : ModelWithCorners ℝ V G}
  [TopologicalSpace N] [ChartedSpace G N]

/-- A **normalized defining function** of the domain `D = {f ≤ a}` relative to a tube `c` around
`∂D`, with target `W` and signed distance `r`, and to a set `W₁ ⊆ W`: a smooth function `ρ` on the
ambient manifold which equals `r` on `W₁`, is `1` on `D ∖ W` and `-1` outside `D ∪ W`, and in the
tube lies between `r` and `1` on `D`, and between `r` and `-1` outside `D`. -/
structure IsNormalizedDefiningFunction (f : N → ℝ) (a : ℝ)
    (c : PartialDiffeomorph (I.prod 𝓘(ℝ, ℝ)) J (M × ℝ) N ∞) (W₁ : Set N) (ρ : N → ℝ) : Prop where
  /-- A normalized defining function is smooth. -/
  contMDiff : ContMDiff J 𝓘(ℝ) ∞ ρ
  /-- The set `W₁` lies in the tube, where the signed distance is defined. -/
  subset_target : W₁ ⊆ c.target
  /-- A normalized defining function is the signed distance on `W₁`. -/
  eqOn : EqOn ρ (coordinate c.toOpenPartialHomeomorph) W₁
  /-- A normalized defining function is `1` at the points of the domain outside the tube. -/
  eq_one : ∀ y ∉ c.target, f y ≤ a → ρ y = 1
  /-- A normalized defining function is `-1` outside the domain and the tube. -/
  eq_neg_one : ∀ y ∉ c.target, a < f y → ρ y = -1
  /-- In the tube, the values at points of the domain lie between the signed distance and `1`. -/
  mem_uIcc_one : ∀ y ∈ c.target, f y ≤ a → ρ y ∈ uIcc (coordinate c.toOpenPartialHomeomorph y) 1
  /-- In the tube, the values outside the domain lie between the signed distance and `-1`. -/
  mem_uIcc_neg_one : ∀ y ∈ c.target, a < f y →
    ρ y ∈ uIcc (coordinate c.toOpenPartialHomeomorph y) (-1)

/-- For `δ < 1`, a point outside the domain at which a normalized defining function is at least `-δ`
lies in the tube, and its signed distance is at least `-δ`. -/
theorem IsNormalizedDefiningFunction.neg_le_coordinate {f : N → ℝ} {a : ℝ}
    {c : PartialDiffeomorph (I.prod 𝓘(ℝ, ℝ)) J (M × ℝ) N ∞} {W₁ : Set N} {ρ : N → ℝ}
    (hρ : IsNormalizedDefiningFunction f a c W₁ ρ) {δ : ℝ} (hδ : δ < 1)
    {y : N} (hy : a < f y) (hyδ : -δ ≤ ρ y) :
    y ∈ c.target ∧ -δ ≤ coordinate c.toOpenPartialHomeomorph y := by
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

omit [J.Boundaryless] [T2Space N] in
/-- On each normal segment inside the inner tube the defining function reads off the height. -/
theorem apply_riemannianExpAlong {b : ℝ} {W : Set N}
    (hρ : IsNormalizedDefiningFunction f a c W ρ) (h : IsNormalTube i ν ε c)
    (hb : ∀ x, b ≤ ε x) (hW : riemannianExpAlong J i ν '' {p | |p.2| < b} ⊆ W)
    {p : M × ℝ} (hp : |p.2| < b) :
    ρ (riemannianExpAlong J i ν p) = p.2 :=
  (hρ.eqOn (hW ⟨p, hp, rfl⟩)).trans
    (h.coordinate_riemannianExpAlong (h.mem_source_iff.2 (hp.trans_le (hb p.1))))

/-- A normalized defining function is negative outside the domain. -/
theorem neg_of_lt (hρ : IsNormalizedDefiningFunction f a c W₁ ρ) (h : IsNormalTube i ν ε c)
    (hf : MDifferentiable J 𝓘(ℝ) f) (hi : range i = f ⁻¹' {a})
    (hν : ∀ x, mvfderiv J f (i x) (ν x) < 0) {y : N} (hy : a < f y) : ρ y < 0 := by
  by_cases hyc : y ∈ c.target
  · have hr : coordinate c.toOpenPartialHomeomorph y < 0 :=
      not_le.1 fun hr ↦ hy.not_ge ((h.coordinate_nonneg_iff hf hi hν hyc).1 hr)
    exact (hρ.mem_uIcc_neg_one y hyc hy).2.trans_lt (max_lt hr (by norm_num))
  · rw [hρ.eq_neg_one y hyc hy]
    norm_num

/-- A normalized defining function is nonnegative exactly on the domain. -/
theorem nonneg_iff (hρ : IsNormalizedDefiningFunction f a c W₁ ρ) (h : IsNormalTube i ν ε c)
    (hf : MDifferentiable J 𝓘(ℝ) f) (hi : range i = f ⁻¹' {a})
    (hν : ∀ x, mvfderiv J f (i x) (ν x) < 0) {y : N} : 0 ≤ ρ y ↔ f y ≤ a := by
  refine ⟨fun h0 ↦ not_lt.1 fun hy ↦ (hρ.neg_of_lt h hf hi hν hy).not_ge h0, fun hy ↦ ?_⟩
  by_cases hyc : y ∈ c.target
  · exact (le_min ((h.coordinate_nonneg_iff hf hi hν hyc).2 hy) zero_le_one).trans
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
      have hr : coordinate c.toOpenPartialHomeomorph y ≤ 0 :=
        (min_le_iff.1 hmem).resolve_right (by norm_num)
      exact hi.subset ((h.coordinate_eq_zero_iff hyc).1
        (hr.antisymm ((h.coordinate_nonneg_iff hf hi hν hyc).2 hy)))
    · exact absurd (h0.symm.trans (hρ.eq_one y hyc hy)) zero_ne_one
  · intro hy
    obtain ⟨x, rfl⟩ := hi.superset hy
    rw [hρ.eqOn (hW₁ (mem_range_self x)), h.coordinate_apply_eq_zero]

/-- A normalized defining function is positive exactly where `f < a`, which is the interior of the
domain when `a` is a regular value. -/
theorem pos_iff (hρ : IsNormalizedDefiningFunction f a c W₁ ρ) (h : IsNormalTube i ν ε c)
    (hf : MDifferentiable J 𝓘(ℝ) f) (hi : range i = f ⁻¹' {a})
    (hν : ∀ x, mvfderiv J f (i x) (ν x) < 0) (hW₁ : range i ⊆ W₁) {y : N} : 0 < ρ y ↔ f y < a := by
  rw [lt_iff_le_and_ne', lt_iff_le_and_ne, hρ.nonneg_iff h hf hi hν, ne_eq, ne_eq,
    hρ.eq_zero_iff h hf hi hν hW₁]

/-- The gradient of a normalized defining function along the boundary of the domain is the unit
normal `ν`. -/
theorem mgradient_eq [BoundarylessManifold I M] (hρ : IsNormalizedDefiningFunction f a c W₁ ρ)
    (h : IsNormalTube i ν ε c) (hW₁o : IsOpen W₁) (hW₁ : range i ⊆ W₁) (x : M) :
    mgradient J ρ (i x) = ν x := by
  rw [(hρ.eqOn.eventuallyEq_of_mem (hW₁o.mem_nhds (hW₁ (mem_range_self x)))).mgradient_eq,
    h.mgradient_coordinate_apply]

/-- **Normalized defining functions are boundary defining functions.** Let `D = {f ≤ a}` be a
regular domain and `c` a normal tube of `f⁻¹(a)` for a normal pointing into `D`. A normalized
defining function of `D`, which is the signed distance on an open neighbourhood `W₁` of `f⁻¹(a)`,
restricts to a boundary defining function on all of `D`. -/
theorem isBoundaryDefiningFunctionOn [BoundarylessManifold I M] {n : ℕ}
    (hf : ContMDiff J 𝓘(ℝ) ∞ f) (hreg : IsRegularValue J 𝓘(ℝ) f a) (hn : finrank ℝ V = n + 1)
    (hρ : IsNormalizedDefiningFunction f a c W₁ ρ) (h : IsNormalTube i ν ε c)
    (hi : range i = f ⁻¹' {a}) (hν : ∀ x, mvfderiv J f (i x) (ν x) < 0) (hW₁o : IsOpen W₁)
    (hW₁ : range i ⊆ W₁) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
    IsBoundaryDefiningFunctionOn n (ρ ∘ (Subtype.val : {x | f x ≤ a} → N)) univ := by
  let := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
  have hfd : MDifferentiable J 𝓘(ℝ) f := hf.mdifferentiable (by simp)
  refine ⟨isOpen_univ, (hρ.contMDiff.comp
    (contMDiff_subtypeVal_scalarRegularSublevel hreg hn ENat.LEInfty.out hf)).contMDiffOn,
    fun x _ hx ↦ ?_, fun x _ hx ↦ ?_, fun x _ hx ↦ ?_⟩
  · rw [interior_scalarRegularSublevel hreg hn ENat.LEInfty.out hf] at hx
    exact (hρ.pos_iff h hfd hi hν hW₁).2 hx
  · rw [boundary_scalarRegularSublevel hreg hn ENat.LEInfty.out hf] at hx
    exact (hρ.eq_zero_iff h hfd hi hν hW₁).2 hx
  · -- Near the boundary, `ρ` is the signed distance.
    have hxW : (x : N) ∈ W₁ :=
      hW₁ (hi.superset ((boundary_scalarRegularSublevel hreg hn ENat.LEInfty.out hf).subset hx))
    have heq := (hρ.eqOn.eventuallyEq_of_mem (hW₁o.mem_nhds hxW)).comp_tendsto
      (continuous_subtypeVal (p := (· ∈ {x | f x ≤ a}))).continuousAt
    rw [heq.mvfderiv_eq]
    exact (h.isBoundaryDefiningFunctionOn_coordinate hf hreg hn hi hν).mvfderiv_ne_zero x
      (hρ.subset_target hxW) hx

end IsNormalizedDefiningFunction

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
  set r := coordinate c.toOpenPartialHomeomorph
  -- The support of the cutoff `ψ` lies in the tube, so `ψ r` is smooth on `N`.
  obtain ⟨ψ, hψ, hψ01, hts, hψ1⟩ :=
    hcl₁.exists_contMDiff_tsupport_subset_eq_one_iff (I := J) c.open_target hKc
  have hψr : ContMDiff J 𝓘(ℝ) ∞ fun y ↦ ψ y * r y :=
    contMDiffOn_coordinate.contMDiff_smul_of_tsupport_subset c.open_target hψ.contMDiffOn hts
  obtain ⟨s, hs, -, hs1, hs0⟩ :=
    hf.exists_contMDiff_mem_Icc_eq_one_eq_neg_one (I := J) hopen hiW₁
  have hρ₁ {y : N} (hy : y ∈ W₁) : ψ y * r y + (1 - ψ y) * s y = r y := by
    rw [(hψ1 y).1 (hWK hy)]
    ring
  have hoff {y : N} (hy : y ∉ c.target) : ψ y * r y + (1 - ψ y) * s y = s y := by
    rw [image_eq_zero_of_notMem_tsupport fun hy' ↦ hy (hts hy')]
    ring
  have hoff₁ {y : N} (hy : y ∉ c.target) : y ∉ W₁ := fun hy' ↦ hy (hKc (hWK hy'))
  -- A convex combination of `r` and `s` lies between them.
  have hconv (y : N) : ψ y * r y + (1 - ψ y) * s y ∈ uIcc (r y) (s y) := by
    rw [← segment_eq_uIcc]
    exact ⟨ψ y, 1 - ψ y, (hψ01 y).1, sub_nonneg.2 (hψ01 y).2, by ring, by simp⟩
  have huIcc (y : N) (z : ℝ) (hz : y ∉ W₁ → s y = z) :
      ψ y * r y + (1 - ψ y) * s y ∈ uIcc (r y) z := by
    by_cases hy : y ∈ W₁
    · rw [hρ₁ hy]
      exact left_mem_uIcc
    · exact hz hy ▸ hconv y
  exact ⟨fun y ↦ ψ y * r y + (1 - ψ y) * s y,
    hψr.add ((contMDiff_const.sub hψ).mul hs), hWK.trans hKc, fun y hy ↦ hρ₁ hy,
    fun y hy hya ↦ (hoff hy).trans (hs1 y (hoff₁ hy) hya),
    fun y hy hya ↦ (hoff hy).trans (hs0 y (hoff₁ hy) hya),
    fun y _ hya ↦ huIcc y 1 fun hy ↦ hs1 y hy hya,
    fun y _ hya ↦ huIcc y (-1) fun hy ↦ hs0 y hy hya⟩

/-- **Constant radii for a compact boundary.** If the hypersurface is compact, a normal tube `c` of
it contains a normal tube `c'` of constant radius `δ`, and for every constant `0 < ε₁ < δ` the
closed tube of radius `ε₁` is closed and there is a normalized defining function relative to `c'`
which is the signed distance on the open tube of radius `ε₁`. -/
theorem IsNormalTube.exists_isNormalizedDefiningFunction_of_compactSpace [SigmaCompactSpace N]
    [CompactSpace M] (h : IsNormalTube i ν ε c) (hf : Continuous f) (hi : range i = f ⁻¹' {a}) :
    ∃ δ > 0, ∃ c' : PartialDiffeomorph (I.prod 𝓘(ℝ, ℝ)) J (M × ℝ) N ∞,
      IsNormalTube i ν (fun _ ↦ δ) c' ∧ c'.target ⊆ c.target ∧
      ∀ ε₁ ∈ Ioo 0 δ, IsClosed (riemannianExpAlong J i ν '' {p | |p.2| ≤ ε₁}) ∧
        ∃ ρ : N → ℝ, IsNormalizedDefiningFunction f a c'
          (riemannianExpAlong J i ν '' {p | |p.2| < ε₁}) ρ := by
  obtain ⟨δ, hδ, hδε⟩ := h.exists_pos_forall_lt
  have h' := h.restrOpen (continuous_const (y := δ)) (fun _ ↦ hδ) fun x ↦ (hδε x).le
  refine ⟨δ, hδ, _, h', (c.restrOpen_target _).trans_subset inter_subset_left, fun ε₁ hε₁ ↦ ?_⟩
  have hcl := (h'.isCompact_image (continuous_const (y := ε₁)) fun _ ↦ hε₁.2).isClosed
  exact ⟨hcl, h'.exists_isNormalizedDefiningFunction hf hi continuous_const (fun _ ↦ hε₁.1)
    (fun _ ↦ hε₁.2) hcl⟩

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
  have hi : range (Subtype.val : {y : N // f y = a} → N) = f ⁻¹' {a} := by ext; simp
  obtain ⟨ε, c, h, -⟩ :=
    exists_isNormalTube_neg_normalize_mgradient hf hreg hn isOpen_univ (subset_univ _)
  obtain ⟨ε₁, hpos, h1, hcl⟩ := h.exists_isClosed_image (hi ▸ hclosed)
  obtain ⟨ρ, hρ⟩ := h.exists_isNormalizedDefiningFunction hf.continuous hi
    ε₁.contMDiff.continuous hpos h1 hcl
  exact ⟨ε, ε₁, c, ρ, h, hpos, h1, hcl, hρ⟩

end TauCeti.Manifold

end
