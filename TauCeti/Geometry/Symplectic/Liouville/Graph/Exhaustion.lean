/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.SmoothTransition
public import TauCeti.Geometry.Manifold.Exhaustion
public import TauCeti.Geometry.Symplectic.Liouville.ClosedCharacteristic
public import TauCeti.Geometry.Symplectic.Liouville.Graph.ContactForm
public import TauCeti.Geometry.Symplectic.Liouville.Graph.Region
import TauCeti.Geometry.Manifold.ContMDiff.Log
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective

/-!
# A smooth exhaustion function of a Liouville graph in an ambient manifold

Let `W` be a Liouville domain in a manifold `M` (`TauCeti.IsLiouvilleDomain`), with primitive `α`
and complete Liouville field `Z`, with flow `φ`, let `ι : S → M` be a smooth injective immersion of
a compact manifold of one dimension less onto the frontier `∂W`, and let `f > 1` be smooth on `S`.
The Liouville graph `Σ_f = {φ_{log f(s)}(ι s)}` (`TauCeti.liouvilleGraph`) is a hypersurface
outside `W` on which `α` restricts to the contact form `f ι^* α`, and it bounds the region
`U_f = W ∪ {φ_t(ι s) | t < log f(s)}` (`TauCeti.liouvilleGraphRegion`), which deformation retracts
onto `W` (`TauCeti.IsLiouvilleDomain.exists_liouvilleGraphRegion_deformation`).

When `M` is a completion of `W`, the graph is the regular level of a smooth function with compact
sublevel sets built from the radial coordinate of the cylindrical end
(`TauCeti.smoothLogLiouvilleGraphFunction`). Here `M` is not assumed to be a completion: not every
point of `M` need flow into `W`, as for a domain of restricted contact type in a cotangent bundle
`T*Q` whose complete Liouville field has zeros outside it. The flow-out
`Φ(t, s) = φ_t(ι s)` is still an open embedding of the symplectization `ℝ × S` into `M`
(`TauCeti.IsLiouvilleDomain.isOpenEmbedding_flowOf_comp`), and in its coordinates the function
`L(φ_t(ι s)) = t - log f(s)`, the logarithm of `r / f` for the radial coordinate `r = eᵗ`, is
smooth on its open image.

If `M` is moreover σ-compact, there is a smooth function `G` on all of `M`
(`TauCeti.IsLiouvilleDomain.exists_smooth_exhaustion_liouvilleGraph`) with

* **compact sublevel sets** `{G ≤ c}` for every `c`;
* **the Liouville graph as its level `0`**, and **the region bounded by the graph as `{G < 0}`**;
* **`G = L` near the graph**: for some `ε > 0`, `G(φ_t(ι s)) = t - log f(s)` whenever
  `|t - log f(s)| < ε`, and every point with `|G| < ε` is of this form.

So the Liouville flow translates `G` near its level `0`, which is therefore regular, and the
contact-type argument applies: if this level has the contractible almost existence property, then
the contact form `f ι^* α` has a closed Reeb orbit whose loop on `∂W`, run at another speed, is
contractible in `M`
(`TauCeti.IsLiouvilleDomain.exists_smooth_exhaustion_liouvilleGraph_reebVectorField`). This is the
function `F_α` of the graph construction in the proof of Corollary E of Barraud, Damian, Humilière
and Oancea, in logarithmic form, for a hypersurface of restricted contact type in an arbitrary
ambient manifold.

Every contact form `β` defining the contact structure of `∂W` is reached this way: up to a nonzero
constant on each component of `S` it is `f ι^* α` for a smooth `f > 1`
(`TauCeti.IsLiouvilleDomain.exists_one_lt_forall_exists_isMIntegralCurve_reebVectorField`). So
there is a smooth function with compact sublevel sets, negative on `W` and with regular value `0`,
whose almost existence at `0` gives a closed Reeb orbit of `β` contractible in `M`
(`exists_smooth_exhaustion_forall_exists_isMIntegralCurve_reebVectorField` in
`TauCeti.IsLiouvilleDomain`).
This is how Corollary E follows from an almost existence theorem for the regular levels of proper
functions negative on a given set, such as Theorems A and C of Barraud, Damian, Humilière and
Oancea in a cotangent bundle: the set lies in `W`, hence in `{G < 0}`.

The function `G` is the smooth lower truncation of `L` at a level below its values on `W`, capped
smoothly at the value `2` far out along the flow-out, extended by its constant values to the points
of `W` and of `M` that the flow-out misses, and finally raised by a nonnegative smooth proper
function vanishing on a compact set containing everything below the cap
(`TauCeti.exists_contMDiffMap_isProperMap_nonneg_eqOn_zero`). The cap makes the extension smooth:
a point of `M` outside the flow-out and outside `W` has a neighbourhood on which the extended core
is the cap `2`, since the points of the flow-out below the cap lie in the image of a compact set.

## Main results

* `TauCeti.IsLiouvilleDomain.exists_smooth_exhaustion_liouvilleGraph`: a smooth function with
  compact sublevel sets, level `0` the Liouville graph and sublevel set `{G < 0}` the region bounded
  by the graph, which is `t - log f(s)` near the graph.

In the namespace `TauCeti.IsLiouvilleDomain`:

* `exists_smooth_exhaustion_liouvilleGraph_hasContractibleClosedCharacteristic`,
  `exists_smooth_exhaustion_liouvilleGraph_reebVectorField`: such a function, with `0` a regular
  value, for which almost existence gives a contractible closed characteristic on the graph, and a
  contractible closed Reeb orbit of `f ι^* α`.
* `exists_smooth_exhaustion_forall_exists_isMIntegralCurve_reebVectorField`: for every contact form
  `β` defining the contact structure of `∂W`, a smooth function with compact sublevel sets,
  negative on `W`, whose almost existence at the regular value `0` gives a contractible closed Reeb
  orbit of `β`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Corollary E and its proof (the graph of a
  contact form in the symplectization of a hypersurface of restricted contact type).
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Proposition 2.28 (smooth exhaustion functions).
-/

public section

open Function Module Set Topology
open scoped Manifold

namespace TauCeti

/-! ### The profile of the exhaustion function -/

/-- The profile `y ↦ -τ₂(-τ₁(y))` of the exhaustion function, where `τ₁` is the smooth lower
truncation at `a < b` and `τ₂` that at `-2 < -1`: the constant `a` on `(-∞, a]`, the identity on
`[b, 1]` and the constant `2` on `[2, ∞)`. -/
private noncomputable def graphProfile (a b y : ℝ) : ℝ :=
  -smoothLowerTruncation (-2) (-1) (-smoothLowerTruncation a b y)

private theorem contDiff_graphProfile (a b : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (graphProfile a b) :=
  ((contDiff_smoothLowerTruncation (-2) (-1)).comp
    (contDiff_smoothLowerTruncation a b).neg).neg

/-- The profile is the smooth lower truncation where that truncation is at most `1`. -/
private theorem graphProfile_of_le_one {a b y : ℝ} (hy : smoothLowerTruncation a b y ≤ 1) :
    graphProfile a b y = smoothLowerTruncation a b y := by
  rw [graphProfile, smoothLowerTruncation_of_right_le (by norm_num) (by linarith), neg_neg]

/-- Where the profile is below `1`, it is the smooth lower truncation. -/
private theorem graphProfile_eq_of_lt_one {a b y : ℝ} (hy : graphProfile a b y < 1) :
    graphProfile a b y = smoothLowerTruncation a b y := by
  refine graphProfile_of_le_one (not_lt.1 fun h1 ↦ hy.not_ge ?_)
  have := smoothLowerTruncation_lt_of_lt (a := -2) (b := -1) (s := -smoothLowerTruncation a b y)
    (by norm_num) (by linarith)
  rw [graphProfile]
  linarith

private theorem graphProfile_of_le_left {a b y : ℝ} (hab : a < b) (ha : a ≤ 1) (hy : y ≤ a) :
    graphProfile a b y = a := by
  have h1 : smoothLowerTruncation a b y = a := smoothLowerTruncation_of_le_left hab.le hy
  rw [graphProfile_of_le_one (h1.trans_le ha), h1]

private theorem graphProfile_of_two_le {a b y : ℝ} (hb : b ≤ 2) (hab : a < b) (hy : 2 ≤ y) :
    graphProfile a b y = 2 := by
  rw [graphProfile, smoothLowerTruncation_of_right_le hab (hb.trans hy),
    smoothLowerTruncation_of_le_left (by norm_num) (by linarith), neg_neg]

private theorem le_graphProfile {a b : ℝ} (hab : a < b) (ha : a ≤ 2) (y : ℝ) :
    a ≤ graphProfile a b y := by
  have hz := le_smoothLowerTruncation hab.le y
  rcases le_or_gt (smoothLowerTruncation a b y) 1 with h1 | -
  · rw [graphProfile_of_le_one h1]
    exact hz
  · -- Beyond `1`, the cap is at least `min (τ₁ y) 2 ≥ a`.
    rw [graphProfile]
    rcases le_or_gt (-2) (-smoothLowerTruncation a b y) with h2 | h2
    · linarith [smoothLowerTruncation_le_self (b := -1) h2]
    · rw [smoothLowerTruncation_of_le_left (by norm_num) h2.le]
      linarith

private theorem graphProfile_lt_zero_iff {a b y : ℝ} (hab : a < b) (hb : b ≤ 0) :
    graphProfile a b y < 0 ↔ y < 0 := by
  refine Iff.trans ?_ (smoothLowerTruncation_lt_iff (a := a) hab hb)
  refine ⟨fun h ↦ graphProfile_eq_of_lt_one (h.trans one_pos) ▸ h, fun h ↦ ?_⟩
  rwa [graphProfile_of_le_one (h.le.trans zero_le_one)]

private theorem graphProfile_eq_zero_iff {a b y : ℝ} (hab : a < b) (hb : b ≤ 0) :
    graphProfile a b y = 0 ↔ y = 0 := by
  refine Iff.trans ?_ (smoothLowerTruncation_eq_iff (a := a) hab hb)
  refine ⟨fun h ↦ graphProfile_eq_of_lt_one (h.trans_lt one_pos) ▸ h, fun h ↦ ?_⟩
  rwa [graphProfile_of_le_one (h.le.trans zero_le_one)]

/-- On `[b, 1]` the profile is the identity. -/
private theorem graphProfile_of_mem {a b y : ℝ} (hab : a < b) (hb : b ≤ y) (hy : y ≤ 1) :
    graphProfile a b y = y := by
  rw [graphProfile_of_le_one (by rwa [smoothLowerTruncation_of_right_le hab hb]),
    smoothLowerTruncation_of_right_le hab hb]

/-- Where the profile lies strictly between `b` and `1`, it is the identity. -/
private theorem graphProfile_eq_self {a b y : ℝ} (hab : a < b) (hb : b < graphProfile a b y)
    (h1 : graphProfile a b y < 1) : graphProfile a b y = y := by
  rw [graphProfile_eq_of_lt_one h1] at hb ⊢
  exact smoothLowerTruncation_of_right_le hab
    (not_lt.1 fun hy ↦ (smoothLowerTruncation_lt_of_lt hab hy).not_gt hb)

/-! ### The core function on the flow-out -/

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {S : Type*}
  {Z : (x : M) → TangentSpace I x} {W : Set M} {ι : S → M} {f : S → ℝ}

variable (Z W ι f) in
open scoped Classical in
/-- The core of the exhaustion function: the profile of `t - log f(s)` at the point `φ_t(ι s)` of
the flow-out, the constant `a` at the other points of `W` and the cap `2` elsewhere. -/
private noncomputable def graphCore (a b : ℝ) (x : M) : ℝ :=
  if hx : x ∈ range (fun p : ℝ × S ↦ flowOf Z p.1 (ι p.2)) then
    graphProfile a b (hx.choose.1 - Real.log (f hx.choose.2))
  else if x ∈ W then a else 2

private theorem graphCore_of_notMem_of_mem {a b : ℝ} {x : M}
    (hx : x ∉ range (fun p : ℝ × S ↦ flowOf Z p.1 (ι p.2))) (hxW : x ∈ W) :
    graphCore Z W ι f a b x = a := by
  rw [graphCore, dite_eq_right hx, ite_eq_left hxW]

private theorem graphCore_of_notMem_of_notMem {a b : ℝ} {x : M}
    (hx : x ∉ range (fun p : ℝ × S ↦ flowOf Z p.1 (ι p.2))) (hxW : x ∉ W) :
    graphCore Z W ι f a b x = 2 := by
  rw [graphCore, dite_eq_right hx, ite_eq_right hxW]

variable (Z W ι) in
/-- The set `W ∪ {φ_t(ι s) | 0 ≤ t ≤ T}`, outside which the core is the cap `2` once
`log f(s) + 2 ≤ T` for every `s`. -/
private noncomputable abbrev graphCoreSupport (T : ℝ) : Set M :=
  W ∪ (fun p : ℝ × S ↦ flowOf Z p.1 (ι p.2)) '' (Icc 0 T ×ˢ univ)

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I (⊤ : ℕ∞) M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S]
  [IsManifold J (⊤ : ℕ∞) S] [BoundarylessManifold J S] [CompactSpace S]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I (⊤ : ℕ∞) M] in
/-- For a continuous `f > 1` on a compact space, a level `a < 0` with `-log f ≤ a` and a time `T`
with `log f + 2 ≤ T`. -/
private theorem exists_log_bounds (hf : Continuous f) (hf₁ : ∀ s, 1 < f s) :
    ∃ a < 0, ∃ T, (∀ s, -Real.log (f s) ≤ a) ∧ ∀ s, Real.log (f s) + 2 ≤ T := by
  obtain ⟨B, hB⟩ := (isCompact_range (hf.log fun s ↦ (zero_lt_one.trans (hf₁ s)).ne')).bddAbove
  have hT (s : S) : Real.log (f s) + 2 ≤ B + 2 := by linarith [hB (mem_range_self s)]
  rcases isEmpty_or_nonempty S with hS | hS
  · exact ⟨-1, by norm_num, B + 2, fun s ↦ isEmptyElim s, hT⟩
  obtain ⟨s₀, -, hs₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf.continuousOn
  exact ⟨-Real.log (f s₀), neg_neg_of_pos (Real.log_pos (hf₁ s₀)), B + 2, fun s ↦ neg_le_neg
    (Real.log_le_log (zero_lt_one.trans (hf₁ s₀)) (isMinOn_iff.1 hs₀ s (mem_univ s))), hT⟩

namespace IsLiouvilleDomain

variable (h : IsLiouvilleDomain ω α W) (hZ : RoughForm.interior Z ω.val = α.val)
  (hc : IsCompleteVectorField Z) (hι : ContMDiff J I (⊤ : ℕ∞) ι)
  (hιs : ∀ s, Injective (mfderiv J I ι s)) (hinj : Injective ι) (hιW : range ι = frontier W)
  (hdim : finrank ℝ E' + 1 = finrank ℝ E) (hf : ContMDiff J 𝓘(ℝ) (⊤ : ℕ∞) f)
  (hf₁ : ∀ s, 1 < f s)

section Core

variable {a b T : ℝ} (hab : a < b) (hb : b ≤ 0) (ha : ∀ s, -Real.log (f s) ≤ a)
  (hT : ∀ s, Real.log (f s) + 2 ≤ T)

omit [FiniteDimensional ℝ E] [TopologicalSpace S] [CompactSpace S] in
include h hZ hc hinj hιW in
private theorem graphCore_flowOf (t : ℝ) (s : S) :
    graphCore Z W ι f a b (flowOf Z t (ι s)) = graphProfile a b (t - Real.log (f s)) := by
  have hΦi := h.injective_flowOf_comp hZ hc hinj (hιW ▸ mem_range_self ·)
  have hx : flowOf Z t (ι s) ∈ range (fun p : ℝ × S ↦ flowOf Z p.1 (ι p.2)) := ⟨(t, s), rfl⟩
  rw [graphCore, dite_eq_left hx, @hΦi hx.choose (t, s) hx.choose_spec]

omit [FiniteDimensional ℝ E] [TopologicalSpace S] [CompactSpace S] in
include h hZ hc hinj hιW in
/-- Case analysis on the core: it is the profile of `t - log f(s)` at the point `φ_t(ι s)` of the
flow-out, the constant `a` at the other points of `W` and the cap `2` elsewhere. -/
private theorem graphCore_cases (P : M → ℝ → Prop)
    (hΦ : ∀ t s, P (flowOf Z t (ι s)) (graphProfile a b (t - Real.log (f s))))
    (hW : ∀ x ∈ W, x ∉ range (fun p : ℝ × S ↦ flowOf Z p.1 (ι p.2)) → P x a)
    (h2 : ∀ x ∉ W, x ∉ range (fun p : ℝ × S ↦ flowOf Z p.1 (ι p.2)) → P x 2) (x : M) :
    P x (graphCore Z W ι f a b x) := by
  by_cases hxΦ : x ∈ range (fun p : ℝ × S ↦ flowOf Z p.1 (ι p.2))
  · obtain ⟨⟨t, s⟩, rfl⟩ := hxΦ
    rw [h.graphCore_flowOf hZ hc hinj hιW]
    exact hΦ t s
  by_cases hxW : x ∈ W
  · rw [graphCore_of_notMem_of_mem hxΦ hxW]
    exact hW x hxW hxΦ
  · rw [graphCore_of_notMem_of_notMem hxΦ hxW]
    exact h2 x hxW hxΦ

include h hZ hc hι hιs hinj hιW hdim in
/-- The set `W ∪ {φ_t(ι s) | 0 ≤ t ≤ T}` is compact. -/
private theorem isCompact_graphCoreSupport : IsCompact (graphCoreSupport Z W ι T) :=
  h.isCompact.union ((isCompact_Icc.prod isCompact_univ).image
    (h.isOpenEmbedding_flowOf_comp hZ hc hι hιs hinj (hιW ▸ mem_range_self ·)
      hdim.symm).continuous)

omit [FiniteDimensional ℝ E] [TopologicalSpace S] [CompactSpace S] in
include h hZ hc hinj hιW hab hb hT in
/-- Outside `W` and the flow-out up to the time `T`, the core is the cap `2`. -/
private theorem graphCore_eq_two {x : M} (hx : x ∉ graphCoreSupport Z W ι T) :
    graphCore Z W ι f a b x = 2 := by
  refine h.graphCore_cases hZ hc hinj hιW (a := a) (b := b)
    (fun x y ↦ x ∉ graphCoreSupport Z W ι T → y = 2) (fun t s hx ↦ ?_)
    (fun _ hxW _ hx ↦ (hx (Or.inl hxW)).elim) (fun _ _ _ _ ↦ rfl) x hx
  have ht : 0 < t := not_le.1 fun ht ↦
    hx (Or.inl ((h.flowOf_mem_iff_of_mem_frontier hZ hc (hιW ▸ mem_range_self s)).2 ht))
  have hTt : T < t := not_le.1 fun hTt ↦ hx (Or.inr ⟨(t, s), ⟨⟨ht.le, hTt⟩, mem_univ _⟩, rfl⟩)
  exact graphProfile_of_two_le (by linarith) hab (by linarith [hT s])

include h hZ hc hι hιs hinj hιW hdim hf hf₁ hab hb ha hT in
/-- The core is smooth on all of `M`. -/
private theorem contMDiff_graphCore :
    ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) (graphCore Z W ι f a b) := by
  set Φ := fun p : ℝ × S ↦ flowOf Z p.1 (ι p.2)
  have hιW' (s : S) : ι s ∈ frontier W := hιW ▸ mem_range_self s
  have hΦi : Injective Φ := h.injective_flowOf_comp hZ hc hinj hιW'
  have hΦl := h.isLocalDiffeomorph_flowOf_comp hZ hc hι hιs hιW' hdim.symm
  have hopen : IsOpen (range Φ) := (h.isOpenEmbedding_flowOf_comp hZ hc hι hιs hinj hιW'
    hdim.symm).isOpen_range
  intro x
  by_cases hxΦ : x ∈ range Φ
  · -- On the open flow-out the core is the profile of `t - log f(s)`, read off by the smooth
    -- inverse of `Φ`.
    have : Nonempty S := ⟨hxΦ.choose.2⟩
    have hinv : ContMDiffAt I (𝓘(ℝ).prod J) (⊤ : ℕ∞) (invFunOn Φ univ) x := by
      have := (hΦl.isLocalDiffeomorphOn univ).contMDiffOn_invFunOn isOpen_univ hΦi.injOn
      rw [image_univ] at this
      exact this.contMDiffAt (hopen.mem_nhds hxΦ)
    have hev : graphCore Z W ι f a b =ᶠ[𝓝 x] fun y ↦ graphProfile a b
        ((invFunOn Φ univ y).1 - Real.log (f (invFunOn Φ univ y).2)) := by
      filter_upwards [hopen.mem_nhds hxΦ] with y ⟨⟨t, s⟩, hy⟩
      rw [← hy, hΦi.injOn.leftInvOn_invFunOn (mem_univ (t, s))]
      exact h.graphCore_flowOf hZ hc hinj hιW t s
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
    exact (contDiff_graphProfile a b).contDiffAt.comp_contMDiffAt ((contMDiffAt_fst.comp x hinv).sub
      (((hf _).comp x (contMDiffAt_snd.comp x hinv)).log
        (zero_lt_one.trans (hf₁ _)).ne'))
  by_cases hxW : x ∈ W
  · -- In the interior of `W` the core is the constant `a`.
    have hxi : x ∈ interior W := by
      by_contra hxi
      obtain ⟨s, hs⟩ : x ∈ range ι := hιW ▸ ⟨subset_closure hxW, hxi⟩
      exact hxΦ ⟨(0, s), by simp only [Φ, flowOf_zero, hs]⟩
    refine (contMDiffAt_const : ContMDiffAt I 𝓘(ℝ) _ (fun _ ↦ a) x).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_interior.mem_nhds hxi] with y hy
    refine h.graphCore_cases hZ hc hinj hιW (a := a) (b := b)
      (fun y v ↦ y ∈ interior W → v = a) (fun t s hy ↦ ?_) (fun _ _ _ _ ↦ rfl)
      (fun _ hyW _ hy ↦ (hyW (interior_subset hy)).elim) y hy
    have ht := (h.flowOf_mem_iff_of_mem_frontier hZ hc (hιW' s)).1 (interior_subset hy)
    exact graphProfile_of_le_left hab (by linarith) (by linarith [ha s])
  · -- Outside `W` and the flow-out, the core is the cap `2` near `x`.
    have hxC : x ∉ graphCoreSupport Z W ι T := fun hxC ↦
      hxC.elim hxW fun ⟨p, _, hp⟩ ↦ hxΦ ⟨p, hp⟩
    refine (contMDiffAt_const : ContMDiffAt I 𝓘(ℝ) _ (fun _ ↦ (2 : ℝ)) x).congr_of_eventuallyEq ?_
    filter_upwards [(h.isCompact_graphCoreSupport hZ hc hι hιs hinj hιW hdim).isClosed.isOpen_compl
      |>.mem_nhds hxC] with y hy
    exact h.graphCore_eq_two hZ hc hinj hιW hab hb hT hy

omit [FiniteDimensional ℝ E] [TopologicalSpace S] [CompactSpace S] in
include h hZ hc hinj hιW hab hb in
/-- The level `0` of the core is the Liouville graph. -/
private theorem graphCore_eq_zero_iff {x : M} :
    graphCore Z W ι f a b x = 0 ↔ x ∈ range (liouvilleGraph Z ι f) := by
  have hΦi := h.injective_flowOf_comp hZ hc hinj (hιW ▸ mem_range_self ·)
  have hne {x : M} (hxΦ : x ∉ range (fun p : ℝ × S ↦ flowOf Z p.1 (ι p.2))) :
      x ∉ range (liouvilleGraph Z ι f) := fun ⟨s, hs⟩ ↦
    hxΦ ⟨(Real.log (f s), s), by rw [← hs, liouvilleGraph_apply]⟩
  refine h.graphCore_cases hZ hc hinj hιW (a := a) (b := b)
    (fun x y ↦ y = 0 ↔ x ∈ range (liouvilleGraph Z ι f)) (fun t s ↦ ?_)
    (fun _ _ hxΦ ↦ iff_of_false (hab.trans_le hb).ne (hne hxΦ))
    (fun _ _ hxΦ ↦ iff_of_false two_ne_zero (hne hxΦ)) x
  rw [graphProfile_eq_zero_iff hab hb, sub_eq_zero]
  refine ⟨fun ht ↦ ⟨s, by rw [liouvilleGraph_apply, ht]⟩, fun ⟨s', hs'⟩ ↦ ?_⟩
  rw [liouvilleGraph_apply] at hs'
  obtain ⟨ht, rfl⟩ := Prod.mk_inj.1 (@hΦi (Real.log (f s'), s') (t, s) hs')
  exact ht.symm

omit [FiniteDimensional ℝ E] [TopologicalSpace S] [CompactSpace S] in
include h hZ hc hinj hιW hf₁ hab hb in
/-- The sublevel set `{G < 0}` of the core is the region bounded by the Liouville graph. -/
private theorem graphCore_lt_zero_iff {x : M} :
    graphCore Z W ι f a b x < 0 ↔ x ∈ liouvilleGraphRegion Z W ι f := by
  have hιW' (s : S) : ι s ∈ frontier W := hιW ▸ mem_range_self s
  have hΦi := h.injective_flowOf_comp hZ hc hinj hιW'
  refine h.graphCore_cases hZ hc hinj hιW (a := a) (b := b)
    (fun x y ↦ y < 0 ↔ x ∈ liouvilleGraphRegion Z W ι f) (fun t s ↦ ?_)
    (fun _ hxW _ ↦ iff_of_true (hab.trans_le hb) (mem_liouvilleGraphRegion.2 (Or.inl hxW)))
    (fun _ hxW hxΦ ↦ iff_of_false (by norm_num) fun hx ↦ (mem_liouvilleGraphRegion.1 hx).elim hxW
      fun ⟨t, s, _, hts⟩ ↦ hxΦ ⟨(t, s), hts⟩) x
  rw [mem_liouvilleGraphRegion, graphProfile_lt_zero_iff hab hb, sub_neg]
  refine ⟨fun ht ↦ Or.inr ⟨t, s, ht, rfl⟩, ?_⟩
  rintro (hW | ⟨t', s', ht', heq⟩)
  · -- A point of the trajectory through `ι s` lies in `W` only at a time `t ≤ 0 < log f(s)`.
    linarith [(h.flowOf_mem_iff_of_mem_frontier hZ hc (hιW' s)).1 hW, Real.log_pos (hf₁ s)]
  · obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 (@hΦi (t', s') (t, s) heq)
    exact ht'

omit [FiniteDimensional ℝ E] [TopologicalSpace S] [CompactSpace S] in
include h hZ hc hinj hιW hab in
/-- The core is at least `a`. -/
private theorem le_graphCore (ha₂ : a ≤ 2) (x : M) : a ≤ graphCore Z W ι f a b x :=
  h.graphCore_cases hZ hc hinj hιW (fun _ y ↦ a ≤ y) (fun _ _ ↦ le_graphProfile hab ha₂ _)
    (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ ha₂) x

omit [FiniteDimensional ℝ E] [TopologicalSpace S] [CompactSpace S] in
include h hZ hc hinj hιW hab in
/-- Where `|graphCore| < ε` for `ε ≤ -b` and `ε ≤ 1`, the core is `t - log f(s)` at a point
`φ_t(ι s)`. -/
private theorem exists_graphCore_eq {ε : ℝ} (hεb : ε ≤ -b) (hε₁ : ε ≤ 1) {x : M}
    (hx : |graphCore Z W ι f a b x| < ε) :
    ∃ t s, flowOf Z t (ι s) = x ∧ graphCore Z W ι f a b x = t - Real.log (f s) :=
  h.graphCore_cases hZ hc hinj hιW (a := a) (b := b)
    (fun x y ↦ |y| < ε → ∃ t s, flowOf Z t (ι s) = x ∧ y = t - Real.log (f s))
    (fun t s hx ↦ ⟨t, s, rfl, graphProfile_eq_self hab (by linarith [(abs_lt.1 hx).1])
      (by linarith [(abs_lt.1 hx).2])⟩)
    (fun _ _ _ hx ↦ by linarith [(abs_lt.1 hx).1]) (fun _ _ _ hx ↦ by linarith [(abs_lt.1 hx).2])
    x hx

omit [FiniteDimensional ℝ E] [TopologicalSpace S] [CompactSpace S] in
include h hZ hc hinj hιW hab hb hT in
/-- Adding a nonnegative function vanishing where the core is below the cap does not change the
level `0`. -/
private theorem graphCore_add_eq_zero_iff {ρ : M → ℝ} (hρ₀ : ∀ x, 0 ≤ ρ x)
    (hρ : EqOn ρ 0 (graphCoreSupport Z W ι T)) {x : M} :
    graphCore Z W ι f a b x + ρ x = 0 ↔ x ∈ range (liouvilleGraph Z ι f) := by
  rw [← h.graphCore_eq_zero_iff hZ hc hinj hιW hab hb]
  by_cases hx : x ∈ graphCoreSupport Z W ι T
  · rw [hρ hx, Pi.zero_apply, add_zero]
  · rw [h.graphCore_eq_two hZ hc hinj hιW hab hb hT hx]
    exact iff_of_false (by linarith [hρ₀ x]) two_ne_zero

omit [FiniteDimensional ℝ E] [TopologicalSpace S] [CompactSpace S] in
include h hZ hc hinj hιW hf₁ hab hb hT in
/-- Adding a nonnegative function vanishing where the core is below the cap does not change the
sublevel set `{G < 0}`. -/
private theorem graphCore_add_lt_zero_iff {ρ : M → ℝ} (hρ₀ : ∀ x, 0 ≤ ρ x)
    (hρ : EqOn ρ 0 (graphCoreSupport Z W ι T)) {x : M} :
    graphCore Z W ι f a b x + ρ x < 0 ↔ x ∈ liouvilleGraphRegion Z W ι f := by
  rw [← h.graphCore_lt_zero_iff hZ hc hinj hιW hf₁ hab hb]
  by_cases hx : x ∈ graphCoreSupport Z W ι T
  · rw [hρ hx, Pi.zero_apply, add_zero]
  · rw [h.graphCore_eq_two hZ hc hinj hιW hab hb hT hx]
    exact iff_of_false (by linarith [hρ₀ x]) (by norm_num)

end Core

/-! ### The exhaustion function -/

include h hZ hc hι hιs hinj hιW hdim hf hf₁ in
/-- **A smooth exhaustion function of a Liouville graph.** Let `W` be a Liouville domain in a
σ-compact manifold `M` whose Liouville field `Z` is complete, with flow `φ`, let `ι : S → M` be a
smooth injective immersion of a compact boundaryless manifold of one dimension less onto the
frontier of `W`, and let `f > 1` be smooth on `S`. Then there is a smooth function `G` on `M` with
compact sublevel sets whose level `0` is the Liouville graph of `f` and whose sublevel set
`{G < 0}` is the region bounded by the graph, and which near the graph is the logarithm of `r / f`
in the coordinates of the flow-out: for some `ε > 0`, `G(φ_t(ι s)) = t - log f(s)` whenever
`|t - log f(s)| < ε`, and every point where `|G| < ε` is such a point `φ_t(ι s)`. -/
theorem exists_smooth_exhaustion_liouvilleGraph [SigmaCompactSpace M] :
    ∃ G : M → ℝ, ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) G ∧ (∀ c, IsCompact {x | G x ≤ c}) ∧
      {x | G x = 0} = range (liouvilleGraph Z ι f) ∧
      {x | G x < 0} = liouvilleGraphRegion Z W ι f ∧
      ∃ ε > 0, (∀ t s, |t - Real.log (f s)| < ε → G (flowOf Z t (ι s)) = t - Real.log (f s)) ∧
        ∀ x, |G x| < ε → ∃ t s, flowOf Z t (ι s) = x ∧ |t - Real.log (f s)| < ε := by
  -- Levels `a < b < 0` below `t - log f(s)` on `W`, and a time `T` beyond the graph.
  obtain ⟨a, ha₀, T, ha, hT⟩ := exists_log_bounds hf.continuous hf₁
  set b := a / 2 with hb_def
  have hab : a < b := by linarith
  have hb₀ : b < 0 := by linarith
  have hb : b ≤ 0 := hb₀.le
  -- Add a smooth proper function vanishing on the compact set `C` off which the core is `2`.
  set C := graphCoreSupport Z W ι T
  obtain ⟨ρ, hρp, hρ₀, hρC⟩ := exists_contMDiffMap_isProperMap_nonneg_eqOn_zero I
    (h.isCompact_graphCoreSupport hZ hc hι hιs hinj hιW hdim : IsCompact C)
  have hG : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) fun x ↦ graphCore Z W ι f a b x + ρ x :=
    (h.contMDiff_graphCore hZ hc hι hιs hinj hιW hdim hf hf₁ hab hb ha hT).add ρ.contMDiff
  set ε := min (-b) 1
  refine ⟨fun x ↦ graphCore Z W ι f a b x + ρ x, hG, fun c ↦ ?_,
    Set.ext fun x ↦ h.graphCore_add_eq_zero_iff hZ hc hinj hιW hab hb hT hρ₀ hρC,
    Set.ext fun x ↦ h.graphCore_add_lt_zero_iff hZ hc hinj hιW hf₁ hab hb hT hρ₀ hρC, ε,
    lt_min (neg_pos.2 hb₀) one_pos, fun t s hts ↦ ?_, fun x hx ↦ ?_⟩
  · -- The core is at least `a`, so `{G ≤ c}` is a closed subset of the compact `ρ⁻¹[0, c - a]`.
    refine (hρp.isCompact_preimage (isCompact_Icc (a := 0) (b := c - a))).of_isClosed_subset
      (isClosed_le hG.continuous continuous_const) fun x (hx : _ ≤ c) ↦ ⟨hρ₀ x, ?_⟩
    linarith [h.le_graphCore hZ hc hinj hιW hab (by linarith) (b := b) (f := f) x]
  · -- Near the graph the point lies in `C`, and the core is `t - log f(s)`.
    have hts' := abs_lt.1 hts
    have hxC : flowOf Z t (ι s) ∈ C := Or.inr ⟨(t, s), ⟨⟨by linarith [ha s, min_le_left (-b) 1],
      by linarith [hT s, min_le_right (-b) 1]⟩, mem_univ _⟩, rfl⟩
    beta_reduce
    rw [hρC hxC, Pi.zero_apply, add_zero, h.graphCore_flowOf hZ hc hinj hιW]
    exact graphProfile_of_mem hab (by linarith [min_le_left (-b) 1])
      (by linarith [min_le_right (-b) 1])
  · -- Where `|G| < ε ≤ 1`, the point lies in `C`, where `G` is the core.
    beta_reduce at hx
    have hxC : x ∈ C := by_contra fun hxC ↦ by
      linarith [h.graphCore_eq_two hZ hc hinj hιW hab hb hT hxC, hρ₀ x, (abs_lt.1 hx).2,
        min_le_right (-b) 1]
    rw [hρC hxC, Pi.zero_apply, add_zero] at hx
    obtain ⟨t, s, rfl, hGt⟩ :=
      h.exists_graphCore_eq hZ hc hinj hιW hab (min_le_left _ _) (min_le_right _ _) hx
    exact ⟨t, s, rfl, hGt ▸ hx⟩

include h hZ hc hι hιs hinj hιW hdim hf hf₁ in
/-- **Almost existence on a Liouville graph in an ambient manifold gives a closed characteristic on
the graph.** Let `W` be a Liouville domain in a σ-compact manifold `M` with primitive `α` and
complete Liouville field `Z`, let `ι : S → M` be a smooth injective immersion of a compact
boundaryless manifold of one dimension less onto the frontier of `W`, and let `f > 1` be smooth on
`S`. Then there is a smooth function `G` on `M` with compact sublevel sets and regular value `0`,
whose level `0` is the Liouville graph of `f` and whose sublevel set `{G < 0}` is the region bounded
by the graph, such that if the level `0` has the contractible almost existence property in `M`,
then it carries a closed characteristic contractible in `M`. -/
theorem exists_smooth_exhaustion_liouvilleGraph_hasContractibleClosedCharacteristic
    [SigmaCompactSpace M] :
    ∃ G : M → ℝ, ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) G ∧ (∀ c, IsCompact {x | G x ≤ c}) ∧
      IsRegularValue I 𝓘(ℝ) G 0 ∧ {x | G x = 0} = range (liouvilleGraph Z ι f) ∧
      {x | G x < 0} = liouvilleGraphRegion Z W ι f ∧
      (ω.HasContractibleAlmostExistence univ G 0 →
        ω.HasContractibleClosedCharacteristic univ G 0) := by
  obtain ⟨G, hG, hGc, h0, hneg, ε, hε, hGt, hGx⟩ :=
    h.exists_smooth_exhaustion_liouvilleGraph hZ hc hι hιs hinj hιW hdim hf hf₁
  have hZ1 : ContMDiff I I.tangent 1 (T% Z) := (h.contMDiff_of_interior_eq hZ).of_le (by simp)
  have hGd (x : M) (_ : G x ∈ Ioo (0 - ε) (0 + ε)) : MDifferentiableAt I 𝓘(ℝ) G x :=
    (hG x).mdifferentiableAt (by simp)
  -- The Liouville flow translates `G` on the band `|G| < ε`.
  have htr (x : M) (t : ℝ) (hx : G x ∈ Ioo (0 - ε) (0 + ε))
      (hxt : G x + t ∈ Ioo (0 - ε) (0 + ε)) : G (flowOf Z t x) = G x + t := by
    obtain ⟨t₀, s, rfl, hts⟩ := hGx x (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    rw [hGt t₀ s hts] at hxt ⊢
    rw [(flowOf_add hZ1 (hc.mem_flowDomain t₀ (ι s)) (hc.mem_flowDomain t _)).2,
      hGt _ s (abs_lt.2 ⟨by linarith [hxt.1], by linarith [hxt.2]⟩)]
    ring
  exact ⟨G, hG, hGc, isRegularValue_of_apply_flowOf_eq_add hZ1 hGd htr ⟨by linarith, by linarith⟩,
    h0, hneg, (h.isLiouvilleVectorField hZ).hasContractibleClosedCharacteristic_univ
      h.isNondegenerate hc hZ1 hε hGd htr⟩

include h hZ hc hι hιs hinj hιW hdim hf hf₁ in
/-- **Almost existence on a Liouville graph in an ambient manifold gives a contractible closed Reeb
orbit**, the step from almost existence to closed Reeb orbits in Corollary E of
Barraud–Damian–Humilière–Oancea, without a completion. Let `W` be a Liouville domain in a
σ-compact manifold `M` with primitive `α` and complete Liouville field, let `ι : S → M` be a smooth
injective immersion of a compact boundaryless manifold of one dimension less onto the frontier of
`W`, and let `f > 1` be smooth on `S`. Then there is a smooth function `G` on `M` with compact
sublevel sets and regular value `0`, whose level `0` is the Liouville graph `j` of `f` and whose
sublevel set `{G < 0}` is the region bounded by the graph, such that if the level `0` has the
contractible almost existence property in `M`, then the contact form `j^* α = f ι^* α` has a
closed Reeb orbit `γ` whose loop `ι ∘ γ` on the boundary of `W`, run at another speed, is
contractible in `M`. -/
theorem exists_smooth_exhaustion_liouvilleGraph_reebVectorField [SigmaCompactSpace M] :
    ∃ G : M → ℝ, ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) G ∧ (∀ c, IsCompact {x | G x ≤ c}) ∧
      IsRegularValue I 𝓘(ℝ) G 0 ∧ {x | G x = 0} = range (liouvilleGraph Z ι f) ∧
      {x | G x < 0} = liouvilleGraphRegion Z W ι f ∧
      (ω.HasContractibleAlmostExistence univ G 0 →
        ∃ γ : ℝ → S, IsMIntegralCurve γ (SmoothForm.mpullback (liouvilleGraph Z ι f)
            (contMDiff_liouvilleGraph le_top (h.contMDiff_of_interior_eq hZ) hc hι hf
              fun s ↦ (zero_lt_one.trans (hf₁ s)).ne') α).reebVectorField ∧
          (∃ τ, τ ≠ 0 ∧ Periodic γ τ) ∧
          ∃ (T : ℝ) (ψ : ℝ ≃ₜ ℝ), 0 < T ∧
            ∃ g : C(AddCircle T, M), g.Nullhomotopic ∧ ∀ t : ℝ, g t = ι (γ (ψ t))) := by
  obtain ⟨G, hG, hGc, hreg, h0, hneg, hcc⟩ :=
    h.exists_smooth_exhaustion_liouvilleGraph_hasContractibleClosedCharacteristic hZ hc hι hιs hinj
      hιW hdim hf hf₁
  exact ⟨G, hG, hGc, hreg, h0, hneg, fun hae ↦
    h.exists_isMIntegralCurve_reebVectorField_of_hasContractibleClosedCharacteristic hZ hc hι
      hinj hιs (hιW ▸ mem_range_self ·) hf (fun s ↦ zero_lt_one.trans (hf₁ s)) hdim
      (hG.of_le (by simp)) hreg h0 (hcc hae)⟩

include h hZ hc hι hιs hinj hιW hdim in
/-- **Corollary E of Barraud–Damian–Humilière–Oancea, reduced to almost existence.** Let `W` be a
Liouville domain in a σ-compact manifold `M` with primitive `α` and complete Liouville field `Z`,
let `ι : S → M` be a smooth injective immersion of a compact boundaryless manifold of one dimension
less onto the frontier of `W`, and let `β` be a contact form on `S` with the contact distribution
of `ι^* α`, with either coorientation. Then there is a smooth function `G` on `M` with compact
sublevel sets and regular value `0` such that `W ⊆ {G < 0}`, and such that if the level `0` has the
contractible almost existence property in `M`, then `β` has a closed Reeb orbit `γ` whose loop
`ι ∘ γ` on the boundary of `W`, run at another speed, is contractible in `M`.

So an almost existence theorem for the regular levels of the functions with compact sublevel sets
that are negative on a set `K ⊆ W`, such as Theorems A and C of Barraud–Damian–Humilière–Oancea in
a cotangent bundle, with `K` the image of a closed manifold, gives a contractible closed Reeb orbit
of every contact form defining the contact structure of the boundary of `W`. The level `0` of `G`
is the Liouville graph of a function `f > 1` with `f ι^* α = a β` for a nonzero constant `a` on each
component of `S`, and `{G < 0}` is the region it bounds, which deformation retracts onto `W`
(`TauCeti.IsLiouvilleDomain.exists_liouvilleGraphRegion_deformation`). -/
theorem exists_smooth_exhaustion_forall_exists_isMIntegralCurve_reebVectorField
    [SigmaCompactSpace M] [FiniteDimensional ℝ E'] {β : SmoothForm J S ℝ 1}
    (hβ : β.IsContactForm)
    (hker : β.kerDistribution = (SmoothForm.mpullback ι hι α).kerDistribution) :
    ∃ G : M → ℝ, ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) G ∧ (∀ c, IsCompact {x | G x ≤ c}) ∧
      IsRegularValue I 𝓘(ℝ) G 0 ∧ W ⊆ {x | G x < 0} ∧
      (ω.HasContractibleAlmostExistence univ G 0 →
        ∃ γ : ℝ → S, IsMIntegralCurve γ β.reebVectorField ∧ (∃ τ, τ ≠ 0 ∧ Periodic γ τ) ∧
          ∃ (T : ℝ) (ψ : ℝ ≃ₜ ℝ), 0 < T ∧
            ∃ g : C(AddCircle T, M), g.Nullhomotopic ∧ ∀ t : ℝ, g t = ι (γ (ψ t))) := by
  -- The graph of a suitable `f > 1` turns closed characteristics into closed Reeb orbits of `β`.
  obtain ⟨f, hf, hf₁, hE⟩ := h.exists_one_lt_forall_exists_isMIntegralCurve_reebVectorField hZ hc
    hι hinj hιs (hιW ▸ mem_range_self ·) hdim hβ hker
  -- Its exhaustion function turns almost existence into a closed characteristic on the graph.
  obtain ⟨G, hG, hGc, hreg, h0, hneg, hcc⟩ :=
    h.exists_smooth_exhaustion_liouvilleGraph_hasContractibleClosedCharacteristic hZ hc hι hιs hinj
      hιW hdim hf hf₁
  exact ⟨G, hG, hGc, hreg, hneg ▸ subset_liouvilleGraphRegion,
    fun hae ↦ hE (hG.of_le (by simp)) hreg h0 (hcc hae)⟩

end IsLiouvilleDomain

end TauCeti
