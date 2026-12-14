/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.SmoothLowerTruncation
public import TauCeti.Geometry.Manifold.Exhaustion
public import TauCeti.Geometry.Symplectic.Liouville.ClosedCharacteristic
public import TauCeti.Geometry.Symplectic.Liouville.Graph.ContactForm
public import TauCeti.Geometry.Symplectic.Liouville.Graph.Region
import TauCeti.Geometry.Contact.Transition
import TauCeti.Geometry.Manifold.ContMDiff.Log
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.MFDeriv.Basic

/-!
# A smooth exhaustion function of a Liouville graph in an ambient manifold

Let `W` be a Liouville domain in a manifold `M` (`TauCeti.IsLiouvilleDomain`), with primitive `α`
and complete Liouville field `Z`, with flow `φ`, let `ι : S → M` be a smooth injective immersion of
a boundaryless manifold of one dimension less onto the frontier `∂W`, and let `f > 1` be smooth
on `S`. The flow-out embeds `S` at time zero onto the compact frontier, so `S` is compact.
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
(`exists_smooth_exhaustion_exists_isMIntegralCurve_reebVectorField` in
`TauCeti.IsLiouvilleDomain`).
This is how Corollary E follows from an almost existence theorem for the regular levels of proper
functions negative on a given set, such as Theorems A and C of Barraud, Damian, Humilière and
Oancea in a cotangent bundle: the set lies in `W`, hence in `{G < 0}`.

The function `G` is the smooth lower truncation of `L` at an upper bound for its values
on `W`, capped smoothly at the value `2` far out along the flow-out, extended by its constant
values to the points of `W` and of `M` that the flow-out misses, and finally raised by a nonnegative
smooth proper function vanishing on a compact set containing everything below the cap
(`TauCeti.exists_contMDiffMap_isProperMap_nonneg_eqOn_zero_iff_isCompact_closure`). The cap makes
the extension smooth: a point of `M` outside the flow-out and outside `W` has a neighbourhood on
which the extended core is the cap `2`, since the part of the flow-out below the cap outside
`W` lies in the image of a compact strip.

## Main results

* `TauCeti.IsLiouvilleDomain.exists_smooth_exhaustion_liouvilleGraph`: a smooth function with
  compact sublevel sets, level `0` the Liouville graph and sublevel set `{G < 0}` the region bounded
  by the graph, which is `t - log f(s)` near the graph.

In the namespace `TauCeti.IsLiouvilleDomain`:

* `exists_smooth_exhaustion_liouvilleGraph_hasContractibleClosedCharacteristic`,
  `exists_smooth_exhaustion_liouvilleGraph_reebVectorField`: such a function, with `0` a regular
  value, for which almost existence gives a contractible closed characteristic on the graph, and a
  contractible closed Reeb orbit of `f ι^* α`.
* `exists_smooth_exhaustion_exists_isMIntegralCurve_reebVectorField`: for every contact form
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
truncation at `a < b ≤ 0` and `τ₂` that at `-2 < -1`: the constant `a` on `(-∞, a]`, the identity on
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

private theorem graphProfile_of_le_left {a b y : ℝ} (hab : a ≤ b) (ha : a ≤ 1) (hy : y ≤ a) :
    graphProfile a b y = a := by
  have h1 : smoothLowerTruncation a b y = a := smoothLowerTruncation_of_le_left hab hy
  rw [graphProfile_of_le_one (h1.trans_le ha), h1]

private theorem graphProfile_of_two_le {a b y : ℝ} (hb : b ≤ 2) (hab : a < b) (hy : 2 ≤ y) :
    graphProfile a b y = 2 := by
  rw [graphProfile, smoothLowerTruncation_of_right_le hab (hb.trans hy),
    smoothLowerTruncation_of_le_left (by norm_num) (by linarith), neg_neg]

private theorem graphProfile_lt_zero_iff {a b y : ℝ} (hab : a < b) (hb : b ≤ 0) :
    graphProfile a b y < 0 ↔ y < 0 := by
  refine Iff.trans ?_ (smoothLowerTruncation_lt_iff (a := a) hab hb)
  refine ⟨fun h ↦ graphProfile_eq_of_lt_one (h.trans one_pos) ▸ h, fun h ↦ ?_⟩
  rwa [graphProfile_of_le_one (h.le.trans zero_le_one)]

/-- On `[b, 1]` the profile is the identity. -/
private theorem graphProfile_of_mem {a b y : ℝ} (hab : a < b) (hb : b ≤ y) (hy : y ≤ 1) :
    graphProfile a b y = y := by
  rw [graphProfile_of_le_one (by rwa [smoothLowerTruncation_of_right_le hab hb]),
    smoothLowerTruncation_of_right_le hab hb]

/-- Where the profile lies strictly between `b` and `1`, it is the identity. -/
private theorem graphProfile_eq_self {a b y : ℝ} (hab : a < b) (hb : b < graphProfile a b y)
    (h1 : graphProfile a b y < 1) : graphProfile a b y = y := by
  have heq := graphProfile_eq_of_lt_one h1
  exact ((smoothLowerTruncation_eq_iff hab hb.le).1 heq.symm).symm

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

section Core

variable {a b : ℝ}

/-- Evaluating the core in flow coordinates requires only injectivity of the flow-out. -/
private theorem graphCore_flowOf
    (hΦ : Injective (fun p : ℝ × S ↦ flowOf Z p.1 (ι p.2))) (t : ℝ) (s : S) :
    graphCore Z W ι f a b (flowOf Z t (ι s)) = graphProfile a b (t - Real.log (f s)) := by
  have hx : flowOf Z t (ι s) ∈ range (fun p : ℝ × S ↦ flowOf Z p.1 (ι p.2)) := ⟨(t, s), rfl⟩
  rw [graphCore, dite_eq_left hx, @hΦ hx.choose (t, s) hx.choose_spec]

/-- To reason from a value of the core, any preimage chosen in its definition suffices. -/
private theorem graphCore_cases (P : M → ℝ → Prop)
    (hΦ : ∀ t s, P (flowOf Z t (ι s)) (graphProfile a b (t - Real.log (f s))))
    (hW : ∀ x ∈ W, P x a) (h2 : ∀ x ∉ W, P x 2) (x : M) :
    P x (graphCore Z W ι f a b x) := by
  rw [graphCore]
  split_ifs with hx hxW
  · have hp := hΦ hx.choose.1 hx.choose.2
    rwa [show flowOf Z hx.choose.1 (ι hx.choose.2) = x from hx.choose_spec] at hp
  · exact hW x hxW
  · exact h2 x hxW

/-- In the band where the profile is the identity, every point comes from the flow-out. -/
private theorem exists_graphCore_eq (hab : a < b) {x : M}
    (hx : graphCore Z W ι f a b x ∈ Ioo b 1) :
    ∃ t s, flowOf Z t (ι s) = x ∧ graphCore Z W ι f a b x = t - Real.log (f s) := by
  refine graphCore_cases (a := a) (b := b)
    (fun x y ↦ y ∈ Ioo b 1 → ∃ t s, flowOf Z t (ι s) = x ∧ y = t - Real.log (f s))
    (fun t s hy ↦ ⟨t, s, rfl, graphProfile_eq_self hab hy.1 hy.2⟩)
    (fun _ _ hy ↦ (hab.asymm hy.1).elim) (fun _ _ hy ↦ ?_) x hx
  exact (one_lt_two.asymm hy.2).elim

end Core

/-! ### Smoothness and compact sublevels -/

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S]

/-- Check smoothness in flow coordinates and on the two constant pieces off the flow-out. -/
private theorem contMDiff_graphCore {a b : ℝ} {C : Set M}
    (hΦ : Injective (fun p : ℝ × S ↦ flowOf Z p.1 (ι p.2)))
    (hl : IsLocalDiffeomorph (𝓘(ℝ).prod J) I (⊤ : ℕ∞) (fun p : ℝ × S ↦ flowOf Z p.1 (ι p.2)))
    (hf : ContMDiff J 𝓘(ℝ) (⊤ : ℕ∞) f) (hf₀ : ∀ s, f s ≠ 0)
    (hfront : frontier W ⊆ range ι) (hW : EqOn (graphCore Z W ι f a b) (fun _ ↦ a) W)
    (hC : IsClosed C) (hsub : C ⊆ W ∪ range (fun p : ℝ × S ↦ flowOf Z p.1 (ι p.2)))
    (hcap : ∀ x ∉ C, graphCore Z W ι f a b x = 2) :
    ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) (graphCore Z W ι f a b) := by
  intro x
  by_cases hx : x ∈ range (fun p : ℝ × S ↦ flowOf Z p.1 (ι p.2))
  · obtain ⟨p, rfl⟩ := hx
    apply ((hl p).contMDiffAt_comp_iff le_rfl).1
    simp only [Function.comp_def, graphCore_flowOf hΦ]
    exact (contDiff_graphProfile a b).contDiffAt.comp_contMDiffAt
      (contMDiffAt_fst.sub (((hf _).comp p contMDiffAt_snd).log (hf₀ _)))
  by_cases hxW : x ∈ W
  · have hxi : x ∈ interior W := by
      by_contra hxi
      obtain ⟨s, hs⟩ := hfront ⟨subset_closure hxW, hxi⟩
      exact hx ⟨(0, s), (flowOf_zero Z _).trans hs⟩
    exact contMDiffAt_const.congr_of_eventuallyEq
      (hW.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.1 hxi))
  · have hxC : x ∉ C := fun h ↦ (hsub h).elim hxW hx
    refine (contMDiffAt_const (c := (2 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hC.isOpen_compl.mem_nhds hxC] with y hy using hcap y hy

variable [T2Space M] [IsManifold I (⊤ : ℕ∞) M]

/-- Raise the constant cap outside a compact set to make the sublevels compact.
The resulting function agrees with the core wherever the core is below the cap. -/
private theorem exists_exhaustion_of_eq_two [FiniteDimensional ℝ E] [SigmaCompactSpace M]
    {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) g) {C : Set M} (hC : IsCompact C)
    (hcap : ∀ x ∉ C, g x = 2) :
    ∃ G : M → ℝ, ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) G ∧ (∀ c, IsCompact {x | G x ≤ c}) ∧
      g ≤ G ∧ ∀ x, g x < 2 → G x = g x := by
  obtain ⟨ρ, hρp, hρ₀, hρC⟩ :=
    (exists_contMDiffMap_isProperMap_nonneg_eqOn_zero_iff_isCompact_closure I).2 hC.closure
  have hG := hg.add ρ.contMDiff
  refine ⟨fun x ↦ g x + ρ x, hG, fun c ↦ ?_, fun x ↦ le_add_of_nonneg_right (hρ₀ x),
    fun x hx ↦ ?_⟩
  · have hK := hρp.isCompact_preimage (isCompact_Icc (a := 0) (b := c - 2))
    refine (hC.union hK).of_isClosed_subset
      (isClosed_le hG.continuous continuous_const) fun x (hx : _ ≤ c) ↦ ?_
    exact or_iff_not_imp_left.2 fun hxC ↦ ⟨hρ₀ x, by linarith [hcap x hxC]⟩
  · have hxC : x ∈ C := by_contra fun h ↦ hx.ne (hcap x h)
    exact add_eq_left.2 (hρC hxC)

namespace IsLiouvilleDomain

variable [I.Boundaryless] [IsManifold J (⊤ : ℕ∞) S] [BoundarylessManifold J S]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1}
  (h : IsLiouvilleDomain ω α W) (hZ : RoughForm.interior Z ω.val = α.val)
  (hc : IsCompleteVectorField Z) (hι : ContMDiff J I (⊤ : ℕ∞) ι)
  (hιs : ∀ s, Injective (mfderiv J I ι s)) (hinj : Injective ι) (hιW : range ι = frontier W)
  (hdim : finrank ℝ E' + 1 = finrank ℝ E)

include h hZ hc hι hιs hinj hιW hdim

/-- The time-zero slice of the flow-out embeds the parameter manifold onto the compact frontier. -/
private theorem compactSpace_of_range_eq_frontier : CompactSpace S := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (hdim ▸ Nat.succ_pos _)
  have he := h.isOpenEmbedding_flowOf_comp hZ hc hι hιs hinj (hιW ▸ mem_range_self ·) hdim.symm
  have hi : IsEmbedding ι := by
    simpa only [Function.comp_def, flowOf_zero] using
      he.isEmbedding.comp (isEmbedding_prodMkRight (0 : ℝ) (Y := S))
  constructor
  rw [hi.isCompact_iff, image_univ, hιW]
  exact h.isCompact.closure.of_isClosed_subset isClosed_frontier frontier_subset_closure

section Graph

variable (hf : ContMDiff J 𝓘(ℝ) (⊤ : ℕ∞) f) (hf₁ : ∀ s, 1 < f s)

include hf hf₁

/-! ### The exhaustion function -/

/-- Choose the truncation levels and the compact part of the flow-out, then raise the cap. -/
private theorem exists_exhaustion_graphCore [SigmaCompactSpace M] :
    ∃ a b : ℝ, a < b ∧ b < 0 ∧ ∃ G : M → ℝ, ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) G ∧
      (∀ c, IsCompact {x | G x ≤ c}) ∧ graphCore Z W ι f a b ≤ G ∧
      (∀ x, graphCore Z W ι f a b x < 2 → G x = graphCore Z W ι f a b x) ∧
      ∀ x ∈ W, G x = a := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (hdim ▸ Nat.succ_pos _)
  have : CompactSpace S := h.compactSpace_of_range_eq_frontier hZ hc hι hιs hinj hιW hdim
  have hf₀ (s : S) := (zero_lt_one.trans (hf₁ s)).ne'
  have hlog := hf.continuous.log hf₀
  -- The negative lower bound `-d` for the core dominates `t - log f(s)` on `W`.
  obtain ⟨d, hd, hd'⟩ := isCompact_univ.exists_forall_le' hlog.continuousOn
    (fun s _ ↦ Real.log_pos (hf₁ s))
  obtain ⟨T, hT⟩ := (isCompact_range (hlog.add (continuous_const (y := (2 : ℝ))))).bddAbove
  obtain ⟨b, hab, hb⟩ := exists_between (neg_lt_zero.2 hd)
  let Φ := fun p : ℝ × S ↦ flowOf Z p.1 (ι p.2)
  have hιW' (s : S) : ι s ∈ frontier W := hιW ▸ mem_range_self s
  have hΦ : Injective Φ := h.injective_flowOf_comp hZ hc hinj hιW'
  have hl := h.isLocalDiffeomorph_flowOf_comp hZ hc hι hιs hιW' hdim.symm
  let C := W ∪ Φ '' (Icc 0 T ×ˢ univ)
  have hC : IsCompact C :=
    h.isCompact.union ((isCompact_Icc.prod isCompact_univ).image hl.contMDiff.continuous)
  -- The two constant pieces agree with the profile wherever they overlap the flow-out.
  have hW : EqOn (graphCore Z W ι f (-d) b) (fun _ ↦ -d) W := by
    intro x hx
    refine graphCore_cases (a := -d) (b := b) (fun y v ↦ y ∈ W → v = -d)
      (fun t s hy ↦ ?_) (fun _ _ _ ↦ rfl) (fun _ hy h ↦ (hy h).elim) x hx
    have ht := (h.flowOf_mem_iff_of_mem_frontier hZ hc (hιW' s)).1 hy
    exact graphProfile_of_le_left hab.le (by linarith) (by linarith [hd' s (mem_univ s)])
  have hcap (x : M) (hx : x ∉ C) : graphCore Z W ι f (-d) b x = 2 := by
    refine graphCore_cases (a := -d) (b := b) (fun y v ↦ y ∉ C → v = 2)
      (fun t s hy ↦ ?_) (fun _ hy hnot ↦ (hnot (Or.inl hy)).elim) (fun _ _ _ ↦ rfl) x hx
    have ht : 0 < t := not_le.1 fun ht ↦
      hy (Or.inl ((h.flowOf_mem_iff_of_mem_frontier hZ hc (hιW' s)).2 ht))
    have hTt : T < t := not_le.1 fun hle ↦ hy (Or.inr ⟨(t, s), ⟨⟨ht.le, hle⟩, mem_univ _⟩, rfl⟩)
    have hTs : Real.log (f s) + 2 ≤ T := hT (mem_range_self s)
    exact graphProfile_of_two_le (by linarith) hab (by linarith)
  have hg := contMDiff_graphCore hΦ hl hf hf₀ hιW.ge hW hC.isClosed
    (union_subset_union_right _ (image_subset_range _ _)) hcap
  obtain ⟨G, hG, hGc, hle, heq⟩ := exists_exhaustion_of_eq_two hg hC hcap
  exact ⟨-d, b, hab, hb, G, hG, hGc, hle, heq, fun x hx ↦
    (heq x ((hW hx).trans_lt ((neg_lt_zero.2 hd).trans zero_lt_two))).trans (hW hx)⟩

/-- **A smooth exhaustion function of a Liouville graph.** Let `W` be a Liouville domain in a
σ-compact manifold `M` whose Liouville field `Z` is complete, with flow `φ`, let `ι : S → M` be a
smooth injective immersion of a boundaryless manifold of one dimension less onto the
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
  obtain ⟨a, b, hab, hb, G, hG, hGc, hle, heq, hW⟩ :=
    h.exists_exhaustion_graphCore hZ hc hι hιs hinj hιW hdim hf hf₁
  have hΦ := h.injective_flowOf_comp hZ hc hinj (hιW ▸ mem_range_self ·)
  have hflow (t : ℝ) (s : S) (hy : t - Real.log (f s) ∈ Ioo b 1) :
      G (flowOf Z t (ι s)) = t - Real.log (f s) := by
    have he := (graphCore_flowOf (W := W) (f := f) hΦ t s).trans
      (graphProfile_of_mem hab hy.1.le hy.2.le)
    exact (heq _ (he.trans_lt (hy.2.trans one_lt_two))).trans he
  have hband (x : M) (hx : G x ∈ Ioo b 1) :
      ∃ t s, flowOf Z t (ι s) = x ∧ G x = t - Real.log (f s) := by
    have he := heq x ((hle x).trans_lt (hx.2.trans one_lt_two))
    rw [he] at hx ⊢
    exact exists_graphCore_eq hab hx
  let ε := min (-b) 1
  have hε {y : ℝ} (hy : |y| < ε) : y ∈ Ioo b 1 :=
    ⟨by linarith [(abs_lt.1 hy).1, min_le_left (-b) 1],
      (abs_lt.1 hy).2.trans_le (min_le_right _ _)⟩
  refine ⟨G, hG, hGc, Set.ext fun x ↦ ?_, Set.ext fun x ↦ ?_, ε, lt_min (neg_pos.2 hb) one_pos,
    fun t s hts ↦ hflow t s (hε hts), fun x hx ↦ ?_⟩
  · -- The zero level is the central slice of the band.
    change G x = 0 ↔ _
    have hz : (0 : ℝ) ∈ Ioo b 1 := ⟨hb, one_pos⟩
    constructor
    · intro hx
      obtain ⟨t, s, rfl, he⟩ := hband x (hx.symm ▸ hz)
      exact ⟨s, by rw [liouvilleGraph_apply, ← sub_eq_zero.1 (he.symm.trans hx)]⟩
    · rintro ⟨s, rfl⟩
      rw [liouvilleGraph_apply, hflow _ _ (by rwa [sub_self]), sub_self]
  · -- Below the graph the profile preserves the sign of the logarithmic coordinate.
    change G x < 0 ↔ _
    constructor
    · intro hx
      refine graphCore_cases (a := a) (b := b) (fun y v ↦ v < 0 → y ∈ liouvilleGraphRegion Z W ι f)
        (fun t s hy ↦ flowOf_mem_liouvilleGraphRegion
          (sub_neg.1 ((graphProfile_lt_zero_iff hab hb.le).1 hy)))
        (fun _ hy _ ↦ subset_liouvilleGraphRegion hy) (fun _ _ hy ↦ by linarith)
        x ((hle x).trans_lt hx)
    · intro hx
      rcases mem_liouvilleGraphRegion.1 hx with hxW | ⟨t, s, ht, rfl⟩
      · exact (hW x hxW).trans_lt (hab.trans hb)
      have hy := (graphProfile_lt_zero_iff hab hb.le).2 (sub_neg.2 ht)
      rw [heq _ (by rw [graphCore_flowOf hΦ]; exact hy.trans zero_lt_two), graphCore_flowOf hΦ]
      exact hy
  · obtain ⟨t, s, rfl, he⟩ := hband x (hε hx)
    exact ⟨t, s, rfl, he ▸ hx⟩

/-- **Almost existence on a Liouville graph in an ambient manifold gives a closed characteristic on
the graph.** Let `W` be a Liouville domain in a σ-compact manifold `M` with primitive `α` and
complete Liouville field `Z`, let `ι : S → M` be a smooth injective immersion of a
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
  have : FiniteDimensional ℝ E := .of_finrank_pos (hdim ▸ Nat.succ_pos _)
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

/-- **Almost existence on a Liouville graph in an ambient manifold gives a contractible closed Reeb
orbit**, the step from almost existence to closed Reeb orbits in Corollary E of
Barraud–Damian–Humilière–Oancea, without a completion. Let `W` be a Liouville domain in a
σ-compact manifold `M` with primitive `α` and complete Liouville field, let `ι : S → M` be a smooth
injective immersion of a boundaryless manifold of one dimension less onto the frontier of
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
            (have : FiniteDimensional ℝ E := .of_finrank_pos (hdim ▸ Nat.succ_pos _)
             contMDiff_liouvilleGraph le_top (h.contMDiff_of_interior_eq hZ) hc hι hf
                fun s ↦ (zero_lt_one.trans (hf₁ s)).ne') α).reebVectorField ∧
          (∃ τ, τ ≠ 0 ∧ Periodic γ τ) ∧
          ∃ (T : ℝ) (ψ : ℝ ≃ₜ ℝ), 0 < T ∧
            ∃ g : C(AddCircle T, M), g.Nullhomotopic ∧ ∀ t : ℝ, g t = ι (γ (ψ t))) := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (hdim ▸ Nat.succ_pos _)
  have : CompactSpace S := h.compactSpace_of_range_eq_frontier hZ hc hι hιs hinj hιW hdim
  obtain ⟨G, hG, hGc, hreg, h0, hneg, hcc⟩ :=
    h.exists_smooth_exhaustion_liouvilleGraph_hasContractibleClosedCharacteristic hZ hc hι hιs hinj
      hιW hdim hf hf₁
  exact ⟨G, hG, hGc, hreg, h0, hneg, fun hae ↦
    h.exists_isMIntegralCurve_reebVectorField_of_hasContractibleClosedCharacteristic hZ hc hι
      hinj hιs (hιW ▸ mem_range_self ·) hf (fun s ↦ zero_lt_one.trans (hf₁ s)) hdim
      (hG.of_le (by simp)) hreg h0 (hcc hae)⟩

end Graph

/-- **Corollary E of Barraud–Damian–Humilière–Oancea, reduced to almost existence.** Let `W` be a
Liouville domain in a σ-compact manifold `M` with primitive `α` and complete Liouville field `Z`,
let `ι : S → M` be a smooth injective immersion of a boundaryless manifold of one dimension
less onto the frontier of `W`, and let `β` be a smooth one-form on `S` with the same kernel as
`ι^* α`. Thus `β` is contact, with either coorientation. There is a smooth function `G` with compact
sublevel sets and regular value `0` such that `W ⊆ {G < 0}`, and such that if the level `0` has the
contractible almost existence property in `M`, then `β` has a closed Reeb orbit `γ` whose loop
`ι ∘ γ` on the boundary of `W`, run at another speed, is contractible in `M`.

So an almost existence theorem for the regular levels of the functions with compact sublevel sets
that are negative on a set `K ⊆ W`, such as Theorems A and C of Barraud–Damian–Humilière–Oancea in
a cotangent bundle, with `K` the image of a closed manifold, gives a contractible closed Reeb orbit
of every contact form defining the contact structure of the boundary of `W`. The function `G` is
only guaranteed to satisfy `W ⊆ {G < 0}`; its level `0` is not described here. -/
theorem exists_smooth_exhaustion_exists_isMIntegralCurve_reebVectorField
    [SigmaCompactSpace M] {β : SmoothForm J S ℝ 1}
    (hker : β.kerDistribution = (SmoothForm.mpullback ι hι α).kerDistribution) :
    ∃ G : M → ℝ, ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) G ∧ (∀ c, IsCompact {x | G x ≤ c}) ∧
      IsRegularValue I 𝓘(ℝ) G 0 ∧ W ⊆ {x | G x < 0} ∧
      (ω.HasContractibleAlmostExistence univ G 0 →
        ∃ γ : ℝ → S, IsMIntegralCurve γ β.reebVectorField ∧ (∃ τ, τ ≠ 0 ∧ Periodic γ τ) ∧
          ∃ (T : ℝ) (ψ : ℝ ≃ₜ ℝ), 0 < T ∧
            ∃ g : C(AddCircle T, M), g.Nullhomotopic ∧ ∀ t : ℝ, g t = ι (γ (ψ t))) := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (hdim ▸ Nat.succ_pos _)
  have : CompactSpace S := h.compactSpace_of_range_eq_frontier hZ hc hι hιs hinj hιW hdim
  rcases isEmpty_or_nonempty S with hempty | hs
  · -- On an empty boundary even a Reeb orbit for the constant rescaling is impossible.
    obtain ⟨G, hG, hGc, hreg, _, hneg, hReeb⟩ :=
      h.exists_smooth_exhaustion_liouvilleGraph_reebVectorField hZ hc hι hιs
        hinj hιW hdim (f := fun _ ↦ 2) contMDiff_const (fun _ ↦ one_lt_two)
    refine ⟨G, hG, hGc, hreg, hneg ▸ subset_liouvilleGraphRegion, fun hae ↦ ?_⟩
    obtain ⟨γ, _⟩ := hReeb hae
    exact isEmptyElim (γ 0)
  obtain ⟨s⟩ := hs
  have : FiniteDimensional ℝ E' := finiteDimensional_of_injective_mfderiv (hιs s)
  have hα := h.isContactForm_mpullback hι (hιW ▸ mem_range_self ·) hιs hdim
  have hβ := hα.isContactForm_of_kerDistribution_eq hker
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
