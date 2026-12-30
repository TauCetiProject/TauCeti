/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Manifold
public import TauCeti.Topology.Connected.SublevelSaturated
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.Flow.SpanningFamily
import TauCeti.Geometry.Manifold.Morse.PseudoGradient.SublevelSaturated
import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.OrderedFlow
import TauCeti.Geometry.Manifold.SmoothApprox.Basic
import TauCeti.Topology.Algebra.MulAction.Basic
import TauCeti.Topology.Homotopy.Trans

/-!
# Perturbing a map between sublevels to a Morse–Smale map

Let `f₀` and `f₁` be Morse functions on closed manifolds `M` and `M'`, with adapted pseudo-gradients
`X₀` and `X₁`, and let `g : M → M'` be a smooth map sending a region `W₀` of `M` into a region `W₁`
of `M'`. The direct map of Morse complexes along `g` needs `g` to be Morse–Smale
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`). This file replaces `g` by a Morse–Smale map
which sends the closure of `W₀` into `W₁`, and is homotopic to `g` through maps sending `W₀` into
`W₁` (`TauCeti.IsAdaptedPseudoGradient.exists_homotopy_isMorseSmaleMap_mapsTo`).

A small perturbation of `g` is Morse–Smale, but it can leave `W₁` when the image of `W₀` comes
arbitrarily close to the frontier of `W₁`, as it does for a map between strict sublevels `{f₀ < t}`
and `{f₁ < t}` which preserves the levels. So let `W₁` be open and saturated for the sublevels of
`f₁` (`TauCeti.IsSublevelSaturated`), with no critical point of `f₁` on its frontier. The flow of
`X₁` then moves the closure of `W₁` into `W₁` at every positive time
(`TauCeti.IsAdaptedPseudoGradient.flow_mem_of_mem_closure`). After it, the image of the compact
closure of `W₀` is a compact subset of `W₁`, and small perturbations stay in `W₁`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `exists_homotopy_isMorseSmaleMap`: small Morse–Smale perturbations of a smooth map;
  `exists_homotopy_forall_isMorseSmaleMap` is the version for countably many pairs of
  pseudo-gradients at once.
* `exists_isMorseSmaleMap_and_neg_homotopic`: every continuous map is homotopic to one which is
  Morse–Smale for the pseudo-gradients and for their negatives;
  `exists_isMorseSmaleMap_and_neg_homotopic_of_forall_mem` keeps the image in an open set.
* `exists_isMorseSmaleMap_comp_and_neg_homotopic`: two composable maps are homotopic to maps which
  are Morse–Smale, for the pseudo-gradients and for their negatives, together with their composite.
* `exists_homotopy_isMorseSmaleMap_mapsTo`: the perturbation of a map between regions.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 6 (the transversality
  assumptions on a map in the construction of its direct map).
* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapter 3, §2 (the transversality theorems).
-/

public section

open Function Set Filter
open scoped ContDiff Manifold Topology

namespace TauCeti

namespace IsAdaptedPseudoGradient

section Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {M'' : Type*} [TopologicalSpace M''] [ChartedSpace E'' M''] [IsManifold 𝓘(ℝ, E'') ∞ M'']
  [CompactSpace M''] [T2Space M'']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {f₂ : M'' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {X₂ : (x : M'') → TangentSpace 𝓘(ℝ, E'') x}

/-- **Small perturbations which are Morse–Smale for countably many pairs of pseudo-gradients.** Let
`F₀ i` and `F₁ i` be countably many Morse functions on closed manifolds `M` and `M'`, with adapted
pseudo-gradients `Z₀ i` and `Z₁ i`. A smooth map `g : M → M'` is the value at `s = 0` of a homotopy
`H` whose value at `s = 1` is smooth and Morse–Smale for all the pairs `(Z₀ i, Z₁ i)`, and `H` can
be chosen to send a given compact set `K` into a given open set containing `g(K)`. -/
theorem exists_homotopy_forall_isMorseSmaleMap {ι : Sort*} [Countable ι] {F₀ : ι → M → ℝ}
    {F₁ : ι → M' → ℝ} {Z₀ : ι → (x : M) → TangentSpace 𝓘(ℝ, E) x}
    {Z₁ : ι → (x : M') → TangentSpace 𝓘(ℝ, E') x}
    (hZ₀ : ∀ i, IsAdaptedPseudoGradient (F₀ i) (Z₀ i))
    (hZ₁ : ∀ i, IsAdaptedPseudoGradient (F₁ i) (Z₁ i))
    (hF₀ : ∀ i, IsMorse 𝓘(ℝ, E) (F₀ i)) (hF₁ : ∀ i, IsMorse 𝓘(ℝ, E') (F₁ i))
    (g : C(M, M')) (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ g) {K : Set M} (hK : IsCompact K)
    {U : Set M'} (hU : IsOpen U) (hKU : MapsTo g K U) :
    ∃ (φ : C(M, M')) (H : g.Homotopy φ), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ φ ∧
      (∀ i, IsMorseSmaleMap (hZ₀ i) (hZ₁ i) φ) ∧ ∀ s, ∀ x ∈ K, H (s, x) ∈ U := by
  obtain ⟨k, V, hV, hsurj⟩ :=
    exists_eventually_forall_surjective_mfderiv_orderedFlowOf (I := 𝓘(ℝ, E')) (M := M')
  have hc (i : Fin k) : IsCompleteVectorField (V i) :=
    isCompleteVectorField_of_compactSpace ((hV i).of_le (by simp))
  have hΨ := contMDiff_orderedFlowOf_uncurry le_top hV hc
  have hcont := hΨ.continuous
  have h0 (x : M') : orderedFlowOf V 0 x = x := congrFun (orderedFlowOf_zero V) x
  -- For small times the ordered flow, run up to any fraction of them, keeps `g(K)` in `U`.
  have hsmall := hK.eventually_forall_smul_mem (isCompact_Icc (a := (0 : ℝ)) (b := 1)) hU
    (F := fun p : (Fin k → ℝ) × M ↦ orderedFlowOf V p.1 (g p.2))
    (hcont.comp (continuous_fst.prodMk (g.continuous.comp continuous_snd)))
    fun x hx ↦ by simpa [h0] using hKU hx
  -- For times arbitrarily close to zero, `g` followed by the ordered flow is Morse–Smale.
  have hMS := frequently_forall_isMorseSmaleMap_orderedFlowOf_comp hZ₀ hZ₁ hF₀ hF₁ hg hV hsurj
  obtain ⟨t, ht, htU⟩ := (hMS.and_eventually hsmall).exists
  refine ⟨⟨fun x ↦ orderedFlowOf V t (g x),
      hcont.comp (continuous_const.prodMk g.continuous)⟩,
    ⟨⟨fun p ↦ orderedFlowOf V ((p.1 : ℝ) • t) (g p.2),
      hcont.comp (f := fun p : unitInterval × M ↦ ((p.1 : ℝ) • t, g p.2)) (by fun_prop)⟩,
      fun x ↦ by simp [h0], fun x ↦ by simp⟩,
    hΨ.comp (contMDiff_const.prodMk hg), ht, fun s x hx ↦ htU s s.property x hx⟩

/-- **Small Morse–Smale perturbations.** For Morse functions on closed manifolds with adapted
pseudo-gradients, a smooth map `g : M → M'` is the value at `s = 0` of a homotopy `H` whose value at
`s = 1` is smooth and Morse–Smale, and `H` can be chosen to send a given compact set `K` into a
given open set containing `g(K)`. -/
theorem exists_homotopy_isMorseSmaleMap (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E') f₁)
    (g : C(M, M')) (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ g) {K : Set M} (hK : IsCompact K)
    {U : Set M'} (hU : IsOpen U) (hKU : MapsTo g K U) :
    ∃ (φ : C(M, M')) (H : g.Homotopy φ), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ φ ∧
      IsMorseSmaleMap hX₀ hX₁ φ ∧ ∀ s, ∀ x ∈ K, H (s, x) ∈ U :=
  let ⟨φ, H, hφ, hMS, hH⟩ := exists_homotopy_forall_isMorseSmaleMap (ι := Unit) (fun _ ↦ hX₀)
    (fun _ ↦ hX₁) (fun _ ↦ hf₀) (fun _ ↦ hf₁) g hg hK hU hKU
  ⟨φ, H, hφ, hMS (), hH⟩

/-- **Every map into an open set is homotopic to one which is Morse–Smale for the pseudo-gradients
and for their negatives.** For Morse functions `f₀` and `f₁` on closed manifolds `M` and `M'` with
adapted pseudo-gradients `X₀` and `X₁`, every continuous map `g : M → M'` with image in an open set
`U` is homotopic to a smooth map with image in `U` which is Morse–Smale for `(X₀, X₁)` and for
`(-X₀, -X₁)`. -/
theorem exists_isMorseSmaleMap_and_neg_homotopic_of_forall_mem
    (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E') f₁) (g : C(M, M')) {U : Set M'}
    (hU : IsOpen U) (hgU : ∀ x, g x ∈ U) :
    ∃ φ : C(M, M'), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ φ ∧ IsMorseSmaleMap hX₀ hX₁ φ ∧
      IsMorseSmaleMap (hX₀.neg hf₀) (hX₁.neg hf₁) φ ∧ g.Homotopic φ ∧ ∀ x, φ x ∈ U := by
  -- Maps close enough to `g` have image in `U`, since the image of `g` is compact.
  have hD : {p : M' × M' | p.1 ∈ U ∨ p.2 ∉ range g} ∈ 𝓝ˢ (diagonal M') := by
    refine ((hU.preimage continuous_fst).union ((isCompact_range
      g.continuous).isClosed.isOpen_compl.preimage continuous_snd)).mem_nhdsSet.2 ?_
    rintro ⟨x, y⟩ (rfl : x = y)
    by_cases hx : x ∈ range g
    · obtain ⟨m, rfl⟩ := hx
      exact .inl (hgU m)
    · exact .inr hx
  obtain ⟨g', hg', F, hF⟩ := g.exists_contMDiff_homotopyRel (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, E')) ⊤
    isClosed_empty (U := ∅) (by simp) (contMDiffOn_empty (I' := 𝓘(ℝ, E'))) hD
  have hg'U (x : M) : g' x ∈ U := by
    simpa using (hF 1 x).resolve_right (not_not_intro (mem_range_self x))
  obtain ⟨φ, H, hφ, hMS, hH⟩ := exists_homotopy_forall_isMorseSmaleMap (ι := Bool)
    (F₀ := fun b ↦ cond b f₀ (-f₀)) (F₁ := fun b ↦ cond b f₁ (-f₁))
    (Z₀ := fun b ↦ cond b X₀ (-X₀)) (Z₁ := fun b ↦ cond b X₁ (-X₁))
    (Bool.rec (hX₀.neg hf₀) hX₀) (Bool.rec (hX₁.neg hf₁) hX₁) (Bool.rec hf₀.neg hf₀)
    (Bool.rec hf₁.neg hf₁) g' hg' isCompact_univ hU fun x _ ↦ hg'U x
  exact ⟨φ, hφ, hMS true, hMS false, .trans ⟨F.toHomotopy⟩ ⟨H⟩,
    fun x ↦ by simpa using hH 1 x (mem_univ x)⟩

/-- **Every map is homotopic to one which is Morse–Smale for the pseudo-gradients and for their
negatives.** For Morse functions `f₀` and `f₁` on closed manifolds `M` and `M'` with adapted
pseudo-gradients `X₀` and `X₁`, every continuous map `g : M → M'` is homotopic to a smooth map which
is Morse–Smale for `(X₀, X₁)` and for `(-X₀, -X₁)`. The two conditions are the transversality
hypotheses of the Umkehr map and of the direct map along one map. -/
theorem exists_isMorseSmaleMap_and_neg_homotopic (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E') f₁)
    (g : C(M, M')) :
    ∃ φ : C(M, M'), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ φ ∧ IsMorseSmaleMap hX₀ hX₁ φ ∧
      IsMorseSmaleMap (hX₀.neg hf₀) (hX₁.neg hf₁) φ ∧ g.Homotopic φ :=
  let ⟨φ, hφ, hMS, hMS', h, _⟩ := exists_isMorseSmaleMap_and_neg_homotopic_of_forall_mem hX₀ hX₁
    hf₀ hf₁ g isOpen_univ fun _ ↦ mem_univ _
  ⟨φ, hφ, hMS, hMS', h⟩

/-- **Two composable maps are homotopic to maps which are Morse–Smale together with their
composite**, for the pseudo-gradients and for their negatives. Let `f₀`, `f₁` and `f₂` be Morse
functions on closed manifolds `M`, `M'` and `M''` with adapted pseudo-gradients `X₀`, `X₁` and `X₂`,
let `u : M → M'` and `v : M' → M''` be continuous maps, and let `U` be an open set containing the
image of `u`. Then `u` and `v` are homotopic to smooth maps `φ` and `ψ` such that `φ`, `ψ` and
`ψ ∘ φ` are Morse–Smale for the pseudo-gradients and for their negatives, and `U` still contains the
image of `φ`. These are the transversality hypotheses of the composition laws of direct maps and of
Umkehr maps.

The map `φ` is chosen first. Following `v` by the ordered flow of finitely many vector fields on
`M''` then perturbs `v` and `v ∘ φ` at once, and almost every small time is good for both. -/
theorem exists_isMorseSmaleMap_comp_and_neg_homotopic (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (hX₂ : IsAdaptedPseudoGradient f₂ X₂)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E') f₁) (hf₂ : IsMorse 𝓘(ℝ, E'') f₂)
    (u : C(M, M')) (v : C(M', M'')) {U : Set M'} (hU : IsOpen U) (huU : ∀ x, u x ∈ U) :
    ∃ (φ : C(M, M')) (ψ : C(M', M'')), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ φ ∧
      ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E'') ∞ ψ ∧
      (IsMorseSmaleMap hX₀ hX₁ φ ∧ IsMorseSmaleMap (hX₀.neg hf₀) (hX₁.neg hf₁) φ) ∧
      (IsMorseSmaleMap hX₁ hX₂ ψ ∧ IsMorseSmaleMap (hX₁.neg hf₁) (hX₂.neg hf₂) ψ) ∧
      (IsMorseSmaleMap hX₀ hX₂ (ψ.comp φ) ∧
        IsMorseSmaleMap (hX₀.neg hf₀) (hX₂.neg hf₂) (ψ.comp φ)) ∧
      u.Homotopic φ ∧ v.Homotopic ψ ∧ ∀ x, φ x ∈ U := by
  obtain ⟨φ, hφ, hMS, hMS', huφ, hφU⟩ :=
    exists_isMorseSmaleMap_and_neg_homotopic_of_forall_mem hX₀ hX₁ hf₀ hf₁ u hU huU
  obtain ⟨v', hv', hvv'⟩ := v.exists_contMDiff_homotopic (I := 𝓘(ℝ, E')) (J := 𝓘(ℝ, E'')) ⊤
  obtain ⟨k, V, hV, hsurj⟩ :=
    exists_eventually_forall_surjective_mfderiv_orderedFlowOf (I := 𝓘(ℝ, E'')) (M := M'')
  have hc (i : Fin k) : IsCompleteVectorField (V i) :=
    isCompleteVectorField_of_compactSpace ((hV i).of_le (by simp))
  have hΨ := contMDiff_orderedFlowOf_uncurry le_top hV hc
  obtain ⟨ε, hε0, hε⟩ := Metric.eventually_nhds_iff_ball.1 hsurj
  -- Almost every time of the ball is good for `v'`, and almost every one is good for `v' ∘ φ`.
  have h₁ := ae_forall_isMorseSmaleMap_orderedFlowOf_comp (ι := Bool)
    (F₀ := fun b ↦ cond b f₁ (-f₁)) (F₁ := fun b ↦ cond b f₂ (-f₂))
    (Z₀ := fun b ↦ cond b X₁ (-X₁)) (Z₁ := fun b ↦ cond b X₂ (-X₂))
    (Bool.rec (hX₁.neg hf₁) hX₁) (Bool.rec (hX₂.neg hf₂) hX₂) (Bool.rec hf₁.neg hf₁)
    (Bool.rec hf₂.neg hf₂) hv' hV hε
  have h₂ := ae_forall_isMorseSmaleMap_orderedFlowOf_comp (ι := Bool)
    (F₀ := fun b ↦ cond b f₀ (-f₀)) (F₁ := fun b ↦ cond b f₂ (-f₂))
    (Z₀ := fun b ↦ cond b X₀ (-X₀)) (Z₁ := fun b ↦ cond b X₂ (-X₂))
    (Bool.rec (hX₀.neg hf₀) hX₀) (Bool.rec (hX₂.neg hf₂) hX₂) (Bool.rec hf₀.neg hf₀)
    (Bool.rec hf₂.neg hf₂) (hv'.comp hφ) hV hε
  obtain ⟨t, ⟨ht₁, ht₂⟩, htε⟩ := (MeasureTheory.Measure.dense_of_ae (h₁.and h₂)).exists_mem_open
    Metric.isOpen_ball ⟨0, Metric.mem_ball_self hε0⟩
  refine ⟨φ, ⟨fun x ↦ orderedFlowOf V t (v' x),
      hΨ.continuous.comp (continuous_const.prodMk v'.continuous)⟩, hφ,
    hΨ.comp (contMDiff_const.prodMk hv'), ⟨hMS, hMS'⟩, ⟨ht₁ htε true, ht₁ htε false⟩,
    ⟨ht₂ htε true, ht₂ htε false⟩, huφ, hvv'.trans ⟨⟨⟨fun p ↦ orderedFlowOf V ((p.1 : ℝ) • t)
      (v' p.2), hΨ.continuous.comp (f := fun p : unitInterval × M' ↦ ((p.1 : ℝ) • t, v' p.2))
        (by fun_prop)⟩, fun x ↦ ?_, fun x ↦ by simp⟩⟩, hφU⟩
  exact (congrArg (orderedFlowOf V · (v' x)) (zero_smul ℝ t)).trans
    (congrFun (orderedFlowOf_zero V) (v' x))

/-- **Morse–Smale perturbations of a map between regions.** Let `f₀` and `f₁` be Morse functions on
closed manifolds `M` and `M'` with adapted pseudo-gradients, and let `W₁` be an open region of `M'`
saturated for the sublevels of `f₁`, with no critical point of `f₁` on its frontier. Then every
smooth map `g : M → M'` sending a set `W₀` into `W₁` is homotopic, through maps sending `W₀` into
`W₁`, to a smooth Morse–Smale map, which sends the closure of `W₀` into `W₁`. -/
theorem exists_homotopy_isMorseSmaleMap_mapsTo (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E') f₁)
    {W₀ : Set M} {W₁ : Set M'} (hWo : IsOpen W₁) (hW₁ : IsSublevelSaturated f₁ W₁)
    (hfr : ∀ x ∈ frontier W₁, mfderiv 𝓘(ℝ, E') 𝓘(ℝ) f₁ x ≠ 0) (g : C(M, M'))
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ g) (hgW : MapsTo g W₀ W₁) :
    ∃ (φ : C(M, M')) (H : g.Homotopy φ), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ φ ∧
      IsMorseSmaleMap hX₀ hX₁ φ ∧ MapsTo φ (closure W₀) W₁ ∧ ∀ s, ∀ x ∈ W₀, H (s, x) ∈ W₁ := by
  have hflow : Continuous fun p : ℝ × M' ↦ hX₁.flow p.1 p.2 :=
    hX₁.flow.continuous continuous_fst continuous_snd
  -- First `g` is pushed by the flow, which moves the image of the closure of `W₀` into `W₁`.
  let g₁ : C(M, M') := ⟨fun x ↦ hX₁.flow 1 (g x), hflow.comp (continuous_const.prodMk g.continuous)⟩
  let F : g.Homotopy g₁ :=
    { toFun p := hX₁.flow p.1 (g p.2)
      continuous_toFun := hflow.comp (f := fun p : unitInterval × M ↦ ((p.1 : ℝ), g p.2))
        (by fun_prop)
      map_zero_left x := by simp
      map_one_left x := by simp [g₁] }
  have hK : MapsTo g₁ (closure W₀) W₁ := fun x hx ↦
    hX₁.flow_mem_of_mem_closure hW₁ hfr (map_mem_closure g.continuous hx hgW) one_pos
  obtain ⟨φ, H, hφ, hMS, hH⟩ := exists_homotopy_isMorseSmaleMap hX₀ hX₁ hf₀ hf₁ g₁
    ((hX₁.contMDiff_flow_apply 1).comp hg) isClosed_closure.isCompact hWo hK
  refine ⟨φ, F.trans H, hφ, hMS, fun x hx ↦ by simpa using hH 1 x hx, fun s x hx ↦ ?_⟩
  exact ContinuousMap.Homotopy.trans_apply_mem (S := fun x ↦ {y | x ∈ W₀ → y ∈ W₁})
    (fun s _ hx ↦ hX₁.flow_mem_of_mem hW₁ (hgW hx) s.property.1)
    (fun s x hx ↦ hH s x (subset_closure hx)) s x hx

end Perturbation

end IsAdaptedPseudoGradient

end TauCeti
