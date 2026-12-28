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
import TauCeti.Geometry.Manifold.Morse.Stable.ParametrizedPair.Generic
import TauCeti.Geometry.Manifold.SmoothApprox.Basic

/-!
# Perturbing a homotopy between maps of sublevels to a Morse–Smale homotopy

Let `f₀` and `f₁` be Morse functions on closed manifolds `M` and `M'` with adapted pseudo-gradients,
and let `F` be a continuous homotopy between smooth maps `φ₀, φ₁ : M → M'`. This file replaces `F`
by a smooth Morse–Smale homotopy (`TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmaleMap`)
with the same ends, homotopic to `F` relative to the ends.

If `F` sends a compact set `K` into an open set `U` at every time, then so do the new homotopy and
all the intermediate ones
(`TauCeti.IsAdaptedPseudoGradient.exists_isParametrizedMorseSmaleMap_homotopicWith`). First `F` is
made constant near its ends and smoothed relative to them, staying close to `F`; then it is composed
with small ordered flows of `M'`, damped at the two ends
(`TauCeti.IsAdaptedPseudoGradient.frequently_isParametrizedMorseSmaleMap_orderedFlowOf`).

For homotopies through maps sending a region `W₀` into a region `W₁`, the image of `W₀` can come
arbitrarily close to the frontier of `W₁`, and a small perturbation can leave `W₁`. As for a single
map (`TauCeti.IsAdaptedPseudoGradient.exists_homotopy_isMorseSmaleMap_mapsTo`), let `W₁` be open and
saturated for the sublevels of `f₁`, with no critical point of `f₁` on its frontier. If `φ₀` and
`φ₁` send the closure of `W₀` into `W₁`, then `F` can first be pushed by the flow of `X₁`, for a
time which is positive except at the ends. Afterwards it sends the compact closure of `W₀` into `W₁`
at every time
(`TauCeti.IsAdaptedPseudoGradient.exists_isParametrizedMorseSmaleMap_mapsTo_homotopicWith`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `exists_isParametrizedMorseSmaleMap_homotopicWith`: Morse–Smale perturbations of a homotopy, with
  fixed ends, keeping a compact set in an open set.
* `exists_isParametrizedMorseSmaleMap_mapsTo_homotopicWith`: the same for a homotopy through maps
  between regions.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 6 (homotopies between maps
  and the chain homotopies between their direct maps).
* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapter 3, §2 (the transversality theorems).
-/

public section

open Function Set Filter
open scoped ContDiff Manifold Topology

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {φ₀ φ₁ : C(M, M')}

/-- **Smoothing a homotopy with control on a compact set.** Let `F` be a homotopy between smooth
maps `φ₀` and `φ₁` of closed manifolds, sending a compact set `K` into an open set `U` at every
time. Then `F` is homotopic, through homotopies from `φ₀` to `φ₁` sending `K` into `U` at every
time, to the restriction to `[0, 1]` of a smooth family parametrized by `ℝ`. -/
private theorem exists_contMDiff_homotopicWith (hφ₀ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ φ₀)
    (hφ₁ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ φ₁) (F : φ₀.Homotopy φ₁) {K : Set M} (hK : IsCompact K)
    {U : Set M'} (hU : IsOpen U) (hF : ∀ t, ∀ x ∈ K, F (t, x) ∈ U) :
    ∃ g : C(ℝ × M, M'), ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') ∞ g ∧
      F.toContinuousMap.HomotopicWith
        (g.comp ((ContinuousMap.subtypeVal unitInterval).prodMap (.id M)))
        fun f ↦ (∀ x, f (0, x) = φ₀ x) ∧ (∀ x, f (1, x) = φ₁ x) ∧ ∀ t, ∀ x ∈ K, f (t, x) ∈ U := by
  obtain ⟨c, hc₀, hc₁, N, hN, hcN⟩ := F.exists_timeCollar ⊤ hφ₀ hφ₁
  let f : C(M × ℝ, M') := ⟨fun p ↦ F (c p.2, p.1), by fun_prop⟩
  -- Points close to the image of `K` under `F` lie in `U`.
  have hC : IsCompact (F '' univ ×ˢ K) := (isCompact_univ.prod hK).image F.continuous
  have hCU : F '' univ ×ˢ K ⊆ U := by
    rintro _ ⟨⟨t, x⟩, hx, rfl⟩
    exact hF t x hx.2
  have hD : {q : M' × M' | q.1 ∈ U ∨ q.2 ∉ F '' univ ×ˢ K} ∈ 𝓝ˢ (diagonal M') :=
    ((hU.preimage continuous_fst).union
      (hC.isClosed.isOpen_compl.preimage continuous_snd)).mem_nhdsSet.2 fun q hq ↦ by
        by_cases h : q.2 ∈ F '' univ ×ˢ K
        · exact .inl (show q.1 ∈ U from (mem_diagonal_iff.1 hq) ▸ hCU h)
        · exact .inr h
  obtain ⟨g, hg, G, hG⟩ := f.exists_contMDiff_homotopyRel ⊤
    (isClosed_univ.prod (Finite.isClosed (by simp))) hN hcN hD
  refine ⟨g.comp .prodSwap, hg.comp (contMDiff_snd.prodMk contMDiff_fst), ?_⟩
  -- First the time of `F` is reparametrized, then `G` smooths the result.
  let c' : C(unitInterval × unitInterval, unitInterval) := ⟨fun p ↦
    ⟨(1 - p.1) * p.2 + p.1 * c p.2, by
    constructor
    · nlinarith [mul_nonneg (unitInterval.one_sub_nonneg p.1) (unitInterval.nonneg p.2),
        mul_nonneg (unitInterval.nonneg p.1) (unitInterval.nonneg (c p.2))]
    · nlinarith [mul_nonneg (unitInterval.one_sub_nonneg p.1) (unitInterval.one_sub_nonneg p.2),
        mul_nonneg (unitInterval.nonneg p.1) (unitInterval.one_sub_nonneg (c p.2))]⟩, by fun_prop⟩
  let G₀ : F.toContinuousMap.HomotopyWith (f.comp (.comp .prodSwap
      ((ContinuousMap.subtypeVal unitInterval).prodMap (.id M))))
      fun f ↦ (∀ x, f (0, x) = φ₀ x) ∧ (∀ x, f (1, x) = φ₁ x) ∧ ∀ t, ∀ x ∈ K, f (t, x) ∈ U :=
    { toFun p := F (c' (p.1, p.2.1), p.2.2)
      map_zero_left p := by simp [c']
      map_one_left p := by simp [c', f]
      prop' s := ⟨fun x ↦ by simp [c', hc₀], fun x ↦ by simp [c', hc₁],
        fun t x hx ↦ hF _ x hx⟩ }
  let G₁ : (f.comp (.comp .prodSwap
      ((ContinuousMap.subtypeVal unitInterval).prodMap (.id M)))).HomotopyWith
      ((g.comp .prodSwap).comp ((ContinuousMap.subtypeVal unitInterval).prodMap (.id M)))
      fun f ↦ (∀ x, f (0, x) = φ₀ x) ∧ (∀ x, f (1, x) = φ₁ x) ∧ ∀ t, ∀ x ∈ K, f (t, x) ∈ U :=
    { toFun p := G (p.1, (p.2.2, p.2.1))
      map_zero_left p := by simp
      map_one_left p := by simp
      prop' s := ⟨fun x ↦ (G.eq_fst s (x := (x, (0 : ℝ))) (by simp)).trans (by simp [f, hc₀]),
        fun x ↦ (G.eq_fst s (x := (x, (1 : ℝ))) (by simp)).trans (by simp [f, hc₁]),
        fun t x hx ↦ (hG s (x, t)).resolve_right fun h ↦ h ⟨(c t, x), ⟨mem_univ _, hx⟩, rfl⟩⟩ }
  exact ⟨G₀.trans G₁⟩

/-- **Morse–Smale perturbations of a homotopy, with fixed ends.** Let `f₀` and `f₁` be Morse
functions on closed manifolds `M` and `M'` with adapted pseudo-gradients, and let `F` be a homotopy
between smooth maps `φ₀` and `φ₁` from `M` to `M'`, sending a compact set `K` into an open set `U`
at every time. Then `F` is homotopic, through homotopies from `φ₀` to `φ₁` sending `K` into `U` at
every time, to the restriction to `[0, 1]` of a smooth Morse–Smale homotopy. -/
theorem exists_isParametrizedMorseSmaleMap_homotopicWith (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E') f₁)
    (hφ₀ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ φ₀) (hφ₁ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ φ₁)
    (F : φ₀.Homotopy φ₁) {K : Set M} (hK : IsCompact K) {U : Set M'} (hU : IsOpen U)
    (hF : ∀ t, ∀ x ∈ K, F (t, x) ∈ U) :
    ∃ (Ψ : ℝ → M → M') (Φ : C(unitInterval × M, M')),
      ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') ∞ (uncurry Ψ) ∧
      (∀ (t : unitInterval) x, Ψ t x = Φ (t, x)) ∧ IsParametrizedMorseSmaleMap hX₀ hX₁ Ψ ∧
      F.toContinuousMap.HomotopicWith Φ
        fun f ↦ (∀ x, f (0, x) = φ₀ x) ∧ (∀ x, f (1, x) = φ₁ x) ∧
          ∀ t, ∀ x ∈ K, f (t, x) ∈ U := by
  obtain ⟨g, hg, ⟨G⟩⟩ := exists_contMDiff_homotopicWith hφ₀ hφ₁ F hK hU hF
  obtain ⟨hg₀, hg₁, hgK⟩ := by simpa using G.prop 1
  obtain ⟨k, V, hV, hsurj⟩ :=
    exists_eventually_forall_surjective_mfderiv_orderedFlowOf (I := 𝓘(ℝ, E')) (M := M')
  have hc (i : Fin k) : IsCompleteVectorField (V i) :=
    isCompleteVectorField_of_compactSpace ((hV i).of_le (by simp))
  have hψ := contMDiff_orderedFlowOf_uncurry le_top hV hc
  have hcont := hψ.continuous
  have h0 (x : M') : orderedFlowOf V 0 x = x := congrFun (orderedFlowOf_zero V) x
  -- For small times the ordered flow keeps the image of `K` in `U`.
  have hsmall : ∀ᶠ t in 𝓝 (0 : Fin k → ℝ), ∀ q ∈ (Icc (0 : ℝ) 1) ×ˢ K,
      orderedFlowOf V t (g q) ∈ U :=
    (isCompact_Icc.prod hK).eventually_forall_of_forall_eventually fun q hq ↦
      (hcont.comp (continuous_fst.prodMk (g.continuous.comp continuous_snd))).continuousAt
        (hU.mem_nhds (by simpa [h0] using hgK q.1 hq.1.1 hq.1.2 q.2 hq.2))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hsmall
  -- For times arbitrarily close to zero, the ordered flow damped at the ends makes `g` Morse–Smale.
  have hMS := hX₀.frequently_isParametrizedMorseSmaleMap_orderedFlowOf hX₁ hf₀ hf₁
    (H := fun l y ↦ g (l, y)) hg hV hsurj
  obtain ⟨t, ht, htε⟩ := (hMS.and_eventually (Metric.ball_mem_nhds 0 hε)).exists
  rw [dist_zero_right] at htε
  have hβ : ContDiff ℝ ∞ fun l : ℝ ↦ (l * (1 - l)) • t := by fun_prop
  have hΨ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') ∞
      (uncurry fun l y ↦ orderedFlowOf V ((l * (1 - l)) • t) (g (l, y))) :=
    hψ.comp ((hβ.contMDiff.comp contMDiff_fst).prodMk hg)
  let Φ : C(unitInterval × M, M') :=
    ⟨fun p ↦ orderedFlowOf V (((p.1 : ℝ) * (1 - p.1)) • t) (g (p.1, p.2)),
      hcont.comp (f := fun p : unitInterval × M ↦
        (((p.1 : ℝ) * (1 - p.1)) • t, g (p.1, p.2))) (by fun_prop)⟩
  refine ⟨_, Φ, hΨ, fun _ _ ↦ rfl, ht, ⟨G.trans
    { toFun p := orderedFlowOf V ((p.1 : ℝ) • (((p.2.1 : ℝ) * (1 - p.2.1)) • t)) (g (p.2.1, p.2.2))
      continuous_toFun := hcont.comp (f := fun p : unitInterval × (unitInterval × M) ↦
        ((p.1 : ℝ) • (((p.2.1 : ℝ) * (1 - p.2.1)) • t), g (p.2.1, p.2.2))) (by fun_prop)
      map_zero_left p := by simp [h0, Prod.map]
      map_one_left p := by simp [Φ]
      prop' s := ⟨fun x ↦ by simp [h0, hg₀], fun x ↦ by simp [h0, hg₁],
        fun l x hx ↦ hball _ ?_ (l, x) ⟨l.property, hx⟩⟩ }⟩⟩
  have hl : 0 ≤ (l : ℝ) * (1 - l) :=
    mul_nonneg (unitInterval.nonneg l) (unitInterval.one_sub_nonneg l)
  have hl' : (l : ℝ) * (1 - l) ≤ 1 := by nlinarith [sq_nonneg (l : ℝ), unitInterval.le_one l]
  rw [mem_ball_zero_iff, smul_smul, norm_smul]
  refine (mul_le_of_le_one_left (norm_nonneg t) ?_).trans_lt htε
  rw [Real.norm_of_nonneg (mul_nonneg (unitInterval.nonneg s) hl)]
  exact (mul_le_of_le_one_left hl (unitInterval.le_one s)).trans hl'

/-- **Morse–Smale perturbations of a homotopy between maps of regions, with fixed ends.** Let `f₀`
and `f₁` be Morse functions on closed manifolds `M` and `M'` with adapted pseudo-gradients, and let
`W₁` be an open region of `M'` saturated for the sublevels of `f₁`, with no critical point of `f₁`
on its frontier. Let `φ₀` and `φ₁` be smooth maps from `M` to `M'` sending the closure of a set `W₀`
into `W₁`, and let `F` be a homotopy between them sending `W₀` into `W₁` at every time. Then `F` is
homotopic, through homotopies from `φ₀` to `φ₁` sending `W₀` into `W₁` at every time, to the
restriction to `[0, 1]` of a smooth Morse–Smale homotopy. -/
theorem exists_isParametrizedMorseSmaleMap_mapsTo_homotopicWith
    (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {W₀ : Set M} {W₁ : Set M'}
    (hWo : IsOpen W₁) (hW₁ : IsSublevelSaturated f₁ W₁)
    (hfr : ∀ x ∈ frontier W₁, mfderiv 𝓘(ℝ, E') 𝓘(ℝ) f₁ x ≠ 0)
    (hφ₀ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ φ₀) (hφ₁ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ φ₁)
    (hφ₀W : MapsTo φ₀ (closure W₀) W₁) (hφ₁W : MapsTo φ₁ (closure W₀) W₁) (F : φ₀.Homotopy φ₁)
    (hF : ∀ t, ∀ x ∈ W₀, F (t, x) ∈ W₁) :
    ∃ (Ψ : ℝ → M → M') (Φ : C(unitInterval × M, M')),
      ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') ∞ (uncurry Ψ) ∧
      (∀ (t : unitInterval) x, Ψ t x = Φ (t, x)) ∧ IsParametrizedMorseSmaleMap hX₀ hX₁ Ψ ∧
      F.toContinuousMap.HomotopicWith Φ
        fun f ↦ (∀ x, f (0, x) = φ₀ x) ∧ (∀ x, f (1, x) = φ₁ x) ∧
          ∀ t, ∀ x ∈ W₀, f (t, x) ∈ W₁ := by
  have hflow : Continuous fun p : ℝ × M' ↦ hX₁.flow p.1 p.2 :=
    hX₁.flow.continuous continuous_fst continuous_snd
  -- First `F` is pushed by the flow, for a positive time except at the two ends. The result sends
  -- the closure of `W₀` into `W₁` at every time.
  let F' : φ₀.Homotopy φ₁ :=
    { toFun p := hX₁.flow ((p.1 : ℝ) * (1 - p.1)) (F p)
      continuous_toFun := hflow.comp (f := fun p : unitInterval × M ↦ ((p.1 : ℝ) * (1 - p.1), F p))
        (by fun_prop)
      map_zero_left x := by simp
      map_one_left x := by simp }
  have hF' (t : unitInterval) (x : M) (hx : x ∈ closure W₀) : F' (t, x) ∈ W₁ := by
    by_cases ht₀ : t = 0
    · simpa [ht₀] using hφ₀W hx
    by_cases ht₁ : t = 1
    · simpa [ht₁] using hφ₁W hx
    · have hcl : F (t, x) ∈ closure W₁ :=
        map_mem_closure (f := fun x ↦ F (t, x)) (by fun_prop) hx (hF t)
      exact hX₁.flow_mem_of_mem_closure hW₁ hfr hcl
        (mul_pos (unitInterval.pos_iff_ne_zero.2 ht₀)
          (sub_pos.2 (unitInterval.lt_one_iff_ne_one.2 ht₁)))
  obtain ⟨Ψ, Φ, hΨ, hΨΦ, hMS, ⟨G⟩⟩ := exists_isParametrizedMorseSmaleMap_homotopicWith hX₀ hX₁ hf₀
    hf₁ hφ₀ hφ₁ F' isClosed_closure.isCompact hWo hF'
  refine ⟨Ψ, Φ, hΨ, hΨΦ, hMS, ⟨.trans (f₁ := F'.toContinuousMap)
    { toFun p := hX₁.flow ((p.1 : ℝ) * ((p.2.1 : ℝ) * (1 - p.2.1))) (F p.2)
      continuous_toFun := hflow.comp (f := fun p : unitInterval × (unitInterval × M) ↦
        ((p.1 : ℝ) * ((p.2.1 : ℝ) * (1 - p.2.1)), F p.2)) (by fun_prop)
      map_zero_left p := by simp
      map_one_left p := by simp [F']
      prop' s := ⟨fun x ↦ by simp, fun x ↦ by simp, fun t x hx ↦ hX₁.flow_mem_of_mem hW₁ (hF t x hx)
        (mul_nonneg (unitInterval.nonneg s)
          (mul_nonneg (unitInterval.nonneg t) (unitInterval.one_sub_nonneg t)))⟩ }
    { G with
      prop' s := ⟨(G.prop s).1, (G.prop s).2.1,
        fun t x hx ↦ (G.prop s).2.2 t x (subset_closure hx)⟩ }⟩⟩

end IsAdaptedPseudoGradient

end TauCeti
