/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Signed.Basic
public import TauCeti.Geometry.Manifold.Morse.Boundary.Pair.Sign
public import TauCeti.Geometry.Manifold.Morse.Gluing.FixedTime
public import TauCeti.Geometry.Manifold.Morse.Stable.Breaking
public import TauCeti.Geometry.Manifold.Morse.Stable.LongNeck
public import TauCeti.Geometry.Manifold.Morse.Stable.Manifold
public import TauCeti.Geometry.Manifold.Morse.Stable.Pair
public import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Signed.ChainMap
public import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Signed.Hom
import Mathlib.Data.Set.Card.Arithmetic
import TauCeti.Geometry.Manifold.Morse.Boundary.SignedTriangleHomotopy
import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Manifold
import Mathlib.Geometry.Manifold.Metrizable

/-!
# Counting the solutions across a long neck

Let `X₀`, `X₁` and `X₂` be Morse–Smale pseudo-gradients adapted to Morse functions `f₀`, `f₁` and
`f₂` on a compact boundaryless manifold `M`, such that `(X₀, X₁)` and `(X₁, X₂)` are Morse–Smale
pairs (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair`), and let `φ_T` be the flow of `X₁`. For
critical points `p` of `f₀` and `r` of `f₂` with `ind p ≤ ind r`, this file shows that for every
large time `T` the points `w` of `W^u_{X₀}(p)` whose image `φ_T w` lies in `W^s_{X₂}(r)` are counted
by the composite of the two pair counts through the critical points `q` of `f₁`:

`#(W^u_{X₀}(p) ∩ φ_T⁻¹ W^s_{X₂}(r))`
`  = ∑_q #(W^u_{X₀}(p) ∩ W^s_{X₁}(q)) · #(W^u_{X₁}(q) ∩ W^s_{X₂}(r))`

(`IsMorseSmalePair.eventually_ncard_unstableSet_inter_preimage_flow_stableSet`, in the namespace
`TauCeti.IsAdaptedPseudoGradient`).

Since `φ_T⁻¹ W^s_{X₂}(r)` is the stable manifold `W^s_{φ_T^* X₂}(φ_T⁻¹ r)` of the pullback
`φ_T^* X₂`, the left side counts the intersections of the pair `(X₀, φ_T^* X₂)` at `p` and
`φ_T⁻¹ r`, that is, the rigid continuation trajectories from `X₀` to `X₂` along the
diffeomorphism `φ_T`. So, for every large `T` at which this continuation is transverse, the integral
continuation map along `φ_T` with coefficients in `ZMod 2`
(`TauCeti.IsAdaptedPseudoGradient.signedContinuationMap`) is the signed pair map of `(X₀, X₁)`
followed by that of `(X₁, X₂)`
(`IsMorseSmalePair.eventually_signedContinuationMap_flowDiffeomorph_eq_comp`). This is the
composition of continuation maps across a long neck, which flows for a long time `T` by the
intermediate pseudo-gradient (M. Hutchings, §4.2; Audin–Damian, Chapter 6).

The same holds for continuations along diffeomorphisms `Φ` and `Ψ` of `M` such that the
continuations from `X₀` to `X₁` along `Φ` and from `X₁` to `X₂` along `Ψ` are transverse, that is,
`(X₀, Φ^* X₁)` and `(X₁, Ψ^* X₂)` are Morse–Smale pairs. For every large `T`, the points of
`W^u_{X₀}(p)` which `Ψ ∘ φ_T ∘ Φ` carries into `W^s_{X₂}(r)` are counted by the composite of the
two continuation counts
(`IsMorseSmalePair.eventually_ncard_unstableSet_inter_preimage_comp_flow_comp_stableSet`), and for
every large `T` at which the continuation along `Ψ ∘ φ_T ∘ Φ` is transverse, its continuation map
modulo two is the continuation map along `Φ` followed by that along `Ψ`
(`IsMorseSmalePair.eventually_signedContinuationMap_trans_flowDiffeomorph_trans_eq_comp`), and so
is its continuation morphism of Morse chain complexes
(`IsMorseSmalePair.eventually_signedContinuationHom_trans_flowDiffeomorph_trans_eq_comp`). The
count is the count above for the pullbacks `Φ^* X₁` and `(Ψ ∘ Φ)^* X₂`, which `Φ` carries to `X₁`
and to `Ψ^* X₂`, so that the time-`T` map of `Φ^* X₁` is `Φ⁻¹ ∘ φ_T ∘ Φ`. For `Φ = Ψ = id` the
continuation maps along `Φ` and `Ψ` are the pair maps, which gives the map statement above.

The proof matches the solutions for large `T` with the configurations broken at the intermediate
function: the pairs `(x, b)` with `x ∈ W^u_{X₀}(p) ∩ W^s_{X₁}(q)` and
`b ∈ W^u_{X₁}(q) ∩ W^s_{X₂}(r)` for some `q`. These form a finite set.

* **Gluing.** Each broken configuration `(x, b)` is glued, for every large `T`, by exactly one
  solution `w` with `(w, φ_T w)` near `(x, b)`, by the fixed-time gluing at `q`
  (`TauCeti.IsAdaptedPseudoGradient.exists_tendsto_eventually_flow_mem_of_isSliceChart` and
  `TauCeti.IsAdaptedPseudoGradient.eventually_eq_of_flow_mem_of_isSliceChart`). Its hypotheses are
  the slice charts of the unstable and stable manifolds and the two Morse–Smale pair conditions; the
  dimension conditions hold since `ind p ≤ ind r` forces `ind p = ind q = ind r`.
* **Compactness.** Conversely, if solutions `wₙ` at times `Tₙ → ∞` have `(wₙ, φ_{Tₙ} wₙ)`
  converging to `(y₀, z₀)`, then `(y₀, z₀)` is a broken configuration
  (`IsMorseSmalePair.exists_mem_of_tendsto_flow`). The point `y₀` lies in the closure of
  `W^u_{X₀}(p)`, hence in `W^u_{X₀}(p')` for some `p'` below `p`, and `z₀` in `W^s_{X₂}(r')` for
  some `r'` above `r` (`TauCeti.IsAdaptedPseudoGradient.reflTransGen_of_mem_closure_unstableSet`,
  `TauCeti.IsAdaptedPseudoGradient.reflTransGen_of_mem_closure_stableSet`). If
  `y₀ ∈ W^s_{X₁}(a)` and `z₀ ∈ W^u_{X₁}(b)`, the long orbit segments of `X₁` give `ind b ≤ ind a`
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.manifoldMorseIndex_le_of_tendsto_flow`), and the
  two pairs give `ind a ≤ ind p'` and `ind r' ≤ ind b`. So
  `ind p ≤ ind r ≤ ind r' ≤ ind b ≤ ind a ≤ ind p' ≤ ind p`, all these are equalities, and the
  Morse–Smale conditions force `p' = p`, `r' = r` and `a = b`.

Since `M × M` is compact, for every large `T` all solutions lie near broken configurations,
and near each there is exactly one.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair`:

* `exists_mem_of_tendsto_flow`: the limits of solutions across longer and longer necks are broken
  configurations.
* `finite_iUnion_unstableSet_inter_stableSet_prod`,
  `ncard_iUnion_unstableSet_inter_stableSet_prod`: there are finitely many broken
  configurations, counted by the composite of the two pair counts.
* `eventually_ncard_unstableSet_inter_preimage_flow_stableSet`: for every large `T`, the solutions
  are counted by the composite of the two pair counts.
* `eventually_signedContinuationMap_flowDiffeomorph_eq_comp`: for every large `T` at which the
  continuation along `φ_T` is transverse, its continuation map modulo two is the composite of the
  two pair maps.
* `eventually_ncard_unstableSet_inter_preimage_comp_flow_comp_stableSet`,
  `eventually_signedContinuationMap_trans_flowDiffeomorph_trans_eq_comp`,
  `eventually_signedContinuationHom_trans_flowDiffeomorph_trans_eq_comp`: the same for the
  continuation along `Ψ ∘ φ_T ∘ Φ`, counted by the composite of the continuation counts along `Φ`
  and `Ψ`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.2 (composition of continuation maps).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 6 (invariance of Morse homology by continuation) and Chapter 3 (gluing and compactness).
-/

public section

open Filter Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ f₂ : M → ℝ} {X₀ X₁ X₂ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {p r : M}

namespace IsAdaptedPseudoGradient

namespace IsMorseSmalePair

variable (h₀₁ : IsMorseSmalePair hX₀ hX₁) (h₁₂ : IsMorseSmalePair hX₁ hX₂)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)

include h₀₁ h₁₂ h₀ h₁ h₂ hf₀ hf₁ hf₂ in
/-- **Limits of solutions across longer and longer necks are broken at the middle.** Let `wₙ` be
points of `W^u_{X₀}(p)` whose images under the flow of `X₁` at times `Tₙ → ∞` lie in
`W^s_{X₂}(r)`, with `ind p ≤ ind r`. If `wₙ → y₀` and `φ_{Tₙ} wₙ → z₀`, then for some critical
point `q` of `f₁`, `y₀ ∈ W^u_{X₀}(p) ∩ W^s_{X₁}(q)` and `z₀ ∈ W^u_{X₁}(q) ∩ W^s_{X₂}(r)`. -/
theorem exists_mem_of_tendsto_flow
    (hpr : manifoldMorseIndex 𝓘(ℝ, E) f₀ p ≤ manifoldMorseIndex 𝓘(ℝ, E) f₂ r)
    {w : ℕ → M} {T : ℕ → ℝ}
    (hw : ∀ n, w n ∈ hX₀.flow.unstableSet p ∩ hX₁.flow (T n) ⁻¹' hX₂.flow.stableSet r)
    {y₀ z₀ : M} (hy : Tendsto w atTop (𝓝 y₀)) (hT : Tendsto T atTop atTop)
    (hz : Tendsto (fun n ↦ hX₁.flow (T n) (w n)) atTop (𝓝 z₀)) :
    ∃ q, y₀ ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet q ∧
      z₀ ∈ hX₁.flow.unstableSet q ∩ hX₂.flow.stableSet r := by
  -- Read off the critical points at the ends of the orbits through the two limits.
  obtain ⟨p', -, hp'⟩ := hX₀.exists_tendsto_atBot y₀
  replace hp' : y₀ ∈ hX₀.flow.unstableSet p' := Flow.mem_unstableSet.2 hp'
  obtain ⟨a, -, ha⟩ := hX₁.exists_tendsto_atTop y₀
  replace ha : y₀ ∈ hX₁.flow.stableSet a := Flow.mem_stableSet.2 ha
  obtain ⟨b, -, hb⟩ := hX₁.exists_tendsto_atBot z₀
  replace hb : z₀ ∈ hX₁.flow.unstableSet b := Flow.mem_unstableSet.2 hb
  obtain ⟨r', -, hr'⟩ := hX₂.exists_tendsto_atTop z₀
  replace hr' : z₀ ∈ hX₂.flow.stableSet r' := Flow.mem_stableSet.2 hr'
  -- The limits lie in the closures, which only meet the manifolds below `p` and above `r`.
  have hpp' := reflTransGen_of_mem_closure_unstableSet hf₀
    (mem_closure_of_tendsto hy (Eventually.of_forall fun n ↦ (hw n).1)) hp'
  have hr'r := reflTransGen_of_mem_closure_stableSet hf₂
    (mem_closure_of_tendsto hz (Eventually.of_forall fun n ↦ (hw n).2)) hr'
  have hp'p := h₀.manifoldMorseIndex_le_of_reflTransGen hf₀ hpp'
  have hrr' := h₂.manifoldMorseIndex_le_of_reflTransGen hf₂ hr'r
  have hap' := h₀₁.manifoldMorseIndex_le hf₀ ⟨y₀, hp', ha⟩
  have hr'b := h₁₂.manifoldMorseIndex_le hf₁ ⟨z₀, hb, hr'⟩
  have hba := h₁.manifoldMorseIndex_le_of_tendsto_flow hf₁ ha hb hy hT hz
  -- The chain of index inequalities closes up, so every inequality is an equality.
  have hpe : p' = p := by
    by_contra hne
    have := h₀.manifoldMorseIndex_lt_of_reflTransGen hf₀ hpp' hne
    omega
  have hre : r' = r := by
    by_contra hne
    have := h₂.manifoldMorseIndex_lt_of_reflTransGen hf₂ hr'r (Ne.symm hne)
    omega
  have hab : a = b := h₁.eq_of_tendsto_flow_of_manifoldMorseIndex_le hf₁ ha hb hy hT hz (by omega)
  subst hpe hre hab
  exact ⟨a, ⟨hp', ha⟩, hb, hr'⟩

include h₀₁ h₁₂ h₀ h₁ h₂ hf₀ hf₁ hf₂ in
/-- **There are finitely many configurations broken at the middle.** For `ind p ≤ ind r`, the
pairs `(x, b)` with `x ∈ W^u_{X₀}(p) ∩ W^s_{X₁}(q)` and `b ∈ W^u_{X₁}(q) ∩ W^s_{X₂}(r)` for a
critical point `q` of `f₁` form a finite set. Only the critical points `q` of the index of `p` and
`r` contribute. -/
theorem finite_iUnion_unstableSet_inter_stableSet_prod
    (hpr : manifoldMorseIndex 𝓘(ℝ, E) f₀ p ≤ manifoldMorseIndex 𝓘(ℝ, E) f₂ r) :
    (⋃ q : criticalPoints 𝓘(ℝ, E) f₁, (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet q) ×ˢ
      (hX₁.flow.unstableSet q ∩ hX₂.flow.stableSet r)).Finite := by
  have := hf₁.finite_criticalPoints.to_subtype
  refine finite_iUnion fun q ↦ ?_
  by_cases hpq : manifoldMorseIndex 𝓘(ℝ, E) f₁ q < manifoldMorseIndex 𝓘(ℝ, E) f₀ p
  · rw [h₁₂.unstableSet_inter_stableSet_eq_empty hf₁ (hpq.trans_le hpr), prod_empty]
    exact finite_empty
  by_cases hqr : manifoldMorseIndex 𝓘(ℝ, E) f₂ r < manifoldMorseIndex 𝓘(ℝ, E) f₁ q
  · rw [h₀₁.unstableSet_inter_stableSet_eq_empty hf₀ (hpr.trans_lt hqr), empty_prod]
    exact finite_empty
  exact (h₀₁.finite_unstableSet_inter_stableSet h₀ h₁ hf₀ hf₁ (not_lt.1 hpq)).prod
    (h₁₂.finite_unstableSet_inter_stableSet h₁ h₂ hf₁ hf₂ (not_lt.1 hqr))

include h₀₁ h₁₂ hf₀ hf₁ in
/-- **Gluing at one broken configuration.** A configuration `(x, b)` broken at a critical point
`q` of `f₁` is the limit of solutions `w T`, with `(w T, φ_T (w T)) → (x, b)`, and near `(x, b)`
there is, for every large `T`, at most one solution. -/
private theorem exists_tendsto_and_eventually_eq
    (hpr : manifoldMorseIndex 𝓘(ℝ, E) f₀ p ≤ manifoldMorseIndex 𝓘(ℝ, E) f₂ r) {q x b : M}
    (hx : x ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet q)
    (hb : b ∈ hX₁.flow.unstableSet q ∩ hX₂.flow.stableSet r) :
    (∃ w : ℝ → M, Tendsto (fun T ↦ (w T, hX₁.flow T (w T))) atTop (𝓝 (x, b)) ∧
      ∀ᶠ T in atTop, w T ∈ hX₀.flow.unstableSet p ∩ hX₁.flow T ⁻¹' hX₂.flow.stableSet r) ∧
    ∃ N ∈ 𝓝 (x, b), ∀ᶠ T in atTop,
      ∀ w ∈ hX₀.flow.unstableSet p ∩ hX₁.flow T ⁻¹' hX₂.flow.stableSet r,
      ∀ w' ∈ hX₀.flow.unstableSet p ∩ hX₁.flow T ⁻¹' hX₂.flow.stableSet r,
        (w, hX₁.flow T w) ∈ N → (w', hX₁.flow T w') ∈ N → w = w' := by
  -- Slice charts of `A = W^u_{X₀}(p)` at `x` and of `Z = W^s_{X₂}(r)` at `b`.
  obtain ⟨LA, φA, hLA, hxφA, hφA, hA⟩ :=
    hX₀.exists_isSliceChart_unstableSet hf₀ (hX₀.mfderiv_eq_zero_of_mem_unstableSet hx.1) hx.1
  obtain ⟨LZ, φZ, hLZ, hbφZ, hφZ, hZ⟩ :=
    hX₂.exists_isSliceChart_stableSet (hX₂.mfderiv_eq_zero_of_mem_stableSet hb.2) hb.2
  have htrA := isMorseSmalePair_iff.1 h₀₁ hx
  have htrZ : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₂.flow.stableSet r) b) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.unstableSet q) b) = ⊤ := by
    rw [sup_comm]
    exact isMorseSmalePair_iff.1 h₁₂ hb
  -- The indices of `p`, `q` and `r` agree, which gives the dimension conditions.
  have hqp := h₀₁.manifoldMorseIndex_le hf₀ ⟨x, hx⟩
  have hrq := h₁₂.manifoldMorseIndex_le hf₁ ⟨b, hb⟩
  obtain ⟨w, hwx, hwb, hw, -⟩ := hX₁.exists_tendsto_eventually_flow_mem_of_isSliceChart hf₁ hx.2
    hb.1 hφA hA hxφA hx.1 htrA hφZ hZ hbφZ hb.2 htrZ
  obtain ⟨Na, hNa, Nb, hNb, huniq⟩ := hX₁.eventually_eq_of_flow_mem_of_isSliceChart hf₁ hx.2
    hb.1 hφA hA hxφA hx.1 htrA hφZ hZ hbφZ hb.2 htrZ (by omega) (by omega)
  refine ⟨⟨w, hwx.prodMk_nhds hwb, hw⟩, Na ×ˢ Nb, prod_mem_nhds hNa hNb, ?_⟩
  filter_upwards [huniq] with T hT w₁ hw₁ w₂ hw₂ h₁ h₂
  exact hT w₁ ⟨hw₁.1, h₁.1⟩ w₂ ⟨hw₂.1, h₂.1⟩ ⟨hw₁.2, h₁.2⟩ ⟨hw₂.2, h₂.2⟩

/-- A point of `M × M` is a configuration broken at the middle exactly when its first component
lies in `W^u_{X₀}(p) ∩ W^s_{X₁}(q)` and its second in `W^u_{X₁}(q) ∩ W^s_{X₂}(r)`, for some point
`q`, necessarily a critical point of `f₁`. -/
private theorem mem_iUnion_unstableSet_inter_stableSet_prod_iff {β : M × M} :
    β ∈ ⋃ q : criticalPoints 𝓘(ℝ, E) f₁, (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet q) ×ˢ
      (hX₁.flow.unstableSet q ∩ hX₂.flow.stableSet r) ↔
      ∃ q, β.1 ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet q ∧
        β.2 ∈ hX₁.flow.unstableSet q ∩ hX₂.flow.stableSet r := by
  simp only [mem_iUnion, mem_prod]
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨q, hq⟩, fun ⟨q, hq⟩ ↦ ⟨⟨q, ?_⟩, hq⟩⟩
  exact mem_criticalPoints_iff_mfderiv_eq_zero.2 (hX₁.mfderiv_eq_zero_of_mem_stableSet hq.1.2)

include h₀₁ h₁₂ h₀ h₁ h₂ hf₀ hf₁ hf₂ in
/-- **The number of configurations broken at the middle.** For `ind p ≤ ind r`, the pairs `(x, b)`
with `x ∈ W^u_{X₀}(p) ∩ W^s_{X₁}(q)` and `b ∈ W^u_{X₁}(q) ∩ W^s_{X₂}(r)` for a critical point `q`
of `f₁` are counted by the composite of the two pair counts. -/
theorem ncard_iUnion_unstableSet_inter_stableSet_prod
    (hpr : manifoldMorseIndex 𝓘(ℝ, E) f₀ p ≤ manifoldMorseIndex 𝓘(ℝ, E) f₂ r) :
    (⋃ q : criticalPoints 𝓘(ℝ, E) f₁, (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet q) ×ˢ
      (hX₁.flow.unstableSet q ∩ hX₂.flow.stableSet r)).ncard =
      ∑ᶠ q : criticalPoints 𝓘(ℝ, E) f₁,
        (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet q).ncard *
          (hX₁.flow.unstableSet q ∩ hX₂.flow.stableSet r).ncard := by
  have := hf₁.finite_criticalPoints.to_subtype
  have hB := finite_iUnion_unstableSet_inter_stableSet_prod h₀₁ h₁₂ h₀ h₁ h₂ hf₀ hf₁ hf₂ hpr
  rw [ncard_iUnion_of_finite (fun q ↦ hB.subset (subset_iUnion_of_subset q subset_rfl))]
  · simp only [ncard_prod]
  · intro q q' hqq'
    exact ((Disjoint.inter_left' _ (Flow.disjoint_stableSet
      (Subtype.coe_injective.ne hqq'))).inter_right' _).set_prod_left _ _

include h₀₁ h₁₂ h₀ h₁ h₂ hf₀ hf₁ hf₂ in
/-- **For every large `T`, the solutions lie near the broken configurations.** Given a
neighbourhood `V β` of each configuration `β` broken at the middle, for every large `T` each
solution `w` has `(w, φ_T w)` in one of them. -/
private theorem eventually_forall_exists_mem
    (hpr : manifoldMorseIndex 𝓘(ℝ, E) f₀ p ≤ manifoldMorseIndex 𝓘(ℝ, E) f₂ r)
    {B : Set (M × M)}
    (hB : B = ⋃ q : criticalPoints 𝓘(ℝ, E) f₁,
      (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet q) ×ˢ
        (hX₁.flow.unstableSet q ∩ hX₂.flow.stableSet r))
    {V : M × M → Set (M × M)} (hV : ∀ β ∈ B, V β ∈ 𝓝 β) :
    ∀ᶠ T in atTop, ∀ w ∈ hX₀.flow.unstableSet p ∩ hX₁.flow T ⁻¹' hX₂.flow.stableSet r,
      ∃ β ∈ B, (w, hX₁.flow T w) ∈ V β := by
  -- Otherwise there are solutions `wₙ` at times `Tₙ → ∞` far from every broken configuration;
  -- a subsequence of `(wₙ, φ_{Tₙ} wₙ)` converges, and its limit is a broken configuration.
  by_contra hcon
  obtain ⟨T, hT, hTw⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
  push Not at hTw
  choose w hwS hwV using hTw
  have := Manifold.metrizableSpace 𝓘(ℝ, E) M
  obtain ⟨β₀, -, φ, hφ, hlim⟩ := (isCompact_univ (X := M × M)).tendsto_subseq
    (x := fun n ↦ (w n, hX₁.flow (T n) (w n))) fun _ ↦ mem_univ _
  have hβ₀ : β₀ ∈ B := hB ▸ mem_iUnion_unstableSet_inter_stableSet_prod_iff.2
    (exists_mem_of_tendsto_flow h₀₁ h₁₂ h₀ h₁ h₂ hf₀ hf₁ hf₂ hpr (fun n ↦ hwS (φ n))
      ((continuous_fst.tendsto _).comp hlim) (hT.comp hφ.tendsto_atTop)
      ((continuous_snd.tendsto _).comp hlim))
  obtain ⟨n, hn⟩ := (hlim.eventually (hV β₀ hβ₀)).exists
  exact hwV (φ n) β₀ hβ₀ hn

include h₀₁ h₁₂ h₀ h₁ h₂ hf₀ hf₁ hf₂ in
/-- **Counting the solutions across a long neck.** Let `(X₀, X₁)` and `(X₁, X₂)` be Morse–Smale
pairs of Morse–Smale pseudo-gradients adapted to Morse functions on a compact boundaryless
manifold, and `ind p ≤ ind r`. For every large `T`, the number of points of `W^u_{X₀}(p)` which
the flow of `X₁` carries in time `T` into `W^s_{X₂}(r)` is the sum, over the critical points `q` of
`f₁`, of the products of the numbers of points of `W^u_{X₀}(p) ∩ W^s_{X₁}(q)` and of
`W^u_{X₁}(q) ∩ W^s_{X₂}(r)`. -/
theorem eventually_ncard_unstableSet_inter_preimage_flow_stableSet
    (hpr : manifoldMorseIndex 𝓘(ℝ, E) f₀ p ≤ manifoldMorseIndex 𝓘(ℝ, E) f₂ r) :
    ∀ᶠ T in atTop, (hX₀.flow.unstableSet p ∩ hX₁.flow T ⁻¹' hX₂.flow.stableSet r).ncard =
      ∑ᶠ q : criticalPoints 𝓘(ℝ, E) f₁,
        (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet q).ncard *
          (hX₁.flow.unstableSet q ∩ hX₂.flow.stableSet r).ncard := by
  set S : ℝ → Set M := fun T ↦ hX₀.flow.unstableSet p ∩ hX₁.flow T ⁻¹' hX₂.flow.stableSet r
  set B := ⋃ q : criticalPoints 𝓘(ℝ, E) f₁,
    (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet q) ×ˢ
      (hX₁.flow.unstableSet q ∩ hX₂.flow.stableSet r) with hBdef
  have hB : B.Finite :=
    finite_iUnion_unstableSet_inter_stableSet_prod h₀₁ h₁₂ h₀ h₁ h₂ hf₀ hf₁ hf₂ hpr
  -- Pairwise disjoint neighbourhoods `V β` of the broken configurations, small enough for gluing:
  -- for every large `T` there is exactly one solution `w` with `(w, φ_T w) ∈ V β`.
  obtain ⟨U, hU, hUdisj⟩ := hB.t2_separation
  have hglue : ∀ β ∈ B, ∃ V ∈ 𝓝 β, V ⊆ U β ∧
      (∀ᶠ T in atTop, ∃ w ∈ S T, (w, hX₁.flow T w) ∈ V) ∧
      ∀ᶠ T in atTop, ∀ w ∈ S T, ∀ w' ∈ S T,
        (w, hX₁.flow T w) ∈ V → (w', hX₁.flow T w') ∈ V → w = w' := by
    intro β hβ
    obtain ⟨q, hx, hb⟩ := mem_iUnion_unstableSet_inter_stableSet_prod_iff.1 hβ
    obtain ⟨⟨w, hwlim, hw⟩, N, hN, huniq⟩ :=
      exists_tendsto_and_eventually_eq h₀₁ h₁₂ hf₀ hf₁ hpr hx hb
    have hV : U β ∩ N ∈ 𝓝 β := inter_mem ((hU β).2.mem_nhds (hU β).1) hN
    refine ⟨U β ∩ N, hV, inter_subset_left, ?_, ?_⟩
    · filter_upwards [hw, hwlim.eventually hV] with T hT hTV
      exact ⟨w T, hT, hTV⟩
    · filter_upwards [huniq] with T hT w₁ hw₁ w₂ hw₂ h₁ h₂
      exact hT w₁ hw₁ w₂ hw₂ h₁.2 h₂.2
  choose! V hV hVU hVex hVuniq using hglue
  -- So for every large `T` the solutions correspond to the broken configurations.
  filter_upwards [eventually_forall_exists_mem h₀₁ h₁₂ h₀ h₁ h₂ hf₀ hf₁ hf₂ hpr hBdef hV,
    (eventually_all_finite hB).2 hVex, (eventually_all_finite hB).2 hVuniq]
    with T hTcover hTex hTuniq
  rw [← ncard_iUnion_unstableSet_inter_stableSet_prod h₀₁ h₁₂ h₀ h₁ h₂ hf₀ hf₁ hf₂ hpr]
  choose g hgS hgV using hTex
  refine (ncard_congr (t := S T) g hgS (fun β β' hβ hβ' hgg ↦ ?_) fun w hw ↦ ?_).symm
  · by_contra hne
    exact (hUdisj hβ hβ' hne).le_bot
      ⟨hVU β hβ (hgV β hβ), hgg ▸ hVU β' hβ' (hgV β' hβ')⟩
  · obtain ⟨β, hβ, hwβ⟩ := hTcover w hw
    exact ⟨β, hβ, hTuniq β hβ (g β hβ) (hgS β hβ) w hw (hgV β hβ) hwβ⟩

end IsMorseSmalePair

/-! ### Continuations along diffeomorphisms -/

namespace IsMorseSmalePair

variable {Φ Ψ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}
  (h₀₁ : IsMorseSmalePair hX₀ (hX₁.mpullback Φ)) (h₁₂ : IsMorseSmalePair hX₁ (hX₂.mpullback Ψ))
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)

include h₀₁ h₁₂ h₀ h₁ h₂ hf₀ hf₁ hf₂ in
/-- **Counting the continuation trajectories along `Ψ ∘ φ_T ∘ Φ`.** Let `Φ` and `Ψ` be
diffeomorphisms of a compact boundaryless manifold such that `(X₀, Φ^* X₁)` and `(X₁, Ψ^* X₂)` are
Morse–Smale pairs of Morse–Smale pseudo-gradients adapted to Morse functions, let `φ_T` be the flow
of `X₁`, and let `r` be a critical point of `f₂` with `ind p ≤ ind r`. For every large `T`, the
number of points of `W^u_{X₀}(p)` which `Ψ ∘ φ_T ∘ Φ` carries into `W^s_{X₂}(r)` is the sum, over
the critical points `q` of `f₁`, of the products of the numbers of points of
`W^u_{X₀}(p) ∩ Φ⁻¹ (W^s_{X₁}(q))` and of `W^u_{X₁}(q) ∩ Ψ⁻¹ (W^s_{X₂}(r))`.

This is `IsMorseSmalePair.eventually_ncard_unstableSet_inter_preimage_flow_stableSet` for the
pullbacks `Φ^* X₁` and `(Ψ ∘ Φ)^* X₂`, whose flow and stable manifolds `Φ` carries to those of
`X₁` and of `Ψ^* X₂`. -/
theorem eventually_ncard_unstableSet_inter_preimage_comp_flow_comp_stableSet
    (hr : r ∈ criticalPoints 𝓘(ℝ, E) f₂)
    (hpr : manifoldMorseIndex 𝓘(ℝ, E) f₀ p ≤ manifoldMorseIndex 𝓘(ℝ, E) f₂ r) :
    ∀ᶠ T in atTop,
      (hX₀.flow.unstableSet p ∩ (Ψ ∘ hX₁.flow T ∘ Φ) ⁻¹' hX₂.flow.stableSet r).ncard =
        ∑ᶠ q : criticalPoints 𝓘(ℝ, E) f₁,
          (hX₀.flow.unstableSet p ∩ Φ ⁻¹' hX₁.flow.stableSet q).ncard *
            (hX₁.flow.unstableSet q ∩ Ψ ⁻¹' hX₂.flow.stableSet r).ncard := by
  -- `Φ` intertwines `Φ^* X₁` with `X₁`, and `(Ψ ∘ Φ)^* X₂` with `Ψ^* X₂`.
  have hΦ₁ := Φ.mfderiv_apply_mpullback (by simp) X₁
  have hΦ₂ (y : M) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ y
      (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ.trans Ψ) X₂ y) =
        VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ X₂ (Φ y) := by
    rw [Diffeomorph.mpullback_trans Φ Ψ (by simp)]
    exact Φ.mfderiv_apply_mpullback (by simp) _ y
  have hind : manifoldMorseIndex 𝓘(ℝ, E) (f₂ ∘ Φ.trans Ψ) ((Φ.trans Ψ).symm r) =
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r :=
    manifoldMorseIndex_symm_apply_eq_of_comp rfl ((hX₂.contMDiffAt_of_mfderiv_eq_zero
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 hr)).of_le (by simp)) hr
  -- The long-neck count for the pulled-back pseudo-gradients.
  have h₁₂' : IsMorseSmalePair (hX₁.mpullback Φ) (hX₂.mpullback (Φ.trans Ψ)) :=
    h₁₂.pullback hΦ₁ hΦ₂
  have h₁' : (hX₁.mpullback Φ).IsMorseSmale := h₁.pullback hΦ₁
  have h₂' : (hX₂.mpullback (Φ.trans Ψ)).IsMorseSmale :=
    h₂.pullback ((Φ.trans Ψ).mfderiv_apply_mpullback (by simp) X₂)
  filter_upwards [eventually_ncard_unstableSet_inter_preimage_flow_stableSet h₀₁ h₁₂' h₀ h₁' h₂'
    hf₀ (hf₁.comp_isLocalDiffeomorph Φ.isLocalDiffeomorph)
    (hf₂.comp_isLocalDiffeomorph (Φ.trans Ψ).isLocalDiffeomorph) (hind ▸ hpr)] with T hT
  have hflow (y : M) : Φ ((hX₁.mpullback Φ).flow T y) = hX₁.flow T (Φ y) :=
    (flow_apply_diffeomorph (hX₁.mpullback Φ) hX₁ hΦ₁ T y).symm
  have hL : (Ψ ∘ hX₁.flow T ∘ Φ) ⁻¹' hX₂.flow.stableSet r =
      (hX₁.mpullback Φ).flow T ⁻¹' (hX₂.mpullback (Φ.trans Ψ)).flow.stableSet
        ((Φ.trans Ψ).symm r) := by
    ext y
    rw [mem_preimage, mem_preimage, stableSet_mpullback hX₂, mem_preimage,
      Diffeomorph.apply_symm_apply, Diffeomorph.coe_trans]
    simp only [Function.comp_apply, hflow]
  rw [hL, hT, ← finsum_comp_equiv (criticalPointsEquivOfComp (σ := Φ) (f' := f₁) rfl)]
  refine finsum_congr fun q ↦ ?_
  rw [stableSet_mpullback hX₁, unstableSet_mpullback hX₁, stableSet_mpullback hX₂,
    Diffeomorph.apply_symm_apply, Diffeomorph.coe_trans, preimage_comp, ← preimage_inter,
    ncard_preimage_of_injective_subset_range (f := Φ) Φ.injective (by simp),
    coe_criticalPointsEquivOfComp_apply]

variable (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁)
  (𝔬₂ : MorseOrientation f₂ X₂)

include h₀₁ h₁₂ h₀ h₁ h₂ hf₀ hf₁ hf₂ in
/-- **Across a long neck, continuation along `Ψ ∘ φ_T ∘ Φ` is the composite modulo two.** Let `Φ`
and `Ψ` be diffeomorphisms of a compact boundaryless manifold such that the continuations from `X₀`
to `X₁` along `Φ` and from `X₁` to `X₂` along `Ψ` are transverse, that is `(X₀, Φ^* X₁)` and
`(X₁, Ψ^* X₂)` are Morse–Smale pairs, for Morse–Smale pseudo-gradients adapted to Morse functions,
and let `φ_T` be the time-`T` map of the flow of `X₁`. For every large `T` such that the
continuation from `X₀` to `X₂` along `Ψ ∘ φ_T ∘ Φ` is transverse, its integral continuation map
with coefficients in `ZMod 2` is the continuation map along `Φ` followed by that along `Ψ`. -/
theorem eventually_signedContinuationMap_trans_flowDiffeomorph_trans_eq_comp :
    ∀ᶠ T in atTop,
      IsMorseSmalePair hX₀ (hX₂.mpullback (Φ.trans ((hX₁.flowDiffeomorph T).trans Ψ))) →
        hX₀.signedContinuationMap hX₂ 𝔬₀ 𝔬₂ (Φ.trans ((hX₁.flowDiffeomorph T).trans Ψ)) hf₂
            (ZMod 2) =
          hX₁.signedContinuationMap hX₂ 𝔬₁ 𝔬₂ Ψ hf₂ (ZMod 2) ∘ₗ
            hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ (ZMod 2) := by
  have := hf₀.finite_criticalPoints.to_subtype
  have := hf₁.finite_criticalPoints.to_subtype
  have := hf₂.finite_criticalPoints.to_subtype
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₁)
  have hΦ := (isMorseSmaleMap_diffeomorph_iff hX₁ Φ).2 h₀₁
  have hΨ := (isMorseSmaleMap_diffeomorph_iff hX₂ Ψ).2 h₁₂
  -- The counts across the neck, for all pairs of critical points of equal index at once.
  have hev : ∀ᶠ T in atTop, ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E) f₂),
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₂ r →
      (hX₀.flow.unstableSet p ∩ (Ψ ∘ hX₁.flow T ∘ Φ) ⁻¹' hX₂.flow.stableSet r).ncard =
        ∑ᶠ q : criticalPoints 𝓘(ℝ, E) f₁,
          (hX₀.flow.unstableSet p ∩ Φ ⁻¹' hX₁.flow.stableSet q).ncard *
            (hX₁.flow.unstableSet q ∩ Ψ ⁻¹' hX₂.flow.stableSet r).ncard := by
    refine eventually_all.2 fun p ↦ eventually_all.2 fun r ↦ ?_
    by_cases hpr : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₂ r
    · exact (eventually_ncard_unstableSet_inter_preimage_comp_flow_comp_stableSet h₀₁ h₁₂ h₀ h₁
        h₂ hf₀ hf₁ hf₂ r.property hpr.le).mono fun T hT _ ↦ hT
    · exact .of_forall fun T h ↦ (hpr h).elim
  filter_upwards [hev] with T hT hMS
  refine Finsupp.lhom_ext fun p a ↦ Finsupp.ext fun r ↦ ?_
  rw [LinearMap.comp_apply, signedContinuationMap_single_apply,
    signedContinuationMap_signedContinuationMap_single_apply 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂]
  congr 1
  by_cases hpr : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₂ r
  · have hcoe : ⇑(Φ.trans ((hX₁.flowDiffeomorph T).trans Ψ)) = Ψ ∘ hX₁.flow T ∘ Φ := by
      ext y
      simp [hX₁.flowDiffeomorph_apply]
    rw [hMS.intCast_signedContinuationCoeff 𝔬₀ 𝔬₂ h₀ h₂ hf₀ hf₂ hpr, hcoe, hT p r hpr,
      finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Nat.cast_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Nat.cast_mul, Int.cast_mul]
    by_cases hpq : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q
    · rw [h₀₁.intCast_signedContinuationCoeff 𝔬₀ 𝔬₁ h₀ h₁ hf₀ hf₁ hpq,
        h₁₂.intCast_signedContinuationCoeff 𝔬₁ 𝔬₂ h₁ h₂ hf₁ hf₂ (hpq ▸ hpr)]
    -- Off the index of `p`, one of the two intersections is empty.
    rw [signedContinuationCoeff_eq_zero_of_morseIndex_ne 𝔬₀ 𝔬₁ hpq, Int.cast_zero, zero_mul]
    rcases lt_or_gt_of_ne hpq with hlt | hlt
    · rw [hΦ.unstableSet_inter_preimage_stableSet_eq_empty hf₀ hlt, ncard_empty, Nat.cast_zero,
        zero_mul]
    · rw [hΨ.unstableSet_inter_preimage_stableSet_eq_empty hf₁ (hpr ▸ hlt), ncard_empty,
        Nat.cast_zero, mul_zero]
  · rw [signedContinuationCoeff_eq_zero_of_morseIndex_ne 𝔬₀ 𝔬₂ hpr,
      finsum_signedContinuationCoeff_mul_eq_zero_of_morseIndex_ne 𝔬₀ 𝔬₁ 𝔬₂ hpr]

open CategoryTheory in
include h₀₁ h₁₂ in
/-- **Across a long neck, the continuation morphism along `Ψ ∘ φ_T ∘ Φ` is the composite modulo
two.** Under the hypotheses of
`IsMorseSmalePair.eventually_signedContinuationMap_trans_flowDiffeomorph_trans_eq_comp`, for every
large `T` such that the continuation from `X₀` to `X₂` along `Ψ ∘ φ_T ∘ Φ` is transverse, the
morphism of mod-two Morse chain complexes it induces is the continuation morphism along `Φ`
followed by that along `Ψ`. So on Morse homology modulo two its map is the composite of the two
continuation maps (`HomologicalComplex.homologyMap_comp`). -/
theorem eventually_signedContinuationHom_trans_flowDiffeomorph_trans_eq_comp :
    ∀ᶠ T in atTop,
      ∀ hMS : IsMorseSmalePair hX₀ (hX₂.mpullback (Φ.trans ((hX₁.flowDiffeomorph T).trans Ψ))),
        signedContinuationHom h₀ h₂
            (hMS.signedMorseBoundary_comp_signedContinuationMap h₀ h₂ hf₀ hf₂ 𝔬₀ 𝔬₂
              (R := ZMod 2)) =
          signedContinuationHom h₀ h₁
              (h₀₁.signedMorseBoundary_comp_signedContinuationMap h₀ h₁ hf₀ hf₁ 𝔬₀ 𝔬₁) ≫
            signedContinuationHom h₁ h₂
              (h₁₂.signedMorseBoundary_comp_signedContinuationMap h₁ h₂ hf₁ hf₂ 𝔬₁ 𝔬₂) := by
  filter_upwards [eventually_signedContinuationMap_trans_flowDiffeomorph_trans_eq_comp h₀₁ h₁₂ h₀
    h₁ h₂ hf₀ hf₁ hf₂ 𝔬₀ 𝔬₁ 𝔬₂] with T hT hMS
  exact signedContinuationHom_eq_comp h₀ h₁ h₂ _ _ _ (hT hMS)

end IsMorseSmalePair

/-! ### The pair maps -/

namespace IsMorseSmalePair

variable (h₀₁ : IsMorseSmalePair hX₀ hX₁) (h₁₂ : IsMorseSmalePair hX₁ hX₂)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
  (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁) (𝔬₂ : MorseOrientation f₂ X₂)

include h₀₁ h₁₂ h₀ h₁ h₂ hf₀ hf₁ hf₂ in
/-- **Across a long neck, the continuation map is the composite of the pair maps modulo two.** Let
`(X₀, X₁)` and `(X₁, X₂)` be Morse–Smale pairs of Morse–Smale pseudo-gradients adapted to Morse
functions on a compact boundaryless manifold. For every large `T` such that the continuation from
`X₀` to `X₂` along the time-`T` map `φ_T` of the flow of `X₁` is transverse, its integral
continuation map with coefficients in `ZMod 2` is the signed pair map of `(X₀, X₁)` followed by
that of `(X₁, X₂)`. -/
theorem eventually_signedContinuationMap_flowDiffeomorph_eq_comp :
    ∀ᶠ T in atTop, IsMorseSmalePair hX₀ (hX₂.mpullback (hX₁.flowDiffeomorph T)) →
      hX₀.signedContinuationMap hX₂ 𝔬₀ 𝔬₂ (hX₁.flowDiffeomorph T) hf₂ (ZMod 2) =
        hX₁.signedPairMap hX₂ 𝔬₁ 𝔬₂ hf₂ (ZMod 2) ∘ₗ
          hX₀.signedPairMap hX₁ 𝔬₀ 𝔬₁ hf₁ (ZMod 2) := by
  -- The case `Φ = Ψ = id` of the continuations along `Ψ ∘ φ_T ∘ Φ`: pulling back along the
  -- identity changes no pseudo-gradient, and the continuation maps along it are the pair maps.
  simpa only [Diffeomorph.refl_trans, Diffeomorph.trans_refl, signedContinuationMap_refl] using
    eventually_signedContinuationMap_trans_flowDiffeomorph_trans_eq_comp
      (hX₁ := hX₁) (hX₂ := hX₂) (Φ := Diffeomorph.refl 𝓘(ℝ, E) M ∞)
      (Ψ := Diffeomorph.refl 𝓘(ℝ, E) M ∞) (by simpa using h₀₁) (by simpa using h₁₂) h₀ h₁ h₂ hf₀
      hf₁ hf₂ 𝔬₀ 𝔬₁ 𝔬₂

end IsMorseSmalePair

end IsAdaptedPseudoGradient

end TauCeti
