/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Transverse
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.OrderedFlow
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Window
import TauCeti.Geometry.Manifold.TangentCone.Diffeomorph
import TauCeti.Geometry.Manifold.VectorField.Prod

/-!
# Transverse continuation fields exist

Let `f₀` and `f₁` be Morse functions on a compact boundaryless manifold `M`, with adapted
pseudo-gradients `X₀` and `X₁`. This file constructs a smooth continuation field from `X₀` to `X₁`
at any rate `C > 0` (`TauCeti.IsContinuationField`) which satisfies the transversality condition
for continuations (`TauCeti.IsTransverseContinuation`)
(`TauCeti.IsAdaptedPseudoGradient.exists_isTransverseContinuation`). The pair `(X₀, X₁)` itself
need not be a Morse–Smale pair, so the field cannot simply interpolate between `X₀` and `X₁`.

**Transversality is unchanged by the end flows.** The continuation along a field is transverse
when, for very negative `a` and very positive `b`, the pair `(X₀, Φ^* X₁)` is Morse–Smale, for the
transition diffeomorphism `Φ` of the slab from `a` to `b`
(`TauCeti.isTransverseContinuation_iff_eventually_isMorseSmalePair`). If
`Ψ = Φ_t^{X₁} ∘ Φ ∘ Φ_s^{X₀}` is `Φ` preceded and followed by time maps of the flows of `X₀` and
`X₁`, the pair `(X₀, Ψ^* X₁)` is Morse–Smale exactly when `(X₀, Φ^* X₁)` is
(`TauCeti.IsAdaptedPseudoGradient.isMorseSmalePair_mpullback_iff_of_apply_eq_flow`): the time map
`Φ_s^{X₀}` preserves the unstable manifolds of `X₀` and carries
`W^u_{X₀}(a) ∩ Ψ⁻¹ (W^s_{X₁}(b))` onto `W^u_{X₀}(a) ∩ Φ⁻¹ (W^s_{X₁}(b))` together with their
tangent spaces, while `Φ_t^{X₁}` preserves the stable manifolds of `X₁`.

**The field.** Ordered flows `ψ_τ` of finitely many smooth fields `G 0, …, G (k - 1)` give
Morse–Smale pairs `(X₀, ψ_τ^* X₁)` for some times `τ` (by
`exists_frequently_isMorseSmalePair_mpullback_orderedFlowDiffeomorph` in the namespace
`TauCeti.IsAdaptedPseudoGradient`).
The slab `0 < t < 1` is cut into `k + 2` disjoint windows, separated by gaps. Write `h_j` for the
smooth step rising from `0` to `1` across the window `j`, and `q` for the base trajectory
`TauCeti.intervalBaseOrbit C`, along which `q' = C q (1 - q²)`. The space component of the field
at `(x, t)` is

`(1 - h_0 t) • X₀ x + ∑ i, τ i • (C t (1 - t²) h_(k-i)' t) • G i x + h_(k+1) t • X₁ x`,

and its time component is `C t (1 - t²)`. Below the first window it is `X₀`, and above the last one
`X₁`. Along `q`, the coefficient of `G i` is the derivative of `τ i • h_(k-i) ∘ q`, which increases
by exactly `τ i` across the window `k - i`. So the time-dependent flow across that window is the
time-`τ i` map of the flow of `G i` (`TauCeti.timeDependentFlowOf_eq_of_eq_smul`), across all the
windows of the fields `G i` it is `ψ_τ` (`TauCeti.timeDependentFlowOf_eq_orderedFlowOf`), and the
transition diffeomorphism of the slab is `Φ_t^{X₁} ∘ ψ_τ ∘ Φ_s^{X₀}` for some times `s` and `t`.
By the invariance above, the continuation is transverse.

This is the existence half of the continuation maps of Morse homology: the transversality
hypotheses under which they are defined
(`TauCeti.IsTransverseContinuation.finite_morseContinuationSlice` and the chain-map theorem
`TauCeti.IsTransverseContinuation.morseBoundary_comp_morseContinuationMap`) can always be met.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.isMorseSmalePair_mpullback_iff_of_apply_eq_flow`: the
  Morse–Smale condition for `(X₀, Φ^* X₁)` is invariant under the end flows.
* `TauCeti.IsAdaptedPseudoGradient.exists_isTransverseContinuation`: between pseudo-gradients
  adapted to Morse functions on a compact manifold, there is a smooth transverse continuation
  field at every rate `C > 0`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.1 (continuation maps, defined by a generic time-dependent
  pseudo-gradient which agrees with the two ends outside a compact time interval).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 6 (invariance of Morse homology by continuation).
-/

public section

open Filter Function Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

/-! ### Invariance of the Morse–Smale condition under the end flows -/

section EndFlows

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]

namespace IsAdaptedPseudoGradient

/-- **The Morse–Smale condition is invariant under the end flows.** If `Ψ` is the diffeomorphism
`Φ` preceded by the time-`s` map of the flow of `X₀` and followed by the time-`t` map of the flow of
`X₁`, then `(X₀, Ψ^* X₁)` is a Morse–Smale pair exactly when `(X₀, Φ^* X₁)` is. -/
theorem isMorseSmalePair_mpullback_iff_of_apply_eq_flow (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hX₁ : IsAdaptedPseudoGradient f₁ X₁) {Φ Ψ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} {s t : ℝ}
    (h : ∀ x, Ψ x = hX₁.flow t (Φ (hX₀.flow s x))) :
    IsMorseSmalePair hX₀ (hX₁.mpullback Ψ) ↔ IsMorseSmalePair hX₀ (hX₁.mpullback Φ) := by
  rw [isMorseSmalePair_mpullback_iff hX₁, isMorseSmalePair_mpullback_iff hX₁]
  set σ := hX₀.flowDiffeomorph s
  have hσ (x : M) : σ x = hX₀.flow s x := hX₀.flowDiffeomorph_apply s x
  -- The time map `σ` preserves the unstable manifolds of `X₀`, and `Ψ⁻¹` is `σ⁻¹ ∘ Φ⁻¹` on the
  -- stable manifolds of `X₁`.
  have hU (a : M) : σ ⁻¹' hX₀.flow.unstableSet a = hX₀.flow.unstableSet a := by
    ext y
    rw [mem_preimage, hσ]
    exact Flow.apply_mem_unstableSet_iff _ _
  have hS (b : M) : Ψ ⁻¹' hX₁.flow.stableSet b = σ ⁻¹' (Φ ⁻¹' hX₁.flow.stableSet b) := by
    ext y
    rw [mem_preimage, h, Flow.apply_mem_stableSet_iff, mem_preimage, mem_preimage, hσ]
  -- The differential of `σ` carries the tangent spaces at `y` to those at `σ y`.
  have key (a b y : M) :
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y) ⊔
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (Ψ ⁻¹' hX₁.flow.stableSet b) y) = ⊤ ↔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) (σ y)) ⊔
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (Φ ⁻¹' hX₁.flow.stableSet b) (σ y)) = ⊤ := by
    have hmap := σ.map_span_mtangentConeAt_preimage (by simp) (hX₀.flow.unstableSet a) y
    rw [hU a] at hmap
    rw [hS, ← σ.map_span_mtangentConeAt_sup_eq_top_iff (by simp)]
    -- The two lemmas type the differential with the model space and with the tangent space.
    erw [hmap]
  have hmem (a b y : M) : y ∈ hX₀.flow.unstableSet a ∩ Ψ ⁻¹' hX₁.flow.stableSet b ↔
      σ y ∈ hX₀.flow.unstableSet a ∩ Φ ⁻¹' hX₁.flow.stableSet b := by
    rw [hS]
    conv_lhs => rw [← hU a]
    rfl
  refine ⟨fun hΨ a b z hz ↦ ?_, fun hΦ a b y hy ↦ (key a b y).2 (hΦ ((hmem a b y).1 hy))⟩
  have hz' : σ (σ.symm z) = z := σ.apply_symm_apply z
  rw [← hz'] at hz ⊢
  exact (key a b _).1 (hΨ ((hmem a b _).2 hz))

end IsAdaptedPseudoGradient

end EndFlows

/-! ### The windows of the slab -/

/-- The smooth step of the window `j` of the slab cut at the scale `L`: it is `0` for
`L t ≤ 2 j + 1` and `1` for `L t ≥ 2 j + 2`. -/
private noncomputable def windowStep (L : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition (L * t - (2 * j + 1))

/-- The rate of the window `j`: along the base trajectory, the derivative of the step `h_j` of the
window, `C t (1 - t²) h_j' t`. -/
private noncomputable def windowRate (C L : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  C * t * (1 - t ^ 2) * (L * deriv Real.smoothTransition (L * t - (2 * j + 1)))

private theorem windowStep_eq_zero {L t : ℝ} {j : ℕ} (h : L * t ≤ 2 * j + 1) :
    windowStep L j t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem windowStep_eq_one {L t : ℝ} {j : ℕ} (h : 2 * j + 2 ≤ L * t) :
    windowStep L j t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem windowRate_eq_zero {C L t : ℝ} {j : ℕ}
    (h : L * t ≤ 2 * j + 1 ∨ 2 * j + 2 ≤ L * t) : windowRate C L j t = 0 := by
  rw [windowRate, h.elim (fun h ↦ Real.smoothTransition.deriv_of_nonpos (by linarith))
    (fun h ↦ Real.smoothTransition.deriv_of_one_le (by linarith)), mul_zero, mul_zero]

private theorem contDiff_windowStep (L : ℝ) (j : ℕ) : ContDiff ℝ ∞ (windowStep L j) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

private theorem contDiff_windowRate (C L : ℝ) (j : ℕ) : ContDiff ℝ ∞ (windowRate C L j) := by
  have hd : ContDiff ℝ ∞ (deriv Real.smoothTransition) :=
    (contDiff_infty_iff_deriv.1 Real.smoothTransition.contDiff).2
  exact (by fun_prop : ContDiff ℝ ∞ fun t : ℝ ↦ C * t * (1 - t ^ 2)).mul
    (contDiff_const.mul (hd.comp (by fun_prop)))

/-- Along the base trajectory, the rate of a window is the derivative of its step. -/
private theorem hasDerivAt_windowStep_intervalBaseOrbit (C L : ℝ) (j : ℕ) (u : ℝ) :
    HasDerivAt (fun u ↦ windowStep L j (intervalBaseOrbit C u))
      (windowRate C L j (intervalBaseOrbit C u)) u := by
  have hlin := ((hasDerivAt_intervalBaseOrbit C u).const_mul L).sub_const (2 * j + 1 : ℝ)
  have hs := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    _).hasDerivAt.comp u hlin
  convert hs using 1
  · ext
    simp [windowStep]
  · simp only [windowRate]
    ring

/-- Every level `0 < c < L` of the scaled base trajectory `L q` is reached. -/
private theorem exists_mul_intervalBaseOrbit_eq {C : ℝ} (hC : 0 < C) {L c : ℝ} (hL : 0 < L)
    (hc0 : 0 < c) (hcL : c < L) : ∃ s, L * intervalBaseOrbit C s = c := by
  obtain ⟨s, hs⟩ := exists_intervalBaseOrbit_eq hC.ne' (t := c / L)
    ⟨div_pos hc0 hL, (div_lt_one hL).2 hcL⟩
  exact ⟨s, by rw [hs]; field_simp⟩

private theorem mul_intervalBaseOrbit_mem_Ioo {C : ℝ} (hC : 0 < C) {L a b w : ℝ} (hL : 0 < L)
    (hw : w ∈ Ioo a b) :
    L * intervalBaseOrbit C w ∈ Ioo (L * intervalBaseOrbit C a) (L * intervalBaseOrbit C b) :=
  ⟨mul_lt_mul_of_pos_left (strictMono_intervalBaseOrbit hC hw.1) hL,
    mul_lt_mul_of_pos_left (strictMono_intervalBaseOrbit hC hw.2) hL⟩

private theorem lt_of_mul_intervalBaseOrbit_lt {C : ℝ} (hC : 0 < C) {L s t : ℝ} (hL : 0 < L)
    (h : L * intervalBaseOrbit C s < L * intervalBaseOrbit C t) : s < t :=
  (strictMono_intervalBaseOrbit hC).lt_iff_lt.1 (lt_of_mul_lt_mul_left h hL.le)

/-! ### The windowed continuation field -/

/-- The **windowed continuation field** from `X₀` to `X₁` through the ordered flow of the fields
`G i` for the times `τ i`, at the rate `C`: its time component is `C t (1 - t²)`, and its space
component is `X₀` below the first window, rescaled by `τ i` times the rate of the window `k - i`
times `G i` across that window, and `X₁` above the last window `k + 1`. The slab is cut at the
scale `L = 2 k + 6`. -/
private noncomputable def windowField (X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x) {k : ℕ}
    (G : Fin k → (x : M) → TangentSpace 𝓘(ℝ, E) x) (τ : Fin k → ℝ) (C : ℝ) :
    (z : M × ℝ) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ)) z := fun z ↦
  (1 - windowStep (2 * k + 6) 0 z.2) •
      Manifold.prodVectorField X₀ (0 : (t : ℝ) → TangentSpace 𝓘(ℝ) t) z +
    ∑ i : Fin k, (τ i * windowRate C (2 * k + 6) (k - i) z.2) •
      Manifold.prodVectorField (G i) (0 : (t : ℝ) → TangentSpace 𝓘(ℝ) t) z +
    windowStep (2 * k + 6) (k + 1) z.2 •
      Manifold.prodVectorField X₁ (0 : (t : ℝ) → TangentSpace 𝓘(ℝ) t) z +
    Manifold.prodVectorField (0 : (x : M) → TangentSpace 𝓘(ℝ, E) x)
      (fun t ↦ (C * t * (1 - t ^ 2) : TangentSpace 𝓘(ℝ) t)) z

variable {k : ℕ} {G : Fin k → (x : M) → TangentSpace 𝓘(ℝ, E) x} {τ : Fin k → ℝ} {C : ℝ}

/-- The two components of the windowed field. -/
private theorem tangentSpaceProdEquiv_windowField (z : M × ℝ) :
    Manifold.tangentSpaceProdEquiv z (windowField X₀ X₁ G τ C z) =
      ((1 - windowStep (2 * k + 6) 0 z.2) • X₀ z.1 +
        ∑ i : Fin k, (τ i * windowRate C (2 * k + 6) (k - i) z.2) • G i z.1 +
        windowStep (2 * k + 6) (k + 1) z.2 • X₁ z.1, C * z.2 * (1 - z.2 ^ 2)) := by
  simp only [windowField, map_add, map_smul, map_sum,
    Manifold.tangentSpaceProdEquiv_prodVectorField]
  refine Prod.ext ?_ ?_
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum]

private theorem windowField_fst (z : M × ℝ) :
    (windowField X₀ X₁ G τ C z : E × ℝ).1 =
      (1 - windowStep (2 * k + 6) 0 z.2) • X₀ z.1 +
        ∑ i : Fin k, (τ i * windowRate C (2 * k + 6) (k - i) z.2) • G i z.1 +
        windowStep (2 * k + 6) (k + 1) z.2 • X₁ z.1 := by
  have h := tangentSpaceProdEquiv_windowField (X₀ := X₀) (X₁ := X₁) (G := G) (τ := τ) (C := C) z
  rw [Manifold.tangentSpaceProdEquiv_apply] at h
  exact congrArg Prod.fst h

private theorem windowField_snd (z : M × ℝ) :
    (windowField X₀ X₁ G τ C z : E × ℝ).2 = C * z.2 * (1 - z.2 ^ 2) := by
  have h := tangentSpaceProdEquiv_windowField (X₀ := X₀) (X₁ := X₁) (G := G) (τ := τ) (C := C) z
  rw [Manifold.tangentSpaceProdEquiv_apply] at h
  exact congrArg Prod.snd h

/-- The window `k - i` of the field `G i` lies between the windows `0` and `k + 1`. -/
private theorem one_le_sub_cast (i : Fin k) :
    (1 : ℝ) ≤ ((k - i : ℕ) : ℝ) ∧ ((k - i : ℕ) : ℝ) ≤ k := by
  have hi := i.is_lt
  constructor
  · exact_mod_cast (by omega : 1 ≤ k - (i : ℕ))
  · exact_mod_cast Nat.sub_le k i

/-- Below the window `1` the space component is the rescaled `X₀`. -/
private theorem windowField_fst_of_lt (z : M × ℝ) (hz : (2 * k + 6) * z.2 < 3) :
    (windowField X₀ X₁ G τ C z : E × ℝ).1 = (1 - windowStep (2 * k + 6) 0 z.2) • X₀ z.1 := by
  rw [windowField_fst, windowStep_eq_zero (j := k + 1)
    (by push_cast; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]), zero_smul, add_zero,
    Finset.sum_eq_zero fun i _ ↦ by
      rw [windowRate_eq_zero (.inl (by linarith [(one_le_sub_cast i).1])), mul_zero, zero_smul],
    add_zero]

/-- Above the window `k` the space component is the rescaled `X₁`. -/
private theorem windowField_fst_of_gt (z : M × ℝ) (hz : 2 * k + 2 < (2 * k + 6) * z.2) :
    (windowField X₀ X₁ G τ C z : E × ℝ).1 = windowStep (2 * k + 6) (k + 1) z.2 • X₁ z.1 := by
  rw [windowField_fst, windowStep_eq_one (j := 0)
    (by push_cast; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]), sub_self, zero_smul, zero_add,
    Finset.sum_eq_zero fun i _ ↦ by
      rw [windowRate_eq_zero (.inr (by linarith [(one_le_sub_cast i).2])), mul_zero, zero_smul],
    zero_add]

/-- Around the window `k - i` the space component is the rescaled `G i`. -/
private theorem windowField_fst_of_mem (i : Fin k) (z : M × ℝ)
    (hz : (2 * k + 6) * z.2 ∈ Ioo (2 * (k - i : ℕ) : ℝ) (2 * (k - i : ℕ) + 3)) :
    (windowField X₀ X₁ G τ C z : E × ℝ).1 =
      (τ i * windowRate C (2 * k + 6) (k - i) z.2) • G i z.1 := by
  obtain ⟨hz₁, hz₂⟩ := hz
  obtain ⟨hj₁, hj₂⟩ := one_le_sub_cast i
  rw [windowField_fst, windowStep_eq_one (j := 0) (by push_cast; linarith), sub_self, zero_smul,
    zero_add, windowStep_eq_zero (j := k + 1) (by push_cast; linarith), zero_smul, add_zero,
    Finset.sum_eq_single i (fun i' _ hi' ↦ by
      rw [windowRate_eq_zero, mul_zero, zero_smul]
      have hi := i.is_lt
      have hi'k := i'.is_lt
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hi') with h | h
      · -- The window of `G i'` comes after that of `G i`.
        have : ((k - i : ℕ) : ℝ) + 1 ≤ ((k - i' : ℕ) : ℝ) := by exact_mod_cast (by omega)
        left
        linarith
      · -- The window of `G i'` comes before that of `G i`.
        have : ((k - i' : ℕ) : ℝ) + 1 ≤ ((k - i : ℕ) : ℝ) := by exact_mod_cast (by omega)
        right
        linarith) (by simp)]

/-- **The windowed field is smooth** when `X₀`, `X₁` and the `G i` are. -/
private theorem contMDiff_windowField [IsManifold 𝓘(ℝ, E) ∞ M]
    (hX₀ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ fun x ↦ (⟨x, X₀ x⟩ : TangentBundle 𝓘(ℝ, E) M))
    (hX₁ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ fun x ↦ (⟨x, X₁ x⟩ : TangentBundle 𝓘(ℝ, E) M))
    (hG : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      fun x ↦ (⟨x, G i x⟩ : TangentBundle 𝓘(ℝ, E) M)) :
    ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ)).tangent ∞ fun z ↦
      (⟨z, windowField X₀ X₁ G τ C z⟩ : TangentBundle (𝓘(ℝ, E).prod 𝓘(ℝ)) (M × ℝ)) := by
  have h0 : ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent ∞
      fun t : ℝ ↦ (⟨t, (0 : TangentSpace 𝓘(ℝ) t)⟩ : TangentBundle 𝓘(ℝ) ℝ) :=
    contMDiff_tangentBundle_mk_modelSpace contMDiff_id (contMDiff_const (c := (0 : ℝ)))
  have hv : ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent ∞ fun t : ℝ ↦
      (⟨t, (C * t * (1 - t ^ 2) : TangentSpace 𝓘(ℝ) t)⟩ : TangentBundle 𝓘(ℝ) ℝ) :=
    contMDiff_tangentBundle_mk_modelSpace contMDiff_id
      (by fun_prop : ContDiff ℝ ∞ fun t : ℝ ↦ C * t * (1 - t ^ 2)).contMDiff
  have hz : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      fun x ↦ (⟨x, (0 : TangentSpace 𝓘(ℝ, E) x)⟩ : TangentBundle 𝓘(ℝ, E) M) :=
    Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, E))
  have hf {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
      ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ fun z : M × ℝ ↦ g z.2 :=
    hg.contMDiff.comp contMDiff_snd
  exact ((((hf (contDiff_const.sub (contDiff_windowStep _ _))).smul_section
    (Manifold.contMDiff_prodVectorField hX₀ h0)).add_section
      (ContMDiff.sum_section fun i _ ↦
        (hf (contDiff_const.mul (contDiff_windowRate _ _ _))).smul_section
          (Manifold.contMDiff_prodVectorField (hG i) h0))).add_section
      ((hf (contDiff_windowStep _ _)).smul_section
        (Manifold.contMDiff_prodVectorField hX₁ h0))).add_section
    (Manifold.contMDiff_prodVectorField hz hv)

/-- **The windowed field is a continuation field** from `X₀` to `X₁`. -/
private theorem isContinuationField_windowField :
    IsContinuationField X₀ X₁ C (windowField X₀ X₁ G τ C) where
  snd_eq z _ := windowField_snd z
  eventually_fst_eq_left := by
    have hL : (0 : ℝ) < 2 * k + 6 := by positivity
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (div_pos one_pos hL))] with t ht x
    have hLt : (2 * k + 6) * t < 1 := by
      rw [mem_Iio, lt_div_iff₀ hL] at ht
      linarith
    rw [windowField_fst_of_lt (x, t) (by linarith), windowStep_eq_zero (by push_cast; linarith),
      sub_zero, one_smul]
  eventually_fst_eq_right := by
    have hL : (0 : ℝ) < 2 * k + 6 := by positivity
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds
      ((div_lt_one hL).2 (by linarith : (2 * k + 4 : ℝ) < 2 * k + 6)))] with t ht x
    have hLt : 2 * k + 4 < (2 * k + 6) * t := by
      rw [mem_Ioi, div_lt_iff₀ hL] at ht
      linarith
    rw [windowField_fst_of_gt (x, t) (by linarith), windowStep_eq_one (by push_cast; linarith),
      one_smul]

/-! ### The transition diffeomorphism of the windowed field -/

section Transition

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]

/-- The window of `G i` lies between the gaps `k - i - 1` and `k - i`, which are the gaps
`Fin.rev i.succ` and `Fin.rev i.castSucc` of `Fin (k + 1)`. -/
private theorem cast_rev_succ_add_one_and_cast_rev_castSucc (i : Fin k) :
    ((Fin.rev i.succ : Fin (k + 1)) : ℝ) + 1 = ((k - i : ℕ) : ℝ) ∧
      ((Fin.rev i.castSucc : Fin (k + 1)) : ℝ) = ((k - i : ℕ) : ℝ) := by
  have := i.is_lt
  rw [Fin.val_rev, Fin.val_succ, Fin.val_rev, Fin.val_castSucc]
  constructor <;> norm_cast <;> omega

omit [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M] in
/-- The space component of the windowed field along the base trajectory is `C¹`. -/
private theorem contMDiff_continuationSpaceField_windowField
    (hVs : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ)).tangent ∞ fun z ↦
      (⟨z, windowField X₀ X₁ G τ C z⟩ : TangentBundle (𝓘(ℝ, E).prod 𝓘(ℝ)) (M × ℝ))) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent 1 fun p : ℝ × M ↦
      (⟨p.2, continuationSpaceField C (windowField X₀ X₁ G τ C) p.1 p.2⟩ :
        TangentBundle 𝓘(ℝ, E) M) :=
  (contMDiff_continuationSpaceField hVs).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)

/-- **Across the window of `X₀`**, below the level `3` of the slab cut at the scale
`L = 2 k + 6`, the time-dependent flow of the windowed field is a time map of the flow of `X₀`. -/
private theorem exists_timeDependentFlowOf_windowField_eq_flow_left
    (hVs : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ)).tangent ∞ fun z ↦
      (⟨z, windowField X₀ X₁ G τ C z⟩ : TangentBundle (𝓘(ℝ, E).prod 𝓘(ℝ)) (M × ℝ)))
    (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hC : 0 < C) {a s b₀ : ℝ}
    (hb₀ : (2 * k + 6) * intervalBaseOrbit C b₀ ≤ 3) (has : a ≤ s) (hs : s < b₀) :
    ∃ T : ℝ, ∀ x, timeDependentFlowOf (continuationSpaceField C (windowField X₀ X₁ G τ C)) a s x =
      hX₀.flow T x := by
  have hL : (0 : ℝ) < 2 * k + 6 := by positivity
  have hcont : Continuous fun w ↦ 1 - windowStep (2 * k + 6) 0 (intervalBaseOrbit C w) :=
    continuous_const.sub
      ((contDiff_windowStep _ 0).continuous.comp (continuous_intervalBaseOrbit C))
  -- Below the level `3` the field is the rescaling `(1 - h_0) • X₀`.
  exact ⟨_, timeDependentFlowOf_eq_of_eq_smul (contMDiff_continuationSpaceField_windowField hVs)
    (φ := fun t x ↦ hX₀.flow t x) hX₀.isMIntegralCurve_flow (fun x ↦ Flow.map_zero_apply _ x)
    (A := fun u ↦ ∫ w in (0 : ℝ)..u, 1 - windowStep (2 * k + 6) 0 (intervalBaseOrbit C w))
    (a := a - 1) (b := b₀) (fun u _ ↦ (hcont.integral_hasStrictDerivAt 0 u).hasDerivAt)
    (fun u hu ↦ funext fun x ↦ by
      rw [continuationSpaceField_apply, Pi.smul_apply, windowField_fst_of_lt _
        (by have := (mul_intervalBaseOrbit_mem_Ioo hC hL hu).2; linarith)])
    ⟨by linarith, has.trans_lt hs⟩ ⟨by linarith, hs⟩⟩

/-- **Across the window of `X₁`**, above the level `2 k + 2` of the slab cut at the scale
`L = 2 k + 6`, the time-dependent flow of the windowed field is a time map of the flow of `X₁`. -/
private theorem exists_timeDependentFlowOf_windowField_eq_flow_right
    (hVs : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ)).tangent ∞ fun z ↦
      (⟨z, windowField X₀ X₁ G τ C z⟩ : TangentBundle (𝓘(ℝ, E).prod 𝓘(ℝ)) (M × ℝ)))
    (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (hC : 0 < C) {a₁ s b : ℝ}
    (ha₁ : 2 * k + 2 ≤ (2 * k + 6) * intervalBaseOrbit C a₁) (hs : a₁ < s) (hsb : s ≤ b) :
    ∃ T : ℝ, ∀ x, timeDependentFlowOf (continuationSpaceField C (windowField X₀ X₁ G τ C)) s b x =
      hX₁.flow T x := by
  have hL : (0 : ℝ) < 2 * k + 6 := by positivity
  have hcont : Continuous fun w ↦ windowStep (2 * k + 6) (k + 1) (intervalBaseOrbit C w) :=
    (contDiff_windowStep _ _).continuous.comp (continuous_intervalBaseOrbit C)
  -- Above the level `2 k + 2` the field is the rescaling `h_(k+1) • X₁`.
  exact ⟨_, timeDependentFlowOf_eq_of_eq_smul (contMDiff_continuationSpaceField_windowField hVs)
    (φ := fun t x ↦ hX₁.flow t x) hX₁.isMIntegralCurve_flow (fun x ↦ Flow.map_zero_apply _ x)
    (A := fun u ↦ ∫ w in (0 : ℝ)..u, windowStep (2 * k + 6) (k + 1) (intervalBaseOrbit C w))
    (a := a₁) (b := b + 1) (fun u _ ↦ (hcont.integral_hasStrictDerivAt 0 u).hasDerivAt)
    (fun u hu ↦ funext fun x ↦ by
      rw [continuationSpaceField_apply, Pi.smul_apply, windowField_fst_of_gt _
        (by have := (mul_intervalBaseOrbit_mem_Ioo hC hL hu).1; linarith)])
    ⟨hs, hsb.trans_lt (by linarith)⟩ ⟨hs.trans_le hsb, by linarith⟩⟩

/-- **Across the windows of the fields `G i`**, from the gap `0` to the gap `k`, the
time-dependent flow of the windowed field is the ordered flow of the `G i` for the times `τ i`.
Here `σ g` is a time at which the slab, cut at the scale `L = 2 k + 6`, is at the level
`2 g + 5 / 2` in the middle of the gap `g`. -/
private theorem timeDependentFlowOf_windowField_eq_orderedFlowOf
    (hVs : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ)).tangent ∞ fun z ↦
      (⟨z, windowField X₀ X₁ G τ C z⟩ : TangentBundle (𝓘(ℝ, E).prod 𝓘(ℝ)) (M × ℝ)))
    (hG : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      fun x ↦ (⟨x, G i x⟩ : TangentBundle 𝓘(ℝ, E) M))
    (hGc : ∀ i, IsCompleteVectorField (G i)) (hC : 0 < C) {σ : Fin (k + 1) → ℝ}
    (hσ : ∀ g, (2 * k + 6) * intervalBaseOrbit C (σ g) = 2 * g + 5 / 2) :
    timeDependentFlowOf (continuationSpaceField C (windowField X₀ X₁ G τ C)) (σ 0)
      (σ (Fin.last k)) = orderedFlowOf G τ := by
  have hL : (0 : ℝ) < 2 * k + 6 := by positivity
  have hY := contMDiff_continuationSpaceField_windowField hVs
  -- The ends of the window of `G i`, at the levels `2 (k - i) + 1 / 4` and `2 (k - i) + 11 / 4`.
  choose aw haw using fun i : Fin k ↦ exists_mul_intervalBaseOrbit_eq hC hL
    (c := 2 * (k - i : ℕ) + 1 / 4) (by positivity) (by linarith [(one_le_sub_cast i).2])
  choose bw hbw using fun i : Fin k ↦ exists_mul_intervalBaseOrbit_eq hC hL
    (c := 2 * (k - i : ℕ) + 11 / 4) (by positivity) (by linarith [(one_le_sub_cast i).2])
  have hmid := timeDependentFlowOf_eq_orderedFlowOf hY
    (isCompleteVectorField_timeDependentSuspensionField_of_compactSpace hY)
    (fun i ↦ (hG i).of_le (by simp)) hGc (u := fun j ↦ σ (Fin.rev j))
    (A := fun i w ↦ τ i * windowStep (2 * k + 6) (k - i) (intervalBaseOrbit C w))
    (ρ := fun i w ↦ τ i * windowRate C (2 * k + 6) (k - i) (intervalBaseOrbit C w)) fun i ↦ by
      obtain ⟨h₁, h₀⟩ := cast_rev_succ_add_one_and_cast_rev_castSucc i
      refine ⟨aw i, bw i, ⟨lt_of_mul_intervalBaseOrbit_lt hC hL ?_,
        lt_of_mul_intervalBaseOrbit_lt hC hL ?_⟩, ⟨lt_of_mul_intervalBaseOrbit_lt hC hL ?_,
        lt_of_mul_intervalBaseOrbit_lt hC hL ?_⟩, fun w hw ↦
          ⟨(hasDerivAt_windowStep_intervalBaseOrbit C _ _ w).const_mul _, funext fun x ↦ ?_⟩⟩
      · rw [haw, hσ]
        linarith
      · rw [hσ, hbw]
        linarith
      · rw [haw, hσ]
        linarith
      · rw [hσ, hbw]
        linarith
      -- Around the window of `G i` the field is the rescaling `(τ i * h_(k-i)') • G i`.
      have hw' := mul_intervalBaseOrbit_mem_Ioo hC hL hw
      rw [haw, hbw] at hw'
      rw [continuationSpaceField_apply, Pi.smul_apply,
        windowField_fst_of_mem i _ ⟨by linarith [hw'.1], by linarith [hw'.2]⟩]
  -- Each step rises from `0` to `1` across its window, so the ordered flow runs for the times `τ`.
  simp only [Fin.rev_last, Fin.rev_zero] at hmid
  rw [hmid]
  congr 1
  funext i
  obtain ⟨h₁, h₀⟩ := cast_rev_succ_add_one_and_cast_rev_castSucc i
  rw [windowStep_eq_one (by rw [hσ, h₀]; linarith), windowStep_eq_zero (by rw [hσ]; linarith),
    mul_one, mul_zero, sub_zero]

/-- **The transition diffeomorphism of the windowed field** from a time `a` before the first gap
to a time `b` after the last one is the ordered flow of the fields `G i` for the times `τ i`,
preceded by a time map of the flow of `X₀` and followed by a time map of the flow of `X₁`. -/
private theorem exists_continuationTransition_windowField_eq
    (hVs : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ)).tangent ∞ fun z ↦
      (⟨z, windowField X₀ X₁ G τ C z⟩ : TangentBundle (𝓘(ℝ, E).prod 𝓘(ℝ)) (M × ℝ)))
    (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
    (hG : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      fun x ↦ (⟨x, G i x⟩ : TangentBundle 𝓘(ℝ, E) M))
    (hGc : ∀ i, IsCompleteVectorField (G i)) (hC : 0 < C) :
    ∃ σ₀ σ₁ : ℝ, ∀ a ≤ σ₀, ∀ b, σ₁ ≤ b → ∃ T₀ T₁ : ℝ, ∀ x,
      continuationTransition C hVs a b x =
        hX₁.flow T₁ (orderedFlowDiffeomorph le_top hG hGc τ (hX₀.flow T₀ x)) := by
  have hL : (0 : ℝ) < 2 * k + 6 := by positivity
  have hY := contMDiff_continuationSpaceField_windowField hVs
  have hYc := isCompleteVectorField_timeDependentSuspensionField_of_compactSpace hY
  -- The times `σ g` in the middle of the gaps `g ≤ k`, and the far end `b₀` of the window of `X₀`
  -- and the near end `a₁` of the window of `X₁`.
  choose σ hσ using fun g : Fin (k + 1) ↦ exists_mul_intervalBaseOrbit_eq hC hL
    (c := 2 * g + 5 / 2) (by positivity) (by
      have : (g : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 g.is_lt
      linarith)
  obtain ⟨b₀, hb₀⟩ := exists_mul_intervalBaseOrbit_eq hC hL (c := 11 / 4) (by norm_num)
    (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
  obtain ⟨a₁, ha₁⟩ := exists_mul_intervalBaseOrbit_eq hC hL (c := 2 * k + 9 / 4) (by positivity)
    (by linarith)
  have hσ₀ : σ 0 < b₀ := lt_of_mul_intervalBaseOrbit_lt hC hL (by rw [hσ, hb₀]; norm_num)
  have hσ₁ : a₁ < σ (Fin.last k) :=
    lt_of_mul_intervalBaseOrbit_lt hC hL (by rw [hσ, ha₁]; simp; linarith)
  refine ⟨σ 0, σ (Fin.last k), fun a ha b hb ↦ ?_⟩
  obtain ⟨T₀, hT₀⟩ := exists_timeDependentFlowOf_windowField_eq_flow_left hVs hX₀ hC
    (by rw [hb₀]; norm_num) ha hσ₀
  obtain ⟨T₁, hT₁⟩ := exists_timeDependentFlowOf_windowField_eq_flow_right hVs hX₁ hC
    (by rw [ha₁]; linarith) hσ₁ hb
  refine ⟨T₀, T₁, fun x ↦ ?_⟩
  rw [coe_continuationTransition, ← timeDependentFlowOf_trans hYc hY a (σ (Fin.last k)),
    ← timeDependentFlowOf_trans hYc hY a (σ 0), hT₀,
    timeDependentFlowOf_windowField_eq_orderedFlowOf hVs hG hGc hC hσ, hT₁,
    orderedFlowDiffeomorph_apply]

end Transition

/-! ### Existence of transverse continuations -/

namespace IsAdaptedPseudoGradient

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]

/-- **Transverse continuation fields exist.** Let `X₀` and `X₁` be pseudo-gradients adapted to
Morse functions `f₀` and `f₁` on a compact boundaryless manifold. For every rate `C > 0` there is a
smooth continuation field from `X₀` to `X₁` at rate `C` whose continuation is transverse: for very
negative `a` and very positive `b`, the pair `(X₀, Φ^* X₁)` is Morse–Smale for the transition
diffeomorphism `Φ` of the slab from `a` to `b`. -/
theorem exists_isTransverseContinuation (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    {C : ℝ} (hC : 0 < C) :
    ∃ V : (z : M × ℝ) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ)) z,
      ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ)).tangent ∞
        (fun z ↦ (⟨z, V z⟩ : TangentBundle (𝓘(ℝ, E).prod 𝓘(ℝ)) (M × ℝ))) ∧
      IsContinuationField X₀ X₁ C V ∧ IsTransverseContinuation C V hX₀ hX₁ := by
  obtain ⟨k, G, hG, hGc, hfreq⟩ :=
    hX₀.exists_frequently_isMorseSmalePair_mpullback_orderedFlowDiffeomorph hX₁ hf₀ hf₁
  obtain ⟨τ, hτ⟩ := hfreq.exists
  have hVs := contMDiff_windowField (C := C) (τ := τ) hX₀.contMDiff hX₁.contMDiff hG
  refine ⟨windowField X₀ X₁ G τ C, hVs, isContinuationField_windowField, ?_⟩
  rw [isTransverseContinuation_iff_eventually_isMorseSmalePair hVs]
  obtain ⟨σ₀, σ₁, h⟩ := exists_continuationTransition_windowField_eq hVs hX₀ hX₁ hG hGc hC
  filter_upwards [eventually_le_atBot σ₀] with a ha
  filter_upwards [eventually_ge_atTop σ₁] with b hb
  obtain ⟨T₀, T₁, hT⟩ := h a ha b hb
  exact (isMorseSmalePair_mpullback_iff_of_apply_eq_flow hX₀ hX₁ hT).2 hτ

end IsAdaptedPseudoGradient

end TauCeti
