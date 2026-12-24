/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Rigid
public import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Set.Card.Arithmetic
import TauCeti.Algebra.BigOperators.Finprod

/-!
# Continuation trajectories into a maximum count its fibre

Let `f₀` and `f₁` be Morse functions on compact boundaryless manifolds `M` and `M'` of the same
dimension `n`, with Morse–Smale pseudo-gradients `X₀` and `X₁` adapted to them, and let `φ : M → M'`
be a map of class `C¹` which is Morse–Smale for `(X₀, X₁)`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`). Let `r` be a critical point of `f₁` of index
`n`, a local maximum, whose stable manifold is the point `r`.

When `p` is the only critical point of `f₀` of index `n`, the continuation space `N(p, r)` along `φ`
is a copy of the fibre `φ⁻¹ {r}` (in the namespace
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`,
`natCard_morseContinuationSpace_eq_natCard_preimage_singleton`). This file drops the uniqueness of
the maximum of `f₀`. For every critical point `p` of `f₀`, no configuration from `p` to `r` breaks,
so `N(p, r)` is a copy of `W^u_{X₀}(p) ∩ φ⁻¹ {r}`
(`exists_homeomorph_morseContinuationSpace_unstableSet_inter_preimage_singleton`, in the same
namespace) and has as many points
(`natCard_morseContinuationSpace_eq_ncard_unstableSet_inter_preimage_singleton`). Every point of
`M` lies in the unstable manifold of exactly one critical point, so these sets partition the fibre,
and

`∑ₚ #N(p, r) = #φ⁻¹ {r}`

(`sum_natCard_morseContinuationSpace_eq_natCard_preimage_singleton`). Only the critical points of
index `n` contribute: the others have no configuration into `r`. Since `r` is a regular value of
`φ` (`isRegularValue_of_manifoldMorseIndex_eq_finrank`), the right side is, modulo `2`, the degree
of `φ`. This is the count of rigid continuation
trajectories between the maxima behind the identity `φ_* φ_! = deg₂(φ) · Id` of Barraud, Damian,
Humilière and Oancea.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`:

* `natCard_morseContinuationSpace_eq_ncard_unstableSet_inter_preimage_singleton`: the continuation
  space from any critical point `p` into a critical point `r` of top index has as many points as
  `W^u_{X₀}(p) ∩ φ⁻¹ {r}`.
* `sum_finsum_morseContinuationSpace_eq_finsum_mem_preimage_singleton`: the sum of a function on
  `M` over the ends of all configurations into `r` is its sum over the fibre `φ⁻¹ {r}`.
* `sum_natCard_morseContinuationSpace_eq_natCard_preimage_singleton`: summed over the critical
  points of `f₀`, the continuation spaces into `r` count the fibre `φ⁻¹ {r}`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Proposition 10.6.1.
* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §4 (the degree mod 2).
-/

public section

open Function Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

namespace IsMorseSmaleMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type*}
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hf₁ : IsMorse 𝓘(ℝ, E') f₁} {φ : C(M, M')} {c₀ c₁ : ι → ℝ}
  {r : criticalPoints 𝓘(ℝ, E') f₁}
  (h : IsMorseSmaleMap hX₀ hX₁ φ) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 φ)
  (hdim : Module.finrank ℝ E = Module.finrank ℝ E')
  (hind : manifoldMorseIndex 𝓘(ℝ, E') f₁ r = Module.finrank ℝ E')

include h h₀ h₁ hf₀ hdim hind

/-- **The continuation space into a critical point of top index.** Let `φ` be Morse–Smale for
`(X₀, X₁)` between manifolds of the same dimension `n`, and let `r` be a critical point of `f₁` of
index `n`. For every critical point `p` of `f₀`, the continuation space `N(p, r)` along `φ`, on any
levels, has as many points as `W^u_{X₀}(p) ∩ φ⁻¹ {r}`: no configuration into `r` breaks, and the
stable manifold of `r` is the point `r`. -/
theorem natCard_morseContinuationSpace_eq_ncard_unstableSet_inter_preimage_singleton
    (p : criticalPoints 𝓘(ℝ, E) f₀) :
    Nat.card (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r) =
      (hX₀.flow.unstableSet p ∩ φ ⁻¹' {(r : M')}).ncard := by
  obtain ⟨Φ, -⟩ := h.exists_homeomorph_morseContinuationSpace_unstableSet_inter_preimage_singleton
    h₀ h₁ hf₀ hdim hind (c₀ := c₀) (c₁ := c₁) (p := p)
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr Φ.toEquiv

include hφ in
/-- **Summing over the continuation trajectories into a maximum sums over its fibre.** Let `φ` be a
Morse–Smale map of class `C¹` for `(X₀, X₁)` between manifolds of the same dimension `n`, let `r` be
a critical point of `f₁` of index `n`, and let `g` be a function on `M` with values in an additive
commutative monoid. Summed over all critical points `p` of `f₀` and all configurations of the
continuation spaces `N(p, r)` along `φ`, the values of `g` at the ends of the configurations in `M`
add up to the sum of `g` over the fibre `φ⁻¹ {r}`: the sets `W^u_{X₀}(p) ∩ φ⁻¹ {r}` partition the
fibre, since every point lies in the unstable manifold of exactly one critical point. -/
theorem sum_finsum_morseContinuationSpace_eq_finsum_mem_preimage_singleton
    [Fintype (criticalPoints 𝓘(ℝ, E) f₀)] {A : Type*} [AddCommMonoid A] (g : M → A) :
    ∑ p : criticalPoints 𝓘(ℝ, E) f₀,
        ∑ᶠ v : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r, g (v.val.1.val.1 : M) =
      ∑ᶠ x ∈ φ ⁻¹' {(r : M')}, g x := by
  have hs := hX₁.stableSet_eq_singleton_of_manifoldMorseIndex_eq_finrank
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 r.property) hind
  -- Each piece of the fibre is finite, a set of rigid continuation trajectories.
  have hfin (p : criticalPoints 𝓘(ℝ, E) f₀) :
      (hX₀.flow.unstableSet p ∩ φ ⁻¹' {(r : M')}).Finite := by
    rw [← hs]
    exact h.finite_unstableSet_inter_preimage_stableSet h₀ h₁ hf₀ hf₁ hφ
      (manifoldMorseIndex_le_finrank.trans (hdim.trans hind.symm).le)
  -- The unstable manifolds of the critical points of `f₀` partition `M`, hence the fibre.
  have hdisj : Pairwise (Disjoint on fun p : criticalPoints 𝓘(ℝ, E) f₀ ↦
      hX₀.flow.unstableSet p ∩ φ ⁻¹' {(r : M')}) := fun p q hpq ↦
    (Flow.disjoint_unstableSet (Subtype.coe_injective.ne hpq)).mono inter_subset_left
      inter_subset_left
  have hU : (⋃ p : criticalPoints 𝓘(ℝ, E) f₀, hX₀.flow.unstableSet p ∩ φ ⁻¹' {(r : M')}) =
      φ ⁻¹' {(r : M')} := by
    refine subset_antisymm (iUnion_subset fun _ ↦ inter_subset_right) fun y hy ↦ ?_
    obtain ⟨a, ha, hya⟩ := hX₀.exists_mem_unstableSet y
    exact mem_iUnion.2 ⟨⟨a, mem_criticalPoints_iff_mfderiv_eq_zero.2 ha⟩, hya, hy⟩
  rw [← hU, finsum_mem_iUnion hdisj hfin, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  -- The configurations from `p` are the points of the piece of `p`, through their ends.
  obtain ⟨Φ, hΦ⟩ := h.exists_homeomorph_morseContinuationSpace_unstableSet_inter_preimage_singleton
    h₀ h₁ hf₀ hdim hind (c₀ := c₀) (c₁ := c₁) (p := p)
  rw [← finsum_set_coe_eq_finsum_mem, ← finsum_comp_equiv Φ.toEquiv]
  exact finsum_congr fun v ↦ congrArg g (hΦ v).symm

include hφ in
/-- **The continuation trajectories into a maximum count its fibre.** Let `φ` be a Morse–Smale map
of class `C¹` for `(X₀, X₁)` between manifolds of the same dimension `n`, and let `r` be a critical
point of `f₁` of index `n`. Summed over all critical points `p` of `f₀`, the numbers of points of
the continuation spaces `N(p, r)` along `φ` add up to the number of points of the fibre
`φ⁻¹ {r}`. -/
theorem sum_natCard_morseContinuationSpace_eq_natCard_preimage_singleton
    [Fintype (criticalPoints 𝓘(ℝ, E) f₀)] :
    ∑ p : criticalPoints 𝓘(ℝ, E) f₀,
        Nat.card (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r) =
      Nat.card ↥(φ ⁻¹' {(r : M')}) := by
  have key := h.sum_finsum_morseContinuationSpace_eq_finsum_mem_preimage_singleton h₀ h₁ hf₀ hφ hdim
    hind (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) fun _ ↦ 1
  rw [finsum_one] at key
  rw [Nat.card_coe_set_eq, ← key]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [finsum_const, smul_eq_mul, mul_one]

end IsMorseSmaleMap

end IsAdaptedPseudoGradient

end TauCeti
