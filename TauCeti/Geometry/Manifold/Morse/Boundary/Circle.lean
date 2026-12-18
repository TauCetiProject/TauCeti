/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.FundamentalChain
public import TauCeti.Geometry.Manifold.Morse.Boundary.OneDimensional
public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedChainComplex
public import TauCeti.Geometry.Manifold.Morse.Circle
public import TauCeti.Geometry.Manifold.Morse.Stable.Pair
public import TauCeti.Geometry.Manifold.Orientation.AddCircle
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Algebra.Homology.ModuleCat.HomologyOfDEqZero
import TauCeti.Algebra.AddCircle
import TauCeti.Geometry.Manifold.Morse.Boundary.AddCircle
import TauCeti.Topology.Order.IntermediateValue

/-!
# The Morse complex of `δ cos (2 (θ - r))` on the circle

On the circle `ℝ ⧸ 2πℤ`, the function `f_r(θ) = δ cos (2 (θ - r))` with `δ > 0`
(`TauCeti.circleCosTwo δ r`) has the two maxima `p_j = r + j π` (`TauCeti.circleCosTwoMax r j`),
of index `1`, and the two minima `q_j = r + π / 2 + j π` (`TauCeti.circleCosTwoMin r j`), of index
`0`. This file computes its Morse boundary for every adapted pseudo-gradient `X`, which is
automatically Morse–Smale in dimension one, and its integral Morse homology.

Since `f` has a second maximum, the two trajectories leaving a maximum end at two different
minima, which are therefore `q_0` and `q_1`
(`TauCeti.IsAdaptedPseudoGradient.exists_ne_signedMorseBoundaryCoeff_of_finrank_eq_one`). So:

* the mod-two Morse boundary of each maximum is `q_0 + q_1`, the sum of all the minima
  (`IsMorseSmale.morseBoundary_single_apply_circleCosTwo`), and the mod-two differential is the
  matrix with all entries `1`;
* with integer coefficients and any orientations of the unstable manifolds, the coefficients of
  `p_j` at `q_0` and `q_1`, weighted by the augmentation signs, are `ε_j` and `-ε_j` for a sign
  `ε_j = ±1` (`exists_augmentationSign_mul_signedMorseBoundaryCoeff_circleCosTwo_eq` in the
  namespace `TauCeti.IsAdaptedPseudoGradient`).

These signs are determined by the orientations. For every adapted pseudo-gradient, the stable
manifold of the minimum `q_j` is the open arc `(r + j π, r + j π + π)` between its two neighbouring
maxima (`mem_stableSet_circleCosTwoMin_iff`), and the unstable manifold of the maximum `p_j` is the
open arc `(r + j π - π / 2, r + j π + π / 2)` between its two neighbouring minima
(`mem_unstableSet_circleCosTwoMax_iff`): an orbit cannot cross a maximum forward in time, nor a
minimum backward, since `f` is monotone along it and takes its extreme values only there
(`coe_mem_stableSet_circleCosTwo_of_mem_Ioo`, `coe_mem_unstableSet_circleCosTwo_of_mem_Ioo`, for
any lifts of the critical points). In particular the point `r + j π + π / 4`, where `f = 0`, lies
on the trajectory from `p_j` to `q_j` (`coe_mem_unstableSet_circleCosTwoMax`,
`coe_mem_stableSet_circleCosTwoMin`). That trajectory leaves `p_j` in the direction `+∂_θ`, along
which `f` decreases, and its sign is read off the orientation of the circle
(`trajectorySign_coe_of_mvfderiv_eq`). With `ε_j` the fundamental sign of `p_j`
for the positive orientation `AddCircle.orientation` of the circle, `1` exactly when `W^u(p_j)` is
oriented by `+∂_θ`, and `η_i` the augmentation sign of `q_i`, the coefficient of `q_i` in the
integral Morse boundary of `p_j` is `-ε_j η_i` for `i = j` and `ε_j η_i` otherwise
(`signedMorseBoundaryCoeff_circleCosTwo`).

So when the unstable manifolds of both maxima are oriented by `+∂_θ` and both minima negatively,
the integral Morse differential, in the ordered bases `(p_0, p_1)` and `(q_0, q_1)`, is
`D = I - S = [[1, -1], [-1, 1]]`, where `S` exchanges the two generators
(`signedMorseBoundaryCoeff_circleCosTwo_eq_ite`); such orientations exist
(`exists_morseOrientation_fundamentalSign_circleCosTwo_eq_one`). With the positive orientations
at the minima the differential is `S - I`: the trajectory signs measure `T W^u(p)` against the
direction `-X` of the flow followed by `T W^u(q)`.

**Homology.** Over every ring `R` and for every choice of orientations, the complex is
`R² → R²` in degrees `1 → 0`, and `∂² = 0` holds since the circle has dimension one
(`signedMorseBoundary_comp_signedMorseBoundary_eq_zero_of_finrank_le_one`). A chain `c` of index
`1` is a cycle exactly when `c(p₀) ε₀ = c(p₁) ε₁`
(`signedMorseBoundaryAt_zero_circleCosTwo_eq_zero_iff`), so the cycles are the multiples of
`ε₀ p₀ + ε₁ p₁` and `H₁ = R` (`nonempty_linearEquiv_homology_one_signedMorseComplex_circleCosTwo`);
the boundaries are the kernel of the signed augmentation `c ↦ c(q₀) η₀ + c(q₁) η₁`
(`mem_range_signedMorseBoundaryAt_zero_circleCosTwo_iff`), so `H₀ = R`
(`nonempty_linearEquiv_homology_zero_signedMorseComplex_circleCosTwo`). This is the integral
homology of the circle.

**The exchange and the chain homotopy `K = -I`.** When the differential is `D = I - S`, the
exchange `S` of the two maxima and of the two minima is a chain map
(`circleCosTwoExchange`), and the map `K = -I : q_i ↦ -p_i` from degree `0` to degree `1`
satisfies `D K = S - I` and `K D = S - I` in the two degrees where they act. So `K` is a chain
homotopy from `S` to the identity (`circleCosTwoExchangeHomotopy`), and `S` induces the identity on
homology (`homologyMap_circleCosTwoExchange`). These are the matrices `D = I - S`, `S` and
`K = -I` of the circle continuation examples, where continuation maps computed along different
paths differ on chains by the exchange `S` (modulo two,
`TauCeti.morseContinuationMap_single_circleCosTwoMaxCrit_add_pi`). The integral continuation maps
on homology are compared in
`TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Circle.Homology`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `isMorseSmale_circleCosTwo`: every pseudo-gradient adapted to `f_r` is Morse–Smale.
* `isMorseSmalePair_circleCosTwo`: pseudo-gradients adapted to `f_r` and to `f_{r + π / 4}` form a
  Morse–Smale pair.
* `IsMorseSmale.morseBoundary_single_apply_circleCosTwo`: the mod-two Morse boundary of a maximum
  is the sum of the two minima.
* `exists_augmentationSign_mul_signedMorseBoundaryCoeff_circleCosTwo_eq`: the weighted integral
  boundary coefficients of `p_j` at `q_0` and `q_1` are `ε_j` and `-ε_j`.
* `coe_mem_stableSet_circleCosTwo_of_mem_Ioo`, `coe_mem_unstableSet_circleCosTwo_of_mem_Ioo`: the
  open arc between two consecutive maxima flows to the minimum between them, and the open arc
  between two consecutive minima flows from the maximum between them.
* `mem_stableSet_circleCosTwoMin_iff`, `mem_unstableSet_circleCosTwoMax_iff`: the stable manifold
  of `q_j` and the unstable manifold of `p_j` are exactly these open arcs.
* `coe_mem_stableSet_circleCosTwoMin`, `coe_mem_unstableSet_circleCosTwoMax`: the point
  `r + j π + π / 4` lies on a trajectory from `p_j` to `q_j`.
* `eq_of_mem_stableSet_circleCosTwoMin`, `eq_of_mem_unstableSet_circleCosTwoMax`: a point lies on
  the stable manifold of at most one minimum and the unstable manifold of at most one maximum.
* `morseTrajectorySlice_circleCosTwo_eq`: it is the only trajectory from `p_j` to `q_j`.
* `signedMorseBoundaryCoeff_circleCosTwo`: the integral Morse differential for any orientations,
  in terms of the fundamental signs of the maxima and the augmentation signs of the minima.
* `signedMorseBoundaryCoeff_circleCosTwo_eq_ite`: for the orientations `+∂_θ` of the maxima and
  the negative orientations of the minima, the integral Morse differential is `I - S`.
* `exists_morseOrientation_fundamentalSign_circleCosTwo_eq_one`: these orientations exist.
* `signedMorseBoundary_single_circleCosTwoMaxCrit_of_eq_ite`: for the differential `I - S`, the
  boundary of `p_j` is `q_j - q_{j + 1}`.
* `signedMorseFundamentalChain_circleCosTwo`: the fundamental chain is `σ₀ p₀ + σ₁ p₁`, for the
  fundamental signs `σⱼ` of the maxima.
* `signedMorseBoundaryCoeff_mul_self_circleCosTwo`: the boundary coefficients from the maxima to
  the minima are signs.
* `fundamentalSign_mul_signedMorseBoundaryCoeff_add_circleCosTwo`: the coefficient
  `σ₀ c₀ + σ₁ c₁` of `q₀` in the boundary of the fundamental chain vanishes.
* `signedMorseBoundary_single_circleCosTwoMaxCrit`: the integral Morse boundary of a maximum is
  the combination of the two minima with its boundary coefficients.
* `signedMorseBoundaryAt_single_circleCosTwoMaxEquiv`: the graded integral Morse boundary of
  `p_j` is `-ε_j η_j q_j + ε_j η_{j + 1} q_{j + 1}`.
* `signedMorseBoundaryAt_zero_circleCosTwo_eq_zero_iff`: the cycles of degree one.
* `mem_range_signedMorseBoundaryAt_zero_circleCosTwo_iff`: the boundaries of degree zero.
* `nonempty_linearEquiv_homology_zero_signedMorseComplex_circleCosTwo`,
  `nonempty_linearEquiv_homology_one_signedMorseComplex_circleCosTwo`: `H₀ = H₁ = R`.
* `signedMorseComplex_circleCosTwo_hom_ext`: a morphism out of the integral Morse complex is
  determined by its values on the critical points.
* `circleCosTwoExchange`, `circleCosTwoExchange_f_zero_single`,
  `circleCosTwoExchange_f_one_single`: the exchange `S` as a chain map, when `D = I - S`.
* `circleCosTwoExchangeHomotopy`, `circleCosTwoExchangeHomotopy_hom_zero_one_single`: the chain
  homotopy `K = -I` from `S` to the identity.
* `homologyMap_circleCosTwoExchange`: `S` induces the identity on homology.

In the namespace `TauCeti`:

* `circleCosTwoMaxEquiv`, `circleCosTwoMinEquiv`: the maxima and the minima enumerate the critical
  points of index `1` and `0`.
* `coe_add_mul_pi_eq_circleCosTwoMaxEquiv`: the real number `r + j π` lifts the maximum `p_j`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations and the Morse complex over `ℤ`) and
  §4.1–4.2 (continuation maps).
-/

public section

open Filter Function Module Set
open scoped Manifold ContDiff Real

namespace TauCeti

local instance morseBoundaryCircleTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

variable {δ r : ℝ} {X : (x : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) x}

/-- The other maximum `p_{j + 1}` is not `p_j`. -/
private theorem circleCosTwoMaxCrit_add_one_ne (δ r : ℝ) (j : Fin 2) :
    circleCosTwoMaxCrit δ r (j + 1) ≠ circleCosTwoMaxCrit δ r j := by
  fin_cases j <;> simp

/-- Two distinct critical points of index `0` are the two minima, so every critical point of
index `0` is one of them. -/
private theorem eq_or_eq_of_manifoldMorseIndex_eq_zero (hδ : 0 < δ)
    {q q₀ q₁ : criticalPoints 𝓘(ℝ) (circleCosTwo δ r)} (hne : q₀ ≠ q₁)
    (hq₀ : manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) q₀ = 0)
    (hq₁ : manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) q₁ = 0)
    (hq : manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) q = 0) : q = q₀ ∨ q = q₁ := by
  obtain ⟨i, hi⟩ := exists_eq_circleCosTwoMin_of_manifoldMorseIndex_eq_zero hδ r q.property hq
  obtain ⟨i₀, hi₀⟩ := exists_eq_circleCosTwoMin_of_manifoldMorseIndex_eq_zero hδ r q₀.property hq₀
  obtain ⟨i₁, hi₁⟩ := exists_eq_circleCosTwoMin_of_manifoldMorseIndex_eq_zero hδ r q₁.property hq₁
  have hi01 : i₀ ≠ i₁ := fun he ↦ hne (Subtype.ext (by rw [hi₀, hi₁, he]))
  fin_cases i <;> fin_cases i₀ <;> fin_cases i₁ <;>
    first
    | exact absurd rfl hi01
    | exact Or.inl (Subtype.ext (hi.trans hi₀.symm))
    | exact Or.inr (Subtype.ext (hi.trans hi₁.symm))

/-- **The maxima have top index**: the Morse index `1` of a maximum is the dimension of the
circle. -/
theorem manifoldMorseIndex_circleCosTwoMaxCrit_eq_finrank (hδ : 0 < δ) (r : ℝ) (j : Fin 2) :
    manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) (circleCosTwoMaxCrit δ r j) = finrank ℝ ℝ :=
  (manifoldMorseIndex_circleCosTwoMaxCrit hδ r j).trans (finrank_self ℝ).symm

namespace IsAdaptedPseudoGradient

/-- **Every pseudo-gradient adapted to `θ ↦ δ cos (2 (θ - r))` is Morse–Smale**, as on every
one-dimensional manifold. -/
theorem isMorseSmale_circleCosTwo (hδ : δ ≠ 0)
    (hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X) : hX.IsMorseSmale :=
  hX.isMorseSmale_of_finrank_eq_one (isMorse_circleCosTwo hδ r) (finrank_self ℝ)

/-- **Pseudo-gradients of `θ ↦ δ cos (2 (θ - r))` and of its rotation by `π / 4` form a
Morse–Smale pair**, as on every one-dimensional manifold for two functions without common critical
points. -/
theorem isMorseSmalePair_circleCosTwo {δ' r' : ℝ}
    {X' : (x : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) x} (hδ : δ ≠ 0) (hδ' : δ' ≠ 0)
    (hr : r' = r + π / 4)
    (hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X)
    (hX' : IsAdaptedPseudoGradient (circleCosTwo δ' r') X') : IsMorseSmalePair hX hX' :=
  IsMorseSmalePair.of_finrank_eq_one (isMorse_circleCosTwo hδ r) (finrank_self ℝ)
    fun _ hx _ hx' _ ↦ notMem_criticalPoints_circleCosTwo_of_eq_add_pi_div_four hδ hδ' hr
      (mem_criticalPoints_iff_mfderiv_eq_zero.2 hx) (mem_criticalPoints_iff_mfderiv_eq_zero.2 hx')

namespace IsMorseSmale

variable {hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X} (h : hX.IsMorseSmale)
  (hf : IsMorse 𝓘(ℝ) (circleCosTwo δ r))

/-- **The mod-two Morse boundary of a maximum is the sum of the two minima.** For `δ > 0` and every
adapted pseudo-gradient, the coefficient of a critical point `q` in the mod-two Morse boundary of a
maximum of `θ ↦ δ cos (2 (θ - r))` is `1` when `q` is a minimum and `0` otherwise. -/
theorem morseBoundary_single_apply_circleCosTwo (hδ : 0 < δ)
    {p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r)}
    (hp : manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 1)
    (q : criticalPoints 𝓘(ℝ) (circleCosTwo δ r)) :
    h.morseBoundary hf (Finsupp.single p 1) q =
      if manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) q = 0 then 1 else 0 := by
  -- `p` is a maximum `p_j`; the other maximum is `p_{j + 1}`.
  obtain ⟨j, hj⟩ := exists_eq_circleCosTwoMax_of_manifoldMorseIndex_eq_one hδ r p.property hp
  obtain rfl : p = circleCosTwoMaxCrit δ r j := Subtype.ext (by rw [hj, coe_circleCosTwoMaxCrit])
  obtain ⟨q₀, q₁, hne, hq₀, hq₁, hd⟩ := h.exists_ne_morseBoundary_single_of_finrank_eq_one hf
    (finrank_self ℝ) hp (circleCosTwoMaxCrit_add_one_ne δ r j)
    (by rw [manifoldMorseIndex_circleCosTwoMaxCrit hδ]; exact one_ne_zero)
  rw [hd, add_apply]
  by_cases hq : manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) q = 0
  · rw [ite_eq_left_iff.2 fun h ↦ (h hq).elim]
    rcases eq_or_eq_of_manifoldMorseIndex_eq_zero hδ hne hq₀ hq₁ hq with rfl | rfl
    · simp [hne]
    · simp [hne.symm]
  · have h₀ : q ≠ q₀ := by rintro rfl; exact hq hq₀
    have h₁ : q ≠ q₁ := by rintro rfl; exact hq hq₁
    simp [hq, h₀, h₁]

end IsMorseSmale

/-- **The integral Morse boundary of the circle, up to orientations.** For `δ > 0`, every adapted
pseudo-gradient and every choice of orientations of the unstable manifolds, the coefficients of the
integral Morse boundary of the maximum `p_j = r + j π` at the minima `q_0 = r + π / 2` and
`q_1 = r + 3π / 2`, weighted by the augmentation signs, are `ε_j` and `-ε_j` for a sign
`ε_j = ±1`. -/
theorem exists_augmentationSign_mul_signedMorseBoundaryCoeff_circleCosTwo_eq (hδ : 0 < δ)
    (hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X)
    (𝔬 : MorseOrientation (circleCosTwo δ r) X) :
    ∃ ε : Fin 2 → ℤ, (∀ j, ε j = 1 ∨ ε j = -1) ∧ ∀ i j : Fin 2,
      𝔬.augmentationSign (circleCosTwoMinCrit δ r i) *
          hX.signedMorseBoundaryCoeff 𝔬 (circleCosTwoMaxCrit δ r j) (circleCosTwoMinCrit δ r i) =
        if i = 0 then ε j else -ε j := by
  have hf := isMorse_circleCosTwo hδ.ne' r
  -- For each maximum, the two minima carry opposite weighted coefficients `±1`.
  have key (j : Fin 2) : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
      𝔬.augmentationSign (circleCosTwoMinCrit δ r 0) * hX.signedMorseBoundaryCoeff 𝔬
          (circleCosTwoMaxCrit δ r j) (circleCosTwoMinCrit δ r 0) = e ∧
      𝔬.augmentationSign (circleCosTwoMinCrit δ r 1) * hX.signedMorseBoundaryCoeff 𝔬
          (circleCosTwoMaxCrit δ r j) (circleCosTwoMinCrit δ r 1) = -e := by
    obtain ⟨Q₀, Q₁, hne, hQ₀, hQ₁, hsign, hrel, -⟩ :=
      hX.exists_ne_signedMorseBoundaryCoeff_of_finrank_eq_one hf (finrank_self ℝ) 𝔬
        (manifoldMorseIndex_circleCosTwoMaxCrit hδ r j) (circleCosTwoMaxCrit_add_one_ne δ r j)
        (by rw [manifoldMorseIndex_circleCosTwoMaxCrit hδ]; exact one_ne_zero)
    have haug := 𝔬.augmentationSign_eq_one_or_eq_neg_one hQ₀
    set e := 𝔬.augmentationSign Q₀ * hX.signedMorseBoundaryCoeff 𝔬 (circleCosTwoMaxCrit δ r j) Q₀
    have he : e = 1 ∨ e = -1 := by
      rcases haug with ha | ha <;> rcases hsign with hs | hs <;> simp [e, ha, hs]
    have hmin := manifoldMorseIndex_circleCosTwoMinCrit hδ r
    have hm01 : circleCosTwoMinCrit δ r 0 ≠ circleCosTwoMinCrit δ r 1 := by simp
    -- The labels of `Q₀` and `Q₁` are `0` and `1` in some order.
    rcases eq_or_eq_of_manifoldMorseIndex_eq_zero hδ hne hQ₀ hQ₁ (hmin 0) with h0 | h0
    · rcases eq_or_eq_of_manifoldMorseIndex_eq_zero hδ hne hQ₀ hQ₁ (hmin 1) with h1 | h1
      · exact absurd (h0.trans h1.symm) hm01
      · exact ⟨e, he, by rw [h0], by rw [h1, hrel]⟩
    · rcases eq_or_eq_of_manifoldMorseIndex_eq_zero hδ hne hQ₀ hQ₁ (hmin 1) with h1 | h1
      · exact ⟨-e, by rcases he with he | he <;> simp [he], by rw [h0, hrel], by rw [h1, neg_neg]⟩
      · exact absurd (h0.trans h1.symm) hm01
  choose ε hε h0 h1 using key
  refine ⟨ε, hε, fun i j ↦ ?_⟩
  fin_cases i
  · exact h0 j
  · exact h1 j

/-! ### The trajectories from a maximum to the next minimum -/

/-- The orbit of `a` under the flow of `X`, lifted to a continuous real function starting at `a`
through the covering map `ℝ → S¹`. -/
private theorem exists_continuous_lift_flow (hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X)
    (a : ℝ) : ∃ Γ : ℝ → ℝ, Continuous Γ ∧ Γ 0 = a ∧
      ∀ t, (Γ t : AddCircle (2 * π)) = hX.flow t a := by
  obtain ⟨Γ, ⟨hΓ0, hΓ⟩, -⟩ := (AddCircle.isCoveringMap_coe (2 * π)).existsUnique_continuousMap_lifts
    ⟨fun t ↦ hX.flow t (a : AddCircle (2 * π)), hX.flow.continuous continuous_id continuous_const⟩
    0 a (by simp)
  exact ⟨Γ, Γ.continuous, hΓ0, fun t ↦ congrFun hΓ t⟩

/-- Let the orbit of `a` under the flow of `X` meet neither the class of `u` nor that of `v` at the
times of `T`, a set of times which contains, with every `t`, all times between `0` and `t`, and let
`a ∈ [u, v]`. Then the lift of the orbit through `a` stays in `[u, v]` at these times, so a limit
of the orbit along a filter containing `T` has a lift in `[u, v]`. -/
private theorem exists_mem_Icc_coe_eq_of_tendsto
    (hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X) {a u v : ℝ} (ha : a ∈ Icc u v)
    {T : Set ℝ} (hT : ∀ t ∈ T, uIcc 0 t ⊆ T)
    (hne : ∀ t ∈ T, hX.flow t a ≠ (u : AddCircle (2 * π)) ∧ hX.flow t a ≠ (v : AddCircle (2 * π)))
    {l : Filter ℝ} [l.NeBot] (hl : T ∈ l) {c : AddCircle (2 * π)}
    (hc : Tendsto (fun t ↦ hX.flow t a) l (nhds c)) :
    ∃ x ∈ Icc u v, (x : AddCircle (2 * π)) = c := by
  obtain ⟨Γ, hΓ, hΓ0, hΓt⟩ := exists_continuous_lift_flow hX a
  -- At the times of `T` the lift never meets `u` or `v`, so it stays in `[u, v]`.
  have hlift (t : ℝ) (ht : t ∈ T) : Γ t ∈ Icc u v :=
    Ioo_subset_Icc_self (isPreconnected_uIcc.forall_mem_Ioo_of_mem_Icc hΓ.continuousOn
      (fun s hs ↦ ⟨fun he ↦ (hne s (hT t ht hs)).1 (by rw [← hΓt s, he]),
        fun he ↦ (hne s (hT t ht hs)).2 (by rw [← hΓt s, he])⟩)
      left_mem_uIcc (hΓ0 ▸ ha) t right_mem_uIcc)
  have hK : IsClosed (((↑) : ℝ → AddCircle (2 * π)) '' Icc u v) :=
    (isCompact_Icc.image (AddCircle.continuous_mk' (2 * π))).isClosed
  exact hK.mem_of_tendsto hc (mem_of_superset hl fun t ht ↦ ⟨Γ t, hlift t ht, hΓt t⟩)

/-- The point `r + j π + π / 4`, halfway between `p_j` and `q_j`, lies on the level `f = 0`. -/
private theorem circleCosTwo_coe_add_pi_div_four (δ r : ℝ) (j : ℕ) :
    circleCosTwo δ r ((r + j * π + π / 4 : ℝ) : AddCircle (2 * π)) = 0 := by
  rw [circleCosTwo_coe, show 2 * (r + j * π + π / 4 - r) = π / 2 + (j : ℝ) * (2 * π) by ring,
    Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_two, mul_zero]

/-- At the maxima `r + n π`, `n ∈ ℤ`, `f = δ`. -/
private theorem circleCosTwo_coe_add_int_mul_pi (δ r : ℝ) (n : ℤ) :
    circleCosTwo δ r ((r + n * π : ℝ) : AddCircle (2 * π)) = δ := by
  rw [circleCosTwo_coe, show 2 * (r + n * π - r) = (n : ℝ) * (2 * π) by ring,
    Real.cos_int_mul_two_pi, mul_one]

/-- At the minima `r + n π + π / 2`, `n ∈ ℤ`, `f = -δ`. -/
private theorem circleCosTwo_coe_add_int_mul_pi_add_pi_div_two (δ r : ℝ) (n : ℤ) :
    circleCosTwo δ r ((r + n * π + π / 2 : ℝ) : AddCircle (2 * π)) = -δ := by
  rw [circleCosTwo_coe, show 2 * (r + n * π + π / 2 - r) = π + (n : ℝ) * (2 * π) by ring,
    Real.cos_add_int_mul_two_pi, Real.cos_pi, mul_neg_one]

/-- At the point `r + j π + π / 4`, the sine `sin (2 (θ - r))` is `1`. -/
private theorem sin_two_mul_add_pi_div_four_sub (r : ℝ) (j : ℕ) :
    Real.sin (2 * (r + j * π + π / 4 - r)) = 1 := by
  rw [show 2 * (r + j * π + π / 4 - r) = π / 2 + (j : ℝ) * (2 * π) by ring,
    Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]

/-- Within `π` of `r + n π`, `cos (2 (y - r)) = 1` only at `y = r + n π`. -/
private theorem cos_two_mul_sub_eq_one_iff {n : ℤ} {y : ℝ} (h₁ : r + n * π - π < y)
    (h₂ : y < r + n * π + π) : Real.cos (2 * (y - r)) = 1 ↔ y = r + n * π := by
  rw [← Real.cos_sub_int_mul_two_pi _ n,
    Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)]
  constructor <;> intro h <;> linarith

/-- Within `π` of `r + n π + π / 2`, `cos (2 (y - r)) = -1` only at `y = r + n π + π / 2`. -/
private theorem cos_two_mul_sub_eq_neg_one_iff {n : ℤ} {y : ℝ} (h₁ : r + n * π - π / 2 < y)
    (h₂ : y < r + n * π + 3 * π / 2) :
    Real.cos (2 * (y - r)) = -1 ↔ y = r + n * π + π / 2 := by
  rw [show 2 * (y - r) = 2 * (y - (r + π / 2)) + π by ring, Real.cos_add_pi, neg_inj,
    cos_two_mul_sub_eq_one_iff (n := n) (by linarith) (by linarith)]
  constructor <;> intro h <;> linarith

/-- On the open arc `(r + n π, r + n π + π)` between two consecutive maxima, `f < δ`. -/
private theorem circleCosTwo_coe_lt (hδ : 0 < δ) {n : ℤ} {y : ℝ}
    (hy : y ∈ Ioo (r + n * π) (r + n * π + π)) :
    circleCosTwo δ r (y : AddCircle (2 * π)) < δ := by
  have hπ := Real.pi_pos
  rw [circleCosTwo_coe]
  refine mul_lt_of_lt_one_right hδ ((Real.cos_le_one _).lt_of_ne fun h ↦ ?_)
  have := (cos_two_mul_sub_eq_one_iff (n := n) (by linarith [hy.1]) hy.2).1 h
  linarith [hy.1]

/-- On the open arc `(r + n π - π / 2, r + n π + π / 2)` between two consecutive minima,
`-δ < f`. -/
private theorem lt_circleCosTwo_coe (hδ : 0 < δ) {n : ℤ} {y : ℝ}
    (hy : y ∈ Ioo (r + n * π - π / 2) (r + n * π + π / 2)) :
    -δ < circleCosTwo δ r (y : AddCircle (2 * π)) := by
  have hπ := Real.pi_pos
  rw [circleCosTwo_coe, ← mul_neg_one δ]
  refine mul_lt_mul_of_pos_left ((Real.neg_one_le_cos _).lt_of_ne fun h ↦ ?_) hδ
  have := (cos_two_mul_sub_eq_neg_one_iff (n := n - 1) (by push_cast; linarith [hy.1])
    (by push_cast; linarith [hy.2])).1 h.symm
  push_cast at this
  linarith [hy.1]

/-- A lift in `[r + n π, r + n π + π]` of a point where `f = -δ` is the minimum
`r + n π + π / 2`. -/
private theorem eq_of_mem_Icc_of_circleCosTwo_eq_neg (hδ : δ ≠ 0) {n : ℤ} {x : ℝ}
    (hx : x ∈ Icc (r + n * π) (r + n * π + π))
    (h : circleCosTwo δ r (x : AddCircle (2 * π)) = -δ) : x = r + n * π + π / 2 := by
  have hπ := Real.pi_pos
  rw [circleCosTwo_coe, ← mul_neg_one δ] at h
  exact (cos_two_mul_sub_eq_neg_one_iff (by linarith [hx.1]) (by linarith [hx.2])).1
    (mul_left_cancel₀ hδ h)

/-- A lift in `[r + n π - π / 2, r + n π + π / 2]` of a point where `f = δ` is the maximum
`r + n π`. -/
private theorem eq_of_mem_Icc_of_circleCosTwo_eq (hδ : δ ≠ 0) {n : ℤ} {x : ℝ}
    (hx : x ∈ Icc (r + n * π - π / 2) (r + n * π + π / 2))
    (h : circleCosTwo δ r (x : AddCircle (2 * π)) = δ) : x = r + n * π := by
  have hπ := Real.pi_pos
  rw [circleCosTwo_coe] at h
  exact (cos_two_mul_sub_eq_one_iff (by linarith [hx.1]) (by linarith [hx.2])).1
    (mul_left_cancel₀ hδ (h.trans (mul_one δ).symm))

/-- **The open arc between two consecutive maxima flows to the minimum between them.** For
`δ > 0`, every adapted pseudo-gradient and every integer `n`, the points of the arc
`(r + n π, r + n π + π)` lie on the stable manifold of the minimum `r + n π + π / 2`. -/
theorem coe_mem_stableSet_circleCosTwo_of_mem_Ioo (hδ : 0 < δ)
    (hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X) {n : ℤ} {y : ℝ}
    (hy : y ∈ Ioo (r + n * π) (r + n * π + π)) :
    (y : AddCircle (2 * π)) ∈ hX.flow.stableSet ((r + n * π + π / 2 : ℝ) : AddCircle (2 * π)) := by
  obtain ⟨c, hc, hyc⟩ := hX.exists_mem_stableSet (y : AddCircle (2 * π))
  -- Along the forward orbit of `y`, `f ≤ f y < δ`.
  have hle (t : ℝ) (ht : 0 ≤ t) :
      circleCosTwo δ r (hX.flow t (y : AddCircle (2 * π))) ≤ circleCosTwo δ r y := by
    simpa only [Flow.map_zero_apply] using hX.antitone_flow (y : AddCircle (2 * π)) ht
  have hfy := circleCosTwo_coe_lt hδ hy
  -- So it never meets the maxima `r + m π`, where `f = δ`, and the limit `c` has a lift `x` in
  -- `[r + n π, r + n π + π]`.
  have hne (t : ℝ) (ht : 0 ≤ t) (m : ℤ) :
      hX.flow t (y : AddCircle (2 * π)) ≠ ((r + m * π : ℝ) : AddCircle (2 * π)) := fun he ↦ by
    have h := hle t ht
    rw [he, circleCosTwo_coe_add_int_mul_pi] at h
    linarith
  obtain ⟨x, hx, hxc⟩ := exists_mem_Icc_coe_eq_of_tendsto hX (Ioo_subset_Icc_self hy)
    (fun t ht ↦ by rw [uIcc_of_le ht]; exact fun s hs ↦ hs.1)
    (fun t ht ↦ ⟨hne t ht n, fun he ↦ hne t ht (n + 1) (by rw [he]; congr 1; push_cast; ring)⟩)
    (Ici_mem_atTop 0) (Flow.mem_stableSet.1 hyc)
  -- As `f c < δ`, `c` is not a maximum: it is a minimum, so `x = r + n π + π / 2`.
  have hfc : circleCosTwo δ r c < δ :=
    (le_of_tendsto (((contMDiff_circleCosTwo δ r).continuous.tendsto c).comp
      (Flow.mem_stableSet.1 hyc)) (eventually_atTop.2 ⟨0, hle⟩)).trans_lt hfy
  obtain ⟨i, hi | hi⟩ := (mem_criticalPoints_circleCosTwo_iff_exists hδ.ne' r).1
    (mem_criticalPoints_iff_mfderiv_eq_zero.2 hc)
  · rw [hi, circleCosTwo_circleCosTwoMax] at hfc
    exact absurd hfc (lt_irrefl δ)
  · have hfx : circleCosTwo δ r (x : AddCircle (2 * π)) = -δ := by
      rw [hxc, hi, circleCosTwo_circleCosTwoMin]
    rwa [← eq_of_mem_Icc_of_circleCosTwo_eq_neg hδ.ne' hx hfx, hxc]

/-- **The open arc between two consecutive minima flows from the maximum between them.** For
`δ > 0`, every adapted pseudo-gradient and every integer `n`, the points of the arc
`(r + n π - π / 2, r + n π + π / 2)` lie on the unstable manifold of the maximum `r + n π`. -/
theorem coe_mem_unstableSet_circleCosTwo_of_mem_Ioo (hδ : 0 < δ)
    (hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X) {n : ℤ} {y : ℝ}
    (hy : y ∈ Ioo (r + n * π - π / 2) (r + n * π + π / 2)) :
    (y : AddCircle (2 * π)) ∈ hX.flow.unstableSet ((r + n * π : ℝ) : AddCircle (2 * π)) := by
  obtain ⟨c, hc, hyc⟩ := hX.exists_mem_unstableSet (y : AddCircle (2 * π))
  -- Along the backward orbit of `y`, `-δ < f y ≤ f`.
  have hge (t : ℝ) (ht : t ≤ 0) :
      circleCosTwo δ r y ≤ circleCosTwo δ r (hX.flow t (y : AddCircle (2 * π))) := by
    simpa only [Flow.map_zero_apply] using hX.antitone_flow (y : AddCircle (2 * π)) ht
  have hfy := lt_circleCosTwo_coe hδ hy
  -- So it never meets the minima `r + m π + π / 2`, where `f = -δ`, and the limit `c` has a lift
  -- `x` in `[r + n π - π / 2, r + n π + π / 2]`.
  have hne (t : ℝ) (ht : t ≤ 0) (m : ℤ) :
      hX.flow t (y : AddCircle (2 * π)) ≠ ((r + m * π + π / 2 : ℝ) : AddCircle (2 * π)) :=
    fun he ↦ by
      have h := hge t ht
      rw [he, circleCosTwo_coe_add_int_mul_pi_add_pi_div_two] at h
      linarith
  obtain ⟨x, hx, hxc⟩ := exists_mem_Icc_coe_eq_of_tendsto hX (Ioo_subset_Icc_self hy)
    (fun t ht ↦ by rw [uIcc_of_ge ht]; exact fun s hs ↦ hs.2)
    (fun t ht ↦ ⟨fun he ↦ hne t ht (n - 1) (by rw [he]; congr 1; push_cast; ring), hne t ht n⟩)
    (Iic_mem_atBot 0) (Flow.mem_unstableSet.1 hyc)
  -- As `-δ < f c`, `c` is not a minimum: it is a maximum, so `x = r + n π`.
  have hfc : -δ < circleCosTwo δ r c :=
    hfy.trans_le (ge_of_tendsto (((contMDiff_circleCosTwo δ r).continuous.tendsto c).comp
      (Flow.mem_unstableSet.1 hyc)) (eventually_atBot.2 ⟨0, hge⟩))
  obtain ⟨i, hi | hi⟩ := (mem_criticalPoints_circleCosTwo_iff_exists hδ.ne' r).1
    (mem_criticalPoints_iff_mfderiv_eq_zero.2 hc)
  · have hfx : circleCosTwo δ r (x : AddCircle (2 * π)) = δ := by
      rw [hxc, hi, circleCosTwo_circleCosTwoMax]
    rwa [← eq_of_mem_Icc_of_circleCosTwo_eq hδ.ne' hx hfx, hxc]
  · rw [hi, circleCosTwo_circleCosTwoMin] at hfc
    exact absurd hfc (lt_irrefl _)

/-- The minimum `q_j` is the class of `r + j π + π / 2`, with `j` read as an integer. -/
private theorem circleCosTwoMin_eq_coe_int (r : ℝ) (j : Fin 2) :
    circleCosTwoMin r j = ((r + ((j : ℕ) : ℤ) * π + π / 2 : ℝ) : AddCircle (2 * π)) := by
  rw [circleCosTwoMin_def]
  congr 1
  push_cast
  ring

/-- The maximum `p_j` is the class of `r + j π`, with `j` read as an integer. -/
private theorem circleCosTwoMax_eq_coe_int (r : ℝ) (j : Fin 2) :
    circleCosTwoMax r j = ((r + ((j : ℕ) : ℤ) * π : ℝ) : AddCircle (2 * π)) := by
  rw [circleCosTwoMax_def, Int.cast_natCast]

/-- **The stable manifold of a minimum is the open arc between its two neighbouring maxima.** For
`δ > 0` and every adapted pseudo-gradient, a point lies on the stable manifold of the minimum
`q_j = r + π / 2 + j π` exactly when it is the class of a point of `(r + j π, r + j π + π)`. -/
theorem mem_stableSet_circleCosTwoMin_iff (hδ : 0 < δ)
    (hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X) (j : Fin 2) {x : AddCircle (2 * π)} :
    x ∈ hX.flow.stableSet (circleCosTwoMin r j) ↔
      ∃ y ∈ Ioo (r + j * π) (r + j * π + π), (y : AddCircle (2 * π)) = x := by
  have hπ := Real.pi_pos
  rw [circleCosTwoMin_eq_coe_int]
  refine ⟨fun hx ↦ ?_, fun ⟨y, hy, hyx⟩ ↦
    hyx ▸ coe_mem_stableSet_circleCosTwo_of_mem_Ioo hδ hX (by push_cast; exact hy)⟩
  -- Lift `x` to `[r + j π, r + j π + 2 π)`.
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ Ico (r + j * π) (r + j * π + 2 * π),
      (y : AddCircle (2 * π)) = x := by
    rw [← mem_image, AddCircle.coe_image_Ico_eq]
    exact mem_univ x
  -- The maxima are fixed by the flow, so they do not flow to `q_j`.
  have hmax (m : ℤ) : ((r + m * π : ℝ) : AddCircle (2 * π)) ∉
      hX.flow.stableSet ((r + ((j : ℕ) : ℤ) * π + π / 2 : ℝ) : AddCircle (2 * π)) := fun h ↦ by
    obtain ⟨i, hi⟩ := exists_circleCosTwoMax_eq r m
    rw [← hi, ← circleCosTwoMin_eq_coe_int] at h
    exact circleCosTwoMax_ne_circleCosTwoMin r i j (Flow.eq_of_mem_stableSet
      (hX.flow_apply_of_mfderiv_eq_zero (mem_criticalPoints_iff_mfderiv_eq_zero.1
        (circleCosTwoMax_mem_criticalPoints δ r i))) h)
  rcases hy.1.eq_or_lt with hy₁ | hy₁
  · exact absurd hx (by rw [← hy₁]; simpa using hmax (j : ℕ))
  rcases lt_trichotomy y (r + j * π + π) with hy₂ | rfl | hy₂
  · exact ⟨y, ⟨hy₁, hy₂⟩, rfl⟩
  · exact absurd hx (by simpa [add_mul, add_assoc] using hmax ((j : ℕ) + 1))
  -- A point of `(r + j π + π, r + j π + 2 π)` flows to the other minimum instead.
  have h := coe_mem_stableSet_circleCosTwo_of_mem_Ioo hδ hX (n := (j : ℕ) + 1) (y := y)
    ⟨by push_cast; linarith, by push_cast; linarith [hy.2]⟩
  refine absurd (tendsto_nhds_unique (Flow.mem_stableSet.1 h) (Flow.mem_stableSet.1 hx)) ?_
  rw [AddCircle.coe_eq_coe_iff_of_mem_Ico (a := r + j * π)
    (by push_cast; constructor <;> linarith) (by push_cast; constructor <;> linarith)]
  push_cast
  intro he
  linarith

/-- **The unstable manifold of a maximum is the open arc between its two neighbouring minima.**
For `δ > 0` and every adapted pseudo-gradient, a point lies on the unstable manifold of the
maximum `p_j = r + j π` exactly when it is the class of a point of
`(r + j π - π / 2, r + j π + π / 2)`. -/
theorem mem_unstableSet_circleCosTwoMax_iff (hδ : 0 < δ)
    (hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X) (j : Fin 2) {x : AddCircle (2 * π)} :
    x ∈ hX.flow.unstableSet (circleCosTwoMax r j) ↔
      ∃ y ∈ Ioo (r + j * π - π / 2) (r + j * π + π / 2), (y : AddCircle (2 * π)) = x := by
  have hπ := Real.pi_pos
  rw [circleCosTwoMax_eq_coe_int]
  refine ⟨fun hx ↦ ?_, fun ⟨y, hy, hyx⟩ ↦
    hyx ▸ coe_mem_unstableSet_circleCosTwo_of_mem_Ioo hδ hX (by push_cast; exact hy)⟩
  -- Lift `x` to `[r + j π - π / 2, r + j π + 3 π / 2)`.
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ Ico (r + j * π - π / 2) (r + j * π - π / 2 + 2 * π),
      (y : AddCircle (2 * π)) = x := by
    rw [← mem_image, AddCircle.coe_image_Ico_eq]
    exact mem_univ x
  -- The minima are fixed by the flow, so they do not flow from `p_j`.
  have hmin (m : ℤ) : ((r + m * π + π / 2 : ℝ) : AddCircle (2 * π)) ∉
      hX.flow.unstableSet ((r + ((j : ℕ) : ℤ) * π : ℝ) : AddCircle (2 * π)) := fun h ↦ by
    obtain ⟨i, hi⟩ := exists_circleCosTwoMin_eq r m
    rw [show r + m * π + π / 2 = r + π / 2 + m * π by ring, ← hi,
      ← circleCosTwoMax_eq_coe_int] at h
    exact circleCosTwoMax_ne_circleCosTwoMin r j i (hX.eq_of_mem_unstableSet_of_mfderiv_eq_zero
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 (circleCosTwoMin_mem_criticalPoints δ r i)) h).symm
  rcases hy.1.eq_or_lt with hy₁ | hy₁
  · refine absurd hx ?_
    rw [← hy₁,
      show r + j * π - π / 2 = r + (((j : ℕ) - 1 : ℤ) : ℝ) * π + π / 2 by push_cast; ring]
    exact hmin _
  rcases lt_trichotomy y (r + j * π + π / 2) with hy₂ | rfl | hy₂
  · exact ⟨y, ⟨hy₁, hy₂⟩, rfl⟩
  · exact absurd hx (by simpa using hmin (j : ℕ))
  -- A point of `(r + j π + π / 2, r + j π + 3 π / 2)` flows from the other maximum instead.
  have h := coe_mem_unstableSet_circleCosTwo_of_mem_Ioo hδ hX (n := (j : ℕ) + 1) (y := y)
    ⟨by push_cast; linarith, by push_cast; linarith [hy.2]⟩
  refine absurd (tendsto_nhds_unique (Flow.mem_unstableSet.1 h) (Flow.mem_unstableSet.1 hx)) ?_
  rw [AddCircle.coe_eq_coe_iff_of_mem_Ico (a := r + j * π - π / 2)
    (by push_cast; constructor <;> linarith) (by push_cast; constructor <;> linarith)]
  push_cast
  intro he
  linarith

/-- **The point `r + j π + π / 4` flows to the minimum `q_j`.** For `δ > 0` and every adapted
pseudo-gradient, the point halfway between the maximum `p_j = r + j π` and the minimum
`q_j = r + π / 2 + j π` lies on the stable manifold of `q_j`. -/
theorem coe_mem_stableSet_circleCosTwoMin (hδ : 0 < δ)
    (hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X) (j : Fin 2) :
    ((r + j * π + π / 4 : ℝ) : AddCircle (2 * π)) ∈ hX.flow.stableSet (circleCosTwoMin r j) :=
  have hπ := Real.pi_pos
  (mem_stableSet_circleCosTwoMin_iff hδ hX j).2 ⟨_, ⟨by linarith, by linarith⟩, rfl⟩

/-- **The point `r + j π + π / 4` comes from the maximum `p_j`.** For `δ > 0` and every adapted
pseudo-gradient, the point halfway between the maximum `p_j = r + j π` and the minimum
`q_j = r + π / 2 + j π` lies on the unstable manifold of `p_j`. -/
theorem coe_mem_unstableSet_circleCosTwoMax (hδ : 0 < δ)
    (hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X) (j : Fin 2) :
    ((r + j * π + π / 4 : ℝ) : AddCircle (2 * π)) ∈
      hX.flow.unstableSet (circleCosTwoMax r j) :=
  have hπ := Real.pi_pos
  (mem_unstableSet_circleCosTwoMax_iff hδ hX j).2 ⟨_, ⟨by linarith, by linarith⟩, rfl⟩

/-- **A point flows to at most one minimum.** For every pseudo-gradient `X` adapted to a function on
the circle, a point on the stable manifolds of the minima `q_i` and `q_l` of `cos (2 (θ - r))` has
`l = i`. -/
theorem eq_of_mem_stableSet_circleCosTwoMin {f : AddCircle (2 * π) → ℝ}
    (hX : IsAdaptedPseudoGradient f X) {i l : Fin 2} {x : AddCircle (2 * π)}
    (hi : x ∈ hX.flow.stableSet (circleCosTwoMin r i))
    (hl : x ∈ hX.flow.stableSet (circleCosTwoMin r l)) : l = i :=
  (circleCosTwoMin_inj r).1
    (tendsto_nhds_unique (Flow.mem_stableSet.1 hl) (Flow.mem_stableSet.1 hi))

/-- **A point comes from at most one maximum.** For every pseudo-gradient `X` adapted to a function
on the circle, a point on the unstable manifolds of the maxima `p_i` and `p_l` of `cos (2 (θ - r))`
has `l = i`. -/
theorem eq_of_mem_unstableSet_circleCosTwoMax {f : AddCircle (2 * π) → ℝ}
    (hX : IsAdaptedPseudoGradient f X) {i l : Fin 2} {x : AddCircle (2 * π)}
    (hi : x ∈ hX.flow.unstableSet (circleCosTwoMax r i))
    (hl : x ∈ hX.flow.unstableSet (circleCosTwoMax r l)) : l = i :=
  (circleCosTwoMax_inj r).1
    (tendsto_nhds_unique (Flow.mem_unstableSet.1 hl) (Flow.mem_unstableSet.1 hi))

/-! ### The integral Morse differential for the orientation of the circle -/

/-- **The trajectory from `p_j` to `q_j`.** For `δ > 0` and every adapted pseudo-gradient, there is
exactly one trajectory from the maximum `p_j = r + j π` to the minimum `q_j = r + π / 2 + j π`, and
it crosses the middle level `f = 0` at `r + j π + π / 4`. -/
theorem morseTrajectorySlice_circleCosTwo_eq (hδ : 0 < δ)
    (hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X) (j : Fin 2) :
    hX.morseTrajectorySlice (circleCosTwoMax r j) (circleCosTwoMin r j) =
      {((r + j * π + π / 4 : ℝ) : AddCircle (2 * π))} := by
  have hf := isMorse_circleCosTwo hδ.ne' r
  set z := ((r + j * π + π / 4 : ℝ) : AddCircle (2 * π))
  have hz : z ∈ hX.morseTrajectorySlice (circleCosTwoMax r j) (circleCosTwoMin r j) := by
    refine (hX.mem_morseTrajectorySlice).2 ⟨coe_mem_unstableSet_circleCosTwoMax hδ hX j,
      coe_mem_stableSet_circleCosTwoMin hδ hX j, ?_⟩
    rw [circleCosTwo_circleCosTwoMax, circleCosTwo_circleCosTwoMin,
      circleCosTwo_coe_add_pi_div_four]
    ring
  -- The slice from `p_j` to a critical point of index `0` is empty or a single point.
  obtain ⟨q₀, q₁, -, -, -, ⟨y₀, hy₀⟩, ⟨y₁, hy₁⟩, hempty⟩ :=
    hX.exists_ne_morseTrajectorySlice_eq_singleton_of_finrank_eq_one hf (finrank_self ℝ)
      (p := circleCosTwoMaxCrit δ r j) (c := circleCosTwoMaxCrit δ r (j + 1))
      (manifoldMorseIndex_circleCosTwoMaxCrit hδ r j) (circleCosTwoMaxCrit_add_one_ne δ r j)
      (by rw [manifoldMorseIndex_circleCosTwoMaxCrit hδ]; exact one_ne_zero)
  rw [coe_circleCosTwoMaxCrit] at hy₀ hy₁ hempty
  by_cases h₀ : circleCosTwoMin r j = q₀
  · rw [h₀, hy₀] at hz ⊢
    rw [mem_singleton_iff.1 hz]
  by_cases h₁ : circleCosTwoMin r j = q₁
  · rw [h₁, hy₁] at hz ⊢
    rw [mem_singleton_iff.1 hz]
  rw [hempty _ (circleCosTwoMin_ne_circleCosTwoMax r j j) h₀ h₁] at hz
  exact hz.elim

/-- The coefficient of `q_j` in the integral Morse boundary of `p_j` is the sign of the
trajectory through `z = r + j π + π / 4`, where `f` decreases in the direction `+∂_θ`. -/
private theorem signedMorseBoundaryCoeff_circleCosTwo_self (hδ : 0 < δ)
    (hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X)
    (𝔬 : MorseOrientation (circleCosTwo δ r) X) (j : Fin 2) :
    hX.signedMorseBoundaryCoeff 𝔬 (circleCosTwoMaxCrit δ r j) (circleCosTwoMinCrit δ r j) =
      -hX.fundamentalSign 𝔬
          ((AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm))
          (circleCosTwoMaxCrit δ r j) *
        𝔬.augmentationSign (circleCosTwoMinCrit δ r j) := by
  have hpq : manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) (circleCosTwoMaxCrit δ r j) =
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) (circleCosTwoMinCrit δ r j) + 1 := by
    rw [manifoldMorseIndex_circleCosTwoMaxCrit hδ, manifoldMorseIndex_circleCosTwoMinCrit hδ]
  have hz : ((r + j * π + π / 4 : ℝ) : AddCircle (2 * π)) ∈
      hX.flow.unstableSet (circleCosTwoMaxCrit δ r j) ∩
        hX.flow.stableSet (circleCosTwoMinCrit δ r j) := by
    rw [coe_circleCosTwoMaxCrit, coe_circleCosTwoMinCrit]
    exact ⟨coe_mem_unstableSet_circleCosTwoMax hδ hX j, coe_mem_stableSet_circleCosTwoMin hδ hX j⟩
  have hslice : hX.morseTrajectorySlice (circleCosTwoMaxCrit δ r j)
      (circleCosTwoMinCrit δ r j) = {((r + j * π + π / 4 : ℝ) : AddCircle (2 * π))} := by
    rw [coe_circleCosTwoMaxCrit, coe_circleCosTwoMinCrit]
    exact morseTrajectorySlice_circleCosTwo_eq hδ hX j
  -- At `r + j π + π / 4`, `df` is multiplication by `-2 δ`.
  rw [signedMorseBoundaryCoeff_of_morseIndex_eq_add_one hpq, signedTrajectoryCount_def, hslice,
    finsum_mem_singleton, hX.trajectorySign_coe_of_mvfderiv_eq (isMorse_circleCosTwo hδ.ne' r) 𝔬
      hpq hz ((mvfderiv_circleCosTwo_coe δ r _).trans
        (by rw [sin_two_mul_add_pi_div_four_sub, mul_one])), sign_neg (by linarith)]
  simp

/-- **The integral Morse differential of the circle.** For `δ > 0`, every adapted pseudo-gradient
and every choice of orientations of the unstable manifolds, the coefficient of the minimum
`q_i = r + π / 2 + i π` in the integral Morse boundary of the maximum `p_j = r + j π` is
`-ε_j η_i` for `i = j` and `ε_j η_i` otherwise. Here `ε_j` is the fundamental sign of `p_j` for the
positive orientation of the circle, `1` when the unstable manifold of `p_j` is oriented by `+∂_θ`,
and `η_i` is the augmentation sign of `q_i`. The trajectory from `p_j` to `q_j` runs in the
direction `+∂_θ`, along which `f` decreases. -/
theorem signedMorseBoundaryCoeff_circleCosTwo (hδ : 0 < δ)
    (hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X)
    (𝔬 : MorseOrientation (circleCosTwo δ r) X) (i j : Fin 2) :
    hX.signedMorseBoundaryCoeff 𝔬 (circleCosTwoMaxCrit δ r j) (circleCosTwoMinCrit δ r i) =
      (if i = j then -1 else 1) *
        hX.fundamentalSign 𝔬
          ((AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm))
          (circleCosTwoMaxCrit δ r j) *
        𝔬.augmentationSign (circleCosTwoMinCrit δ r i) := by
  set oM := (AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm)
  have hη (k : Fin 2) := 𝔬.augmentationSign_eq_one_or_eq_neg_one
    (manifoldMorseIndex_circleCosTwoMinCrit hδ r k)
  have hdiag := signedMorseBoundaryCoeff_circleCosTwo_self hδ hX 𝔬 j
  by_cases hij : i = j
  · subst hij
    rw [hdiag, ite_eq_left rfl]
    ring
  -- The two coefficients of `p_j`, weighted by the augmentation signs, are opposite.
  obtain ⟨e, -, he⟩ := hX.exists_augmentationSign_mul_signedMorseBoundaryCoeff_circleCosTwo_eq hδ 𝔬
  have hηi := hη i
  have hηj := hη j
  set ε := hX.fundamentalSign 𝔬 oM (circleCosTwoMaxCrit δ r j)
  set A := 𝔬.augmentationSign (circleCosTwoMinCrit δ r i)
  set B := 𝔬.augmentationSign (circleCosTwoMinCrit δ r j)
  set C := hX.signedMorseBoundaryCoeff 𝔬 (circleCosTwoMaxCrit δ r j) (circleCosTwoMinCrit δ r i)
  have hopp : A * C = -(B * (-ε * B)) := by
    rw [← hdiag, he, he]
    -- As `i ≠ j` in `Fin 2`, exactly one of them is `0`.
    by_cases hi : i = 0
    · rw [ite_eq_left hi, ite_eq_right (by omega : j ≠ 0), neg_neg]
    · rw [ite_eq_right hi, ite_eq_left (by omega : j = 0)]
  have hA : A * A = 1 := by rcases hηi with h | h <;> rw [h] <;> norm_num
  have hB : B * B = 1 := by rcases hηj with h | h <;> rw [h] <;> norm_num
  rw [ite_eq_right hij]
  linear_combination (-C) * hA + A * hopp + ε * A * hB

/-- **The circle differential `I - S`.** Orient the unstable manifolds of both maxima by `+∂_θ`,
that is with fundamental sign `1` for the positive orientation of the circle, and both minima
negatively, with augmentation sign `-1`. Then the integral Morse differential of
`θ ↦ δ cos (2 (θ - r))`, in the ordered bases `(p_0, p_1)` and `(q_0, q_1)`, is
`I - S = [[1, -1], [-1, 1]]`, where `S` exchanges the two generators: the coefficient of `q_i` in
the boundary of `p_j` is `1` when `i = j` and `-1` otherwise. With the positive orientations at the
minima it is `S - I` (`signedMorseBoundaryCoeff_circleCosTwo`). -/
theorem signedMorseBoundaryCoeff_circleCosTwo_eq_ite (hδ : 0 < δ)
    (hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X)
    {𝔬 : MorseOrientation (circleCosTwo δ r) X}
    (hmax : ∀ j, hX.fundamentalSign 𝔬
      ((AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm))
      (circleCosTwoMaxCrit δ r j) = 1)
    (hmin : ∀ i, 𝔬.augmentationSign (circleCosTwoMinCrit δ r i) = -1) (i j : Fin 2) :
    hX.signedMorseBoundaryCoeff 𝔬 (circleCosTwoMaxCrit δ r j) (circleCosTwoMinCrit δ r i) =
      if i = j then 1 else -1 := by
  rw [signedMorseBoundaryCoeff_circleCosTwo hδ hX 𝔬 i j, hmax, hmin]
  split_ifs <;> norm_num

/-- **The boundary of a maximum for the differential `I - S`.** For `δ > 0` and orientations for
which the coefficient of `q_i` in the integral Morse boundary of `p_j` is `1` when `i = j` and `-1`
otherwise, the integral Morse boundary of `a • p_j`, with coefficients in any ring, is
`a • q_j - a • q_{j + 1}`. -/
theorem signedMorseBoundary_single_circleCosTwoMaxCrit_of_eq_ite (hδ : 0 < δ)
    {hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X}
    {𝔬 : MorseOrientation (circleCosTwo δ r) X}
    (hD : ∀ i j : Fin 2, hX.signedMorseBoundaryCoeff 𝔬 (circleCosTwoMaxCrit δ r j)
      (circleCosTwoMinCrit δ r i) = if i = j then 1 else -1)
    (hf : IsMorse 𝓘(ℝ) (circleCosTwo δ r)) {R : Type*} [Ring R] (j : Fin 2) (a : R) :
    hX.signedMorseBoundary 𝔬 hf R (Finsupp.single (circleCosTwoMaxCrit δ r j) a) =
      Finsupp.single (circleCosTwoMinCrit δ r j) a -
        Finsupp.single (circleCosTwoMinCrit δ r (j + 1)) a := by
  ext q
  rw [signedMorseBoundary_single_apply, sub_apply, Finsupp.single_apply,
    Finsupp.single_apply]
  obtain ⟨i, rfl | rfl⟩ := exists_eq_circleCosTwoMaxCrit_or_eq_circleCosTwoMinCrit hδ.ne' r q
  · -- The maxima have the index of `p_j`, so their coefficients vanish.
    rw [signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one (by
      rw [manifoldMorseIndex_circleCosTwoMaxCrit hδ, manifoldMorseIndex_circleCosTwoMaxCrit hδ]
      omega)]
    simp
  · simp only [hD, circleCosTwoMinCrit_inj]
    fin_cases i <;> fin_cases j <;> simp

/-- **Orientations `+∂_θ` exist.** For `δ > 0` and every pseudo-gradient adapted to
`θ ↦ δ cos (2 (θ - r))`, there are orientations of the unstable manifolds orienting both maxima by
`+∂_θ` (fundamental sign `1` for the positive orientation of the circle) and both minima
negatively (augmentation sign `-1`); for these the integral Morse differential is `I - S`
(`signedMorseBoundaryCoeff_circleCosTwo_eq_ite`). -/
theorem exists_morseOrientation_fundamentalSign_circleCosTwo_eq_one (hδ : 0 < δ)
    (hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X) :
    ∃ 𝔬 : MorseOrientation (circleCosTwo δ r) X,
      (∀ j, hX.fundamentalSign 𝔬
        ((AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm))
        (circleCosTwoMaxCrit δ r j) = 1) ∧
      ∀ i, 𝔬.augmentationSign (circleCosTwoMinCrit δ r i) = -1 := by
  classical
  set oM := (AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm)
  obtain ⟨𝔬₀⟩ := hX.nonempty_morseOrientation
  -- Reverse the orientations at the maxima of sign `-1` and at the minima of sign `1`.
  refine ⟨𝔬₀.reverse {p | hX.fundamentalSign 𝔬₀ oM p = -1 ∨ 𝔬₀.augmentationSign p = 1},
    fun j ↦ ?_, fun i ↦ ?_⟩
  · have hj := manifoldMorseIndex_circleCosTwoMaxCrit_eq_finrank hδ r j
    have haug : 𝔬₀.augmentationSign (circleCosTwoMaxCrit δ r j) = 0 :=
      𝔬₀.augmentationSign_of_morseIndex_ne_zero (by rw [hj, finrank_self]; exact one_ne_zero)
    rw [fundamentalSign_reverse]
    rcases fundamentalSign_eq_one_or_eq_neg_one (hX := hX) (𝔬 := 𝔬₀) (oM := oM) hj with h | h <;>
      simp [h, haug]
  · have hfund : hX.fundamentalSign 𝔬₀ oM (circleCosTwoMinCrit δ r i) = 0 :=
      fundamentalSign_of_morseIndex_ne (by
        rw [manifoldMorseIndex_circleCosTwoMinCrit hδ, finrank_self]; exact zero_ne_one)
    rw [MorseOrientation.augmentationSign_reverse]
    rcases 𝔬₀.augmentationSign_eq_one_or_eq_neg_one
      (manifoldMorseIndex_circleCosTwoMinCrit hδ r i) with h | h <;> simp [h, hfund]

/-- **The fundamental chain of the circle.** For `δ > 0`, every adapted pseudo-gradient, all
orientation data and every orientation `oS` of the circle, the fundamental chain is
`σ₀ p₀ + σ₁ p₁`, for the fundamental signs `σⱼ` of the two maxima `pⱼ`: the minima have
index `0`. -/
theorem signedMorseFundamentalChain_circleCosTwo (hδ : 0 < δ)
    (hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X)
    (𝔬 : MorseOrientation (circleCosTwo δ r) X)
    (oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ)))
    (hf : IsMorse 𝓘(ℝ) (circleCosTwo δ r)) (R : Type*) [Ring R] :
    hX.signedMorseFundamentalChain 𝔬 oS hf R =
      Finsupp.single (circleCosTwoMaxCrit δ r 0)
          (hX.fundamentalSign 𝔬 oS (circleCosTwoMaxCrit δ r 0) : R) +
        Finsupp.single (circleCosTwoMaxCrit δ r 1)
          (hX.fundamentalSign 𝔬 oS (circleCosTwoMaxCrit δ r 1) : R) := by
  ext x
  obtain ⟨j, rfl | rfl⟩ := exists_eq_circleCosTwoMaxCrit_or_eq_circleCosTwoMinCrit hδ.ne' r x
  · fin_cases j <;> simp
  · rw [signedMorseFundamentalChain_apply, fundamentalSign_of_morseIndex_ne (by
      rw [manifoldMorseIndex_circleCosTwoMinCrit hδ, finrank_self]; exact zero_ne_one)]
    simp

/-- **The boundary coefficients of the circle are signs.** For `δ > 0`, every adapted
pseudo-gradient and all orientation data, the integral Morse boundary coefficient from either
maximum to either minimum squares to `1` in every commutative ring. -/
theorem signedMorseBoundaryCoeff_mul_self_circleCosTwo (hδ : 0 < δ)
    (hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X)
    (𝔬 : MorseOrientation (circleCosTwo δ r) X) {R : Type*} [CommRing R] (i j : Fin 2) :
    (hX.signedMorseBoundaryCoeff 𝔬 (circleCosTwoMaxCrit δ r j) (circleCosTwoMinCrit δ r i) : R) *
      hX.signedMorseBoundaryCoeff 𝔬 (circleCosTwoMaxCrit δ r j) (circleCosTwoMinCrit δ r i) =
        1 := by
  have hε := fundamentalSign_mul_self (R := R) (hX := hX) (𝔬 := 𝔬)
    (oM := (AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm))
    (manifoldMorseIndex_circleCosTwoMaxCrit_eq_finrank hδ r j)
  have hη := 𝔬.augmentationSign_mul_self (R := R) (manifoldMorseIndex_circleCosTwoMinCrit hδ r i)
  rw [signedMorseBoundaryCoeff_circleCosTwo hδ hX 𝔬 i j]
  split_ifs <;> push_cast <;>
    linear_combination hη + (𝔬.augmentationSign (circleCosTwoMinCrit δ r i) : R) ^ 2 * hε

/-- **The fundamental chain of the circle is a cycle at `q₀`.** For `δ > 0`, every adapted
pseudo-gradient, all orientation data and every orientation `oS` of the circle, the boundary
coefficients `cⱼ` from the two maxima `pⱼ` to the minimum `q₀` satisfy `σ₀ c₀ + σ₁ c₁ = 0`, for
the fundamental signs `σⱼ`: this is the coefficient of `q₀` in the boundary of the fundamental
cycle. -/
theorem fundamentalSign_mul_signedMorseBoundaryCoeff_add_circleCosTwo (hδ : 0 < δ)
    (hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X)
    (𝔬 : MorseOrientation (circleCosTwo δ r) X)
    (oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ)))
    (hf : IsMorse 𝓘(ℝ) (circleCosTwo δ r)) (R : Type*) [Ring R] :
    (hX.fundamentalSign 𝔬 oS (circleCosTwoMaxCrit δ r 0) : R) *
        hX.signedMorseBoundaryCoeff 𝔬 (circleCosTwoMaxCrit δ r 0) (circleCosTwoMinCrit δ r 0) +
      (hX.fundamentalSign 𝔬 oS (circleCosTwoMaxCrit δ r 1) : R) *
        hX.signedMorseBoundaryCoeff 𝔬 (circleCosTwoMaxCrit δ r 1) (circleCosTwoMinCrit δ r 0) =
      0 := by
  have h := congrArg (· (circleCosTwoMinCrit δ r 0))
    (IsMorseSmale.signedMorseBoundary_signedMorseFundamentalChain (𝔬 := 𝔬) (oM := oS) hf (R := R)
      (hX.isMorseSmale_of_finrank_eq_one hf (finrank_self ℝ)))
  simpa [signedMorseFundamentalChain_circleCosTwo hδ hX 𝔬 oS hf R,
    signedMorseBoundary_single_apply] using h

/-- **The boundary of a maximum of the circle.** For `δ > 0`, every adapted pseudo-gradient and
all orientation data, the integral Morse boundary of the maximum `p_j` is the combination of the two
minima `q_0` and `q_1` with the boundary coefficients from `p_j`. -/
theorem signedMorseBoundary_single_circleCosTwoMaxCrit (hδ : 0 < δ)
    (hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X)
    (𝔬 : MorseOrientation (circleCosTwo δ r) X) (hf : IsMorse 𝓘(ℝ) (circleCosTwo δ r))
    (R : Type*) [Ring R] (j : Fin 2) :
    hX.signedMorseBoundary 𝔬 hf R (Finsupp.single (circleCosTwoMaxCrit δ r j) 1) =
      Finsupp.single (circleCosTwoMinCrit δ r 0)
          (hX.signedMorseBoundaryCoeff 𝔬 (circleCosTwoMaxCrit δ r j)
            (circleCosTwoMinCrit δ r 0) : R) +
        Finsupp.single (circleCosTwoMinCrit δ r 1)
          (hX.signedMorseBoundaryCoeff 𝔬 (circleCosTwoMaxCrit δ r j)
            (circleCosTwoMinCrit δ r 1) : R) := by
  ext x
  obtain ⟨i, rfl | rfl⟩ := exists_eq_circleCosTwoMaxCrit_or_eq_circleCosTwoMinCrit hδ.ne' r x
  · rw [signedMorseBoundary_single_apply, signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one
      (by rw [manifoldMorseIndex_circleCosTwoMaxCrit hδ, manifoldMorseIndex_circleCosTwoMaxCrit hδ];
          omega)]
    simp
  · fin_cases i <;> simp

/-! ### The integral Morse homology of the circle -/

end IsAdaptedPseudoGradient

/-- The maxima `p_0` and `p_1` enumerate the critical points of index `1`. -/
noncomputable def circleCosTwoMaxEquiv (hδ : 0 < δ) (r : ℝ) :
    Fin 2 ≃ {p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 1} :=
  Equiv.ofBijective
    (fun j ↦ ⟨circleCosTwoMaxCrit δ r j, manifoldMorseIndex_circleCosTwoMaxCrit hδ r j⟩)
    ⟨fun _ _ h ↦ (circleCosTwoMaxCrit_inj δ r).1 (congrArg Subtype.val h), fun p ↦ by
      obtain ⟨j, hj⟩ :=
        exists_eq_circleCosTwoMax_of_manifoldMorseIndex_eq_one hδ r p.val.property p.property
      exact ⟨j, Subtype.ext (Subtype.ext (by rw [coe_circleCosTwoMaxCrit, hj]))⟩⟩

/-- The minima `q_0` and `q_1` enumerate the critical points of index `0`. -/
noncomputable def circleCosTwoMinEquiv (hδ : 0 < δ) (r : ℝ) :
    Fin 2 ≃ {p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 0} :=
  Equiv.ofBijective
    (fun j ↦ ⟨circleCosTwoMinCrit δ r j, manifoldMorseIndex_circleCosTwoMinCrit hδ r j⟩)
    ⟨fun _ _ h ↦ (circleCosTwoMinCrit_inj δ r).1 (congrArg Subtype.val h), fun p ↦ by
      obtain ⟨j, hj⟩ :=
        exists_eq_circleCosTwoMin_of_manifoldMorseIndex_eq_zero hδ r p.val.property p.property
      exact ⟨j, Subtype.ext (Subtype.ext (by rw [coe_circleCosTwoMinCrit, hj]))⟩⟩

/-- The enumeration `TauCeti.circleCosTwoMaxEquiv` sends `j` to the maximum `p_j`. -/
theorem circleCosTwoMaxEquiv_apply (hδ : 0 < δ) (j : Fin 2) :
    circleCosTwoMaxEquiv hδ r j =
      ⟨circleCosTwoMaxCrit δ r j, manifoldMorseIndex_circleCosTwoMaxCrit hδ r j⟩ :=
  (rfl)

/-- The enumeration `TauCeti.circleCosTwoMinEquiv` sends `i` to the minimum `q_i`. -/
theorem circleCosTwoMinEquiv_apply (hδ : 0 < δ) (i : Fin 2) :
    circleCosTwoMinEquiv hδ r i =
      ⟨circleCosTwoMinCrit δ r i, manifoldMorseIndex_circleCosTwoMinCrit hδ r i⟩ :=
  (rfl)

/-- The real number `r + j π` lifts the maximum `p_j`. -/
theorem coe_add_mul_pi_eq_circleCosTwoMaxEquiv (hδ : 0 < δ) (j : Fin 2) :
    ((r + (j : ℕ) * π : ℝ) : AddCircle (2 * π)) = (circleCosTwoMaxEquiv hδ r j).val.val := by
  rw [circleCosTwoMaxEquiv_apply, coe_circleCosTwoMaxCrit, circleCosTwoMax_def]

namespace IsAdaptedPseudoGradient

/-- **The graded boundary of a maximum of the circle.** For `δ > 0`, every adapted pseudo-gradient
and all orientation data, the graded integral Morse boundary of the maximum `p_j`, with
coefficients in any ring, is `-ε_j η_j q_j + ε_j η_{j + 1} q_{j + 1}`, where `ε_j` is the
fundamental sign of `p_j` for the positive orientation of the circle and `η_i` is the augmentation
sign of `q_i`. -/
theorem signedMorseBoundaryAt_single_circleCosTwoMaxEquiv (hδ : 0 < δ)
    (hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X)
    (𝔬 : MorseOrientation (circleCosTwo δ r) X) (hf : IsMorse 𝓘(ℝ) (circleCosTwo δ r))
    (R : Type*) [Ring R] (j : Fin 2) :
    hX.signedMorseBoundaryAt 𝔬 hf R 0 (Finsupp.single (circleCosTwoMaxEquiv hδ r j) 1) =
      Finsupp.single (circleCosTwoMinEquiv hδ r j) (-(hX.fundamentalSign 𝔬
          ((AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm))
          (circleCosTwoMaxCrit δ r j) * 𝔬.augmentationSign (circleCosTwoMinCrit δ r j) : ℤ) : R) +
        Finsupp.single (circleCosTwoMinEquiv hδ r (j + 1)) ((hX.fundamentalSign 𝔬
          ((AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm))
          (circleCosTwoMaxCrit δ r j) *
            𝔬.augmentationSign (circleCosTwoMinCrit δ r (j + 1)) : ℤ) : R) := by
  ext q
  obtain ⟨i, rfl⟩ := (circleCosTwoMinEquiv hδ r).surjective q
  rw [signedMorseBoundaryAt_single_apply, add_apply, Finsupp.single_apply, Finsupp.single_apply]
  simp only [(circleCosTwoMinEquiv hδ r).injective.eq_iff]
  rw [circleCosTwoMaxEquiv_apply, circleCosTwoMinEquiv_apply,
    signedMorseBoundaryCoeff_circleCosTwo hδ hX 𝔬]
  fin_cases i <;> fin_cases j <;> simp

/-- A chain of index `1` is the sum of its terms at the two maxima. -/
private theorem eq_single_add_single_circleCosTwoMaxEquiv {R : Type*} [Ring R] (hδ : 0 < δ)
    (c : {p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 1} →₀ R) :
    c = Finsupp.single (circleCosTwoMaxEquiv hδ r 0) (c (circleCosTwoMaxEquiv hδ r 0)) +
      Finsupp.single (circleCosTwoMaxEquiv hδ r 1) (c (circleCosTwoMaxEquiv hδ r 1)) := by
  ext p
  obtain ⟨j, rfl⟩ := (circleCosTwoMaxEquiv hδ r).surjective p
  fin_cases j <;> simp [(circleCosTwoMaxEquiv hδ r).injective.eq_iff]

section Homology

variable {R : Type*} [Ring R] {hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X}
  {𝔬 : MorseOrientation (circleCosTwo δ r) X} {hf : IsMorse 𝓘(ℝ) (circleCosTwo δ r)}

/-- The graded integral differential of the circle on a chain of index `1`, at the minimum `q_i`:
`(∂ c)(q_i) = ∑ j, c(p_j) [∂ p_j : q_i]`. -/
private theorem signedMorseBoundaryAt_zero_apply_circleCosTwoMinEquiv_eq_sum (hδ : 0 < δ)
    (c : {p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 1} →₀ R) (i : Fin 2) :
    hX.signedMorseBoundaryAt 𝔬 hf R 0 c (circleCosTwoMinEquiv hδ r i) =
      ∑ j : Fin 2, c (circleCosTwoMaxEquiv hδ r j) *
        (hX.signedMorseBoundaryCoeff 𝔬 (circleCosTwoMaxCrit δ r j) (circleCosTwoMinCrit δ r i) :
          R) := by
  conv_lhs => rw [eq_single_add_single_circleCosTwoMaxEquiv hδ c]
  rw [map_add, add_apply, signedMorseBoundaryAt_single_apply,
    signedMorseBoundaryAt_single_apply, Fin.sum_univ_two]
  simp only [circleCosTwoMaxEquiv_apply, circleCosTwoMinEquiv_apply]

/-- The graded integral differential of the circle at the minimum `q_i`, in normal form:
`(∂ c)(q_i) = (c(p_{i + 1}) ε_{i + 1} - c(p_i) ε_i) η_i`. -/
private theorem signedMorseBoundaryAt_zero_apply_circleCosTwoMinEquiv_eq_sub_mul (hδ : 0 < δ)
    (c : {p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 1} →₀ R) (i : Fin 2) :
    hX.signedMorseBoundaryAt 𝔬 hf R 0 c (circleCosTwoMinEquiv hδ r i) =
      (c (circleCosTwoMaxEquiv hδ r (i + 1)) * (hX.fundamentalSign 𝔬
          ((AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm))
          (circleCosTwoMaxCrit δ r (i + 1)) : R) -
        c (circleCosTwoMaxEquiv hδ r i) * (hX.fundamentalSign 𝔬
          ((AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm))
          (circleCosTwoMaxCrit δ r i) : R)) *
        (𝔬.augmentationSign (circleCosTwoMinCrit δ r i) : R) := by
  rw [signedMorseBoundaryAt_zero_apply_circleCosTwoMinEquiv_eq_sum, Fin.sum_univ_two,
    signedMorseBoundaryCoeff_circleCosTwo hδ hX 𝔬, signedMorseBoundaryCoeff_circleCosTwo hδ hX 𝔬]
  match i with
  | 0 =>
    rw [ite_eq_left rfl, ite_eq_right zero_ne_one, zero_add]
    push_cast
    noncomm_ring
  | 1 =>
    rw [ite_eq_right one_ne_zero, ite_eq_left rfl]
    simp only [Fin.reduceAdd]
    push_cast
    noncomm_ring

/-- A chain of index `0` vanishes when it vanishes at both minima. -/
private theorem eq_zero_of_forall_circleCosTwoMinEquiv (hδ : 0 < δ)
    {c : {p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 0} →₀ R}
    (h : ∀ i, c (circleCosTwoMinEquiv hδ r i) = 0) : c = 0 := by
  ext q
  obtain ⟨i, rfl⟩ := (circleCosTwoMinEquiv hδ r).surjective q
  exact h i

/-- **The cycles of degree one of the circle.** For `δ > 0`, every adapted pseudo-gradient and
every choice of orientations, a chain `c` of index `1` with coefficients in a ring `R` is an
integral Morse cycle exactly when `c(p₀) ε₀ = c(p₁) ε₁`, where `ε_j = ±1` is the fundamental sign
of the maximum `p_j` for the positive orientation of the circle. So the cycles are the multiples of
`ε₀ p₀ + ε₁ p₁`. -/
theorem signedMorseBoundaryAt_zero_circleCosTwo_eq_zero_iff (hδ : 0 < δ)
    (c : {p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 1} →₀ R) :
    hX.signedMorseBoundaryAt 𝔬 hf R 0 c = 0 ↔
      c ⟨circleCosTwoMaxCrit δ r 0, manifoldMorseIndex_circleCosTwoMaxCrit hδ r 0⟩ *
          (hX.fundamentalSign 𝔬
            ((AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm))
            (circleCosTwoMaxCrit δ r 0) : R) =
        c ⟨circleCosTwoMaxCrit δ r 1, manifoldMorseIndex_circleCosTwoMaxCrit hδ r 1⟩ *
          (hX.fundamentalSign 𝔬
            ((AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm))
            (circleCosTwoMaxCrit δ r 1) : R) := by
  -- The sign `η_i = ±1` is a unit, so it cancels from `(∂ c)(q_i) = (⋯) η_i = 0`.
  have hcancel (i : Fin 2) (x : R) :
      x * (𝔬.augmentationSign (circleCosTwoMinCrit δ r i) : R) = 0 ↔ x = 0 :=
    have hη := 𝔬.augmentationSign_mul_self (R := R) (manifoldMorseIndex_circleCosTwoMinCrit hδ r i)
    (Units.mk _ _ hη hη).isUnit.mul_left_eq_zero
  -- The chain `∂ c` vanishes exactly when it vanishes at both minima.
  have hzero : hX.signedMorseBoundaryAt 𝔬 hf R 0 c = 0 ↔
      ∀ i, hX.signedMorseBoundaryAt 𝔬 hf R 0 c (circleCosTwoMinEquiv hδ r i) = 0 :=
    ⟨fun h i ↦ by rw [h, zero_apply], eq_zero_of_forall_circleCosTwoMinEquiv hδ⟩
  rw [hzero, Fin.forall_fin_two, ← circleCosTwoMaxEquiv_apply hδ 0,
    ← circleCosTwoMaxEquiv_apply hδ 1]
  simp only [signedMorseBoundaryAt_zero_apply_circleCosTwoMinEquiv_eq_sub_mul, hcancel, zero_add,
    Fin.reduceAdd, sub_eq_zero, eq_comm (a := c (circleCosTwoMaxEquiv hδ r 1) * _), and_self]

/-- **`H₁` of the circle is `R`.** For `δ > 0`, every adapted pseudo-gradient, every choice of
orientations and every ring `R` of coefficients, the integral Morse homology of
`θ ↦ δ cos (2 (θ - r))` in degree `1` is isomorphic to `R`. -/
theorem nonempty_linearEquiv_homology_one_signedMorseComplex_circleCosTwo (hδ : 0 < δ)
    (hMS : hX.IsMorseSmale) :
    Nonempty ((hMS.signedMorseComplex 𝔬 hf R).homology 1 ≃ₗ[R] R) := by
  set oM := (AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm)
  set K := hMS.signedMorseComplex 𝔬 hf R
  set ε : Fin 2 → R := fun j ↦ (hX.fundamentalSign 𝔬 oM (circleCosTwoMaxCrit δ r j) : R)
  have hε (j : Fin 2) : ε j * ε j = 1 :=
    fundamentalSign_mul_self (manifoldMorseIndex_circleCosTwoMaxCrit_eq_finrank hδ r j)
  -- The fundamental cycle `z = ε₀ p₀ + ε₁ p₁` spans the cycles, freely.
  set z := Finsupp.single (circleCosTwoMaxEquiv hδ r 0) (ε 0) +
    Finsupp.single (circleCosTwoMaxEquiv hδ r 1) (ε 1)
  have hz (j : Fin 2) : z (circleCosTwoMaxEquiv hδ r j) = ε j := by
    fin_cases j <;> simp [z, (circleCosTwoMaxEquiv hδ r).injective.eq_iff]
  set φ := LinearMap.toSpanSingleton R _ z
  have hφ : Injective φ := fun a b hab ↦ by
    have h := congrArg (fun c ↦ c (circleCosTwoMaxEquiv hδ r 0) * ε 0) hab
    simpa [φ, hz, mul_assoc, hε] using h
  have hrange : LinearMap.range φ = LinearMap.ker (hX.signedMorseBoundaryAt 𝔬 hf R 0) := by
    ext c
    rw [LinearMap.mem_range, LinearMap.mem_ker,
      signedMorseBoundaryAt_zero_circleCosTwo_eq_zero_iff hδ, ← circleCosTwoMaxEquiv_apply hδ 0,
      ← circleCosTwoMaxEquiv_apply hδ 1]
    constructor
    · rintro ⟨a, rfl⟩
      have h : φ a (circleCosTwoMaxEquiv hδ r 0) * ε 0 =
          φ a (circleCosTwoMaxEquiv hδ r 1) * ε 1 := by
        simp [φ, hz, mul_assoc, hε]
      simpa only [ε] using h
    · intro h
      have h' : c (circleCosTwoMaxEquiv hδ r 0) * ε 0 = c (circleCosTwoMaxEquiv hδ r 1) * ε 1 := by
        simpa only [ε] using h
      refine ⟨c (circleCosTwoMaxEquiv hδ r 0) * ε 0, ?_⟩
      ext p
      obtain ⟨j, rfl⟩ := (circleCosTwoMaxEquiv hδ r).surjective p
      match j with
      | 0 => simp [φ, hz, mul_assoc, hε]
      | 1 =>
        simp only [φ, LinearMap.toSpanSingleton_apply, smul_apply, smul_eq_mul]
        rw [hz, h', mul_assoc, hε, mul_one]
  -- In degree `1` the homology is the kernel of `∂`, since there are no chains of index `2`.
  have hd21 : K.d 2 1 = 0 :=
    (hMS.isZero_signedMorseComplex_X_of_finrank_lt (by simp : finrank ℝ ℝ < 2)).eq_of_src _ _
  have hg : ∀ j, j = 0 → LinearMap.ker (K.d 1 j).hom =
      LinearMap.ker (hX.signedMorseBoundaryAt 𝔬 hf R 0) := by
    rintro j rfl
    exact congrArg LinearMap.ker (LinearMap.ext (hMS.signedMorseComplex_d_apply 0))
  have e₁ := K.homologyLinearEquivKerOfIncomingDEqZero (by simp) rfl hd21
  have e₂ := LinearEquiv.ofEq (LinearMap.ker (K.d 1 ((ComplexShape.down ℕ).next 1)).hom)
    (LinearMap.range φ) ((hg _ (ChainComplex.next_nat_succ 0)).trans hrange.symm)
  exact ⟨e₁.trans (e₂.trans (LinearEquiv.ofInjective φ hφ).symm)⟩

/-- **The boundaries of degree zero of the circle.** For `δ > 0`, every adapted pseudo-gradient
and every choice of orientations, a chain `c` of index `0` with coefficients in a ring `R` is an
integral Morse boundary exactly when its signed augmentation `c(q₀) η₀ + c(q₁) η₁` vanishes, where
`η_i = ±1` is the augmentation sign of the minimum `q_i`. -/
theorem mem_range_signedMorseBoundaryAt_zero_circleCosTwo_iff (hδ : 0 < δ)
    (c : {p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 0} →₀ R) :
    c ∈ LinearMap.range (hX.signedMorseBoundaryAt 𝔬 hf R 0) ↔
      c ⟨circleCosTwoMinCrit δ r 0, manifoldMorseIndex_circleCosTwoMinCrit hδ r 0⟩ *
          (𝔬.augmentationSign (circleCosTwoMinCrit δ r 0) : R) +
        c ⟨circleCosTwoMinCrit δ r 1, manifoldMorseIndex_circleCosTwoMinCrit hδ r 1⟩ *
          (𝔬.augmentationSign (circleCosTwoMinCrit δ r 1) : R) = 0 := by
  rw [LinearMap.mem_range, ← circleCosTwoMinEquiv_apply hδ 0, ← circleCosTwoMinEquiv_apply hδ 1]
  set oM := (AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm)
  set ε : Fin 2 → R := fun j ↦ (hX.fundamentalSign 𝔬 oM (circleCosTwoMaxCrit δ r j) : R)
  set η : Fin 2 → R := fun i ↦ (𝔬.augmentationSign (circleCosTwoMinCrit δ r i) : R)
  have hε (j : Fin 2) : ε j * ε j = 1 :=
    fundamentalSign_mul_self (manifoldMorseIndex_circleCosTwoMaxCrit_eq_finrank hδ r j)
  have hη (i : Fin 2) : η i * η i = 1 :=
    𝔬.augmentationSign_mul_self (manifoldMorseIndex_circleCosTwoMinCrit hδ r i)
  have hD (b) (i : Fin 2) : hX.signedMorseBoundaryAt 𝔬 hf R 0 b (circleCosTwoMinEquiv hδ r i) =
      (b (circleCosTwoMaxEquiv hδ r (i + 1)) * ε (i + 1) -
        b (circleCosTwoMaxEquiv hδ r i) * ε i) * η i :=
    signedMorseBoundaryAt_zero_apply_circleCosTwoMinEquiv_eq_sub_mul hδ b i
  -- The augmentation, in terms of the signs `η i`. `set` cannot fold the casts
  -- `(𝔬.augmentationSign (circleCosTwoMinCrit δ r i) : R)` into `η i` here, since they are
  -- beta-instances of the lambda defining `η` rather than syntactic occurrences of it, so we fold
  -- them by `change`, which holds by unfolding the local definition `η`.
  change _ ↔ c (circleCosTwoMinEquiv hδ r 0) * η 0 + c (circleCosTwoMinEquiv hδ r 1) * η 1 = 0
  constructor
  · -- The augmentation of a boundary vanishes.
    rintro ⟨b, rfl⟩
    simp only [hD, zero_add, Fin.reduceAdd, mul_assoc, hη, mul_one, sub_add_sub_cancel, sub_self]
  · -- If `c(q₀) η₀ + c(q₁) η₁ = 0`, then `c` is the boundary of `c(q₀) η₀ ε₁ p₁`.
    intro h
    refine ⟨Finsupp.single (circleCosTwoMaxEquiv hδ r 1) (c (circleCosTwoMinEquiv hδ r 0) *
      η 0 * ε 1), ?_⟩
    ext q
    obtain ⟨i, rfl⟩ := (circleCosTwoMinEquiv hδ r).surjective q
    rw [hD]
    match i with
    | 0 =>
      simp only [zero_add, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne ((circleCosTwoMaxEquiv hδ r).injective.ne zero_ne_one), zero_mul,
        sub_zero, mul_assoc, hε, mul_one, hη]
    | 1 =>
      have h' : c (circleCosTwoMinEquiv hδ r 1) =
          -(c (circleCosTwoMinEquiv hδ r 0) * η 0) * η 1 := by
        rw [← eq_neg_of_add_eq_zero_right h, mul_assoc, hη, mul_one]
      simp only [h', Fin.reduceAdd, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne ((circleCosTwoMaxEquiv hδ r).injective.ne zero_ne_one), zero_mul,
        zero_sub, mul_assoc, hε, mul_one, neg_mul]

/-- **`H₀` of the circle is `R`.** For `δ > 0`, every adapted pseudo-gradient, every choice of
orientations and every ring `R` of coefficients, the integral Morse homology of
`θ ↦ δ cos (2 (θ - r))` in degree `0` is isomorphic to `R`. The boundaries are described by
`mem_range_signedMorseBoundaryAt_zero_circleCosTwo_iff`. -/
theorem nonempty_linearEquiv_homology_zero_signedMorseComplex_circleCosTwo (hδ : 0 < δ)
    (hMS : hX.IsMorseSmale) :
    Nonempty ((hMS.signedMorseComplex 𝔬 hf R).homology 0 ≃ₗ[R] R) := by
  set K := hMS.signedMorseComplex 𝔬 hf R
  set η : Fin 2 → R := fun i ↦ (𝔬.augmentationSign (circleCosTwoMinCrit δ r i) : R)
  have hη (i : Fin 2) : η i * η i = 1 :=
    𝔬.augmentationSign_mul_self (manifoldMorseIndex_circleCosTwoMinCrit hδ r i)
  -- The augmentation `ψ c = c(q₀) η₀ + c(q₁) η₁` is onto, with kernel the boundaries.
  let ψ : ({p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 0} →₀ R) →ₗ[R] R :=
    LinearMap.mulRight R (η 0) ∘ₗ FunLike.evalLinearMap R (_ →₀ R) (circleCosTwoMinEquiv hδ r 0) +
      LinearMap.mulRight R (η 1) ∘ₗ FunLike.evalLinearMap R (_ →₀ R) (circleCosTwoMinEquiv hδ r 1)
  have hψ : Surjective ψ := fun a ↦ ⟨Finsupp.single (circleCosTwoMinEquiv hδ r 0) (a * η 0), by
    simp [ψ, (circleCosTwoMinEquiv hδ r).injective.eq_iff, mul_assoc, hη]⟩
  have hexact : Function.Exact (hX.signedMorseBoundaryAt 𝔬 hf R 0) ψ := fun c ↦ by
    rw [← LinearMap.coe_range, SetLike.mem_coe,
      mem_range_signedMorseBoundaryAt_zero_circleCosTwo_iff hδ]
    simp [ψ, η, circleCosTwoMinEquiv_apply]
  -- In degree `0` the homology is the cokernel of `∂`.
  have hd : (K.d (0 + 1) 0).hom = hX.signedMorseBoundaryAt 𝔬 hf R 0 :=
    LinearMap.ext (hMS.signedMorseComplex_d_apply 0)
  rw [← hd, ← ChainComplex.prev ℕ 0] at hexact
  exact ⟨(K.homologyLinearEquivQuotOfOutgoingDEqZero rfl ChainComplex.next_nat_zero
    (K.shape 0 0 (by simp))).trans (hexact.linearEquivOfSurjective hψ)⟩

/-- **Morphisms out of the integral Morse complex of the circle are determined on the critical
points.** For `δ > 0`, two morphisms from the integral Morse complex of `θ ↦ δ cos (2 (θ - r))` to a
chain complex of `R`-modules agree when they agree on the minima `q_i` in degree `0` and on the
maxima `p_j` in degree `1`: there are no other critical points, and no chains of higher index. -/
theorem signedMorseComplex_circleCosTwo_hom_ext (hδ : 0 < δ)
    {hMS : hX.IsMorseSmale}
    {C : ChainComplex (ModuleCat R) ℕ} {F G : hMS.signedMorseComplex 𝔬 hf R ⟶ C}
    (h₀ : ∀ i, (F.f 0).hom (Finsupp.single
        ⟨circleCosTwoMinCrit δ r i, manifoldMorseIndex_circleCosTwoMinCrit hδ r i⟩ 1) =
      (G.f 0).hom (Finsupp.single
        ⟨circleCosTwoMinCrit δ r i, manifoldMorseIndex_circleCosTwoMinCrit hδ r i⟩ 1))
    (h₁ : ∀ j, (F.f 1).hom (Finsupp.single
        ⟨circleCosTwoMaxCrit δ r j, manifoldMorseIndex_circleCosTwoMaxCrit hδ r j⟩ 1) =
      (G.f 1).hom (Finsupp.single
        ⟨circleCosTwoMaxCrit δ r j, manifoldMorseIndex_circleCosTwoMaxCrit hδ r j⟩ 1)) :
    F = G := by
  ext n : 1
  match n with
  | 0 =>
    refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun p ↦ LinearMap.ext_ring ?_)
    obtain ⟨i, hi⟩ :=
      exists_eq_circleCosTwoMin_of_manifoldMorseIndex_eq_zero hδ r p.val.property p.property
    obtain rfl : p = ⟨circleCosTwoMinCrit δ r i, manifoldMorseIndex_circleCosTwoMinCrit hδ r i⟩ :=
      Subtype.ext (Subtype.ext (by rw [coe_circleCosTwoMinCrit, hi]))
    exact h₀ i
  | 1 =>
    refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun p ↦ LinearMap.ext_ring ?_)
    obtain ⟨j, hj⟩ :=
      exists_eq_circleCosTwoMax_of_manifoldMorseIndex_eq_one hδ r p.val.property p.property
    obtain rfl : p = ⟨circleCosTwoMaxCrit δ r j, manifoldMorseIndex_circleCosTwoMaxCrit hδ r j⟩ :=
      Subtype.ext (Subtype.ext (by rw [coe_circleCosTwoMaxCrit, hj]))
    exact h₁ j
  | n + 2 =>
    -- There are no chains of index `n + 2`.
    exact (hMS.isZero_signedMorseComplex_X_of_finrank_lt (by simp)).eq_of_src _ _

/-! ### The exchange of the critical points and the chain homotopy `K = -I` -/

/-- The exchange `p_j ↦ p_{j + 1}` of the two maxima. -/
private noncomputable def circleCosTwoMaxSwap (hδ : 0 < δ) (r : ℝ) :
    {p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 1} ≃
    {p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 1} :=
  (circleCosTwoMaxEquiv hδ r).permCongr (Equiv.addRight 1)

/-- The exchange `q_i ↦ q_{i + 1}` of the two minima. -/
private noncomputable def circleCosTwoMinSwap (hδ : 0 < δ) (r : ℝ) :
    {p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 0} ≃
    {p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 0} :=
  (circleCosTwoMinEquiv hδ r).permCongr (Equiv.addRight 1)

private theorem circleCosTwoMaxSwap_apply (hδ : 0 < δ) (j : Fin 2) :
    circleCosTwoMaxSwap hδ r (circleCosTwoMaxEquiv hδ r j) =
      circleCosTwoMaxEquiv hδ r (j + 1) := by
  simp [circleCosTwoMaxSwap, Equiv.permCongr_apply]

private theorem circleCosTwoMinSwap_apply (hδ : 0 < δ) (i : Fin 2) :
    circleCosTwoMinSwap hδ r (circleCosTwoMinEquiv hδ r i) =
      circleCosTwoMinEquiv hδ r (i + 1) := by
  simp [circleCosTwoMinSwap, Equiv.permCongr_apply]

private theorem circleCosTwoMaxSwap_symm_apply (hδ : 0 < δ) (j : Fin 2) :
    (circleCosTwoMaxSwap hδ r).symm (circleCosTwoMaxEquiv hδ r j) =
      circleCosTwoMaxEquiv hδ r (j + 1) := by
  rw [Equiv.symm_apply_eq, circleCosTwoMaxSwap_apply]
  fin_cases j <;> rfl

private theorem circleCosTwoMinSwap_symm_apply (hδ : 0 < δ) (i : Fin 2) :
    (circleCosTwoMinSwap hδ r).symm (circleCosTwoMinEquiv hδ r i) =
      circleCosTwoMinEquiv hδ r (i + 1) := by
  rw [Equiv.symm_apply_eq, circleCosTwoMinSwap_apply]
  fin_cases i <;> rfl

/-- The map `q_i ↦ -p_i` from the chains of index `0` to those of index `1`. -/
private noncomputable def circleCosTwoHomotopyMap (hδ : 0 < δ) (r : ℝ) :
    ({p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 0} →₀ R) →ₗ[R]
    ({p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 1} →₀ R) :=
  -(Finsupp.domLCongr
    ((circleCosTwoMinEquiv hδ r).symm.trans (circleCosTwoMaxEquiv hδ r))).toLinearMap

private theorem circleCosTwoHomotopyMap_apply (hδ : 0 < δ)
    (c : {p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 0} →₀ R) (j : Fin 2) :
    circleCosTwoHomotopyMap hδ r c (circleCosTwoMaxEquiv hδ r j) =
      -c (circleCosTwoMinEquiv hδ r j) := by
  simp [circleCosTwoHomotopyMap, Finsupp.domLCongr_apply]

private theorem circleCosTwoHomotopyMap_single (hδ : 0 < δ) (i : Fin 2) (a : R) :
    circleCosTwoHomotopyMap hδ r (Finsupp.single (circleCosTwoMinEquiv hδ r i) a) =
      Finsupp.single (circleCosTwoMaxEquiv hδ r i) (-a) := by
  simp [circleCosTwoHomotopyMap]

variable (hδ : 0 < δ)
  (hMS : hX.IsMorseSmale)
  (hD : ∀ i j : Fin 2, hX.signedMorseBoundaryCoeff 𝔬 (circleCosTwoMaxCrit δ r j)
    (circleCosTwoMinCrit δ r i) = if i = j then 1 else -1)

include hD in
/-- When the differential is `I - S`, `(∂ c)(q_i) = c(p_i) - c(p_{i + 1})`. -/
private theorem signedMorseBoundaryAt_zero_apply_circleCosTwoMinEquiv_of_eq_ite
    (c : {p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 1} →₀ R) (i : Fin 2) :
    hX.signedMorseBoundaryAt 𝔬 hf R 0 c (circleCosTwoMinEquiv hδ r i) =
      c (circleCosTwoMaxEquiv hδ r i) - c (circleCosTwoMaxEquiv hδ r (i + 1)) := by
  rw [signedMorseBoundaryAt_zero_apply_circleCosTwoMinEquiv_eq_sum, Fin.sum_univ_two, hD, hD]
  fin_cases i <;> simp <;> abel

include hD in
/-- `∂ ∘ S = S ∘ ∂` on chains of index `1`, when the differential is `I - S`. -/
private theorem signedMorseBoundaryAt_zero_comp_domLCongr_circleCosTwoMaxSwap :
    hX.signedMorseBoundaryAt 𝔬 hf R 0 ∘ₗ
        (Finsupp.domLCongr (R := R) (M := R) (circleCosTwoMaxSwap hδ r)).toLinearMap =
      (Finsupp.domLCongr (R := R) (M := R) (circleCosTwoMinSwap hδ r)).toLinearMap ∘ₗ
        hX.signedMorseBoundaryAt 𝔬 hf R 0 := by
  refine LinearMap.ext fun c ↦ Finsupp.ext fun q ↦ ?_
  obtain ⟨i, rfl⟩ := (circleCosTwoMinEquiv hδ r).surjective q
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Finsupp.domLCongr_apply,
    Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, circleCosTwoMinSwap_symm_apply,
    signedMorseBoundaryAt_zero_apply_circleCosTwoMinEquiv_of_eq_ite hδ hD,
    circleCosTwoMaxSwap_symm_apply]

include hD in
/-- `D K + I = S` on chains of index `0`, when the differential is `D = I - S` and `K = -I`. -/
private theorem signedMorseBoundaryAt_zero_comp_circleCosTwoHomotopyMap_add_id :
    hX.signedMorseBoundaryAt 𝔬 hf R 0 ∘ₗ circleCosTwoHomotopyMap hδ r + LinearMap.id =
      (Finsupp.domLCongr (R := R) (M := R) (circleCosTwoMinSwap hδ r)).toLinearMap := by
  refine LinearMap.ext fun c ↦ Finsupp.ext fun q ↦ ?_
  obtain ⟨i, rfl⟩ := (circleCosTwoMinEquiv hδ r).surjective q
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, add_apply,
    LinearEquiv.coe_toLinearMap, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_apply,
    circleCosTwoMinSwap_symm_apply,
    signedMorseBoundaryAt_zero_apply_circleCosTwoMinEquiv_of_eq_ite hδ hD,
    circleCosTwoHomotopyMap_apply]
  abel

include hD in
/-- `K D + I = S` on chains of index `1`, when the differential is `D = I - S` and `K = -I`. -/
private theorem circleCosTwoHomotopyMap_comp_signedMorseBoundaryAt_zero_add_id :
    circleCosTwoHomotopyMap hδ r ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf R 0 + LinearMap.id =
      (Finsupp.domLCongr (R := R) (M := R) (circleCosTwoMaxSwap hδ r)).toLinearMap := by
  refine LinearMap.ext fun c ↦ Finsupp.ext fun p ↦ ?_
  obtain ⟨j, rfl⟩ := (circleCosTwoMaxEquiv hδ r).surjective p
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, add_apply,
    LinearEquiv.coe_toLinearMap, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_apply,
    circleCosTwoMaxSwap_symm_apply, circleCosTwoHomotopyMap_apply,
    signedMorseBoundaryAt_zero_apply_circleCosTwoMinEquiv_of_eq_ite hδ hD]
  abel

variable (R 𝔬 hf) in
/-- The degree-`n` component of `circleCosTwoExchange`. -/
private noncomputable def circleCosTwoExchangeF :
    (n : ℕ) → (hMS.signedMorseComplex 𝔬 hf R).X n ⟶ (hMS.signedMorseComplex 𝔬 hf R).X n
  | 0 => ModuleCat.ofHom (Finsupp.domLCongr (circleCosTwoMinSwap hδ r)).toLinearMap
  | 1 => ModuleCat.ofHom (Finsupp.domLCongr (circleCosTwoMaxSwap hδ r)).toLinearMap
  | _ + 2 => CategoryTheory.CategoryStruct.id _

variable (R 𝔬 hf) in
/-- The components of `circleCosTwoExchangeHomotopy`: `K = -I` from degree `0` to degree `1`,
and `0` otherwise. -/
private noncomputable def circleCosTwoExchangeHomotopyHom :
    (i j : ℕ) → (hMS.signedMorseComplex 𝔬 hf R).X i ⟶ (hMS.signedMorseComplex 𝔬 hf R).X j
  | 0, 1 => ModuleCat.ofHom (circleCosTwoHomotopyMap hδ r)
  | _, _ => 0

/-- The differential from degree `1` to degree `0`, as a linear map, is the graded boundary. -/
private theorem signedMorseComplex_d_one_zero_hom :
    ((hMS.signedMorseComplex 𝔬 hf R).d 1 0).hom = hX.signedMorseBoundaryAt 𝔬 hf R 0 :=
  LinearMap.ext (hMS.signedMorseComplex_d_apply 0)

/-- In degree `0`, `circleCosTwoExchangeF` is the exchange of the minima. -/
private theorem circleCosTwoExchangeF_zero_hom :
    (circleCosTwoExchangeF R 𝔬 hf hδ hMS 0).hom =
      (Finsupp.domLCongr (R := R) (M := R) (circleCosTwoMinSwap hδ r)).toLinearMap :=
  rfl

/-- In degree `1`, `circleCosTwoExchangeF` is the exchange of the maxima. -/
private theorem circleCosTwoExchangeF_one_hom :
    (circleCosTwoExchangeF R 𝔬 hf hδ hMS 1).hom =
      (Finsupp.domLCongr (R := R) (M := R) (circleCosTwoMaxSwap hδ r)).toLinearMap :=
  rfl

/-- From degree `0` to degree `1`, `circleCosTwoExchangeHomotopyHom` is `K = -I`. -/
private theorem circleCosTwoExchangeHomotopyHom_zero_one_hom :
    (circleCosTwoExchangeHomotopyHom R 𝔬 hf hδ hMS 0 1).hom = circleCosTwoHomotopyMap hδ r :=
  rfl

/-- From degree `1` to degree `2`, `circleCosTwoExchangeHomotopyHom` vanishes. -/
private theorem circleCosTwoExchangeHomotopyHom_one_two :
    circleCosTwoExchangeHomotopyHom R 𝔬 hf hδ hMS 1 2 = 0 :=
  rfl

include hD in
variable (R hf) in
/-- **The exchange `S` of the critical points of the circle.** For `δ > 0`, an adapted
pseudo-gradient and orientations for which the integral Morse differential of
`θ ↦ δ cos (2 (θ - r))` is `I - S` (the coefficient of `q_i` in `∂ p_j` is `1` for `i = j` and
`-1` otherwise, as for the orientations of
`TauCeti.IsAdaptedPseudoGradient.signedMorseBoundaryCoeff_circleCosTwo_eq_ite`), the exchange
`p_j ↦ p_{j + 1}`, `q_i ↦ q_{i + 1}` of the two maxima and of the two minima is a chain map of the
integral Morse complex. -/
noncomputable def circleCosTwoExchange :
    hMS.signedMorseComplex 𝔬 hf R ⟶ hMS.signedMorseComplex 𝔬 hf R where
  f := circleCosTwoExchangeF R 𝔬 hf hδ hMS
  comm' := by
    rintro (_ | _ | n) j (h : j + 1 = _)
    · omega
    · obtain rfl : j = 0 := by omega
      ext1
      rw [ModuleCat.hom_comp, ModuleCat.hom_comp, signedMorseComplex_d_one_zero_hom,
        circleCosTwoExchangeF_zero_hom, circleCosTwoExchangeF_one_hom]
      exact signedMorseBoundaryAt_zero_comp_domLCongr_circleCosTwoMaxSwap hδ hD
    · -- There are no chains of index `n + 2`.
      exact (hMS.isZero_signedMorseComplex_X_of_finrank_lt (by simp)).eq_of_src _ _

/-- In degree `0`, `circleCosTwoExchange` is the exchange of the minima. -/
private theorem circleCosTwoExchange_f_zero_hom :
    ((circleCosTwoExchange R hf hδ hMS hD).f 0).hom =
      (Finsupp.domLCongr (R := R) (M := R) (circleCosTwoMinSwap hδ r)).toLinearMap :=
  circleCosTwoExchangeF_zero_hom hδ hMS

/-- In degree `1`, `circleCosTwoExchange` is the exchange of the maxima. -/
private theorem circleCosTwoExchange_f_one_hom :
    ((circleCosTwoExchange R hf hδ hMS hD).f 1).hom =
      (Finsupp.domLCongr (R := R) (M := R) (circleCosTwoMaxSwap hδ r)).toLinearMap :=
  circleCosTwoExchangeF_one_hom hδ hMS

/-- The exchange `S` sends the minimum `q_i` to `q_{i + 1}`. -/
@[simp]
theorem circleCosTwoExchange_f_zero_single (i : Fin 2) (a : R) :
    ((circleCosTwoExchange R hf hδ hMS hD).f 0).hom (Finsupp.single
        ⟨circleCosTwoMinCrit δ r i, manifoldMorseIndex_circleCosTwoMinCrit hδ r i⟩ a) =
      Finsupp.single
        ⟨circleCosTwoMinCrit δ r (i + 1), manifoldMorseIndex_circleCosTwoMinCrit hδ r (i + 1)⟩ a :=
  (Finsupp.domLCongr_single _ _ _).trans
    (congrArg (Finsupp.single · a) (circleCosTwoMinSwap_apply hδ i))

/-- The exchange `S` sends the maximum `p_j` to `p_{j + 1}`. -/
@[simp]
theorem circleCosTwoExchange_f_one_single (j : Fin 2) (a : R) :
    ((circleCosTwoExchange R hf hδ hMS hD).f 1).hom (Finsupp.single
        ⟨circleCosTwoMaxCrit δ r j, manifoldMorseIndex_circleCosTwoMaxCrit hδ r j⟩ a) =
      Finsupp.single
        ⟨circleCosTwoMaxCrit δ r (j + 1), manifoldMorseIndex_circleCosTwoMaxCrit hδ r (j + 1)⟩ a :=
  (Finsupp.domLCongr_single _ _ _).trans
    (congrArg (Finsupp.single · a) (circleCosTwoMaxSwap_apply hδ j))

variable (R hf) in
/-- **The chain homotopy `K = -I` between the exchange and the identity.** When the integral Morse
differential of `θ ↦ δ cos (2 (θ - r))` is `D = I - S`, the map `K = -I : q_i ↦ -p_i` from
degree `0` to degree `1` satisfies `D K = S - I` in degree `0` and `K D = S - I` in degree `1`, so
it is a chain homotopy from the exchange `S` to the identity. -/
noncomputable def circleCosTwoExchangeHomotopy :
    Homotopy (circleCosTwoExchange R hf hδ hMS hD) (CategoryTheory.CategoryStruct.id _) where
  hom := circleCosTwoExchangeHomotopyHom R 𝔬 hf hδ hMS
  zero
    | 0, 1, h => absurd rfl h
    | 0, 0, _ => rfl
    | 0, _ + 2, _ => rfl
    | _ + 1, _, _ => rfl
  comm
    | 0 => by
      -- In degree `0`: `S = D K + I`.
      rw [Homotopy.dNext_zero_chainComplex,
        prevD_eq _ (show (ComplexShape.down ℕ).Rel 1 0 from rfl), zero_add, HomologicalComplex.id_f]
      ext1
      rw [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_id, circleCosTwoExchange_f_zero_hom,
        circleCosTwoExchangeHomotopyHom_zero_one_hom, signedMorseComplex_d_one_zero_hom]
      exact (signedMorseBoundaryAt_zero_comp_circleCosTwoHomotopyMap_add_id hδ hD).symm
    | 1 => by
      -- In degree `1`: `S = K D + I`.
      rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel 1 0 from rfl),
        prevD_eq _ (show (ComplexShape.down ℕ).Rel 2 1 from rfl), HomologicalComplex.id_f,
        circleCosTwoExchangeHomotopyHom_one_two, CategoryTheory.Limits.zero_comp, add_zero]
      ext1
      rw [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_id, circleCosTwoExchange_f_one_hom,
        circleCosTwoExchangeHomotopyHom_zero_one_hom, signedMorseComplex_d_one_zero_hom]
      exact (circleCosTwoHomotopyMap_comp_signedMorseBoundaryAt_zero_add_id hδ hD).symm
    | n + 2 => (hMS.isZero_signedMorseComplex_X_of_finrank_lt (by simp)).eq_of_src _ _

/-- The chain homotopy `K` sends the minimum `q_i` to `-p_i`. -/
@[simp]
theorem circleCosTwoExchangeHomotopy_hom_zero_one_single (i : Fin 2) (a : R) :
    ((circleCosTwoExchangeHomotopy R hf hδ hMS hD).hom 0 1).hom (Finsupp.single
        ⟨circleCosTwoMinCrit δ r i, manifoldMorseIndex_circleCosTwoMinCrit hδ r i⟩ a) =
      Finsupp.single ⟨circleCosTwoMaxCrit δ r i, manifoldMorseIndex_circleCosTwoMaxCrit hδ r i⟩
        (-a) :=
  circleCosTwoHomotopyMap_single hδ i a

/-- **The exchange acts trivially on the integral Morse homology of the circle.** When the integral
Morse differential of `θ ↦ δ cos (2 (θ - r))` is `I - S`, the exchange `S` of the critical points
induces the identity on homology in every degree, being chain homotopic to the identity through
`K = -I`. -/
theorem homologyMap_circleCosTwoExchange (n : ℕ) :
    HomologicalComplex.homologyMap (circleCosTwoExchange R hf hδ hMS hD) n =
      CategoryTheory.CategoryStruct.id _ :=
  ((circleCosTwoExchangeHomotopy R hf hδ hMS hD).homologyMap_eq n).trans
    (HomologicalComplex.homologyMap_id _ n)

end Homology

end IsAdaptedPseudoGradient

end TauCeti
