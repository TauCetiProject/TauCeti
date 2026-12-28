/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Quasilinear
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.Analysis.Calculus.LineDeriv.FundamentalDomain
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.MeasureTheory.Group.FundamentalDomain.Translation
import TauCeti.Topology.EMetricSpace.Lipschitz
import TauCeti.Topology.MetricSpace.Lipschitz.Compact

/-!
# Lens functions and periodised moving cones

Local uniqueness for a quasilinear symmetric hyperbolic system is proved by an energy estimate on
a *lens*, the region `{φ > 0}` of a slab `[t₁, t₂] × E` cut out by a function `φ` whose inward
conormal `-dφ` is a causal covector for the solution. Solutions periodic under a group `Λ` of
spatial translations are handled through `Λ`-periodic `φ`, and the energy is integrated over a
fundamental domain, which needs `{φ > 0}` to be relatively compact modulo `Λ`. Such a `φ` is a
*lens function* (`TauCeti.IsLensFunction`), and the region is its lens (`TauCeti.lens`).

The basic lens functions are the *periodised moving cones*

    φ(t, x) = R - ‖x - x₀ - (t - t₀) w‖_{E/Λ} - M (t - t₀),

where `‖y‖_{E/Λ} = inf_{ℓ ∈ Λ} ‖y - ℓ‖` is the quotient norm, so that `φ` is the supremum over
`ℓ ∈ Λ` of the cones `R - ‖x - ℓ - x₀ - (t - t₀) w‖ - M (t - t₀)` with apex moving at velocity
`w` and shrinking at speed `M`. For `Λ = 0` this is the single moving cone.

The main results are:

* `TauCeti.IsLensFunction.exists_isCompact_mapsTo` and
  `TauCeti.IsLensFunction.exists_norm_fderivWithin_le`: a function that is periodic on the lens and
  continuous on its closure takes the lens into a compact set, and its first derivatives are bounded
  on the lens if it is `C¹` near that closure;
* `TauCeti.IsLensFunction.exists_lipschitzOnWith_mul`: the product of a nonnegative lens function
  and a real function periodic on the lens and `C¹` near its closure is Lipschitz on the slab;
* `TauCeti.IsLensFunction.ae_differentiableAt`: a lens function is differentiable at almost every
  point of its slab;
* `TauCeti.IsLensFunction.setIntegral_mul_sub_eq`: integration by parts over `[t₁, t₂] × F` against
  a lens function, for a fundamental domain `F` of the periods and a scalar flux;
* `TauCeti.isLensFunction_periodizedMovingCone`: a periodised moving cone is a lens function on
  every slab of a proper space;
* `TauCeti.periodizedMovingCone_pos_iff`: its positive set at time `t` is the union of the
  `Λ`-translates of the ball of radius `R - M (t - t₀)` about `x₀ + (t - t₀) w`;
* `TauCeti.closure_lens_periodizedMovingCone_bot_subset`: without periods, the closure of the lens
  on `[t₀, t]` lies in a cylinder of radius `R + (t - t₀) ‖w‖` about `x₀ + (t - t₀) w`;
* `TauCeti.mul_norm_fderiv_comp_inr_le_of_eventually_le`: if `0 ≤ M` and `φ` lies above the
  backward cone `φ(q) - ‖ξ - τ w‖ - M τ` near `q`, then `-dφ(q)` satisfies
  `M ‖dφ(q)|_E‖ ≤ -dφ(q)(1, w)`, the defining inequality of the covectors tested by a round cone
  of speed `M` about `w`; this holds at every point, with `dφ(q) = 0` where `φ` is not
  differentiable;
* `TauCeti.QuasilinearSystem.Dominates.posSemidef_neg_symbol_fderiv_periodizedMovingCone`: if
  the round cone `(M, w)` dominates a quasilinear symmetric hyperbolic system at a state `U`,
  then the symbol `σ(U; dφ)` of the periodised moving cone is negative semidefinite at every
  point, so that the cone is spacelike for every solution whose states are dominated by `(M, w)`.

## References

* A. Majda, *Compressible Fluid Flow and Systems of Conservation Laws in Several Space
  Variables*, Springer (1984), Chapter 2, §2.1, the energy method for symmetric hyperbolic
  systems, whose localisation to cones these functions serve.
-/

public section

open Set Filter Topology ContinuousLinearMap
open scoped NNReal

namespace TauCeti

variable {E : Type*}

/-! ### Lens functions -/

section Lens

variable [NormedAddCommGroup E]

/-- A *lens function* on the slab `[t₁, t₂] × E` for a group `Λ` of spatial periods: a function
`φ` that is Lipschitz on the slab, `Λ`-periodic in space there, and whose positive set
`{φ > 0}` in the slab is covered by the `Λ`-translates of one compact set, that is, is relatively
compact modulo `Λ`. Its *lens* is the positive set `{(t, x) ∈ [t₁, t₂] × E : φ(t, x) > 0}`. -/
structure IsLensFunction (Λ : AddSubgroup E) (t₁ t₂ : ℝ) (φ : ℝ × E → ℝ) : Prop where
  /-- The function is Lipschitz on the slab. -/
  exists_lipschitzOnWith : ∃ C, LipschitzOnWith C φ (Icc t₁ t₂ ×ˢ univ)
  /-- The function is invariant under the spatial translations by `Λ` on the slab. -/
  periodic : ∀ ℓ ∈ Λ, ∀ t ∈ Icc t₁ t₂, ∀ x, φ (t, x + ℓ) = φ (t, x)
  /-- The positive set in the slab is covered by the `Λ`-translates of a compact set. -/
  exists_isCompact : ∃ K : Set (ℝ × E), IsCompact K ∧
    ∀ t ∈ Icc t₁ t₂, ∀ x, 0 < φ (t, x) → ∃ ℓ ∈ Λ, (t, x - ℓ) ∈ K

/-- The zero function, whose lens is empty, is a lens function. -/
theorem isLensFunction_zero {Λ : AddSubgroup E} {t₁ t₂ : ℝ} :
    IsLensFunction Λ t₁ t₂ fun _ ↦ 0 where
  exists_lipschitzOnWith := ⟨0, (LipschitzWith.const 0).lipschitzOnWith⟩
  periodic _ _ _ _ _ := rfl
  exists_isCompact := ⟨∅, isCompact_empty, fun _ _ _ h ↦ absurd h (lt_irrefl 0)⟩

namespace IsLensFunction

variable {Λ : AddSubgroup E} {t₁ t₂ : ℝ} {φ ψ : ℝ × E → ℝ}

/-- The maximum of two lens functions, whose lens is the union of their lenses, is a lens
function. -/
protected theorem max (hφ : IsLensFunction Λ t₁ t₂ φ) (hψ : IsLensFunction Λ t₁ t₂ ψ) :
    IsLensFunction Λ t₁ t₂ fun q ↦ max (φ q) (ψ q) where
  exists_lipschitzOnWith := by
    obtain ⟨C, hC⟩ := hφ.exists_lipschitzOnWith
    obtain ⟨C', hC'⟩ := hψ.exists_lipschitzOnWith
    refine ⟨max C C', ?_⟩
    rw [lipschitzOnWith_iff_restrict] at hC hC' ⊢
    exact hC.max hC'
  periodic ℓ hℓ t ht x := by rw [hφ.periodic ℓ hℓ t ht x, hψ.periodic ℓ hℓ t ht x]
  exists_isCompact := by
    obtain ⟨K, hK, hφK⟩ := hφ.exists_isCompact
    obtain ⟨K', hK', hψK'⟩ := hψ.exists_isCompact
    refine ⟨K ∪ K', hK.union hK', fun t ht x hx ↦ ?_⟩
    rcases lt_max_iff.1 hx with hx | hx
    · obtain ⟨ℓ, hℓ, hK⟩ := hφK t ht x hx
      exact ⟨ℓ, hℓ, Or.inl hK⟩
    · obtain ⟨ℓ, hℓ, hK'⟩ := hψK' t ht x hx
      exact ⟨ℓ, hℓ, Or.inr hK'⟩

/-- The minimum of a lens function and a function that is Lipschitz and `Λ`-periodic on the slab
is a lens function; its lens is the part of the lens of `φ` where `ψ > 0`. In particular the
minimum of two lens functions, whose lens is the intersection of their lenses, is a lens
function: apply this to `hψ.exists_lipschitzOnWith` and `hψ.periodic`. -/
protected theorem min (hφ : IsLensFunction Λ t₁ t₂ φ)
    (hψL : ∃ C, LipschitzOnWith C ψ (Icc t₁ t₂ ×ˢ univ))
    (hψp : ∀ ℓ ∈ Λ, ∀ t ∈ Icc t₁ t₂, ∀ x, ψ (t, x + ℓ) = ψ (t, x)) :
    IsLensFunction Λ t₁ t₂ fun q ↦ min (φ q) (ψ q) where
  exists_lipschitzOnWith := by
    obtain ⟨C, hC⟩ := hφ.exists_lipschitzOnWith
    obtain ⟨C', hC'⟩ := hψL
    refine ⟨max C C', ?_⟩
    rw [lipschitzOnWith_iff_restrict] at hC hC' ⊢
    exact hC.min hC'
  periodic ℓ hℓ t ht x := by rw [hφ.periodic ℓ hℓ t ht x, hψp ℓ hℓ t ht x]
  exists_isCompact := by
    obtain ⟨K, hK, hφK⟩ := hφ.exists_isCompact
    exact ⟨K, hK, fun t ht x hx ↦ hφK t ht x (lt_min_iff.1 hx).1⟩

end IsLensFunction

end Lens

/-! ### The lens of a function -/

section LensSet

open Function
open scoped Pointwise

variable [NormedAddCommGroup E] {Λ : AddSubgroup E} {s₁ s₂ t₁ t₂ : ℝ} {φ ψ : ℝ × E → ℝ}

/-- The *lens* of a function `φ` on the slab `[t₁, t₂] × E`: the set of points of the slab at which
`φ` is positive. -/
def lens (t₁ t₂ : ℝ) (φ : ℝ × E → ℝ) : Set (ℝ × E) := {q | q.1 ∈ Icc t₁ t₂ ∧ 0 < φ q}

omit [NormedAddCommGroup E] in
/-- A point is in the lens of `φ` when it lies in the slab and `φ` is positive there. -/
@[simp]
theorem mem_lens {q : ℝ × E} : q ∈ lens t₁ t₂ φ ↔ q.1 ∈ Icc t₁ t₂ ∧ 0 < φ q := Iff.rfl

omit [NormedAddCommGroup E] in
/-- Lenses on a shorter time interval are smaller. -/
theorem lens_mono (h : Icc s₁ s₂ ⊆ Icc t₁ t₂) : lens s₁ s₂ φ ⊆ lens t₁ t₂ φ :=
  fun _ hq ↦ ⟨h hq.1, hq.2⟩

/-- The closure of a lens stays in the slab. -/
theorem closure_lens_subset : closure (lens t₁ t₂ φ) ⊆ Icc t₁ t₂ ×ˢ univ :=
  closure_minimal (fun _ hq ↦ ⟨hq.1, mem_univ _⟩) (isClosed_Icc.prod isClosed_univ)

omit [NormedAddCommGroup E] in
/-- The lens of the zero function is empty. -/
@[simp]
theorem lens_zero : lens t₁ t₂ (fun _ : ℝ × E ↦ 0) = ∅ := by
  ext q
  simp

omit [NormedAddCommGroup E] in
/-- The lens of a maximum is the union of the lenses. -/
@[simp]
theorem lens_max : lens t₁ t₂ (fun q ↦ max (φ q) (ψ q)) = lens t₁ t₂ φ ∪ lens t₁ t₂ ψ := by
  ext q
  simp only [mem_lens, mem_union, lt_max_iff, and_or_left]

omit [NormedAddCommGroup E] in
/-- The lens of a minimum is the intersection of the lenses. -/
@[simp]
theorem lens_min : lens t₁ t₂ (fun q ↦ min (φ q) (ψ q)) = lens t₁ t₂ φ ∩ lens t₁ t₂ ψ := by
  ext q
  simp only [mem_lens, mem_inter_iff, lt_min_iff]
  exact and_and_left

omit [NormedAddCommGroup E] in
/-- A positive multiple of a function has the same lens. -/
@[simp]
theorem lens_const_mul {c : ℝ} (hc : 0 < c) : lens t₁ t₂ (fun q ↦ c * φ q) = lens t₁ t₂ φ := by
  ext q
  simp only [mem_lens, mul_pos_iff_of_pos_left hc]

omit [NormedAddCommGroup E] in
/-- The positive part of a function has the same lens. -/
theorem lens_max_zero : lens t₁ t₂ (fun q ↦ max (φ q) 0) = lens t₁ t₂ φ := by
  simp

/-- Near a point of the slab off the closure of its lens, a nonnegative function vanishes. -/
theorem eventuallyEq_zero_of_notMem_closure_lens (hφ : ∀ t ∈ Icc t₁ t₂, ∀ x, 0 ≤ φ (t, x))
    {q : ℝ × E} (hq : q ∉ closure (lens t₁ t₂ φ)) : φ =ᶠ[𝓝[Icc t₁ t₂ ×ˢ univ] q] 0 := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hq)] with p hp hpc
  exact le_antisymm (not_lt.1 fun h ↦ hpc (subset_closure ⟨hp.1, h⟩)) (hφ p.1 hp.1 p.2)

namespace IsLensFunction

/-- The restriction of a lens function to a shorter time interval is a lens function. -/
protected theorem mono (hφ : IsLensFunction Λ t₁ t₂ φ) (h : Icc s₁ s₂ ⊆ Icc t₁ t₂) :
    IsLensFunction Λ s₁ s₂ φ where
  exists_lipschitzOnWith :=
    hφ.exists_lipschitzOnWith.imp fun _ hC ↦ hC.mono (prod_mono_left h)
  periodic ℓ hℓ t ht x := hφ.periodic ℓ hℓ t (h ht) x
  exists_isCompact := hφ.exists_isCompact.imp fun _ hK ↦ ⟨hK.1, fun t ht x ↦ hK.2 t (h ht) x⟩

/-- The positive part of a lens function is a lens function, with the same lens. -/
theorem max_zero (hφ : IsLensFunction Λ t₁ t₂ φ) :
    IsLensFunction Λ t₁ t₂ fun q ↦ max (φ q) 0 :=
  hφ.max isLensFunction_zero

/-- A nonnegative multiple of a lens function is a lens function. If the constant is positive, it
has the same lens. -/
theorem const_mul (hφ : IsLensFunction Λ t₁ t₂ φ) {c : ℝ} (hc : 0 ≤ c) :
    IsLensFunction Λ t₁ t₂ fun q ↦ c * φ q where
  exists_lipschitzOnWith :=
    let ⟨_, hC⟩ := hφ.exists_lipschitzOnWith
    ⟨_, (lipschitzWith_smul c).comp_lipschitzOnWith hC⟩
  periodic ℓ hℓ t ht x := by rw [hφ.periodic ℓ hℓ t ht x]
  exists_isCompact := hφ.exists_isCompact.imp fun _ hK ↦
    ⟨hK.1, fun t ht x hx ↦ hK.2 t ht x (pos_of_mul_pos_right hx hc)⟩

/-- A lens function is continuous on its slab. -/
theorem continuousOn (hφ : IsLensFunction Λ t₁ t₂ φ) : ContinuousOn φ (Icc t₁ t₂ ×ˢ univ) :=
  hφ.exists_lipschitzOnWith.choose_spec.continuousOn

/-- The lens of a lens function is invariant under the periods. -/
theorem add_mem_lens (hφ : IsLensFunction Λ t₁ t₂ φ) {ℓ : E} (hℓ : ℓ ∈ Λ) {q : ℝ × E}
    (hq : q ∈ lens t₁ t₂ φ) : (q.1, q.2 + ℓ) ∈ lens t₁ t₂ φ :=
  ⟨hq.1, by rw [hφ.periodic ℓ hℓ q.1 hq.1]; exact hq.2⟩

/-- The lens of a lens function is relatively open in the slab. -/
theorem eventually_mem_lens (hφ : IsLensFunction Λ t₁ t₂ φ) {q : ℝ × E}
    (hq : q ∈ lens t₁ t₂ φ) : ∀ᶠ p in 𝓝[Icc t₁ t₂ ×ˢ univ] q, p ∈ lens t₁ t₂ φ := by
  filter_upwards [self_mem_nhdsWithin,
    (hφ.continuousOn q ⟨hq.1, mem_univ _⟩).eventually (lt_mem_nhds hq.2)] with p hp hpos
  exact ⟨hp.1, hpos⟩

/-- Every point of the lens of a lens function is a translate, by a period, of a point of the lens
lying in a fixed compact subset of the closure of the lens. -/
theorem exists_isCompact_subset_closure (hφ : IsLensFunction Λ t₁ t₂ φ) :
    ∃ K ⊆ closure (lens t₁ t₂ φ), IsCompact K ∧
      ∀ q ∈ lens t₁ t₂ φ, ∃ ℓ ∈ Λ, (q.1, q.2 - ℓ) ∈ K ∩ lens t₁ t₂ φ := by
  obtain ⟨K, hK, hφK⟩ := hφ.exists_isCompact
  refine ⟨K ∩ closure (lens t₁ t₂ φ), inter_subset_right, hK.inter_right isClosed_closure,
    fun q hq ↦ ?_⟩
  obtain ⟨ℓ, hℓ, hqK⟩ := hφK q.1 hq.1 q.2 hq.2
  have hmem : (q.1, q.2 - ℓ) ∈ lens t₁ t₂ φ := by
    simpa [sub_eq_add_neg] using hφ.add_mem_lens (Λ.neg_mem hℓ) hq
  exact ⟨ℓ, hℓ, ⟨hqK, subset_closure hmem⟩, hmem⟩

/-- A function continuous on the closure of the lens of a lens function and periodic on the lens
maps the lens into a compact subset of the image of that closure. -/
theorem exists_isCompact_mapsTo {X : Type*} [TopologicalSpace X] (hφ : IsLensFunction Λ t₁ t₂ φ)
    {g : ℝ × E → X} (hg : ContinuousOn g (closure (lens t₁ t₂ φ)))
    (hper : ∀ ℓ ∈ Λ, ∀ q ∈ lens t₁ t₂ φ, g (q.1, q.2 + ℓ) = g q) :
    ∃ K ⊆ g '' closure (lens t₁ t₂ φ), IsCompact K ∧ MapsTo g (lens t₁ t₂ φ) K := by
  obtain ⟨K, hKL, hK, hφK⟩ := hφ.exists_isCompact_subset_closure
  refine ⟨g '' K, image_mono hKL, hK.image_of_continuousOn (hg.mono hKL), fun q hq ↦ ?_⟩
  obtain ⟨ℓ, hℓ, hqK, hq'⟩ := hφK q hq
  exact ⟨_, hqK, by simpa using (hper ℓ hℓ _ hq').symm⟩

/-- A function continuous on the closure of the lens of a lens function and periodic on the lens is
bounded on the lens. -/
theorem exists_norm_le {V : Type*} [NormedAddCommGroup V] (hφ : IsLensFunction Λ t₁ t₂ φ)
    {g : ℝ × E → V} (hg : ContinuousOn g (closure (lens t₁ t₂ φ)))
    (hper : ∀ ℓ ∈ Λ, ∀ q ∈ lens t₁ t₂ φ, g (q.1, q.2 + ℓ) = g q) :
    ∃ M, 0 ≤ M ∧ ∀ q ∈ lens t₁ t₂ φ, ‖g q‖ ≤ M := by
  obtain ⟨K, -, hK, hgK⟩ := hφ.exists_isCompact_mapsTo hg hper
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  exact ⟨max M 0, le_max_right _ _, fun q hq ↦ (hM _ (hgK hq)).trans (le_max_left _ _)⟩

/-- There is a compact set of `E` whose translates by the periods contain, at every time, the
support of a nonnegative lens function. -/
theorem exists_isCompact_support_subset (hφ : IsLensFunction Λ t₁ t₂ φ)
    (hφ0 : ∀ t ∈ Icc t₁ t₂, ∀ x, 0 ≤ φ (t, x)) :
    ∃ K : Set E, IsCompact K ∧
      ∀ t ∈ Icc t₁ t₂, support (fun x ↦ φ (t, x)) ⊆ (Λ : Set E) + K := by
  obtain ⟨K, hK, hφK⟩ := hφ.exists_isCompact
  refine ⟨Prod.snd '' K, hK.image continuous_snd, fun t ht x hx ↦ ?_⟩
  obtain ⟨ℓ, hℓ, hk⟩ := hφK t ht x ((hφ0 t ht x).lt_of_ne' hx)
  exact ⟨ℓ, hℓ, x - ℓ, ⟨_, hk, rfl⟩, by simp⟩

/-- The product of a nonnegative lens function and a function periodic on its lens is periodic on
the slab. -/
theorem mul_periodic (hφ : IsLensFunction Λ t₁ t₂ φ) (hφ0 : ∀ t ∈ Icc t₁ t₂, ∀ x, 0 ≤ φ (t, x))
    {p : ℝ × E → ℝ} (hper : ∀ ℓ ∈ Λ, ∀ q ∈ lens t₁ t₂ φ, p (q.1, q.2 + ℓ) = p q) :
    ∀ ℓ ∈ Λ, ∀ t ∈ Icc t₁ t₂, ∀ x, φ (t, x + ℓ) * p (t, x + ℓ) = φ (t, x) * p (t, x) := by
  intro ℓ hℓ t ht x
  rw [hφ.periodic ℓ hℓ t ht x]
  rcases (hφ0 t ht x).eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  · rw [hper ℓ hℓ (t, x) ⟨ht, h⟩]

section Deriv

variable [NormedSpace ℝ E] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : ℝ × E → V}

/-- The derivative within the slab of a function which is periodic on a lens is periodic on that
lens. -/
theorem fderivWithin_add_eq (hφ : IsLensFunction Λ t₁ t₂ φ)
    (hper : ∀ ℓ ∈ Λ, ∀ q ∈ lens t₁ t₂ φ, g (q.1, q.2 + ℓ) = g q) :
    ∀ ℓ ∈ Λ, ∀ q ∈ lens t₁ t₂ φ, fderivWithin ℝ g (Icc t₁ t₂ ×ˢ univ) (q.1, q.2 + ℓ) =
      fderivWithin ℝ g (Icc t₁ t₂ ×ˢ univ) q := by
  intro ℓ hℓ q hq
  have hslab : ((0 : ℝ), ℓ) +ᵥ (Icc t₁ t₂ ×ˢ (univ : Set E)) = Icc t₁ t₂ ×ˢ univ := by
    ext p
    simp [mem_vadd_set_iff_neg_vadd_mem]
  have hshift (p : ℝ × E) : (p.1, p.2 + ℓ) = p + (0, ℓ) := by simp [Prod.ext_iff]
  have heq : (fun p ↦ g (p + (0, ℓ))) =ᶠ[𝓝[Icc t₁ t₂ ×ˢ univ] q] g := by
    filter_upwards [hφ.eventually_mem_lens hq] with p hp
    rw [← hshift, hper ℓ hℓ p hp]
  rw [← heq.fderivWithin_eq (by rw [← hshift, hper ℓ hℓ q hq]), fderivWithin_comp_add_right,
    hslab, hshift]

/-- If a function is `C¹` within the slab at the points of the closure of a lens, its derivative
within the slab is continuous on that closure. -/
theorem _root_.TauCeti.continuousOn_fderivWithin_closure_lens (h : t₁ < t₂)
    (hg : ∀ q ∈ closure (lens t₁ t₂ φ), ContDiffWithinAt ℝ 1 g (Icc t₁ t₂ ×ˢ univ) q) :
    ContinuousOn (fderivWithin ℝ g (Icc t₁ t₂ ×ˢ univ)) (closure (lens t₁ t₂ φ)) :=
  fun q hq ↦ (((hg q hq).fderivWithin_right (m := 0)
    ((uniqueDiffOn_Icc h).prod uniqueDiffOn_univ) le_rfl
    (closure_lens_subset hq)).continuousWithinAt).mono closure_lens_subset

/-- If `g` is `C¹` within the slab at the points of the closure of the lens of a lens function, and
periodic on the lens, its first derivatives are bounded on the lens. -/
theorem exists_norm_fderivWithin_le (hφ : IsLensFunction Λ t₁ t₂ φ) (h : t₁ < t₂)
    (hg : ∀ q ∈ closure (lens t₁ t₂ φ), ContDiffWithinAt ℝ 1 g (Icc t₁ t₂ ×ˢ univ) q)
    (hper : ∀ ℓ ∈ Λ, ∀ q ∈ lens t₁ t₂ φ, g (q.1, q.2 + ℓ) = g q) :
    ∃ M, 0 ≤ M ∧ ∀ q ∈ lens t₁ t₂ φ, ‖fderivWithin ℝ g (Icc t₁ t₂ ×ˢ univ) q‖ ≤ M :=
  hφ.exists_norm_le (continuousOn_fderivWithin_closure_lens h hg) (hφ.fderivWithin_add_eq hper)

/-- The product of a nonnegative lens function `φ` and a real function `p` which is periodic on the
lens and `C¹` within the slab at the points of the closure of the lens is Lipschitz on the slab.
Nothing is assumed of `p` away from the closure of the lens, where the product vanishes. -/
theorem exists_lipschitzOnWith_mul [ProperSpace E] (hφ : IsLensFunction Λ t₁ t₂ φ)
    (hφ0 : ∀ t ∈ Icc t₁ t₂, ∀ x, 0 ≤ φ (t, x)) {p : ℝ × E → ℝ}
    (hp : ∀ q ∈ closure (lens t₁ t₂ φ), ContDiffWithinAt ℝ 1 p (Icc t₁ t₂ ×ˢ univ) q)
    (hper : ∀ ℓ ∈ Λ, ∀ q ∈ lens t₁ t₂ φ, p (q.1, q.2 + ℓ) = p q) :
    ∃ C, LipschitzOnWith C (fun q ↦ φ q * p q) (Icc t₁ t₂ ×ˢ univ) := by
  obtain ⟨K, hK, hφK⟩ := hφ.exists_isCompact_support_subset hφ0
  refine LocallyLipschitzOn.exists_lipschitzOnWith_of_periodic (Λ := Λ) (fun q hq ↦ ?_)
    (fun ℓ hℓ t ht x ↦ hφ.mul_periodic hφ0 hper ℓ hℓ t ht x) hK
    fun t ht x hx ↦ hφK t ht (left_ne_zero_of_mul hx)
  by_cases hqL : q ∈ closure (lens t₁ t₂ φ)
  · -- Near the closure of the lens both factors are Lipschitz, and multiplication is locally so.
    obtain ⟨C, hC⟩ := hφ.exists_lipschitzOnWith
    obtain ⟨D, u, hu, hD⟩ := (hp q hqL).exists_lipschitzOnWith
      ((convex_Icc t₁ t₂).prod convex_univ)
    obtain ⟨B, v, hv, hB⟩ := (contDiff_mul (𝕜 := ℝ) (𝔸 := ℝ) (n := 1)).locallyLipschitz
      (φ q, p q)
    have hpair : ContinuousWithinAt (fun r ↦ (φ r, p r)) (Icc t₁ t₂ ×ˢ univ) q :=
      (hφ.continuousOn q hq).prodMk (hp q hqL).continuousWithinAt
    exact ⟨_, (Icc t₁ t₂ ×ˢ univ) ∩ (u ∩ (fun r ↦ (φ r, p r)) ⁻¹' v),
      inter_mem self_mem_nhdsWithin (inter_mem hu (hpair hv)),
      hB.comp ((hC.mono inter_subset_left).prodMk
        (hD.mono (inter_subset_right.trans inter_subset_left))) fun r hr ↦ hr.2.2⟩
  · refine ⟨0, _, eventuallyEq_zero_of_notMem_closure_lens hφ0 hqL,
      LipschitzOnWith.of_dist_le_mul fun r hr s hs ↦ ?_⟩
    simp only [mem_ofPred_eq, Pi.zero_apply] at hr hs
    simp [hr, hs]

end Deriv

end IsLensFunction

end LensSet

/-! ### Integration by parts against a lens function -/

section Divergence

open Function MeasureTheory

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {Λ : AddSubgroup E} {t₁ t₂ : ℝ}
  {φ : ℝ × E → ℝ}

namespace IsLensFunction

/-- At an interior time, where a nonnegative function `φ` is differentiable, the product rule holds
for `φ p` in every direction as soon as `p` is `C¹` within the slab at the points of the closure of
the lens. -/
private theorem lineDeriv_mul_eq (hφ0 : ∀ t ∈ Icc t₁ t₂, ∀ x, 0 ≤ φ (t, x)) {p : ℝ × E → ℝ}
    (hp : ∀ q ∈ closure (lens t₁ t₂ φ), ContDiffWithinAt ℝ 1 p (Icc t₁ t₂ ×ˢ univ) q)
    {q : ℝ × E} (hq : q.1 ∈ Ioo t₁ t₂) (hd : DifferentiableAt ℝ φ q) (w : ℝ × E) :
    lineDeriv ℝ (fun r ↦ φ r * p r) q w = φ q * fderiv ℝ p q w + fderiv ℝ φ q w * p q := by
  have hnhds : Icc t₁ t₂ ×ˢ univ ∈ 𝓝 q := prod_mem_nhds (Icc_mem_nhds hq.1 hq.2) univ_mem
  by_cases hqL : q ∈ closure (lens t₁ t₂ φ)
  · have hpd := ((hp q hqL).contDiffAt hnhds).differentiableAt one_ne_zero
    rw [(hd.fun_mul hpd).lineDeriv_eq_fderiv, fderiv_fun_mul hd hpd]
    simp [mul_comm]
  · have h0 : φ =ᶠ[𝓝 q] 0 := by
      simpa only [nhdsWithin_eq_nhds.2 hnhds] using
        eventuallyEq_zero_of_notMem_closure_lens hφ0 hqL
    have h1 : (fun r ↦ φ r * p r) =ᶠ[𝓝 q] fun _ ↦ 0 := h0.mono fun r hr ↦ by simp [hr]
    rw [h1.lineDeriv_eq, h0.fderiv_eq, h0.eq_of_nhds]
    simp [lineDeriv]

omit [NormedSpace ℝ E] in
/-- At each time, the product of a nonnegative lens function and a function which is continuous on
the closure of the lens is continuous in space. -/
theorem continuous_mul (hφ : IsLensFunction Λ t₁ t₂ φ)
    (hφ0 : ∀ t ∈ Icc t₁ t₂, ∀ x, 0 ≤ φ (t, x)) {p : ℝ × E → ℝ}
    (hp : ContinuousOn p (closure (lens t₁ t₂ φ))) {t : ℝ} (ht : t ∈ Icc t₁ t₂) :
    Continuous fun x ↦ φ (t, x) * p (t, x) := by
  -- The slab is the union of two closed sets: the closure of the lens, on which both factors are
  -- continuous, and the zero set of `φ`, on which the product vanishes.
  have hclosed : IsClosed ((Icc t₁ t₂ ×ˢ univ) ∩ φ ⁻¹' {0}) :=
    hφ.continuousOn.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_univ)
      isClosed_singleton
  have hzero : ContinuousOn (fun q ↦ φ q * p q) ((Icc t₁ t₂ ×ˢ univ) ∩ φ ⁻¹' {0}) :=
    (continuousOn_const (c := (0 : ℝ))).congr fun q hq ↦ by
      rw [mem_singleton_iff.1 hq.2, zero_mul]
  have h := ((hφ.continuousOn.mono closure_lens_subset).mul hp).union_of_isClosed hzero
    isClosed_closure hclosed
  refine continuousOn_univ.1 (h.comp (Continuous.prodMk_right t).continuousOn fun x _ ↦ ?_)
  rcases (hφ0 t ht x).eq_or_lt with h0 | h0
  · exact .inr ⟨⟨ht, mem_univ x⟩, h0.symm⟩
  · exact .inl (subset_closure (mem_lens.2 ⟨ht, h0⟩))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- A lens function is differentiable at almost every point of its slab. -/
theorem ae_differentiableAt (hφ : IsLensFunction Λ t₁ t₂ φ) :
    ∀ᵐ q ∂(volume : Measure ℝ).prod μ, q.1 ∈ Icc t₁ t₂ → DifferentiableAt ℝ φ q := by
  obtain ⟨C, hC⟩ := hφ.exists_lipschitzOnWith
  filter_upwards [hC.locallyLipschitzOn.ae_differentiableAt_of_mem_of_convex
    ((convex_Icc t₁ t₂).prod convex_univ)] with q hq hqt
  exact hq ⟨hqt, mem_univ _⟩

variable [Countable Λ] {F : Set E}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The product of a nonnegative lens function `φ` and a function `p` which is periodic on the lens
and continuous on the closure of the lens is integrable over a fundamental
domain of the periods at each time. -/
theorem integrableOn_mul (hφ : IsLensFunction Λ t₁ t₂ φ) (hφ0 : ∀ t ∈ Icc t₁ t₂, ∀ x, 0 ≤ φ (t, x))
    (hF : IsAddFundamentalDomain Λ F μ) {p : ℝ × E → ℝ}
    (hp : ContinuousOn p (closure (lens t₁ t₂ φ)))
    (hper : ∀ ℓ ∈ Λ, ∀ q ∈ lens t₁ t₂ φ, p (q.1, q.2 + ℓ) = p q) {t : ℝ} (ht : t ∈ Icc t₁ t₂) :
    IntegrableOn (fun x ↦ φ (t, x) * p (t, x)) F μ := by
  obtain ⟨K, hK, hφK⟩ := hφ.exists_isCompact_support_subset hφ0
  exact hF.integrableOn_of_continuous_of_support_subset hK
    (hφ.continuous_mul hφ0 hp ht) (fun ℓ hℓ x ↦ hφ.mul_periodic hφ0 hper ℓ hℓ t ht x)
    fun x hx ↦ hφK t ht (left_ne_zero_of_mul hx)

/-- The integral of `φ p` over a fundamental domain of the periods is a Lipschitz function of time,
for a nonnegative lens function `φ` and a function `p` which is periodic on the lens and `C¹` within
the slab at the points of the closure of the lens. -/
theorem exists_lipschitzOnWith_setIntegral_mul (hφ : IsLensFunction Λ t₁ t₂ φ)
    (hφ0 : ∀ t ∈ Icc t₁ t₂, ∀ x, 0 ≤ φ (t, x)) (hF : IsAddFundamentalDomain Λ F μ)
    {p : ℝ × E → ℝ}
    (hp : ∀ q ∈ closure (lens t₁ t₂ φ), ContDiffWithinAt ℝ 1 p (Icc t₁ t₂ ×ˢ univ) q)
    (hper : ∀ ℓ ∈ Λ, ∀ q ∈ lens t₁ t₂ φ, p (q.1, q.2 + ℓ) = p q) :
    ∃ C, LipschitzOnWith C (fun t ↦ ∫ x in F, φ (t, x) * p (t, x) ∂μ) (Icc t₁ t₂) := by
  obtain ⟨K, hK, hφK⟩ := hφ.exists_isCompact_support_subset hφ0
  obtain ⟨C, hC⟩ := hφ.exists_lipschitzOnWith_mul hφ0 hp hper
  exact hF.exists_lipschitzOnWith_setIntegral hK hC
    (fun t ht x hx ↦ hφK t ht (left_ne_zero_of_mul hx))
    fun t ht ↦ hφ.integrableOn_mul hφ0 hF
      (fun q hq ↦ (hp q hq).continuousWithinAt.mono closure_lens_subset) hper ht

/-- **Integration by parts against a lens function.** Let `φ` be a nonnegative lens function on
`[t₁, t₂] × E`, and let `p` and `rᵢ` be functions which are periodic on the lens and `C¹` within the
slab at the points of the closure of the lens. Then, for a fundamental domain `F` of the periods and
vectors `vᵢ` of `E`,
`∫_F (φ p)(t₂) - ∫_F (φ p)(t₁) = ∫ ∫_F (φ (∂ₜp + Σᵢ ∂_{vᵢ} rᵢ) + (∂ₜφ p + Σᵢ ∂_{vᵢ}φ rᵢ))`,
the outer integral over `[t₁, t₂]`. -/
theorem setIntegral_mul_sub_eq {ι : Type*} [Fintype ι] (hφ : IsLensFunction Λ t₁ t₂ φ)
    (hφ0 : ∀ t ∈ Icc t₁ t₂, ∀ x, 0 ≤ φ (t, x)) (hF : IsAddFundamentalDomain Λ F μ)
    (h : t₁ ≤ t₂) {p : ℝ × E → ℝ} {r : ι → ℝ × E → ℝ}
    (hp : ∀ q ∈ closure (lens t₁ t₂ φ), ContDiffWithinAt ℝ 1 p (Icc t₁ t₂ ×ˢ univ) q)
    (hr : ∀ i, ∀ q ∈ closure (lens t₁ t₂ φ), ContDiffWithinAt ℝ 1 (r i) (Icc t₁ t₂ ×ˢ univ) q)
    (hpper : ∀ ℓ ∈ Λ, ∀ q ∈ lens t₁ t₂ φ, p (q.1, q.2 + ℓ) = p q)
    (hrper : ∀ i, ∀ ℓ ∈ Λ, ∀ q ∈ lens t₁ t₂ φ, r i (q.1, q.2 + ℓ) = r i q) (v : ι → E) :
    ∫ x in F, φ (t₂, x) * p (t₂, x) ∂μ - ∫ x in F, φ (t₁, x) * p (t₁, x) ∂μ =
      ∫ t in t₁..t₂, ∫ x in F,
        (φ (t, x) * (fderiv ℝ p (t, x) (1, 0) + ∑ i, fderiv ℝ (r i) (t, x) (0, v i)) +
          (fderiv ℝ φ (t, x) (1, 0) * p (t, x) +
            ∑ i, fderiv ℝ φ (t, x) (0, v i) * r i (t, x))) ∂μ := by
  obtain ⟨K, hK, hφK⟩ := hφ.exists_isCompact_support_subset hφ0
  obtain ⟨C, hC⟩ := hφ.exists_lipschitzOnWith_mul hφ0 hp hpper
  choose D hD using fun i ↦ hφ.exists_lipschitzOnWith_mul hφ0 (hr i) (hrper i)
  rw [hF.setIntegral_sub_eq_integral_divergence h hC hD (hφ.mul_periodic hφ0 hpper)
    (fun i ↦ hφ.mul_periodic hφ0 (hrper i)) hK
    (fun t ht x hx ↦ hφK t ht (left_ne_zero_of_mul hx))
    (fun i t ht x hx ↦ hφK t ht (left_ne_zero_of_mul hx)) v]
  -- Almost everywhere `φ` is differentiable, and the product rule applies.
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [Measure.ae_ae_of_ae_prod (hφ.ae_differentiableAt (μ := μ)),
    Measure.ae_ne volume t₂] with t ht htne htI
  rw [uIoc_of_le h] at htI
  have htI' : t ∈ Ioo t₁ t₂ := ⟨htI.1, htI.2.lt_of_ne htne⟩
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [ht] with x hx
  have hd : DifferentiableAt ℝ φ (t, x) := hx (Ioo_subset_Icc_self htI')
  simp only [lineDeriv_mul_eq hφ0 hp htI' hd, lineDeriv_mul_eq hφ0 (hr _) htI' hd,
    Finset.sum_add_distrib, Finset.mul_sum, mul_add]
  ring

end IsLensFunction

end Divergence

/-! ### Periodised moving cones -/

section MovingCone

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The *periodised moving cone* `φ(t, x) = R - ‖x - x₀ - (t - t₀) w‖_{E/Λ} - M (t - t₀)` with
apex `(t₀, x₀)`, radius `R` at time `t₀`, velocity `w` and speed `M`, for a group `Λ` of spatial
periods. Here `‖·‖_{E/Λ}` is the quotient norm, the distance to `Λ`; so `φ` is the supremum over
`ℓ ∈ Λ` of the moving cones `R - ‖x - ℓ - x₀ - (t - t₀) w‖ - M (t - t₀)`
(`periodizedMovingCone_eq_ciSup`), and for `Λ = 0` it is the single moving cone
(`periodizedMovingCone_bot`). -/
noncomputable def periodizedMovingCone (Λ : AddSubgroup E) (t₀ : ℝ) (x₀ w : E) (R M : ℝ)
    (q : ℝ × E) : ℝ :=
  R - ‖((q.2 - x₀ - (q.1 - t₀) • w : E) : E ⧸ Λ)‖ - M * (q.1 - t₀)

variable {Λ : AddSubgroup E} {t₀ : ℝ} {x₀ w : E} {R M : ℝ}

/-- The defining formula of the periodised moving cone. -/
theorem periodizedMovingCone_apply (q : ℝ × E) :
    periodizedMovingCone Λ t₀ x₀ w R M q =
      R - ‖((q.2 - x₀ - (q.1 - t₀) • w : E) : E ⧸ Λ)‖ - M * (q.1 - t₀) := (rfl)

/-- Without periods, the periodised moving cone is the moving cone
`R - ‖x - x₀ - (t - t₀) w‖ - M (t - t₀)`. -/
@[simp]
theorem periodizedMovingCone_bot (t : ℝ) (x : E) :
    periodizedMovingCone ⊥ t₀ x₀ w R M (t, x) = R - ‖x - x₀ - (t - t₀) • w‖ - M * (t - t₀) := by
  rw [periodizedMovingCone_apply, QuotientAddGroup.norm_mk, AddSubgroup.coe_bot,
    Metric.infDist_singleton, dist_zero_right]

/-- Without periods and for a speed `M ≥ 0`, the closure of the lens on `[t₀, t]` of the moving
cone with apex `(t₀, x₀)`, radius `R` and velocity `w` lies in the cylinder of the points `z` with
`z.1 ∈ [t₀, t]` and `‖z.2 - (x₀ + (t - t₀) w)‖ ≤ R + (t - t₀) ‖w‖`. -/
theorem closure_lens_periodizedMovingCone_bot_subset (hM : 0 ≤ M) (t : ℝ) :
    closure (lens t₀ t (periodizedMovingCone ⊥ t₀ x₀ w R M)) ⊆
      {z | z.1 ∈ Icc t₀ t ∧ ‖z.2 - (x₀ + (t - t₀) • w)‖ ≤ R + (t - t₀) * ‖w‖} := by
  set P := {z : ℝ × E | z.1 ∈ Icc t₀ t ∧ ‖z.2 - x₀ - (z.1 - t₀) • w‖ ≤ R}
  have hPc : IsClosed P := (isClosed_Icc.preimage continuous_fst).inter
    (isClosed_le (by fun_prop : Continuous fun z : ℝ × E ↦ ‖z.2 - x₀ - (z.1 - t₀) • w‖)
      continuous_const)
  have hlensP : lens t₀ t (periodizedMovingCone ⊥ t₀ x₀ w R M) ⊆ P := by
    rintro ⟨z₁, z₂⟩ hz
    obtain ⟨hz₁, hz₂⟩ := mem_lens.1 hz
    rw [periodizedMovingCone_bot] at hz₂
    have := mul_nonneg hM (sub_nonneg.2 hz₁.1)
    exact ⟨hz₁, by linarith⟩
  intro z hz
  obtain ⟨hz₁, hz⟩ := closure_minimal hlensP hPc hz
  refine ⟨hz₁, ?_⟩
  have hdecomp : z.2 - (x₀ + (t - t₀) • w) = (z.2 - x₀ - (z.1 - t₀) • w) + (z.1 - t) • w := by
    simp only [sub_smul]
    abel
  rw [hdecomp]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith [hz₁.2])]
  nlinarith [mul_nonneg (sub_nonneg.2 hz₁.1) (norm_nonneg w)]

/-- The periodised moving cone is the supremum over `ℓ ∈ Λ` of the moving cones with apexes
`(t₀, x₀ + ℓ)`. -/
theorem periodizedMovingCone_eq_ciSup (t : ℝ) (x : E) :
    periodizedMovingCone Λ t₀ x₀ w R M (t, x) =
      ⨆ ℓ : Λ, (R - ‖x - ℓ - x₀ - (t - t₀) • w‖ - M * (t - t₀)) := by
  set y := x - x₀ - (t - t₀) • w
  have hterm (ℓ : Λ) : x - ℓ - x₀ - (t - t₀) • w = y - ℓ := by simp only [y]; abel
  have hle (ℓ : Λ) : R - ‖x - ℓ - x₀ - (t - t₀) • w‖ - M * (t - t₀) ≤
      periodizedMovingCone Λ t₀ x₀ w R M (t, x) := by
    have hmk : ((y - ℓ : E) : E ⧸ Λ) = (y : E ⧸ Λ) :=
      (QuotientAddGroup.eq).2 (by simp)
    have := QuotientAddGroup.norm_mk_le_norm (S := Λ) (m := y - ℓ)
    rw [hmk] at this
    rw [periodizedMovingCone_apply, hterm]
    linarith
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) (ciSup_le hle)
  obtain ⟨m, hm, hmε⟩ := QuotientAddGroup.exists_norm_mk_lt (S := Λ) (y : E ⧸ Λ) hε
  have hℓ : y - m ∈ Λ := by
    have := (QuotientAddGroup.eq (s := Λ)).1 hm
    rwa [neg_add_eq_sub] at this
  have hlt := le_ciSup (⟨_, forall_mem_range.2 hle⟩ : BddAbove (range fun ℓ : Λ ↦
    R - ‖x - ℓ - x₀ - (t - t₀) • w‖ - M * (t - t₀))) ⟨y - m, hℓ⟩
  rw [hterm, sub_sub_cancel] at hlt
  rw [periodizedMovingCone_apply]
  linarith

/-- The periodised moving cone is invariant under spatial translations by its periods. -/
theorem periodizedMovingCone_add_of_mem {ℓ : E} (hℓ : ℓ ∈ Λ) (t : ℝ) (x : E) :
    periodizedMovingCone Λ t₀ x₀ w R M (t, x + ℓ) = periodizedMovingCone Λ t₀ x₀ w R M (t, x) := by
  have : ((x + ℓ - x₀ - (t - t₀) • w : E) : E ⧸ Λ) = ((x - x₀ - (t - t₀) • w : E) : E ⧸ Λ) :=
    (QuotientAddGroup.eq).2 (by convert Λ.neg_mem hℓ using 1; abel)
  rw [periodizedMovingCone_apply, periodizedMovingCone_apply, this]

/-- At time `t`, the periodised moving cone is positive exactly on the `Λ`-translates of the open
ball of radius `R - M (t - t₀)` about `x₀ + (t - t₀) w`. -/
theorem periodizedMovingCone_pos_iff {t : ℝ} {x : E} :
    0 < periodizedMovingCone Λ t₀ x₀ w R M (t, x) ↔
      ∃ ℓ ∈ Λ, ‖x - ℓ - x₀ - (t - t₀) • w‖ < R - M * (t - t₀) := by
  set y := x - x₀ - (t - t₀) • w
  have hterm (ℓ : E) : x - ℓ - x₀ - (t - t₀) • w = y - ℓ := by simp only [y]; abel
  have hpos : 0 < periodizedMovingCone Λ t₀ x₀ w R M (t, x) ↔
      ‖(y : E ⧸ Λ)‖ < R - M * (t - t₀) := by
    rw [periodizedMovingCone_apply]
    constructor <;> intro h <;> linarith
  rw [hpos, QuotientAddGroup.norm_lt_iff]
  simp_rw [hterm]
  constructor
  · rintro ⟨m, hm, hmr⟩
    refine ⟨y - m, ?_, by rwa [sub_sub_cancel]⟩
    have := (QuotientAddGroup.eq (s := Λ)).1 hm
    rwa [neg_add_eq_sub] at this
  · rintro ⟨ℓ, hℓ, hr⟩
    exact ⟨y - ℓ, (QuotientAddGroup.eq).2 (by simpa using hℓ), hr⟩

/-- The periodised moving cone lies above the backward cone of speed `M` about `w` through each
of its points: `φ(q + h) ≥ φ(q) - ‖ξ - τ w‖ - M τ` for every `h = (τ, ξ)`. -/
theorem sub_le_periodizedMovingCone_add (q h : ℝ × E) :
    periodizedMovingCone Λ t₀ x₀ w R M q - ‖h.2 - h.1 • w‖ - M * h.1 ≤
      periodizedMovingCone Λ t₀ x₀ w R M (q + h) := by
  set y := q.2 - x₀ - (q.1 - t₀) • w
  have hy : (q + h).2 - x₀ - ((q + h).1 - t₀) • w = y + (h.2 - h.1 • w) := by
    simp only [Prod.fst_add, Prod.snd_add, y]
    rw [show q.1 + h.1 - t₀ = (q.1 - t₀) + h.1 by ring, add_smul]
    abel
  have hnorm : ‖((y + (h.2 - h.1 • w) : E) : E ⧸ Λ)‖ ≤ ‖(y : E ⧸ Λ)‖ + ‖h.2 - h.1 • w‖ := by
    rw [QuotientAddGroup.mk_add]
    exact (norm_add_le _ _).trans
      (by linarith [QuotientAddGroup.norm_mk_le_norm (S := Λ) (m := h.2 - h.1 • w)])
  rw [periodizedMovingCone_apply, periodizedMovingCone_apply (q + h), hy, Prod.fst_add]
  linarith

/-- The periodised moving cone is Lipschitz with constant `1 + ‖w‖ + |M|`. -/
theorem lipschitzWith_periodizedMovingCone :
    LipschitzWith (1 + ‖w‖₊ + ‖M‖₊) (periodizedMovingCone Λ t₀ x₀ w R M) := by
  refine LipschitzWith.of_le_add_mul _ fun p q ↦ ?_
  have h := sub_le_periodizedMovingCone_add (Λ := Λ) (t₀ := t₀) (x₀ := x₀) (w := w) (R := R)
    (M := M) p (q - p)
  rw [add_sub_cancel] at h
  have hdist : dist p q = ‖q - p‖ := by rw [dist_comm, dist_eq_norm]
  have h1 : |(q - p).1| ≤ ‖q - p‖ := by simpa using norm_fst_le (q - p)
  have h2 : ‖(q - p).2‖ ≤ ‖q - p‖ := norm_snd_le (q - p)
  have h3 : ‖(q - p).2 - (q - p).1 • w‖ ≤ ‖(q - p).2‖ + |(q - p).1| * ‖w‖ := by
    simpa [norm_smul] using norm_sub_le (q - p).2 ((q - p).1 • w)
  have h4 : M * (q - p).1 ≤ |M| * |(q - p).1| := by
    rw [← abs_mul]
    exact le_abs_self _
  have h5 : |(q - p).1| * ‖w‖ ≤ ‖q - p‖ * ‖w‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg w)
  have h6 : |M| * |(q - p).1| ≤ |M| * ‖q - p‖ := mul_le_mul_of_nonneg_left h1 (abs_nonneg M)
  push_cast
  rw [hdist, Real.norm_eq_abs]
  nlinarith

/-- A periodised moving cone in a proper space is a lens function on every slab: its positive set
at time `t ∈ [t₁, t₂]` lies in the `Λ`-translates of the ball of radius
`R + (|t₁ - t₀| + |t₂ - t₀|) (‖w‖ + |M|)` about `x₀`. -/
theorem isLensFunction_periodizedMovingCone [ProperSpace E] (Λ : AddSubgroup E) (t₀ : ℝ)
    (x₀ w : E) (R M t₁ t₂ : ℝ) :
    IsLensFunction Λ t₁ t₂ (periodizedMovingCone Λ t₀ x₀ w R M) where
  exists_lipschitzOnWith := ⟨_, lipschitzWith_periodizedMovingCone.lipschitzOnWith⟩
  periodic _ hℓ t _ x := periodizedMovingCone_add_of_mem hℓ t x
  exists_isCompact := by
    refine ⟨Icc t₁ t₂ ×ˢ Metric.closedBall x₀ (R + (|t₁ - t₀| + |t₂ - t₀|) * (‖w‖ + |M|)),
      isCompact_Icc.prod (isCompact_closedBall _ _), fun t ht x hx ↦ ?_⟩
    obtain ⟨ℓ, hℓ, hlt⟩ := periodizedMovingCone_pos_iff.1 hx
    refine ⟨ℓ, hℓ, ht, ?_⟩
    have htt : |t - t₀| ≤ |t₁ - t₀| + |t₂ - t₀| := by
      rw [abs_le]
      constructor
      · linarith [ht.1, neg_abs_le (t₁ - t₀), abs_nonneg (t₂ - t₀)]
      · linarith [ht.2, le_abs_self (t₂ - t₀), abs_nonneg (t₁ - t₀)]
    have hsplit : ‖x - ℓ - x₀‖ ≤ ‖x - ℓ - x₀ - (t - t₀) • w‖ + |t - t₀| * ‖w‖ := by
      simpa [norm_smul] using norm_le_norm_sub_add (x - ℓ - x₀) ((t - t₀) • w)
    have hM : -(M * (t - t₀)) ≤ |t - t₀| * |M| := by
      rw [← abs_mul, mul_comm]
      exact neg_le_abs _
    have hmul : |t - t₀| * (‖w‖ + |M|) ≤ (|t₁ - t₀| + |t₂ - t₀|) * (‖w‖ + |M|) :=
      mul_le_mul_of_nonneg_right htt (by positivity)
    rw [Metric.mem_closedBall, dist_eq_norm]
    nlinarith

end MovingCone

/-! ### Conormals of functions above backward cones -/

section Conormal

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `φ` lies above the backward cone `φ(q) - ‖ξ - τ w‖ - M τ` on a neighbourhood of `q`, with
`M ≥ 0`, then the inward conormal `-dφ(q)` lies in the dual cone of the round cone of speed `M`
about `w`: `M ‖dφ(q)|_E‖ ≤ -dφ(q)(1, w)`. Where `φ` is not differentiable, `fderiv` is `0` and
the inequality is trivial. -/
theorem mul_norm_fderiv_comp_inr_le_of_eventually_le {φ : ℝ × E → ℝ} {q : ℝ × E} {w : E}
    {M : ℝ} (hM : 0 ≤ M)
    (hφ : ∀ᶠ h in 𝓝 (0 : ℝ × E), φ q - ‖h.2 - h.1 • w‖ - M * h.1 ≤ φ (q + h)) :
    M * ‖(fderiv ℝ φ q).comp (inr ℝ ℝ E)‖ ≤ -fderiv ℝ φ q (1, w) := by
  by_cases hd : DifferentiableAt ℝ φ q
  swap
  · simp [fderiv_zero_of_not_differentiableAt hd]
  -- The restriction of `φ` to a line through `q`, corrected by a linear term.
  have hline (v : ℝ × E) (a : ℝ) :
      HasDerivAt (fun r : ℝ ↦ φ (q + r • v) + a * r) (fderiv ℝ φ q v + a) 0 := by
    have h1 : HasDerivAt (fun r : ℝ ↦ q + r • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
    have h2 : HasDerivAt (fun r : ℝ ↦ φ (q + r • v)) (fderiv ℝ φ q v) 0 :=
      hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
    have h3 := h2.add ((hasDerivAt_id' (0 : ℝ)).const_mul a)
    rw [mul_one] at h3
    exact h3
  have hev (v : ℝ × E) :
      ∀ᶠ r : ℝ in 𝓝 0, φ q - ‖(r • v).2 - (r • v).1 • w‖ - M * (r • v).1 ≤ φ (q + r • v) := by
    have : Tendsto (fun r : ℝ ↦ r • v) (𝓝 0) (𝓝 ((0 : ℝ) • v)) := tendsto_id.smul_const v
    rw [zero_smul] at this
    exact this.eventually hφ
  -- Along `(1, w)` the backward cone is the line `φ(q) - M r`, so `dφ(q)(1, w) = -M`.
  have htime : fderiv ℝ φ q (1, w) + M = 0 := by
    refine IsLocalMin.hasDerivAt_eq_zero ?_ (hline (1, w) M)
    filter_upwards [hev (1, w)] with r hr
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, sub_self, norm_zero, sub_zero] at hr
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, zero_smul, add_zero, mul_zero]
    linarith
  -- Along `(0, e)` for `r ≥ 0` the backward cone is `φ(q) - ‖e‖ r`, so `-dφ(q)(0, e) ≤ ‖e‖`.
  have hspace (e : E) : -fderiv ℝ φ q (0, e) ≤ ‖e‖ := by
    have hmin : IsLocalMinOn (fun r : ℝ ↦ φ (q + r • ((0 : ℝ), e)) + ‖e‖ * r) (Ici 0) 0 := by
      filter_upwards [nhdsWithin_le_nhds (hev (0, e)), self_mem_nhdsWithin] with r hr hr0
      simp only [Prod.smul_mk, smul_zero, zero_smul, sub_zero, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (mem_Ici.1 hr0), mul_zero] at hr
      simp only [Prod.smul_mk, smul_zero, zero_smul, add_zero, mul_zero]
      linarith
    have hseg : segment ℝ (0 : ℝ) (0 + 1) ⊆ Ici 0 := by
      rw [zero_add, segment_eq_Icc zero_le_one]
      exact Icc_subset_Ici_self
    have := hmin.hasFDerivWithinAt_nonneg (hline (0, e) ‖e‖).hasDerivWithinAt.hasFDerivWithinAt
      (mem_posTangentConeAt_of_segment_subset hseg)
    simp only [toSpanSingleton_apply, one_smul] at this
    linarith
  have hnorm : ‖(fderiv ℝ φ q).comp (inr ℝ ℝ E)‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun e ↦ ?_
    have hneg := hspace (-e)
    rw [norm_neg, show ((0 : ℝ), -e) = -((0 : ℝ), e) by simp, map_neg, neg_neg] at hneg
    rw [one_mul, comp_apply, inr_apply, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hspace e], hneg⟩
  nlinarith [mul_le_mul_of_nonneg_left hnorm hM]

end Conormal

/-! ### Spacelike moving cones -/

namespace QuasilinearSystem

variable {n N : ℕ} {Q : QuasilinearSystem n N} {U : EuclideanSpace ℝ (Fin N)} {M : ℝ}
  {w : EuclideanSpace ℝ (Fin n)}

/-- If the round cone `(M, w)` dominates the system at `U` and `φ` lies above the backward cone
`φ(q) - ‖ξ - τ w‖ - M τ` near `q`, then the symbol `σ(U; dφ(q))` is negative semidefinite. -/
theorem Dominates.posSemidef_neg_symbol_fderiv (hU : Q.Dominates U M w)
    {φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {q : ℝ × EuclideanSpace ℝ (Fin n)}
    (hφ : ∀ᶠ h in 𝓝 (0 : ℝ × EuclideanSpace ℝ (Fin n)),
      φ q - ‖h.2 - h.1 • w‖ - M * h.1 ≤ φ (q + h)) :
    (-Q.symbol U (fderiv ℝ φ q)).PosSemidef := by
  obtain ⟨hM, hdom⟩ := (Q.dominates_iff U M w).1 hU
  rw [← Q.symbol_neg]
  refine hdom _ ?_
  simpa [neg_comp] using mul_norm_fderiv_comp_inr_le_of_eventually_le hM.le hφ

/-- A periodised moving cone of speed `M` and velocity `w` is spacelike for the system at every
state `U` at which the round cone `(M, w)` dominates: at every point `q` the symbol
`σ(U; dφ(q))` is negative semidefinite. -/
theorem Dominates.posSemidef_neg_symbol_fderiv_periodizedMovingCone (hU : Q.Dominates U M w)
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))) (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (R : ℝ) (q : ℝ × EuclideanSpace ℝ (Fin n)) :
    (-Q.symbol U (fderiv ℝ (periodizedMovingCone Λ t₀ x₀ w R M) q)).PosSemidef :=
  hU.posSemidef_neg_symbol_fderiv (Eventually.of_forall (sub_le_periodizedMovingCone_add q))

end QuasilinearSystem

end TauCeti
