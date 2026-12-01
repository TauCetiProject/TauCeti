/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import TauCeti.Analysis.Calculus.IteratedGradient.Basic
public import TauCeti.Analysis.Sobolev.GraphStep.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Distribution.TestFunction.Inner
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# Arbitrary-order weak Sobolev spaces

This file constructs the real-valued Sobolev space `W^{k,p}(Ω)` for every natural number
`k`, on an open subset of a finite-dimensional real inner product space.  The first-order stage
is `TauCeti.W1p`.  Every successor stage applies `TauCeti.WeakDerivStep` to the highest weak
derivative of the preceding stage.  Thus an element of `W^{k+1,p}(Ω)` records an element of
`W^{k,p}(Ω)` and an `Lᵖ` weak derivative of its order-`k` derivative.

The iterated derivative fields are basis-free.  `TauCeti.IteratedGradient E 0` is `E`, the weak
gradient identified with a linear functional by the real inner product, and
`TauCeti.IteratedGradient E (j+1)` adds one continuous-linear derivative direction on the left.
Consequently the highest field of `W^{k+1,p}` has type
`Lᵖ(Ω; TauCeti.IteratedGradient E k)`.

Every stage is a closed weak-derivative graph, hence complete.  No boundedness or boundary
regularity of `Ω` is used.  The norm of `W^{1,p}(Ω)` is that of `TauCeti.W1p`: the `Lᵖ` norm of
the pointwise Euclidean norm of the value and the gradient.  Each later stage takes the Euclidean
product norm of its two components, so at every order `k + 2` and for every `p` the squared norm is
the sum of the squared norm of the one-order-lower component and the squared norm of the highest
weak derivative.  At order one this identity holds for `p = 2` but not in general; it fails, for
instance, for `sin` in `W^{1,∞}(ℝ)`.  The derivative fields above first order carry operator norms,
so the norm of `W^{k,2}(Ω)` with `k ≥ 2` need not be induced by an inner product: on
`Ω = (0,1)² ⊆ ℝ²`, for instance, `x²/2` and `y²/2` violate the parallelogram law.  It is a
Banach-space norm, not in general the Hilbert-space norm of `H^k(Ω)`.

For finite `p`, the full iterated weak-derivative graph topology is second countable, hence
separable. No separability assertion is made for `p = ∞`.

## Implementation notes

The bundled stage machinery `TauCeti.SobolevStage`, `TauCeti.firstSobolevStage`,
`TauCeti.SobolevStage.next`, and `TauCeti.sobolevStage` is public on purpose: it is what indexes
the type `TauCeti.Wkp`, so its normed, complete structure and the order `0` and `1` boundary cases
are recovered by unfolding it rather than by transport.  `TauCeti.firstSobolevStage`,
`TauCeti.SobolevStage.next`, and `TauCeti.Wkp` are reducible.  The recursion
`TauCeti.sobolevStage` is exposed but semireducible, so that at a concrete order instance search
stops at `(sobolevStage j).Space` and finds the
`TauCeti.SobolevStage` shortcut instances keyed there.  The shortcut instances are provided at both
the bundled-stage and `Wkp` indexings so instance search need not rederive these structures
through the recursion.  The identifications of `Wkp … 1` with `TauCeti.W1p` and of
`Wkp … (k + 2)` with a `TauCeti.WeakDerivStep` are therefore definitional but not reducible, and
`rw` and `simp` do not unfold `TauCeti.sobolevStage` to match across them in either direction: a
lemma stated for `TauCeti.W1p` or `TauCeti.WeakDerivStep` applied to a `Wkp … 1` or
`Wkp … (k + 2)` term, and a `Wkp`-indexed lemma applied to a term typed as `TauCeti.W1p` or
`TauCeti.WeakDerivStep`, must both be given their argument explicitly.
The projections below are sealed instead, and are used through their characteristic equations
`TauCeti.Wkp.lowerOrder_zero`, `TauCeti.Wkp.lowerOrder_succ`, `TauCeti.Wkp.iteratedGradient_zero`,
`TauCeti.Wkp.iteratedGradient_succ`, `TauCeti.Wkp.value_zero`, and `TauCeti.Wkp.value_succ`.

## Main declarations

* `TauCeti.Wkp`: `W^{k,p}(Ω)`, with `Wkp 0 = Lᵖ(Ω)` and `Wkp 1 = W1p`.
* `TauCeti.Wkp.lowerOrder`: the continuous projection `W^{k+1,p} → W^{k,p}`.
* `TauCeti.Wkp.toOrderL`: continuous linear truncation `W^{k,p}(Ω) →L[ℝ] W^{j,p}(Ω)` for `j ≤ k`.
* `TauCeti.Wkp.iteratedGradient`: the highest weak derivative of a positive-order Sobolev function.
* `TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient`: adjacent recorded derivatives satisfy the weak
  derivative identity.
* `TauCeti.Wkp.ae_value_add_sum_eq`: almost everywhere, the value of a sum of Sobolev functions is
  the sum of the almost-everywhere values of the summands.
* `TauCeti.Wkp.tendsto_eLpNorm_sub_of_tendsto`: convergence in `W^{k,p}(Ω)` gives convergence in
  `Lᵖ(Ω)` of any almost-everywhere representatives of the values.
* `TauCeti.Wkp.norm_le_mul_pow_of_ae_le`,
  `TauCeti.Wkp.norm_map_eq_of_measurePreserving_of_ae_norm_eq`:
  inductive `W^{k,p}` norm bounds and isometry criteria along quasi-measure-preserving and
  measure-preserving maps.

## References

The iterated weak-derivative definition and closed-graph completeness argument follow
L. C. Evans, *Partial Differential Equations*, Chapter 5, §5.2.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory TopologicalSpace

universe u

variable {E : Type u} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 <= p)]

/-- The bundled data used to iterate weak-derivative graph spaces.  Its `j`th stage carries the
space of order `j + 1` and its highest derivative projection. -/
structure SobolevStage (mu : Measure E) (Omega : Opens E)
    (p : ENNReal) [Fact (1 <= p)] (j : ℕ) where
  /-- The Sobolev space of order `j + 1`. -/
  Space : Type u
  /-- The normed additive commutative group structure on the order-`j + 1` Sobolev space. -/
  [normedAddCommGroup : NormedAddCommGroup Space]
  /-- The normed `ℝ`-space structure on the order-`j + 1` Sobolev space. -/
  [normedSpace : NormedSpace ℝ Space]
  /-- The completeness instance for the order-`j + 1` Sobolev space. -/
  [completeSpace : CompleteSpace Space]
  /-- The continuous projection to the highest weak derivative field. -/
  iteratedGradientL : Space →L[ℝ] Lp (IteratedGradient E j) p (mu.restrict Omega)

/-- The first stage of the arbitrary-order construction is `W1p`, whose highest-derivative
projection is the weak gradient. -/
@[reducible, expose] def firstSobolevStage : SobolevStage mu Omega p 0 where
  Space := W1p mu Omega p
  iteratedGradientL := W1p.gradientL

/-- Adjoin the weak derivative of a stage's highest derivative field. -/
@[reducible, expose] def SobolevStage.next {j : ℕ} (S : SobolevStage mu Omega p j) :
    SobolevStage mu Omega p (j + 1) :=
  letI : NormedAddCommGroup S.Space := S.normedAddCommGroup
  letI : NormedSpace ℝ S.Space := S.normedSpace
  letI : CompleteSpace S.Space := S.completeSpace
  { Space := WeakDerivStep mu Omega p S.iteratedGradientL
    iteratedGradientL := WeakDerivStep.weakFDerivL S.iteratedGradientL }

/-- The `j`th iterated weak-derivative stage, representing Sobolev order `j + 1`. -/
@[expose] def sobolevStage : (j : ℕ) → SobolevStage mu Omega p j
  | 0 => firstSobolevStage
  | j + 1 => (sobolevStage j).next

@[instance_reducible, expose] def SobolevStage.instNormedAddCommGroup
    (j : ℕ) : NormedAddCommGroup
      (sobolevStage (mu := mu) (Omega := Omega) (p := p) j).Space :=
  (sobolevStage (mu := mu) (Omega := Omega) (p := p) j).normedAddCommGroup

attribute [instance] SobolevStage.instNormedAddCommGroup

@[instance_reducible, expose] def SobolevStage.instNormedSpace
    (j : ℕ) : NormedSpace ℝ
      (sobolevStage (mu := mu) (Omega := Omega) (p := p) j).Space :=
  (sobolevStage (mu := mu) (Omega := Omega) (p := p) j).normedSpace

attribute [instance] SobolevStage.instNormedSpace

theorem SobolevStage.instCompleteSpace (j : ℕ) :
    CompleteSpace (sobolevStage (mu := mu) (Omega := Omega) (p := p) j).Space :=
  (sobolevStage (mu := mu) (Omega := Omega) (p := p) j).completeSpace

attribute [instance] SobolevStage.instCompleteSpace

/-- At finite exponent, every iterated weak-derivative graph stage is second countable. -/
instance SobolevStage.instSecondCountableTopology [Fact (p ≠ ⊤)] (j : ℕ) :
    SecondCountableTopology
      (sobolevStage (mu := mu) (Omega := Omega) (p := p) j).Space := by
  induction j with
  | zero =>
    -- The first stage is definitionally the value-gradient `Lᵖ` subspace `W1p`.
    exact (inferInstance : SecondCountableTopology (W1p mu Omega p))
  | succ j ih =>
    have := ih
    -- The next stage is a graph in the product of the preceding stage and an `Lᵖ` space.
    exact (inferInstance : SecondCountableTopology
      (WeakDerivStep mu Omega p
        (sobolevStage (mu := mu) (Omega := Omega) (p := p) j).iteratedGradientL))

/-- The arbitrary-order, real-valued weak Sobolev space `W^{k,p}(Ω)`.  At order zero this is
`Lᵖ(Ω)`; order one is `W1p`; every further order adjoins the weak derivative of the highest
derivative field from the preceding order. -/
@[reducible, expose] def Wkp (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E)
    (p : ENNReal) [Fact (1 <= p)] : ℕ → Type u
  | 0 => Lp ℝ p (mu.restrict Omega)
  | k + 1 => (sobolevStage (mu := mu) (Omega := Omega) (p := p) k).Space

@[instance_reducible, expose] def Wkp.instNormedAddCommGroup :
    (k : ℕ) → NormedAddCommGroup (Wkp mu Omega p k)
  | 0 => inferInstance
  | k + 1 => (sobolevStage (mu := mu) (Omega := Omega) (p := p) k).normedAddCommGroup

attribute [instance] Wkp.instNormedAddCommGroup

@[instance_reducible, expose] def Wkp.instNormedSpace :
    (k : ℕ) → NormedSpace ℝ (Wkp mu Omega p k)
  | 0 => inferInstance
  | k + 1 => (sobolevStage (mu := mu) (Omega := Omega) (p := p) k).normedSpace

attribute [instance] Wkp.instNormedSpace

/-- Every weak Sobolev space `W^{k,p}(Ω)` is complete in its iterated graph norm. -/
theorem Wkp.instCompleteSpace :
    (k : ℕ) → CompleteSpace (Wkp mu Omega p k)
  | 0 => inferInstance
  | k + 1 => (sobolevStage (mu := mu) (Omega := Omega) (p := p) k).completeSpace

attribute [instance] Wkp.instCompleteSpace

/-- At every order and finite exponent, the full weak Sobolev topology is second countable. -/
instance Wkp.instSecondCountableTopology [Fact (p ≠ ⊤)] :
    (k : ℕ) → SecondCountableTopology (Wkp mu Omega p k)
  | 0 => inferInstance
  | k + 1 => SobolevStage.instSecondCountableTopology k

namespace Wkp

/-- The continuous projection that forgets the highest weak derivative. -/
def lowerOrderL : (k : ℕ) → Wkp mu Omega p (k + 1) →L[ℝ] Wkp mu Omega p k
  | 0 => W1p.valueL
  | k + 1 => WeakDerivStep.prevL
      (sobolevStage (mu := mu) (Omega := Omega) (p := p) k).iteratedGradientL

/-- A positive-order Sobolev function regarded as a Sobolev function of one lower order. -/
def lowerOrder (k : ℕ) (u : Wkp mu Omega p (k + 1)) : Wkp mu Omega p k :=
  lowerOrderL k u

/-- Evaluating the continuous lower-order projection equals `lowerOrder`. -/
theorem lowerOrderL_apply (k : ℕ) (u : Wkp mu Omega p (k + 1)) :
    lowerOrderL k u = lowerOrder k u :=
  (rfl)

/-- The continuous projection to the first-order part of a positive-order Sobolev function. -/
def firstOrderL : (k : ℕ) → Wkp mu Omega p (k + 1) →L[ℝ] W1p mu Omega p
  | 0 => ContinuousLinearMap.id ℝ _
  | k + 1 => (firstOrderL k).comp (lowerOrderL (k + 1))

/-- Forget the derivatives above first order in a higher-order Sobolev function. -/
def firstOrder (k : ℕ) (u : Wkp mu Omega p (k + 1)) : W1p mu Omega p :=
  firstOrderL k u

/-- Evaluating the continuous first-order projection equals `firstOrder`. -/
theorem firstOrderL_apply (k : ℕ) (u : Wkp mu Omega p (k + 1)) :
    firstOrderL k u = firstOrder k u :=
  (rfl)

/-- The first-order part of a first-order Sobolev function is itself. -/
@[simp] theorem firstOrder_zero (u : Wkp mu Omega p 1) : firstOrder 0 u = u :=
  -- `firstOrderL 0` is the identity, and `Wkp … 1` unfolds to `W1p` because `sobolevStage 0`
  -- is `firstSobolevStage`.
  (rfl)

/-- Forgetting one derivative before taking the first-order part has no effect. -/
theorem firstOrder_succ (k : ℕ) (u : Wkp mu Omega p (k + 2)) :
    firstOrder (k + 1) u = firstOrder k (lowerOrder (k + 1) u) :=
  (rfl)

/-- The first-order part preserves subtraction. Unlike `value_sub` it is not `@[simp]`: the
simpNF linter finds that its left-hand side does not simplify with it. -/
theorem firstOrder_sub (k : ℕ) (u v : Wkp mu Omega p (k + 1)) :
    firstOrder k (u - v) = firstOrder k u - firstOrder k v :=
  map_sub (firstOrderL k) u v

/-- The continuous projection to the highest weak derivative of a positive-order Sobolev
function.  For `W^{k+1,p}` its target is `Lᵖ(Ω; IteratedGradient E k)`. -/
def iteratedGradientL (k : ℕ) : Wkp mu Omega p (k + 1) →L[ℝ]
    Lp (IteratedGradient E k) p (mu.restrict Omega) :=
  (sobolevStage (mu := mu) (Omega := Omega) (p := p) k).iteratedGradientL

/-- The highest weak derivative recorded by a positive-order Sobolev function. -/
def iteratedGradient (k : ℕ) (u : Wkp mu Omega p (k + 1)) :
    Lp (IteratedGradient E k) p (mu.restrict Omega) :=
  iteratedGradientL k u

/-- Evaluating the continuous highest-derivative projection equals `iteratedGradient`. -/
theorem iteratedGradientL_apply (k : ℕ) (u : Wkp mu Omega p (k + 1)) :
    iteratedGradientL k u = iteratedGradient k u :=
  (rfl)

/-- The highest weak derivative preserves subtraction. Unlike `value_sub` it is not `@[simp]`: the
simpNF linter finds that its left-hand side does not simplify with it. -/
theorem iteratedGradient_sub (k : ℕ) (u v : Wkp mu Omega p (k + 1)) :
    iteratedGradient k (u - v) = iteratedGradient k u - iteratedGradient k v :=
  map_sub (iteratedGradientL k) u v

/-- The continuous projection of a Sobolev function to its `Lᵖ` value component. -/
def valueL : (k : ℕ) → Wkp mu Omega p k →L[ℝ] Lp ℝ p (mu.restrict Omega)
  | 0 => ContinuousLinearMap.id ℝ _
  | k + 1 => (valueL k).comp (lowerOrderL k)

/-- The `Lᵖ` value component of an arbitrary-order Sobolev function. -/
def value (k : ℕ) (u : Wkp mu Omega p k) : Lp ℝ p (mu.restrict Omega) :=
  valueL k u

/-- Evaluating the continuous value projection equals `value`. -/
@[simp]
theorem valueL_apply (k : ℕ) (u : Wkp mu Omega p k) : valueL k u = value k u :=
  (rfl)

/-- The value component preserves addition. -/
@[simp]
theorem value_add (k : ℕ) (u v : Wkp mu Omega p k) :
    value k (u + v) = value k u + value k v :=
  map_add (valueL k) u v

/-- The value component preserves negation. -/
@[simp]
theorem value_neg (k : ℕ) (u : Wkp mu Omega p k) : value k (-u) = -value k u :=
  map_neg (valueL k) u

/-- The value component preserves subtraction. -/
@[simp]
theorem value_sub (k : ℕ) (u v : Wkp mu Omega p k) :
    value k (u - v) = value k u - value k v :=
  map_sub (valueL k) u v

/-- The value component preserves scalar multiplication. -/
@[simp]
theorem value_smul (k : ℕ) (c : ℝ) (u : Wkp mu Omega p k) :
    value k (c • u) = c • value k u :=
  map_smul (valueL k) c u

/-- The value component of the zero Sobolev function is zero. (The name `value_zero` is the
order-zero characteristic equation below.) -/
@[simp]
theorem value_zero' (k : ℕ) : value k (0 : Wkp mu Omega p k) = 0 :=
  map_zero (valueL k)

/-- On the whole space, the value of a Sobolev function is in `Lᵖ(μ)`. -/
theorem memLp_value (k : ℕ) (u : Wkp mu ⊤ p k) : MemLp (value k u : E → ℝ) p mu := by
  simpa using Lp.memLp (value k u)

/-- The value of a Sobolev function is locally integrable on `Ω`. -/
theorem locallyIntegrableOn_value (k : ℕ) (u : Wkp mu Omega p k) :
    LocallyIntegrableOn (value k u : E → ℝ) Omega mu :=
  locallyIntegrableOn_of_locallyIntegrable_restrict
    ((Lp.memLp (value k u)).locallyIntegrable Fact.out)

/-- The value of the zero Sobolev function vanishes almost everywhere. -/
theorem value_zero_ae (k : ℕ) : ⇑(value k (0 : Wkp mu Omega p k)) =ᵐ[mu.restrict Omega] 0 := by
  simpa only [value_zero'] using Lp.coeFn_zero ℝ p (mu.restrict Omega)

/-- The value of the negation of a Sobolev function is almost everywhere the negation of its
value. -/
theorem value_neg_ae (k : ℕ) (u : Wkp mu Omega p k) :
    ⇑(value k (-u)) =ᵐ[mu.restrict Omega] -⇑(value k u) := by
  simpa only [value_neg] using Lp.coeFn_neg (value k u)

/-- Negating a doubly indexed family of Sobolev functions with given values negates their values
almost everywhere, simultaneously over finitely many indices. -/
theorem ae_forall_value_neg_eq {ι κ : Type*} {k : ℕ} {Y : ι → κ → Wkp mu Omega p k}
    {c : ι → κ → E → ℝ} (hY : ∀ i j, ⇑(value k (Y i j)) =ᵐ[mu.restrict Omega] c i j)
    (s : Finset ι) (t : Finset κ) :
    ∀ᵐ x ∂mu.restrict Omega, ∀ i ∈ s, ∀ j ∈ t, value k (-Y i j) x = -c i j x :=
  s.eventually_all.2 fun i _ => t.eventually_all.2 fun j _ => by
    filter_upwards [value_neg_ae k (Y i j), hY i j] with x h₁ h₂
    rw [h₁, Pi.neg_apply, h₂]

/-- The highest weak derivative preserves negation. (Not `@[simp]`: the `simpNF` linter reports
that `simp` cannot use it to rewrite its own left-hand side.) -/
theorem iteratedGradient_neg (k : ℕ) (u : Wkp mu Omega p (k + 1)) :
    iteratedGradient k (-u) = -iteratedGradient k u :=
  map_neg (iteratedGradientL k) u

/-- The highest weak derivative of the negation of a Sobolev function is almost everywhere the
negation of its highest weak derivative. -/
theorem iteratedGradient_neg_ae (k : ℕ) (u : Wkp mu Omega p (k + 1)) :
    ⇑(iteratedGradient k (-u)) =ᵐ[mu.restrict Omega] -⇑(iteratedGradient k u) := by
  rw [iteratedGradient_neg]
  exact Lp.coeFn_neg (iteratedGradient k u)

/-- The value of a sum of two Sobolev functions is almost everywhere the sum of their values. -/
theorem value_add_ae (k : ℕ) (u v : Wkp mu Omega p k) :
    ⇑(value k (u + v)) =ᵐ[mu.restrict Omega] ⇑(value k u) + ⇑(value k v) := by
  simpa only [value_add] using Lp.coeFn_add (value k u) (value k v)

/-- The value of a difference of two Sobolev functions is almost everywhere the difference of their
values. -/
theorem value_sub_ae (k : ℕ) (u v : Wkp mu Omega p k) :
    ⇑(value k (u - v)) =ᵐ[mu.restrict Omega] ⇑(value k u) - ⇑(value k v) := by
  simpa only [value_sub] using Lp.coeFn_sub (value k u) (value k v)

/-- The value of a scalar multiple of a Sobolev function is almost everywhere the scalar multiple
of its value. -/
theorem value_smul_ae (k : ℕ) (c : ℝ) (u : Wkp mu Omega p k) :
    ⇑(value k (c • u)) =ᵐ[mu.restrict Omega] c • ⇑(value k u) := by
  simpa only [value_smul] using Lp.coeFn_smul c (value k u)

/-- The value of a finite sum of Sobolev functions is almost everywhere the sum of their values. -/
theorem value_finsetSum_ae {κ : Type*} (k : ℕ) (s : Finset κ) (u : κ → Wkp mu Omega p k) :
    ∀ᵐ x ∂mu.restrict Omega, value k (∑ j ∈ s, u j) x = ∑ j ∈ s, value k (u j) x := by
  have h : value k (∑ j ∈ s, u j) = ∑ j ∈ s, value k (u j) := by
    simp only [← valueL_apply, map_sum]
  filter_upwards [Lp.coeFn_fun_finsetSum s fun j => value k (u j)] with x hx
  rw [h, hx]

/-- Almost everywhere, the value of `Fe + ∑ᵢⱼ (M₁ᵢⱼ + M₂ᵢⱼ)`, summed over finite sets `s` and `t`,
is the value of `Fe` plus the sum of the values of the `M₁ᵢⱼ` and `M₂ᵢⱼ`, which are given almost
everywhere by `c₁` and `c₂`. -/
theorem ae_value_add_sum_eq {ι κ : Type*} {k : ℕ} (Fe : Wkp mu Omega p k) (s : Finset ι)
    (t : Finset κ) (M₁ M₂ : ι → κ → Wkp mu Omega p k) {c₁ c₂ : ι → κ → E → ℝ}
    (h₁ : ∀ᵐ x ∂mu.restrict Omega, ∀ i ∈ s, ∀ j ∈ t, Wkp.value k (M₁ i j) x = c₁ i j x)
    (h₂ : ∀ᵐ x ∂mu.restrict Omega, ∀ i ∈ s, ∀ j ∈ t, Wkp.value k (M₂ i j) x = c₂ i j x) :
    ∀ᵐ x ∂mu.restrict Omega,
      Wkp.value k (Fe + ∑ i ∈ s, ∑ j ∈ t, (M₁ i j + M₂ i j)) x =
        Wkp.value k Fe x + ∑ i ∈ s, ∑ j ∈ t, (c₁ i j x + c₂ i j x) := by
  rw [Wkp.value_add]
  filter_upwards [Lp.coeFn_add (Wkp.value k Fe) _,
    Wkp.value_finsetSum_ae k s fun i => ∑ j ∈ t, (M₁ i j + M₂ i j),
    (Filter.eventually_all_finset s).2 fun i _ =>
      Wkp.value_finsetSum_ae k t fun j => M₁ i j + M₂ i j,
    (Filter.eventually_all_finset s).2 fun i _ => (Filter.eventually_all_finset t).2 fun j _ =>
      Lp.coeFn_add (Wkp.value k (M₁ i j)) (Wkp.value k (M₂ i j)), h₁, h₂]
    with x h₃ h₄ h₅ h₆ h₇ h₈
  rw [h₃, Pi.add_apply, h₄]
  refine congrArg _ (Finset.sum_congr rfl fun i hi => ?_)
  rw [h₅ i hi]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Wkp.value_add, h₆ i hi j hj, Pi.add_apply, h₇ i hi j hj, h₈ i hi j hj]

/-- At order zero, the value component of a Sobolev function is the function itself. -/
@[simp]
theorem value_zero (u : Wkp mu Omega p 0) : value 0 u = u :=
  (rfl)

/-- Taking the value component commutes with forgetting the highest derivative. -/
theorem value_succ (k : ℕ) (u : Wkp mu Omega p (k + 1)) :
    value (k + 1) u = value k (lowerOrder k u) :=
  (rfl)

/-- A function agreeing almost everywhere with the value of an element of `W^{k+1,p}(Ω)` agrees
almost everywhere with the value of an element of `W^{k,p}(Ω)`, its lower-order part. -/
theorem exists_value_ae_eq_of_succ {k : ℕ} {ν : Measure E} {f : E → ℝ}
    (h : ∃ u : Wkp mu Omega p (k + 1), (value (k + 1) u : E → ℝ) =ᵐ[ν] f) :
    ∃ u : Wkp mu Omega p k, (value k u : E → ℝ) =ᵐ[ν] f :=
  let ⟨u, hu⟩ := h
  ⟨lowerOrder k u, by rwa [← value_succ]⟩

/-- A function agreeing almost everywhere on `Ω` with the value of an element of `W^{k,p}(Ω)` lies
in `Lᵖ(Ω)`. -/
theorem memLp_of_exists_value_ae_eq {k : ℕ} {f : E → ℝ}
    (h : ∃ u : Wkp mu Omega p k, (value k u : E → ℝ) =ᵐ[mu.restrict Omega] f) :
    MemLp f p (mu.restrict Omega) :=
  let ⟨u, hu⟩ := h
  (Lp.memLp (value k u)).ae_eq hu

/-- Convergence in `W^{k,p}(Ω)` gives convergence of the values in `Lᵖ(Ω)`. -/
theorem tendsto_value {α : Type*} {l : Filter α} {k : ℕ} {u : α → Wkp mu Omega p k}
    {v : Wkp mu Omega p k} (h : Filter.Tendsto u l (nhds v)) :
    Filter.Tendsto (fun i => value k (u i)) l (nhds (value k v)) :=
  ((valueL k).continuous.tendsto v).comp h

/-- If `u i → v` in `W^{k,p}(Ω)` along a filter `l` and the values of `u i` and `v` represent
`f i` and `g` almost everywhere on `Ω`, then `f i → g` in `Lᵖ(Ω)` along `l`. -/
theorem tendsto_eLpNorm_sub_of_tendsto {α : Type*} {l : Filter α} {k : ℕ}
    {u : α → Wkp mu Omega p k} {v : Wkp mu Omega p k} {f : α → E → ℝ} {g : E → ℝ}
    (huv : Filter.Tendsto u l (nhds v)) (hu : ∀ i, value k (u i) =ᵐ[mu.restrict Omega] f i)
    (hv : value k v =ᵐ[mu.restrict Omega] g) :
    Filter.Tendsto (fun i => eLpNorm (f i - g) p (mu.restrict Omega)) l (nhds 0) := by
  refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1
    (tendsto_value huv)).congr fun i => eLpNorm_congr_ae ?_
  exact (hu i).sub hv

/-- At first order, the generic lower-order projection is the `W1p` value projection. -/
@[simp]
theorem lowerOrder_zero (u : Wkp mu Omega p 1) : lowerOrder 0 u = W1p.value u :=
  -- `lowerOrderL 0` is `W1p.valueL`, and `Wkp … 1` unfolds to `W1p` (`sobolevStage 0` is
  -- `firstSobolevStage`).  `W1p.value` is sealed, so the identification goes through its
  -- application theorem.
  W1p.valueL_apply u

/-- At first order, the generic value projection is the `W1p` value projection. -/
@[simp]
theorem value_one (u : Wkp mu Omega p 1) : value 1 u = W1p.value u := by
  simp only [value_succ, value_zero, lowerOrder_zero]

/-- At first order, the generic highest derivative is the `W1p` weak gradient. -/
@[simp]
theorem iteratedGradient_zero (u : Wkp mu Omega p 1) :
    iteratedGradient 0 u = W1p.gradient u :=
  -- `iteratedGradientL 0` is `W1p.gradientL`, and `Wkp … 1` unfolds to `W1p` (`sobolevStage 0`
  -- is `firstSobolevStage`).  `W1p.gradient` is sealed, so the identification goes through its
  -- application theorem.
  W1p.gradientL_apply u

/-- Forgetting higher derivatives preserves the `Lᵖ` value. -/
@[simp] theorem value_firstOrder (k : ℕ) (u : Wkp mu Omega p (k + 1)) :
    W1p.value (firstOrder k u) = value (k + 1) u := by
  induction k with
  | zero => exact (value_one u).symm
  | succ k ih => rw [firstOrder_succ, ih, value_succ (k + 1) u]

/-- At second order, the first-order part is the lower-order part. -/
@[simp] theorem firstOrder_one (u : Wkp mu Omega p 2) : firstOrder 1 u = lowerOrder 1 u :=
  (firstOrder_succ 0 u).trans (firstOrder_zero _)

/-- At second order, the weak gradient of the first-order part is the highest derivative of the
lower-order part. -/
theorem gradient_firstOrder_one (u : Wkp mu Omega p 2) :
    W1p.gradient (firstOrder 1 u) = iteratedGradient 0 (lowerOrder 1 u) := by
  rw [firstOrder_one, iteratedGradient_zero]

/-- At second order, the `Lᵖ` value of the lower-order part is the `Lᵖ` value. -/
@[simp] theorem value_lowerOrder_one (u : Wkp mu Omega p 2) :
    W1p.value (lowerOrder 1 u) = value 2 u :=
  (congrArg W1p.value (firstOrder_one u)).symm.trans (value_firstOrder 1 u)

/-- The highest derivative projection is the one stored in the corresponding recursive stage. -/
theorem iteratedGradient_eq_sobolevStage_iteratedGradientL
    (k : ℕ) (u : Wkp mu Omega p (k + 1)) :
    iteratedGradient k u =
      (sobolevStage (mu := mu) (Omega := Omega) (p := p) k).iteratedGradientL u :=
  (rfl)

/-- Above first order, the lower-order projection is the preceding-component projection of the
generic weak-derivative graph step. -/
theorem lowerOrder_succ (k : ℕ) (u : Wkp mu Omega p (k + 2)) :
    lowerOrder (k + 1) u = WeakDerivStep.prev
      (sobolevStage (mu := mu) (Omega := Omega) (p := p) k).iteratedGradientL u :=
  WeakDerivStep.prevL_apply
    (sobolevStage (mu := mu) (Omega := Omega) (p := p) k).iteratedGradientL u

/-- Above first order, the highest derivative is the derivative component of the generic
weak-derivative graph step. -/
theorem iteratedGradient_succ (k : ℕ) (u : Wkp mu Omega p (k + 2)) :
    iteratedGradient (k + 1) u = WeakDerivStep.weakFDeriv
      (sobolevStage (mu := mu) (Omega := Omega) (p := p) k).iteratedGradientL u :=
  WeakDerivStep.weakFDerivL_apply
    (sobolevStage (mu := mu) (Omega := Omega) (p := p) k).iteratedGradientL u

/-- The first weak derivative identity, with the gradient identified with a linear functional
through the real inner product. -/
theorem hasWeakFDerivOn_value (u : Wkp mu Omega p 1) :
    HasWeakFDerivOn mu Omega (value 1 u)
      (fun x => innerSL ℝ (iteratedGradient 0 u x)) := by
  simpa only [value_one, iteratedGradient_zero] using
    W1p.hasWeakFDerivOn u

/-- Construct an order-`k+2` Sobolev function from an order-`k+1` function and a weak
derivative of its highest derivative. -/
def mk (k : ℕ) (u : Wkp mu Omega p (k + 1))
    (D : Lp (IteratedGradient E (k + 1)) p (mu.restrict Omega))
    (h : HasWeakFDerivOn mu Omega (iteratedGradient k u) D) : Wkp mu Omega p (k + 2) :=
  WeakDerivStep.mk
    (sobolevStage (mu := mu) (Omega := Omega) (p := p) k).iteratedGradientL u D h

/-- Forgetting the adjoined derivative of `mk k u D h` recovers `u`. -/
@[simp]
theorem lowerOrder_mk (k : ℕ) (u : Wkp mu Omega p (k + 1))
    (D : Lp (IteratedGradient E (k + 1)) p (mu.restrict Omega))
    (h : HasWeakFDerivOn mu Omega (iteratedGradient k u) D) :
    lowerOrder (k + 1) (mk k u D h) = u := by
  rw [lowerOrder_succ]
  exact WeakDerivStep.prev_mk
    (sobolevStage (mu := mu) (Omega := Omega) (p := p) k).iteratedGradientL u D h

/-- The value component of `mk k u D h` is the value component of `u`. -/
@[simp]
theorem value_mk (k : ℕ) (u : Wkp mu Omega p (k + 1))
    (D : Lp (IteratedGradient E (k + 1)) p (mu.restrict Omega))
    (h : HasWeakFDerivOn mu Omega (iteratedGradient k u) D) :
    value (k + 2) (mk k u D h) = value (k + 1) u := by
  rw [value_succ, lowerOrder_mk]

/-- The highest weak derivative of `mk k u D h` is the adjoined derivative `D`. -/
@[simp]
theorem iteratedGradient_mk (k : ℕ) (u : Wkp mu Omega p (k + 1))
    (D : Lp (IteratedGradient E (k + 1)) p (mu.restrict Omega))
    (h : HasWeakFDerivOn mu Omega (iteratedGradient k u) D) :
    iteratedGradient (k + 1) (mk k u D h) = D := by
  rw [iteratedGradient_succ]
  exact WeakDerivStep.weakFDeriv_mk
    (sobolevStage (mu := mu) (Omega := Omega) (p := p) k).iteratedGradientL u D h

/-- The highest derivative of an order-`k+2` Sobolev function is the weak Fréchet derivative
of the highest derivative of its order-`k+1` projection. -/
theorem hasWeakFDerivOn_iteratedGradient (k : ℕ) (u : Wkp mu Omega p (k + 2)) :
    HasWeakFDerivOn mu Omega (iteratedGradient k (lowerOrder (k + 1) u))
      (iteratedGradient (k + 1) u) := by
  rw [iteratedGradient_eq_sobolevStage_iteratedGradientL, lowerOrder_succ,
    iteratedGradient_succ]
  exact WeakDerivStep.hasWeakFDerivOn_base_prev
    (sobolevStage (mu := mu) (Omega := Omega) (p := p) k).iteratedGradientL u

/-- On an open subset of the line, the weak gradient of the first-order part of
`u ∈ W^{2,p}(Ω)` has weak derivative the weak Hessian evaluated in the direction `1`. -/
theorem hasWeakLineDerivOn_gradient_lowerOrder {mu : Measure ℝ} [mu.IsAddHaarMeasure]
    {Omega : Opens ℝ} (u : Wkp mu Omega p 2) :
    HasWeakLineDerivOn mu Omega (W1p.gradient (lowerOrder 1 u))
      (fun x => iteratedGradient 1 u x 1) 1 := by
  rw [← iteratedGradient_zero]
  exact (hasWeakFDerivOn_iteratedGradient 0 u).hasWeakLineDerivOn 1

/-- **A Sobolev function vanishing on an open subset has vanishing highest weak derivative
there.** If `u ∈ W^{k+1,p}(Ω)` vanishes almost everywhere on an open `V ⊆ Ω`, then its highest
weak derivative `iteratedGradient k u` vanishes almost everywhere on `V`. The first-order case is
`TauCeti.W1p.gradient_ae_eq_zero_of_value_ae_eq_zero`. -/
theorem iteratedGradient_ae_eq_zero_of_value_ae_eq_zero (k : ℕ) (u : Wkp mu Omega p (k + 1))
    {V : Opens E} (hV : V ≤ Omega) (hu : ∀ᵐ x ∂mu.restrict (V : Set E), value (k + 1) u x = 0) :
    ∀ᵐ x ∂mu.restrict (V : Set E), iteratedGradient k u x = 0 := by
  induction k with
  | zero =>
      rw [iteratedGradient_zero]
      exact W1p.gradient_ae_eq_zero_of_value_ae_eq_zero hV (by rw [← value_one]; exact hu)
  | succ k ih =>
      have hprev := ih (lowerOrder (k + 1) u) (by simpa only [value_succ] using hu)
      have hzero : HasWeakFDerivOn mu V (iteratedGradient k (lowerOrder (k + 1) u)) 0 :=
        hasWeakFDerivOn_zero.congr_ae (by filter_upwards [hprev] with x hx; exact hx.symm)
      exact ((hasWeakFDerivOn_iteratedGradient k u).mono hV).ae_eq hzero

/-- A variant of `TauCeti.Wkp.iteratedGradient_ae_eq_zero_of_value_ae_eq_zero` for an open set
`t` that need not lie in `Ω`: if `u ∈ W^{k+1,p}(Ω)` vanishes almost everywhere on `Ω ∩ t`, then
so does its highest weak derivative `iteratedGradient k u`. Taking `t = sᶜ` for a closed set `s`,
the weak derivatives of a function vanishing outside `s` vanish outside `s`. -/
theorem iteratedGradient_ae_eq_zero_of_value_ae_eq_zero_of_isOpen (k : ℕ)
    (u : Wkp mu Omega p (k + 1)) {t : Set E} (ht : IsOpen t)
    (hu : ∀ᵐ x ∂mu.restrict (Omega : Set E), x ∈ t → value (k + 1) u x = 0) :
    ∀ᵐ x ∂mu.restrict (Omega : Set E), x ∈ t → iteratedGradient k u x = 0 := by
  let V : Opens E := Omega ⊓ ⟨t, ht⟩
  have hVm : MeasurableSet (V : Set E) := V.isOpen.measurableSet
  have hval : ∀ᵐ x ∂mu.restrict (V : Set E), value (k + 1) u x = 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inf_le_left hu, ae_restrict_mem hVm]
      with x hx hxV using hx hxV.2
  have hV := (ae_restrict_iff' hVm).1
    (iteratedGradient_ae_eq_zero_of_value_ae_eq_zero k u inf_le_left hval)
  filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet, ae_restrict_of_ae hV]
    with x hxΩ hx hxt using hx ⟨hxΩ, hxt⟩

/-- Two positive-order Sobolev functions are equal when their lower-order components are equal;
uniqueness of weak derivatives determines the highest components. -/
theorem ext_lowerOrder (k : ℕ) {u v : Wkp mu Omega p (k + 1)}
    (h : lowerOrder k u = lowerOrder k v) : u = v := by
  cases k with
  | zero => exact W1p.ext_value (by simpa only [lowerOrder_zero] using h)
  | succ k =>
      rw [lowerOrder_succ, lowerOrder_succ] at h
      exact WeakDerivStep.ext h

/-- Two arbitrary-order Sobolev functions are equal when their `Lᵖ` value components are equal.
Successive uniqueness of weak derivatives determines every higher component. -/
@[ext]
theorem ext : ∀ (k : ℕ) {u v : Wkp mu Omega p k}, value k u = value k v → u = v
  | 0, _, _, h => by simpa only [value_zero] using h
  | k + 1, _, _, h => ext_lowerOrder k (ext k (by simpa only [value_succ] using h))

/-- The `Lᵖ` value map is injective on `W^{k,p}(Ω)`, by uniqueness of weak derivatives. -/
theorem valueL_injective (k : ℕ) :
    Function.Injective (valueL (mu := mu) (Omega := Omega) (p := p) k) :=
  fun _ _ h ↦ ext k (by simpa only [valueL_apply] using h)

open scoped Distributions in
/-- **Sobolev functions are determined by their integrals against test functions**: if
`∫ φ • u = ∫ φ • v` for every test function `φ` on `Ω`, then `u = v`. -/
theorem ext_of_forall_integral_smul_value_eq {k : ℕ} {u v : Wkp mu Omega p k}
    (h : ∀ φ : 𝓓(Omega, ℝ),
      ∫ x, (φ : E → ℝ) x • value k u x ∂mu = ∫ x, (φ : E → ℝ) x • value k v x ∂mu) :
    u = v :=
  ext k (Lp.ext (ae_eq_of_forall_integral_inner_eq (locallyIntegrableOn_value k u)
    (locallyIntegrableOn_value k v) fun φ ↦ by
      simpa only [RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm] using h φ))

/-- **Pairing with a fixed square-integrable function is continuous** on `W^{k,2}(Ω)`:
`u ↦ ∫_Ω u ψ` for `ψ ∈ L²(Ω)`. -/
theorem continuous_integral_value_mul (k : ℕ) {ψ : E → ℝ} (hψ : MemLp ψ 2 (mu.restrict Omega)) :
    Continuous fun u : Wkp mu Omega 2 k ↦ ∫ x in Omega, value k u x * ψ x ∂mu := by
  -- the integral is the `L²` inner product with `ψ`
  have key (u : Wkp mu Omega 2 k) :
      ∫ x in Omega, value k u x * ψ x ∂mu = inner ℝ (valueL k u) (hψ.toLp ψ) := by
    rw [L2.inner_def, valueL_apply]
    refine integral_congr_ae ?_
    filter_upwards [hψ.coeFn_toLp] with x hx
    rw [hx, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, mul_comm]
  simp_rw [key]
  exact (valueL k).continuous.inner continuous_const

/-- On the whole space, a Sobolev function is determined by its value almost everywhere. -/
theorem ext_ae {k : ℕ} {u v : Wkp mu ⊤ p k} (h : (value k u : E → ℝ) =ᵐ[mu] value k v) :
    u = v :=
  ext k (Lp.ext (by rwa [Filter.EventuallyEq, Measure.ae_restrict_coe_opens_top]))

/-- On an empty domain every Sobolev space is trivial. -/
theorem subsingleton_of_eq_empty (k : ℕ) (h : (Omega : Set E) = ∅) :
    Subsingleton (Wkp mu Omega p k) :=
  ⟨fun _ _ ↦ ext k (Lp.ext (Filter.Eventually.filter_mono
    (ae_eq_bot.2 (Measure.restrict_eq_zero.2 (by simp [h]))).le Filter.eventually_bot))⟩

/-- The graph norm controls the one-order-lower Sobolev component. -/
theorem norm_lowerOrder_le (k : ℕ) (u : Wkp mu Omega p (k + 1)) :
    ‖lowerOrder k u‖ ≤ ‖u‖ := by
  cases k with
  | zero =>
      rw [lowerOrder_zero]
      exact W1p.norm_value_le u
  | succ k =>
      rw [lowerOrder_succ]
      exact WeakDerivStep.norm_prev_le
        (sobolevStage (mu := mu) (Omega := Omega) (p := p) k).iteratedGradientL u

/-- The iterated graph norm controls the `Lᵖ` value component at every order. -/
theorem norm_value_le : ∀ (k : ℕ) (u : Wkp mu Omega p k), ‖value k u‖ ≤ ‖u‖
  | 0, u => by simpa only [value_zero] using le_rfl
  | k + 1, u =>
      (norm_value_le k (lowerOrder k u)).trans (norm_lowerOrder_le k u)

/-- The graph norm controls the highest weak derivative. -/
theorem norm_iteratedGradient_le (k : ℕ) (u : Wkp mu Omega p (k + 1)) :
    ‖iteratedGradient k u‖ ≤ ‖u‖ := by
  cases k with
  | zero =>
      rw [iteratedGradient_zero]
      exact W1p.norm_gradient_le u
  | succ k =>
      rw [iteratedGradient_succ]
      exact WeakDerivStep.norm_weakFDeriv_le
        (sobolevStage (mu := mu) (Omega := Omega) (p := p) k).iteratedGradientL u

/-- At order at least two, and for every exponent `p`, the squared graph norm is the sum of the
squared norms of the lower-order component and the highest weak derivative. -/
theorem norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ (k : ℕ)
    (u : Wkp mu Omega p (k + 2)) :
    ‖u‖ ^ 2 = ‖lowerOrder (k + 1) u‖ ^ 2 + ‖iteratedGradient (k + 1) u‖ ^ 2 := by
  rw [lowerOrder_succ, iteratedGradient_succ]
  exact WeakDerivStep.norm_sq_eq_norm_prev_sq_add_norm_weakFDeriv_sq
    (sobolevStage (mu := mu) (Omega := Omega) (p := p) k).iteratedGradientL u

/-- The Sobolev norm is bounded by the sum of the preceding component norm and the highest
weak-derivative norm, for every exponent and positive order. -/
theorem norm_le_norm_lowerOrder_add_norm_iteratedGradient (k : ℕ)
    (u : Wkp mu Omega p (k + 1)) :
    ‖u‖ ≤ ‖lowerOrder k u‖ + ‖iteratedGradient k u‖ := by
  cases k with
  | zero =>
      rw [lowerOrder_zero, iteratedGradient_zero]
      exact W1p.norm_le_norm_value_add_norm_gradient u
  | succ k =>
      rw [lowerOrder_succ, iteratedGradient_succ]
      exact WeakDerivStep.norm_le_norm_prev_add_norm_weakFDeriv
        (sobolevStage (mu := mu) (Omega := Omega) (p := p) k).iteratedGradientL u

/-- At exponent two, the squared graph norm at every positive order is the sum of the squared
norm of the lower-order component and the squared norm of the highest weak derivative.  The
exponent matters only at order one, where the norm is that of `TauCeti.W1p`; from order two on the
identity holds for every `p`
(`TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ`). -/
theorem norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq (k : ℕ)
    (u : Wkp mu Omega 2 (k + 1)) :
    ‖u‖ ^ 2 = ‖lowerOrder k u‖ ^ 2 + ‖iteratedGradient k u‖ ^ 2 := by
  cases k with
  | zero =>
      rw [lowerOrder_zero, iteratedGradient_zero]
      exact W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u
  | succ k =>
      exact norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ k u

/-- Convergence in a positive-order Sobolev norm is equivalent to convergence of the
preceding Sobolev component and the highest weak derivative. -/
theorem tendsto_iff_lowerOrder_iteratedGradient (k : ℕ) {I : Type*} {l : Filter I}
    {v : I → Wkp mu Omega p (k + 1)} {u : Wkp mu Omega p (k + 1)} :
    Filter.Tendsto v l (nhds u) ↔
      Filter.Tendsto (fun i => lowerOrder k (v i)) l (nhds (lowerOrder k u)) ∧
      Filter.Tendsto (fun i => iteratedGradient k (v i)) l
        (nhds (iteratedGradient k u)) := by
  cases k with
  | zero =>
      simp only [lowerOrder_zero, iteratedGradient_zero]
      exact W1p.tendsto_iff_value_gradient
  | succ k =>
      simp only [lowerOrder_succ, iteratedGradient_succ]
      exact WeakDerivStep.tendsto_iff_prev_weakFDeriv
        (base := (sobolevStage (mu := mu) (Omega := Omega) (p := p) k).iteratedGradientL)

/-- A map into a positive-order Sobolev space is continuous if and only if its preceding Sobolev
component and its highest weak derivative are continuous. -/
theorem continuous_iff_lowerOrder_iteratedGradient (k : ℕ) {Y : Type*} [TopologicalSpace Y]
    {f : Y → Wkp mu Omega p (k + 1)} :
    Continuous f ↔
      Continuous (fun y => lowerOrder k (f y)) ∧
        Continuous (fun y => iteratedGradient k (f y)) := by
  simp only [continuous_iff_continuousAt]
  exact ⟨fun h => ⟨fun y => ((tendsto_iff_lowerOrder_iteratedGradient k).1 (h y)).1,
      fun y => ((tendsto_iff_lowerOrder_iteratedGradient k).1 (h y)).2⟩,
    fun h y => (tendsto_iff_lowerOrder_iteratedGradient k).2 ⟨h.1 y, h.2 y⟩⟩

/-- Approximations defined at every order converge at every order once they converge at order
zero and in each highest weak derivative, provided they commute with `lowerOrder`. For each `u`
of order `k` satisfying a side condition `P k u` inherited by `lowerOrder`, `v k u hu` is a family
of approximations of `w k u`. -/
theorem tendsto_of_tendsto_iteratedGradient {U : Opens E} {I : Type*} {l : Filter I}
    {P : ∀ k, Wkp mu Omega p k → Prop} (hP : ∀ k u, P (k + 1) u → P k (lowerOrder k u))
    {v : ∀ k (u : Wkp mu Omega p k), P k u → I → Wkp mu U p k}
    {w : ∀ k, Wkp mu Omega p k → Wkp mu U p k}
    (hv : ∀ k u hu i, lowerOrder k (v (k + 1) u hu i) = v k (lowerOrder k u) (hP k u hu) i)
    (hw : ∀ k u, lowerOrder k (w (k + 1) u) = w k (lowerOrder k u))
    (hzero : ∀ u hu, Filter.Tendsto (v 0 u hu) l (nhds (w 0 u)))
    (hgrad : ∀ k u hu, Filter.Tendsto (fun i => iteratedGradient k (v (k + 1) u hu i)) l
      (nhds (iteratedGradient k (w (k + 1) u)))) :
    ∀ k u hu, Filter.Tendsto (v k u hu) l (nhds (w k u)) := by
  intro k
  induction k with
  | zero => exact hzero
  | succ k ih =>
      intro u hu
      refine (tendsto_iff_lowerOrder_iteratedGradient k).2 ⟨?_, hgrad k u hu⟩
      simpa only [hv, hw] using ih _ (hP k u hu)

/-! ### Order truncation -/

/-- Forget weak derivatives above order `j`, as a continuous linear map
`W^{k,p}(Ω) →L[ℝ] W^{j,p}(Ω)` for `j ≤ k`. At `j = k` this is the identity, and each step in `k`
precomposes with `TauCeti.Wkp.lowerOrderL`. -/
def toOrderL {j k : ℕ} (h : j ≤ k) : Wkp mu Omega p k →L[ℝ] Wkp mu Omega p j :=
  Nat.leRec (motive := fun k _ => Wkp mu Omega p k →L[ℝ] Wkp mu Omega p j)
    (ContinuousLinearMap.id ℝ _) (fun k _ ih => ih.comp (lowerOrderL k)) h

/-- Truncating a Sobolev space to its own order is the identity operator. -/
@[simp]
theorem toOrderL_self {k : ℕ} (h : k ≤ k) :
    toOrderL (mu := mu) (Omega := Omega) (p := p) h = ContinuousLinearMap.id ℝ _ := by
  obtain rfl : h = le_rfl := Subsingleton.elim _ _
  exact Nat.leRec_self _ _

/-- Truncation from order `k + 1` to order `j ≤ k` factors through forgetting the top derivative at
order `k + 1` followed by truncation from `k` to `j`. -/
theorem toOrderL_succ {j k : ℕ} (h₁ : j ≤ k) (h₂ : j ≤ k + 1) :
    toOrderL (mu := mu) (Omega := Omega) (p := p) h₂ = (toOrderL h₁).comp (lowerOrderL k) := by
  obtain rfl : h₂ = Nat.le_succ_of_le h₁ := Subsingleton.elim _ _
  exact Nat.leRec_succ _ _ _

/-- One-step truncation from `k + 1` to `k` is `TauCeti.Wkp.lowerOrderL`. -/
theorem toOrderL_le_succ (k : ℕ) (h : k ≤ k + 1) :
    toOrderL (mu := mu) (Omega := Omega) (p := p) h = lowerOrderL k := by
  rw [toOrderL_succ le_rfl h, toOrderL_self, ContinuousLinearMap.id_comp]

/-- Order truncations compose transitively as continuous linear maps. -/
@[simp]
theorem toOrderL_comp_toOrderL {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    (toOrderL (mu := mu) (Omega := Omega) (p := p) hij).comp (toOrderL hjk) =
      toOrderL (hij.trans hjk) := by
  induction hjk with
  | refl => simp
  | @step m hm ih =>
      rw [toOrderL_succ hm (Nat.le_succ_of_le hm), ← ContinuousLinearMap.comp_assoc, ih,
        ← toOrderL_succ (hij.trans hm) (hij.trans (Nat.le_succ_of_le hm))]

/-- Applying two successive order truncations equals truncating directly to the lowest order. -/
@[simp]
theorem toOrderL_toOrderL {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (u : Wkp mu Omega p k) :
    toOrderL hij (toOrderL hjk u) = toOrderL (hij.trans hjk) u := by
  rw [← ContinuousLinearMap.comp_apply, toOrderL_comp_toOrderL]

/-- Order truncation does not increase the norm. -/
theorem norm_toOrderL_apply_le {j k : ℕ} (h : j ≤ k) (u : Wkp mu Omega p k) :
    ‖toOrderL h u‖ ≤ ‖u‖ := by
  induction k, h using Nat.le_induction with
  | base => rw [toOrderL_self, ContinuousLinearMap.id_apply]
  | succ k h ih =>
    rw [toOrderL_succ h (Nat.le_succ_of_le h), ContinuousLinearMap.comp_apply]
    exact (ih _).trans (norm_lowerOrder_le k u)

/-- The truncation operator has norm at most one. -/
theorem opNorm_toOrderL_le {j k : ℕ} (h : j ≤ k) :
    ‖(toOrderL h : Wkp mu Omega p k →L[ℝ] Wkp mu Omega p j)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    simpa only [one_mul] using norm_toOrderL_apply_le h u

/-- Precomposing truncation with `lowerOrderL` increases the source order by one. -/
theorem toOrderL_comp_lowerOrderL {j k : ℕ} (h : j ≤ k) :
    (toOrderL (mu := mu) (Omega := Omega) (p := p) h).comp (lowerOrderL k) =
      toOrderL (Nat.le_succ_of_le h) :=
  (toOrderL_succ h (Nat.le_succ_of_le h)).symm

/-- Truncating after `lowerOrder` equals truncating directly from order `k + 1`. -/
@[simp]
theorem toOrderL_lowerOrder {j k : ℕ} (h : j ≤ k) (u : Wkp mu Omega p (k + 1)) :
    toOrderL h (lowerOrder k u) = toOrderL (Nat.le_succ_of_le h) u := by
  rw [← lowerOrderL_apply, ← ContinuousLinearMap.comp_apply, toOrderL_comp_lowerOrderL]

/-- Postcomposing truncation to order `j + 1` with `lowerOrderL j` truncates to order `j`. -/
theorem lowerOrderL_comp_toOrderL {j k : ℕ} (h : j + 1 ≤ k) :
    (lowerOrderL (mu := mu) (Omega := Omega) (p := p) j).comp (toOrderL h) =
      toOrderL (Nat.le_of_succ_le h) := by
  rw [← toOrderL_le_succ j (Nat.le_succ j), toOrderL_comp_toOrderL]

/-- Forgetting one further derivative after truncating to `j + 1` truncates to `j`. -/
theorem lowerOrder_toOrderL {j k : ℕ} (h : j + 1 ≤ k) (u : Wkp mu Omega p k) :
    lowerOrder j (toOrderL h u) = toOrderL (Nat.le_of_succ_le h) u := by
  rw [← lowerOrderL_apply, ← ContinuousLinearMap.comp_apply, lowerOrderL_comp_toOrderL]

/-- Evaluating truncation to order zero yields the `Lᵖ` value component. -/
theorem toOrderL_zero_left_apply (k : ℕ) (h : 0 ≤ k) (u : Wkp mu Omega p k) :
    toOrderL h u = value k u := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [toOrderL_succ (Nat.zero_le k) h, ContinuousLinearMap.comp_apply, lowerOrderL_apply,
        ih (Nat.zero_le k), ← value_succ]

/-- Truncating to order zero is the continuous `Lᵖ` value projection `valueL`. -/
theorem toOrderL_zero_left (k : ℕ) (h : 0 ≤ k) :
    toOrderL (mu := mu) (Omega := Omega) (p := p) h = valueL k :=
  ContinuousLinearMap.ext fun u => (toOrderL_zero_left_apply k h u).trans (valueL_apply k u).symm

/-- Evaluating truncation to order one on `W^{k+1,p}` agrees with `firstOrder`. -/
theorem toOrderL_one_left_apply (k : ℕ) (h : 1 ≤ k + 1) (u : Wkp mu Omega p (k + 1)) :
    toOrderL h u = firstOrder k u := by
  induction k with
  | zero =>
      rw [toOrderL_self, ContinuousLinearMap.id_apply]
      exact (firstOrder_zero u).symm
  | succ k ih =>
      rw [toOrderL_succ (Nat.succ_le_succ (Nat.zero_le k)) h, ContinuousLinearMap.comp_apply,
        lowerOrderL_apply, ih (Nat.succ_le_succ (Nat.zero_le k)) (lowerOrder (k + 1) u),
        ← firstOrder_succ]

/-- Truncating a positive-order Sobolev space to order one is `firstOrderL`. -/
theorem toOrderL_one_left (k : ℕ) (h : 1 ≤ k + 1) :
    toOrderL (mu := mu) (Omega := Omega) (p := p) h = firstOrderL k :=
  ContinuousLinearMap.ext fun u =>
    (toOrderL_one_left_apply k h u).trans (firstOrderL_apply k u).symm

/-- The `Lᵖ` value projection commutes with order truncation at the operator level. -/
@[simp]
theorem valueL_comp_toOrderL {j k : ℕ} (h : j ≤ k) :
    (valueL (mu := mu) (Omega := Omega) (p := p) j).comp (toOrderL h) = valueL k := by
  rw [← toOrderL_zero_left j (Nat.zero_le j), toOrderL_comp_toOrderL, toOrderL_zero_left]

/-- Order truncation preserves the `Lᵖ` value component. -/
@[simp]
theorem value_toOrderL {j k : ℕ} (h : j ≤ k) (u : Wkp mu Omega p k) :
    value j (toOrderL h u) = value k u := by
  rw [← valueL_apply, ← ContinuousLinearMap.comp_apply, valueL_comp_toOrderL, valueL_apply]

/-- Truncating `mk k u D hw` to any order `j ≤ k + 1` forgets the adjoined derivative `D` and
truncates `u`. -/
theorem toOrderL_mk {j k : ℕ} (h₁ : j ≤ k + 1) (h₂ : j ≤ k + 2) (u : Wkp mu Omega p (k + 1))
    (D : Lp (IteratedGradient E (k + 1)) p (mu.restrict Omega))
    (hw : HasWeakFDerivOn mu Omega (iteratedGradient k u) D) :
    toOrderL h₂ (mk k u D hw) = toOrderL h₁ u := by
  rw [toOrderL_succ h₁ h₂, ContinuousLinearMap.comp_apply, lowerOrderL_apply, lowerOrder_mk]

/-- Order truncation is injective because weak derivatives are determined uniquely by the `Lᵖ`
value component. -/
theorem toOrderL_injective {j k : ℕ} (h : j ≤ k) :
    Function.Injective (toOrderL (mu := mu) (Omega := Omega) (p := p) h) := by
  intro u v huv
  apply ext k
  rw [← value_toOrderL h u, ← value_toOrderL h v, huv]

/-- Order truncation is norm-nonincreasing. -/
theorem norm_toOrderL_le {j k : ℕ} (h : j ≤ k) (u : Wkp mu Omega p k) :
    ‖toOrderL h u‖ ≤ ‖u‖ := by
  induction h with
  | refl => simp
  | @step m hm ih =>
      rw [toOrderL_succ hm (Nat.le_succ_of_le hm), ContinuousLinearMap.comp_apply,
        lowerOrderL_apply]
      exact (ih (lowerOrder m u)).trans (norm_lowerOrder_le m u)

/-- The operator norm of `toOrderL` is at most one. -/
theorem norm_toOrderL_le_one {j k : ℕ} (h : j ≤ k) :
    ‖toOrderL (mu := mu) (Omega := Omega) (p := p) h‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    simpa only [one_mul] using norm_toOrderL_le h u

/-- For `1 ≤ k`, the `Lᵖ` value of `u ∈ W^{k,p}(Ω)` has weak Fréchet derivative given by pairing
with the first weak gradient `iteratedGradient 0 (toOrderL h u)`. -/
theorem hasWeakFDerivOn_value_toOrderL {k : ℕ} (h : 1 ≤ k) (u : Wkp mu Omega p k) :
    HasWeakFDerivOn mu Omega (value k u)
      (fun x => innerSL ℝ (iteratedGradient 0 (toOrderL h u) x)) := by
  simpa only [value_toOrderL h u] using hasWeakFDerivOn_value (toOrderL h u)

/-- Adjacent intermediate weak derivatives extracted via `toOrderL` satisfy the weak Fréchet
derivative relation on `Ω`. -/
theorem hasWeakFDerivOn_iteratedGradient_toOrderL {j k : ℕ} (h : j + 2 ≤ k)
    (u : Wkp mu Omega p k) :
    HasWeakFDerivOn mu Omega
      (iteratedGradient j (toOrderL (Nat.le_of_succ_le h) u))
      (iteratedGradient (j + 1) (toOrderL h u)) := by
  rw [← lowerOrder_toOrderL h u]
  exact hasWeakFDerivOn_iteratedGradient j (toOrderL h u)

/-- **Inductive `W^{k,p}` norm bound along a quasi-measure-preserving map.** Suppose a family of
maps `T k : W^{k,p}(W) → W^{k,p}(Ω)` commutes with `lowerOrder`, with `0 ≤ C` and `1 ≤ M`, and
satisfies:
* at order zero, the norm upper bound `‖T 0 u‖ ≤ C * ‖u‖`;
* at order one, a.e. pointwise upper bounds by `M` on the value and first weak gradient of `T 1 u`
  relative to `u ∘ Φ`, together with an `Lᵖ` jet norm comparison giving `‖f‖ ≤ C * M * ‖g‖` from
  `‖f x‖ ≤ M * ‖g (Φ x)‖` a.e.;
* at orders `k + 2`, the highest weak-derivative norm upper bound
  `‖iteratedGradient (k + 1) (T (k + 2) u)‖ ≤ C * M ^ (k + 2) * ‖iteratedGradient (k + 1) u‖`.
Then `‖T k u‖ ≤ C * M ^ k * ‖u‖` for every order `k`. -/
theorem norm_le_mul_pow_of_ae_le {E' : Type*} [MeasurableSpace E'] [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [BorelSpace E']
    {ν : Measure E'} [ν.IsAddHaarMeasure] {W : Opens E'}
    {Φ : E → E'} (hΦ : QuasiMeasurePreserving Φ (mu.restrict Omega) (ν.restrict W))
    (T : ∀ k, Wkp ν W p k → Wkp mu Omega p k)
    (hlow : ∀ k (u : Wkp ν W p (k + 1)), lowerOrder k (T (k + 1) u) = T k (lowerOrder k u))
    {C M : ℝ} (hC : 0 ≤ C) (hM : 1 ≤ M)
    (h0 : ∀ u : Wkp ν W p 0, ‖T 0 u‖ ≤ C * ‖u‖)
    (hjet : ∀ (f : Sobolev1JetLp mu Omega p) (g : Sobolev1JetLp ν W p),
      (∀ᵐ x ∂mu.restrict Omega, ‖f x‖ ≤ M * ‖g (Φ x)‖) → ‖f‖ ≤ C * M * ‖g‖)
    (hval₁ : ∀ u : Wkp ν W p 1,
      ∀ᵐ x ∂mu.restrict Omega, ‖value 1 (T 1 u) x‖ ≤ M * ‖value 1 u (Φ x)‖)
    (hgrad₁ : ∀ u : Wkp ν W p 1,
      ∀ᵐ x ∂mu.restrict Omega,
        ‖iteratedGradient 0 (T 1 u) x‖ ≤ M * ‖iteratedGradient 0 u (Φ x)‖)
    (hgrad : ∀ k (u : Wkp ν W p (k + 2)),
      ‖iteratedGradient (k + 1) (T (k + 2) u)‖ ≤
        C * M ^ (k + 2) * ‖iteratedGradient (k + 1) u‖) :
    ∀ (k : ℕ) (u : Wkp ν W p k), ‖T k u‖ ≤ C * M ^ k * ‖u‖
  | 0, u => by simpa only [pow_zero, mul_one] using h0 u
  | 1, u => by
      have hpt := W1p.ae_norm_apply_le_mul_of_ae_le hΦ
        (v := firstOrder 0 (T 1 u)) (u := firstOrder 0 u) (zero_le_one.trans hM)
        (by
          filter_upwards [hval₁ u] with x hx
          rwa [value_firstOrder, value_firstOrder])
        (by
          filter_upwards [hgrad₁ u] with x hx
          rwa [firstOrder_zero, firstOrder_zero, ← iteratedGradient_zero, ← iteratedGradient_zero])
      have h1 := hjet _ _ hpt
      rwa [Submodule.norm_coe, Submodule.norm_coe, firstOrder_zero, firstOrder_zero,
        ← pow_one M] at h1
  | k + 2, u => by
      have hlow' : ‖lowerOrder (k + 1) (T (k + 2) u)‖ ≤
          C * M ^ (k + 2) * ‖lowerOrder (k + 1) u‖ := by
        rw [hlow]
        exact (norm_le_mul_pow_of_ae_le hΦ T hlow hC hM h0 hjet hval₁ hgrad₁ hgrad (k + 1)
          (lowerOrder (k + 1) u)).trans <|
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM (Nat.le_succ _)) hC) (norm_nonneg _)
      have hgrad' := hgrad k u
      refine le_of_pow_le_pow_left₀ two_ne_zero
        (mul_nonneg (mul_nonneg hC (pow_nonneg (zero_le_one.trans hM) _)) (norm_nonneg _)) ?_
      rw [norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ k (T (k + 2) u),
        mul_pow, norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ k u, mul_add,
        ← mul_pow, ← mul_pow]
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hlow' 2)
        (pow_le_pow_left₀ (norm_nonneg _) hgrad' 2)

/-- **Inductive `W^{k,p}` norm equality along a measure-preserving map.** If `T k` commutes with
`lowerOrder` and preserves the pointwise norms of the value at order zero and of the highest weak
derivative almost everywhere along a measure-preserving map `Φ`, then `‖T k u‖ = ‖u‖` for every
order `k`. -/
theorem norm_map_eq_of_measurePreserving_of_ae_norm_eq {E' : Type*} [MeasurableSpace E']
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [BorelSpace E']
    {ν : Measure E'} [ν.IsAddHaarMeasure] {W : Opens E'}
    {Φ : E → E'} (hΦ : MeasurePreserving Φ (mu.restrict Omega) (ν.restrict W))
    (T : ∀ k, Wkp ν W p k → Wkp mu Omega p k)
    (hlow : ∀ k (u : Wkp ν W p (k + 1)), lowerOrder k (T (k + 1) u) = T k (lowerOrder k u))
    (hval₀ : ∀ u : Wkp ν W p 0,
      ∀ᵐ x ∂mu.restrict Omega, ‖value 0 (T 0 u) x‖ = ‖value 0 u (Φ x)‖)
    (hgrad : ∀ k (u : Wkp ν W p (k + 1)),
      ∀ᵐ x ∂mu.restrict Omega,
        ‖iteratedGradient k (T (k + 1) u) x‖ = ‖iteratedGradient k u (Φ x)‖) :
    ∀ (k : ℕ) (u : Wkp ν W p k), ‖T k u‖ = ‖u‖
  | 0, u => by
      rw [← value_zero (T 0 u)]
      conv_rhs => rw [← value_zero u]
      refine (Lp.norm_eq_norm_of_ae_eq ?_).trans (Lp.norm_compMeasurePreserving (value 0 u) hΦ)
      filter_upwards [hval₀ u, Lp.coeFn_compMeasurePreserving (value 0 u) hΦ] with x hx hcomp
      rw [hx, hcomp, Function.comp_apply]
  | 1, u => by
      have hpt := W1p.ae_norm_apply_eq_of_ae_eq hΦ.quasiMeasurePreserving
        (v := firstOrder 0 (T 1 u)) (u := firstOrder 0 u)
        (by
          filter_upwards [hval₀ (lowerOrder 0 u)] with x hx
          rwa [value_firstOrder, value_firstOrder, value_succ, value_succ, hlow 0 u])
        (by
          filter_upwards [hgrad 0 u] with x hx
          rwa [firstOrder_zero, firstOrder_zero, ← iteratedGradient_zero, ← iteratedGradient_zero])
      have h1 := (Lp.norm_eq_norm_of_ae_eq <| by
        filter_upwards [hpt,
          Lp.coeFn_compMeasurePreserving (firstOrder 0 u : Sobolev1JetLp ν W p) hΦ]
          with x hx hcomp
        rw [hx, hcomp, Function.comp_apply]).trans
        (Lp.norm_compMeasurePreserving (firstOrder 0 u : Sobolev1JetLp ν W p) hΦ)
      rwa [Submodule.norm_coe, Submodule.norm_coe, firstOrder_zero, firstOrder_zero] at h1
  | k + 2, u => by
      have hlow' : ‖lowerOrder (k + 1) (T (k + 2) u)‖ = ‖lowerOrder (k + 1) u‖ := by
        rw [hlow]
        exact norm_map_eq_of_measurePreserving_of_ae_norm_eq hΦ T hlow hval₀ hgrad (k + 1)
          (lowerOrder (k + 1) u)
      have hgrad' : ‖iteratedGradient (k + 1) (T (k + 2) u)‖ = ‖iteratedGradient (k + 1) u‖ := by
        refine (Lp.norm_eq_norm_of_ae_eq ?_).trans
          (Lp.norm_compMeasurePreserving (iteratedGradient (k + 1) u) hΦ)
        filter_upwards [hgrad (k + 1) u,
          Lp.coeFn_compMeasurePreserving (iteratedGradient (k + 1) u) hΦ] with x hx hcomp
        rw [hx, hcomp, Function.comp_apply]
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ k (T (k + 2) u),
        norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ k u, hlow', hgrad']

end Wkp

end TauCeti
