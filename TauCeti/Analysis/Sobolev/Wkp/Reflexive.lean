/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Prod
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule
import TauCeti.Analysis.Sobolev.Wkp.Compactness
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Reflexivity of `W^{k,p}(Ω)`

For `1 < p < ∞` and every order `k`, the Sobolev space `W^{k,p}(Ω)` on an open subset `Ω` of a
finite-dimensional real inner product space is reflexive
(`TauCeti.Wkp.surjective_inclusionInDoubleDual`). Consequently a bounded sequence in `W^{k,p}(Ω)`
has a subsequence converging weakly in `W^{k,p}(Ω)`
(`TauCeti.tendsto_subseq_toWeakSpace_of_isBounded`), and along it every bounded linear image, such
as the value in `Lᵖ(Ω)` or the highest weak derivative, converges weakly too. This is the weak
compactness used to pass to the limit in sequences of solutions of elliptic equations bounded in
`W^{k,p}`, for instance in the compactness arguments behind a priori estimates whose constants are
uniform over a class of coefficients.

The graph norm of `W^{k,p}(Ω)` is not uniformly convex, so the Milman–Pettis theorem does not apply
to it directly. Instead the argument is by induction on `k`. At order zero `W^{0,p}(Ω) = Lᵖ(Ω)` is
uniformly convex, hence reflexive (`MeasureTheory.Lp.surjective_inclusionInDoubleDual`). At order
`k + 1` the lower-order part and the highest weak derivative embed `W^{k+1,p}(Ω)` antilipschitz
into `W^{k,p}(Ω) × Lᵖ(Ω; D^{k+1})`
(`TauCeti.Wkp.antilipschitzWith_lowerOrderL_prod_iteratedGradientL`). The first factor is reflexive
by induction, the second because the finite-dimensional space of iterated gradients is isomorphic to
a Euclidean space (`MeasureTheory.Lp.surjective_inclusionInDoubleDual_of_antilipschitz`), their
product is reflexive (`TauCeti.surjective_inclusionInDoubleDual_prod`), and a Banach space embedded
antilipschitz into a reflexive space is reflexive
(`ContinuousLinearMap.surjective_inclusionInDoubleDual_of_antilipschitz`).

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer,
  2011, Proposition 8.1 and Proposition 9.1 (reflexivity of `W^{1,p}` through an isometric
  embedding into a product of `Lᵖ` spaces).
-/

public section

open MeasureTheory Function NormedSpace
open scoped ENNReal

namespace TauCeti.Wkp

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : TopologicalSpace.Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **`W^{k,p}(Ω)` is reflexive for `1 < p < ∞`**, at every order `k`. -/
theorem surjective_inclusionInDoubleDual (hp : 1 < p) (hp_top : p ≠ ∞) (k : ℕ) :
    Surjective (inclusionInDoubleDual ℝ (Wkp mu Omega p k)) := by
  induction k with
  | zero => exact Lp.surjective_inclusionInDoubleDual (𝕜 := ℝ) hp hp_top
  | succ k ih =>
    -- The iterated gradients form a finite-dimensional space, isomorphic to a Euclidean one.
    let e : IteratedGradient E k ≃L[ℝ]
        EuclideanSpace ℝ (Fin (Module.finrank ℝ (IteratedGradient E k))) :=
      ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
    have hD : Surjective (inclusionInDoubleDual ℝ
        (Lp (IteratedGradient E k) p (mu.restrict (Omega : Set E)))) :=
      Lp.surjective_inclusionInDoubleDual_of_antilipschitz (𝕜 := ℝ) hp hp_top
        e.toContinuousLinearMap e.antilipschitzWith
    exact ContinuousLinearMap.surjective_inclusionInDoubleDual_of_antilipschitz _
      (antilipschitzWith_lowerOrderL_prod_iteratedGradientL k)
      (surjective_inclusionInDoubleDual_prod ih hD)

end TauCeti.Wkp
