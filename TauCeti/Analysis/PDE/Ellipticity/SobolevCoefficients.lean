/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.Seminorm
import TauCeti.Analysis.Sobolev.W1p.Convex
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Matrix

/-!
# Coefficient fields with entries in `W^{k,∞}(Ω)`

Let `a` be a matrix field on an open set `Ω ⊆ ℝⁿ` whose entries are almost everywhere the values of
elements of `W^{k,∞}(Ω)`. This file collects the facts about these coefficient fields that do not
involve an equation.

## Main declarations

* `TauCeti.PDE.aestronglyMeasurable_of_wkp_top`: such a field is a.e. strongly measurable on `Ω`.
* `TauCeti.PDE.exists_locallyLipschitzOn_ae_eq_of_wkp_top`: a coefficient field with entries in
  `W^{m+1,∞}(Ω)` agrees almost everywhere on `Ω` with one whose entries are locally Lipschitz, and
  Lipschitz on convex subsets of `Ω` with constant the essential supremum of the weak gradient.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.8.2, Theorem 4 (`W^{1,∞}` functions are
  locally Lipschitz).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

/-- A coefficient field whose entries are values of elements of `W^{k,∞}(Ω)` is a.e. strongly
measurable on `Ω`. -/
theorem aestronglyMeasurable_of_wkp_top {k : ℕ} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (A : ι → ι → Wkp mu Omega ∞ k)
    (hA : ∀ i j, (Wkp.value k (A i j) : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega]
      fun x => a x i j) : AEStronglyMeasurable a (mu.restrict Omega) :=
  Matrix.aestronglyMeasurable_iff_forall_apply.2 fun i j =>
    (Lp.aestronglyMeasurable _).congr (hA i j)

/-- **Locally Lipschitz representatives of coefficients in `W^{m+1,∞}`.** The precise
representatives of the entries of a coefficient field in `W^{m+1,∞}(Ω)` form a coefficient field
with locally Lipschitz entries, equal almost everywhere on `Ω` to the given one, whose entries are
again the values of the same elements of `W^{m+1,∞}(Ω)`. On every convex subset of `Ω` each entry is
Lipschitz with constant the essential supremum of its weak gradient; on `Ω` itself, which need not
be convex, it need not be. -/
theorem exists_locallyLipschitzOn_ae_eq_of_wkp_top {m : ℕ}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (A : ι → ι → Wkp mu Omega ∞ (m + 1))
    (hA : ∀ i j, (Wkp.value (m + 1) (A i j) : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega]
      fun x => a x i j) :
    ∃ a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ,
      (∀ i j, LocallyLipschitzOn (Omega : Set (EuclideanSpace ℝ ι)) fun x => a' x i j) ∧
        a' =ᵐ[mu.restrict Omega] a ∧
        (∀ i j, (Wkp.value (m + 1) (A i j) : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega]
          fun x => a' x i j) ∧
        ∀ i j ⦃s : Set (EuclideanSpace ℝ ι)⦄, Convex ℝ s → s ⊆ Omega →
          LipschitzOnWith ‖W1p.gradient (Wkp.firstOrder m (A i j))‖₊ (fun x => a' x i j) s := by
  set a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ := fun x => Matrix.of fun i j =>
    MeasureTheory.preciseRepresentative mu (W1p.value (Wkp.firstOrder m (A i j))) x
  have ha'a : ∀ i j, (fun x => a' x i j) =ᵐ[mu.restrict Omega] fun x => a x i j := fun i j =>
    (W1p.ae_eq_preciseRepresentative (Wkp.firstOrder m (A i j))).symm.trans
      (by rw [Wkp.value_firstOrder]; exact hA i j)
  refine ⟨a', fun i j => W1p.locallyLipschitzOn_preciseRepresentative _, ?_,
    fun i j => (hA i j).trans (ha'a i j).symm,
    fun i j _ hs hsΩ => W1p.lipschitzOnWith_preciseRepresentative_of_convex _ hs hsΩ⟩
  filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_all.2 (ha'a i)] with x hx
  ext i j
  exact hx i j

end TauCeti.PDE
