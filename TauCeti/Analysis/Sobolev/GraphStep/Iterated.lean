/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import TauCeti.Analysis.Sobolev.GraphStep.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Iterated
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Sobolev.WeakDeriv.Coordinates
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.ContinuousLinearEquiv

/-!
# Banach-valued Sobolev spaces of arbitrary order

For an open set `Ω` in a finite-dimensional real normed space `E`, a measure `μ`, `1 ≤ p ≤ ∞` and a
real Banach space `X`, this file builds the Sobolev space `W^{k,p}(Ω; X)` of every order `k` as a
closed graph, and identifies it with the functions whose iterated weak derivatives of order at most
`k` all lie in `Lᵖ`.

The membership criterion `TauCeti.MemWkp k p Ω u μ` says that `u ∈ Lᵖ(Ω; X)` and that for every
`n ≤ k` and all directions `v : Fin n → E` the iterated weak derivative of `u` along `v`
(`TauCeti.HasWeakIteratedLineDerivOn`) exists and lies in `Lᵖ(Ω; X)`. Each derivative is required
on its own; nothing is assumed about intermediate derivatives. Taking coordinate vectors with
multiplicities gives the weak partial derivatives `∂ᵅu`, `|α| ≤ k`.

The graph `(TauCeti.sobolevGraph μ Ω p X k).Carrier` starts from `Lᵖ(Ω; X)` at order zero, and
each later order applies `TauCeti.WeakDerivStep` to the highest weak derivative of the previous
one. The highest derivative of order `n` is recorded as a field of continuous `n`-linear maps
`E [×n]→L[ℝ] X`; the new direction is the first argument, as for `iteratedFDeriv`. Every stage is
a closed graph and hence a Banach space. Its continuous linear map
`(TauCeti.sobolevGraph μ Ω p X k).value` to `Lᵖ(Ω; X)` records the underlying function.

The main result, `TauCeti.memWkp_iff_existsUnique_sobolevGraph_value_eq`, states that an element
`f ∈ Lᵖ(Ω; X)` satisfies `TauCeti.MemWkp k p Ω f μ` exactly when it is the value of a unique element
of the graph of order `k`. Along the way, the highest field of a graph element evaluated at `v` is
the iterated weak derivative of its value along `v`
(`TauCeti.hasWeakIteratedLineDerivOn_sobolevGraph_highest`). For the converse, the iterated weak
derivatives along words in a basis of `E` are assembled into a field of multilinear maps, which is
then shown to be the weak derivative of the previous highest field.

## Main declarations

* `TauCeti.MemWkp`: membership in `W^{k,p}(Ω; X)` through iterated weak derivatives.
* `TauCeti.SobolevGraphStage`, `TauCeti.SobolevGraphStage.next`: a graph space carrying a value
  map and a highest derivative field, and the stage obtained by adjoining one more weak derivative.
* `TauCeti.SobolevGraphStage.exists_next_highest_eq`: an `Lᵖ` field whose left currying is a weak
  derivative of the highest field is the highest field of an element of the next stage.
* `TauCeti.sobolevGraph`: the graph of order `k`.
* `TauCeti.hasWeakIteratedLineDerivOn_sobolevGraph_highest`: the highest field gives the iterated
  weak derivatives of the value.
* `TauCeti.sobolevGraph_value_injective`: an element of the graph is determined by its value.
* `TauCeti.memWkp_iff_existsUnique_sobolevGraph_value_eq`: the graph realizes exactly the functions
  in `W^{k,p}(Ω; X)`.

## Implementation notes

As for the scalar `TauCeti.Wkp`, the stages are bundled in a structure so that the recursion can
change the carrier type. `TauCeti.SobolevGraphStage.base` and `TauCeti.SobolevGraphStage.next` are
reducible, so the carrier of `(sobolevGraph μ Ω p X k).next` is literally a `TauCeti.WeakDerivStep`
and its API applies. The body of the recursion `TauCeti.sobolevGraph` is not exposed; use
`TauCeti.sobolevGraph_zero` and `TauCeti.sobolevGraph_succ` to unfold it.

## References

* L. C. Evans, *Partial Differential Equations*, Chapter 5, §5.2.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Section 2.5 (weak derivatives of Bochner functions).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory TopologicalSpace
open scoped ENNReal

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-! ### Membership through iterated weak derivatives -/

section MemWkp

/-- `MemWkp k p Ω u μ` says that `u` belongs to the Sobolev space `W^{k,p}(Ω; X)`: `u` lies in
`Lᵖ(Ω; X)`, and for every order `n ≤ k` and all directions `v : Fin n → E`, `u` has an iterated weak
derivative along `v` on `Ω` (`TauCeti.HasWeakIteratedLineDerivOn`) lying in `Lᵖ(Ω; X)`. Each
derivative is asked for separately; intermediate derivatives are not assumed to exist. As in the
definition of weak derivatives, the order-zero condition forces `X` to be complete. -/
def MemWkp (k : ℕ) (p : ℝ≥0∞) (Ω : Opens E) (u : E → X) (μ : Measure E := by volume_tac) :
    Prop :=
  MemLp u p (μ.restrict Ω) ∧ ∀ n ≤ k, ∀ v : Fin n → E,
    ∃ u' : E → X, MemLp u' p (μ.restrict Ω) ∧ HasWeakIteratedLineDerivOn μ Ω u u' v

variable {k j : ℕ} {p : ℝ≥0∞} {Ω : Opens E} {u : E → X} {μ : Measure E}

/-- The constructor-and-eliminator form of `TauCeti.MemWkp`. The definition is sealed by the
module system, so downstream modules use this theorem rather than unfolding it. -/
theorem memWkp_iff : MemWkp k p Ω u μ ↔ MemLp u p (μ.restrict Ω) ∧ ∀ n ≤ k, ∀ v : Fin n → E,
    ∃ u' : E → X, MemLp u' p (μ.restrict Ω) ∧ HasWeakIteratedLineDerivOn μ Ω u u' v :=
  Iff.rfl

/-- A function in `W^{k,p}(Ω; X)` lies in `Lᵖ(Ω; X)`. -/
theorem MemWkp.memLp (h : MemWkp k p Ω u μ) : MemLp u p (μ.restrict Ω) :=
  h.1

/-- A function in `W^{k,p}(Ω; X)` has an `Lᵖ` iterated weak derivative along all directions
`v : Fin n → E` with `n ≤ k`. -/
theorem MemWkp.exists_hasWeakIteratedLineDerivOn (h : MemWkp k p Ω u μ) {n : ℕ} (hn : n ≤ k)
    (v : Fin n → E) :
    ∃ u' : E → X, MemLp u' p (μ.restrict Ω) ∧ HasWeakIteratedLineDerivOn μ Ω u u' v :=
  h.2 n hn v

/-- `W^{k,p}(Ω; X) ⊆ W^{j,p}(Ω; X)` for `j ≤ k`. -/
theorem MemWkp.of_le (h : MemWkp k p Ω u μ) (hjk : j ≤ k) : MemWkp j p Ω u μ :=
  ⟨h.1, fun n hn => h.2 n (hn.trans hjk)⟩

/-- Membership in `W^{k,p}(Ω; X)` only depends on the almost-everywhere class of the function on
`Ω`. -/
theorem MemWkp.congr_ae {w : E → X} (h : MemWkp k p Ω u μ) (huw : u =ᵐ[μ.restrict Ω] w) :
    MemWkp k p Ω w μ :=
  ⟨h.1.ae_eq huw, fun n hn v =>
    let ⟨u', hu'Lp, hu'⟩ := h.2 n hn v
    ⟨u', hu'Lp, hu'.congr_ae huw⟩⟩

end MemWkp

/-! ### The iterated weak-derivative graph -/

section Graph

/-- A stage of order `n` of the iterated weak-derivative graph: a Banach space `Carrier` together
with the continuous linear map `value` to the underlying function in `Lᵖ(Ω; X)` and the
continuous linear map `highest` to the weak derivative of order `n`, a field of `n`-linear maps. -/
structure SobolevGraphStage (μ : Measure E) (Ω : Opens E) (p : ℝ≥0∞) [Fact (1 ≤ p)] (X : Type v)
    [NormedAddCommGroup X] [NormedSpace ℝ X] (n : ℕ) where
  /-- The graph space. -/
  Carrier : Type (max u v)
  /-- The normed additive group structure on the graph space. -/
  [normedAddCommGroup : NormedAddCommGroup Carrier]
  /-- The real normed space structure on the graph space. -/
  [normedSpace : NormedSpace ℝ Carrier]
  /-- The graph space is complete. -/
  [completeSpace : CompleteSpace Carrier]
  /-- The underlying function. -/
  value : Carrier →L[ℝ] Lp X p (μ.restrict Ω)
  /-- The highest recorded weak derivative, of order `n`. -/
  highest : Carrier →L[ℝ] Lp (E [×n]→L[ℝ] X) p (μ.restrict Ω)

attribute [instance] SobolevGraphStage.normedAddCommGroup SobolevGraphStage.normedSpace
  SobolevGraphStage.completeSpace

variable {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] [CompleteSpace X]

/-- The stage of order zero: `Lᵖ(Ω; X)` itself, whose highest derivative is the function viewed as
a field of `0`-linear maps. -/
@[reducible, expose] def SobolevGraphStage.base : SobolevGraphStage μ Ω p X 0 where
  Carrier := Lp X p (μ.restrict Ω)
  value := ContinuousLinearMap.id ℝ _
  highest := ((continuousMultilinearCurryFin0 ℝ E X).symm.toContinuousLinearEquiv
    : X →L[ℝ] E [×0]→L[ℝ] X).compLpL p (μ.restrict Ω)

/-- The value of an element of the stage of order zero is the element itself. -/
@[simp]
theorem SobolevGraphStage.base_value_apply (f : Lp X p (μ.restrict Ω)) :
    (SobolevGraphStage.base : SobolevGraphStage μ Ω p X 0).value f = f :=
  rfl

/-- The highest field of the stage of order zero is the function itself. -/
theorem SobolevGraphStage.base_highest_apply_ae (f : Lp X p (μ.restrict Ω)) (v : Fin 0 → E) :
    (fun x => (SobolevGraphStage.base : SobolevGraphStage μ Ω p X 0).highest f x v)
      =ᵐ[μ.restrict Ω] f := by
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := p)
    ((continuousMultilinearCurryFin0 ℝ E X).symm.toContinuousLinearEquiv
      : X →L[ℝ] E [×0]→L[ℝ] X) f] with x hx
  exact (congrArg (· v) hx).trans (continuousMultilinearCurryFin0_symm_apply_apply (f x) v)

variable [OpensMeasurableSpace E] [IsFiniteMeasureOnCompacts μ] {n : ℕ}

/-- Adjoin to a stage the weak derivative of its highest field. The new highest field is that weak
derivative, uncurried to a field of `(n + 1)`-linear maps whose first argument is the new
direction. -/
@[reducible, expose] def SobolevGraphStage.next (S : SobolevGraphStage μ Ω p X n) :
    SobolevGraphStage μ Ω p X (n + 1) where
  Carrier := WeakDerivStep μ Ω p S.highest
  value := S.value.comp (WeakDerivStep.prevL S.highest)
  highest := (((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) X).symm
    |>.toContinuousLinearEquiv : (E →L[ℝ] E [×n]→L[ℝ] X) →L[ℝ] E [×(n + 1)]→L[ℝ] X).compLpL p
      (μ.restrict Ω)).comp (WeakDerivStep.weakFDerivL S.highest)

/-- The iterated weak-derivative graph of order `k`, whose carrier is the Banach-valued Sobolev
space `W^{k,p}(Ω; X)`. -/
def sobolevGraph (μ : Measure E) [IsFiniteMeasureOnCompacts μ] (Ω : Opens E)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] : (k : ℕ) → SobolevGraphStage μ Ω p X k
  | 0 => SobolevGraphStage.base
  | k + 1 => (sobolevGraph μ Ω p X k).next

/-- The graph of order zero is `Lᵖ(Ω; X)`. -/
theorem sobolevGraph_zero : sobolevGraph μ Ω p X 0 = SobolevGraphStage.base :=
  (rfl)

/-- The graph of order `k + 1` adjoins a weak derivative to the graph of order `k`. -/
theorem sobolevGraph_succ (k : ℕ) :
    sobolevGraph μ Ω p X (k + 1) = (sobolevGraph μ Ω p X k).next :=
  (rfl)

/-- The value of an element of the next stage is the value of its preceding component. -/
theorem SobolevGraphStage.next_value_apply (S : SobolevGraphStage μ Ω p X n)
    (u : S.next.Carrier) : S.next.value u = S.value (WeakDerivStep.prev S.highest u) :=
  congrArg S.value (WeakDerivStep.prevL_apply S.highest u)

/-- The highest field of the next stage is the adjoined weak derivative, uncurried in `Lᵖ` so that
the new direction is the first argument. -/
theorem SobolevGraphStage.next_highest_apply (S : SobolevGraphStage μ Ω p X n)
    (u : S.next.Carrier) :
    S.next.highest u = ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) X).symm
      |>.toContinuousLinearEquiv : (E →L[ℝ] E [×n]→L[ℝ] X) →L[ℝ] E [×(n + 1)]→L[ℝ] X).compLpL p
        (μ.restrict Ω) (WeakDerivStep.weakFDeriv S.highest u) :=
  -- `SobolevGraphStage.next` is reducible, so its highest field is this composition applied to `u`.
  (WeakDerivStep.weakFDerivL_apply S.highest u) ▸ ContinuousLinearMap.comp_apply _ _ u

/-- Almost everywhere, the highest field of the next stage is the left uncurrying of the adjoined
weak derivative. -/
theorem SobolevGraphStage.next_highest_ae_eq (S : SobolevGraphStage μ Ω p X n)
    (u : S.next.Carrier) :
    S.next.highest u =ᵐ[μ.restrict Ω] fun x =>
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) X).symm
        (WeakDerivStep.weakFDeriv S.highest u x) := by
  rw [S.next_highest_apply u]
  exact ContinuousLinearMap.coeFn_compLpL _ _

/-- The highest field of the next stage, evaluated at `v`, is the adjoined weak derivative in the
direction `v 0`, evaluated at the remaining directions. -/
theorem SobolevGraphStage.next_highest_apply_ae (S : SobolevGraphStage μ Ω p X n)
    (u : S.next.Carrier) (v : Fin (n + 1) → E) :
    (fun x => S.next.highest u x v)
      =ᵐ[μ.restrict Ω] fun x => WeakDerivStep.weakFDeriv S.highest u x (v 0) (Fin.tail v) := by
  filter_upwards [S.next_highest_ae_eq u] with x hx
  rw [hx]
  exact continuousMultilinearCurryLeftEquiv_symm_apply _ v

/-- **Introduction rule for the next stage.** An `Lᵖ` field `T` of `(n + 1)`-linear maps whose left
currying is a weak derivative of the highest field of `u₀ : S.Carrier` is the highest field of an
element of `S.next` above `u₀`. -/
theorem SobolevGraphStage.exists_next_highest_eq (S : SobolevGraphStage μ Ω p X n)
    (u₀ : S.Carrier) (T : Lp (E [×(n + 1)]→L[ℝ] X) p (μ.restrict Ω))
    (hT : HasWeakFDerivOn μ Ω (S.highest u₀) fun x =>
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) X (T x)) :
    ∃ u : S.next.Carrier, S.next.value u = S.value u₀ ∧ S.next.highest u = T := by
  set κ := LinearIsometryEquiv.toContinuousLinearEquiv
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) X).symm
  -- The source type is given explicitly, so that its normed instances are synthesized before
  -- they are unified with those of the space of continuous linear maps.
  set K := ContinuousLinearEquiv.compLpL (𝕜 := ℝ) (E := E →L[ℝ] E [×n]→L[ℝ] X)
    (F := E [×(n + 1)]→L[ℝ] X) κ p (μ.restrict Ω)
  have hD := K.apply_symm_apply T
  have hwD : HasWeakFDerivOn μ Ω (S.highest u₀) (K.symm T) := by
    refine hT.congr_ae_deriv ?_
    filter_upwards [ContinuousLinearEquiv.coeFn_compLpL (𝕜 := ℝ)
        (E := E →L[ℝ] E [×n]→L[ℝ] X) (F := E [×(n + 1)]→L[ℝ] X) (e := κ) (K.symm T)] with x hx
    rw [hD] at hx
    rw [hx, LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.apply_symm_apply]
  refine ⟨WeakDerivStep.mk S.highest u₀ (K.symm T) hwD, ?_, ?_⟩
  · rw [SobolevGraphStage.next_value_apply, WeakDerivStep.prev_mk]
  · rw [SobolevGraphStage.next_highest_apply, WeakDerivStep.weakFDeriv_mk,
      ← ContinuousLinearEquiv.compLpL_apply]
    exact hD

end Graph

/-! ### The graph realizes `W^{k,p}(Ω; X)` -/

section Characterization

variable [OpensMeasurableSpace E] [FiniteDimensional ℝ E] {μ : Measure E}
  [IsFiniteMeasureOnCompacts μ] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] [CompleteSpace X]
  {n : ℕ}

omit [OpensMeasurableSpace E] in
/-- The highest field of an element of the stage of order zero is its value. -/
private theorem base_hasWeakIteratedLineDerivOn (u : Lp X p (μ.restrict Ω)) (v : Fin 0 → E) :
    HasWeakIteratedLineDerivOn μ Ω
      ((SobolevGraphStage.base : SobolevGraphStage μ Ω p X 0).value u)
      (fun x => (SobolevGraphStage.base : SobolevGraphStage μ Ω p X 0).highest u x v) v := by
  rw [SobolevGraphStage.base_value_apply]
  exact (hasWeakIteratedLineDerivOn_self (Lp.locallyIntegrableOn u Fact.out) v).congr_ae_deriv
    (SobolevGraphStage.base_highest_apply_ae u v).symm

/-- Adjoining a weak derivative preserves the property that the highest field gives the iterated
weak derivatives of the value. -/
private theorem next_hasWeakIteratedLineDerivOn (S : SobolevGraphStage μ Ω p X n)
    (hS : ∀ (u : S.Carrier) (v : Fin n → E),
      HasWeakIteratedLineDerivOn μ Ω (S.value u) (fun x => S.highest u x v) v)
    (u : S.next.Carrier) (v : Fin (n + 1) → E) :
    HasWeakIteratedLineDerivOn μ Ω (S.next.value u) (fun x => S.next.highest u x v) v := by
  set u₀ := WeakDerivStep.prev S.highest u
  have hline := (hasWeakFDerivOn_iff.1 (WeakDerivStep.hasWeakFDerivOn_base_prev S.highest u)
    (v 0)).clm_comp (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) X (Fin.tail v))
  simp only [ContinuousMultilinearMap.apply_apply] at hline
  have h := (hS u₀ (Fin.tail v)).snoc hline
  -- Rotate the directions so that `v 0` comes first, as in `S.next.highest`.
  rw [Fin.snoc_eq_cons_rotate, Fin.cons_self_tail] at h
  rw [SobolevGraphStage.next_value_apply]
  exact ((hasWeakIteratedLineDerivOn_comp_perm_iff (finRotate (n + 1))).1 h).congr_ae_deriv
    (S.next_highest_apply_ae u v).symm

private theorem sobolevGraph_hasWeakIteratedLineDerivOn_aux (k : ℕ) :
    ∀ (u : (sobolevGraph μ Ω p X k).Carrier) (v : Fin k → E),
      HasWeakIteratedLineDerivOn μ Ω ((sobolevGraph μ Ω p X k).value u)
        (fun x => (sobolevGraph μ Ω p X k).highest u x v) v := by
  induction k with
  | zero => rw [sobolevGraph_zero]; exact base_hasWeakIteratedLineDerivOn
  | succ k ih => rw [sobolevGraph_succ]; exact next_hasWeakIteratedLineDerivOn _ ih

/-- **The highest field of the graph gives the iterated weak derivatives.** For an element `u` of
the graph of order `k` and directions `v : Fin k → E`, the highest field of `u` evaluated at `v`
is the iterated weak derivative along `v` of the value of `u`. -/
theorem hasWeakIteratedLineDerivOn_sobolevGraph_highest {k : ℕ}
    (u : (sobolevGraph μ Ω p X k).Carrier) (v : Fin k → E) :
    HasWeakIteratedLineDerivOn μ Ω ((sobolevGraph μ Ω p X k).value u)
      (fun x => (sobolevGraph μ Ω p X k).highest u x v) v :=
  sobolevGraph_hasWeakIteratedLineDerivOn_aux k u v

/-- The value of an element of the graph of order `k` has an `Lᵖ` iterated weak derivative along
all directions `v : Fin k → E`, namely its highest field evaluated at `v`. -/
private theorem exists_memLp_hasWeakIteratedLineDerivOn_sobolevGraph_value {k : ℕ}
    (u : (sobolevGraph μ Ω p X k).Carrier) (v : Fin k → E) :
    ∃ u' : E → X, MemLp u' p (μ.restrict Ω) ∧
      HasWeakIteratedLineDerivOn μ Ω ((sobolevGraph μ Ω p X k).value u) u' v :=
  ⟨_, (Lp.memLp _).continuousLinearMap_comp (ContinuousMultilinearMap.apply ℝ _ X v),
    hasWeakIteratedLineDerivOn_sobolevGraph_highest u v⟩

private theorem memWkp_sobolevGraph_value_aux (k : ℕ) :
    ∀ u : (sobolevGraph μ Ω p X k).Carrier, MemWkp k p Ω ((sobolevGraph μ Ω p X k).value u) μ := by
  induction k with
  | zero =>
    intro u
    refine ⟨Lp.memLp _, fun n hn v => ?_⟩
    obtain rfl : n = 0 := Nat.le_zero.1 hn
    exact exists_memLp_hasWeakIteratedLineDerivOn_sobolevGraph_value u v
  | succ k ih =>
    intro u
    refine ⟨Lp.memLp _, fun n hn v => ?_⟩
    rcases hn.lt_or_eq with hn | rfl
    · revert u
      rw [sobolevGraph_succ]
      intro u
      rw [SobolevGraphStage.next_value_apply]
      exact (ih _).exists_hasWeakIteratedLineDerivOn (Nat.lt_succ_iff.1 hn) v
    · exact exists_memLp_hasWeakIteratedLineDerivOn_sobolevGraph_value u v

/-- The value of an element of the graph of order `k` lies in `W^{k,p}(Ω; X)`. -/
theorem memWkp_sobolevGraph_value {k : ℕ} (u : (sobolevGraph μ Ω p X k).Carrier) :
    MemWkp k p Ω ((sobolevGraph μ Ω p X k).value u) μ :=
  memWkp_sobolevGraph_value_aux k u

/-- An element of the graph of order `k` is determined by its value. -/
theorem sobolevGraph_value_injective [BorelSpace E] (k : ℕ) :
    Function.Injective (sobolevGraph μ Ω p X k).value := by
  induction k with
  | zero =>
    rw [sobolevGraph_zero]
    exact fun f g h => by rwa [SobolevGraphStage.base_value_apply,
      SobolevGraphStage.base_value_apply] at h
  | succ k ih =>
    rw [sobolevGraph_succ]
    exact ih.comp (WeakDerivStep.prevL_injective _)

/-- **Assembling the next weak derivative.** If `f ∈ W^{n+1,p}(Ω; X)` and the field `h` of
`n`-linear maps gives the iterated weak derivatives of `f` of order `n`, then `h` has a weak
Fréchet derivative in `Lᵖ`. It is assembled from the iterated weak derivatives of `f` along the
words of length `n + 1` in a basis of `E`. -/
private theorem exists_memLp_hasWeakFDerivOn {f : E → X} (hf : MemWkp (n + 1) p Ω f μ)
    {h : E → E [×n]→L[ℝ] X} (hloc : LocallyIntegrableOn h Ω μ)
    (hh : ∀ v : Fin n → E, HasWeakIteratedLineDerivOn μ Ω f (fun x => h x v) v) :
    ∃ D : E → E →L[ℝ] E [×n]→L[ℝ] X, MemLp D p (μ.restrict Ω) ∧ HasWeakFDerivOn μ Ω h D := by
  classical
  set b := Module.finBasis ℝ E
  choose g hgLp hg using fun i : Fin (n + 1) → Fin (Module.finrank ℝ E) =>
    hf.exists_hasWeakIteratedLineDerivOn le_rfl (b ∘ i)
  -- The products of coordinates `m ↦ ∏ⱼ b.repr (m j) (i j)` weight the basis words.
  obtain ⟨c, hc⟩ : ∃ c : (Fin (n + 1) → Fin (Module.finrank ℝ E)) → E [×(n + 1)]→L[ℝ] ℝ,
      ∀ i m, c i m = ∏ j, b.repr (m j) (i j) :=
    ⟨fun i => (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin (n + 1)) ℝ).compContinuousLinearMap
      fun j => LinearMap.toContinuousLinearMap (b.coord (i j)), fun i m => by simp⟩
  set L := ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin (n + 1) => E) X
  set curry := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) X)
    |>.toContinuousLinearEquiv.toContinuousLinearMap
  -- The next derivative field is `T` applied to the family of basis-word derivatives.
  set T : ((Fin (n + 1) → Fin (Module.finrank ℝ E)) → X) →L[ℝ] E →L[ℝ] E [×n]→L[ℝ] X :=
    ∑ i, (curry.comp (L (c i))).comp (ContinuousLinearMap.proj i) with hTdef
  have hT (y : (Fin (n + 1) → Fin (Module.finrank ℝ E)) → X) (w : E) (v : Fin n → E) :
      T y w v = ∑ i, (∏ j, b.repr ((Fin.cons w v : Fin (n + 1) → E) j) (i j)) • y i := by
    simp only [hTdef, sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [← hc, curry, L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      continuousMultilinearCurryLeftEquiv_apply, ContinuousMultilinearMap.smulRightL_apply,
      ContinuousMultilinearMap.smulRight_apply]
  -- The type of `hDLp` is left to the lemma: ascribing `MemLp (fun x => T fun i => g i x) ..`
  -- forces a costly unification of the two topologies on the operator space.
  have hDLp := (memLp_pi_iff.2 hgLp).continuousLinearMap_comp (𝕜 := ℝ)
    (F := E →L[ℝ] E [×n]→L[ℝ] X) T
  refine ⟨fun x => T fun i => g i x, hDLp, hasWeakFDerivOn_iff.2 fun w => ?_⟩
  have hDloc : LocallyIntegrableOn (fun x => (T fun i => g i x) w) Ω μ :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      ((hDLp.continuousLinearMap_comp (𝕜 := ℝ) (F := E [×n]→L[ℝ] X)
        (ContinuousLinearMap.apply ℝ _ w)).locallyIntegrable Fact.out)
  refine hasWeakLineDerivOn_of_forall_clm_comp hloc hDloc
    (fun v : Fin n → E => ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) X v)
    (fun y z hyz => ContinuousMultilinearMap.ext fun v => by simpa using hyz v) fun v => ?_
  -- The iterated weak derivative of `f` along `Fin.cons w v`, from the basis words.
  have hcons := b.hasWeakIteratedLineDerivOn_of_forall (hh v).locallyIntegrableOn hg
    (Fin.cons w v)
  have hsnoc := hcons.comp_perm (finRotate (n + 1))
  rw [show Fin.cons w v ∘ finRotate (n + 1) = Fin.snoc v w from
    (Fin.snoc_eq_cons_rotate v w).symm] at hsnoc
  simp only [ContinuousMultilinearMap.apply_apply]
  refine ((hh v).hasWeakLineDerivOn_of_snoc hsnoc).congr_ae_deriv
    (Filter.Eventually.of_forall fun x => (hT _ w v).symm)

/-- Adjoining a weak derivative preserves the property that every function in `W^{n,p}(Ω; X)` is
the value of an element of the stage. -/
private theorem next_exists_value_eq (S : SobolevGraphStage μ Ω p X n)
    (hS : ∀ (u : S.Carrier) (v : Fin n → E),
      HasWeakIteratedLineDerivOn μ Ω (S.value u) (fun x => S.highest u x v) v)
    (hex : ∀ f : Lp X p (μ.restrict Ω), MemWkp n p Ω f μ → ∃ u, S.value u = f)
    (f : Lp X p (μ.restrict Ω)) (hf : MemWkp (n + 1) p Ω f μ) : ∃ u, S.next.value u = f := by
  obtain ⟨u₀, rfl⟩ := hex f (hf.of_le n.le_succ)
  obtain ⟨D, hDLp, hD⟩ := exists_memLp_hasWeakFDerivOn hf
    (Lp.locallyIntegrableOn (S.highest u₀) Fact.out) (hS u₀)
  refine ⟨WeakDerivStep.mk S.highest u₀ (hDLp.toLp D) (hD.congr_ae_deriv hDLp.coeFn_toLp.symm), ?_⟩
  rw [SobolevGraphStage.next_value_apply, WeakDerivStep.prev_mk]

private theorem exists_sobolevGraph_value_eq_aux (k : ℕ) :
    ∀ f : Lp X p (μ.restrict Ω), MemWkp k p Ω f μ → ∃ u, (sobolevGraph μ Ω p X k).value u = f := by
  induction k with
  | zero =>
    rw [sobolevGraph_zero]
    exact fun f _ => ⟨f, SobolevGraphStage.base_value_apply f⟩
  | succ k ih =>
    rw [sobolevGraph_succ]
    exact next_exists_value_eq _ hasWeakIteratedLineDerivOn_sobolevGraph_highest ih

/-- **The graph realizes `W^{k,p}(Ω; X)`.** A function `f ∈ Lᵖ(Ω; X)` has `Lᵖ` iterated weak
derivatives along all directions of every order at most `k` exactly when it is the value of a
unique element of the graph of order `k`. -/
theorem memWkp_iff_existsUnique_sobolevGraph_value_eq [BorelSpace E] {k : ℕ}
    (f : Lp X p (μ.restrict Ω)) :
    MemWkp k p Ω f μ ↔ ∃! u : (sobolevGraph μ Ω p X k).Carrier,
      (sobolevGraph μ Ω p X k).value u = f := by
  refine ⟨fun hf => ?_, fun ⟨u, hu, _⟩ => hu ▸ memWkp_sobolevGraph_value u⟩
  obtain ⟨u, hu⟩ := exists_sobolevGraph_value_eq_aux k f hf
  exact ⟨u, hu, fun w hw => sobolevGraph_value_injective k (hw.trans hu.symm)⟩

end Characterization

end TauCeti
