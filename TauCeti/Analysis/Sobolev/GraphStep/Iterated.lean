/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import TauCeti.Analysis.Sobolev.GraphStep.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Iterated.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Sobolev.WeakDeriv.Coordinates
import TauCeti.Analysis.Sobolev.WeakDeriv.Iterated.Local
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.ContinuousLinearEquiv
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Function.LpSeminorm.Multilinear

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

Membership is local: by uniqueness of weak derivatives, it holds on the union of finitely many
open sets on which it holds (`TauCeti.memWkp_of_le_iSup`), and so on every open set whose closure
is compact and covered by such open sets (`TauCeti.memWkp_of_forall_mem_closure`). A function of
class `Cᵏ` on a neighbourhood of a compact closure is in every `W^{k,p}` (`ContDiffOn.memWkp`), and
so is a constant function on an open set of finite measure (`TauCeti.memWkp_const`).

Forgetting the derivatives of order above `n` maps the graph of order `k ≥ n` to the graph of
order `n` (`TauCeti.sobolevGraphToOrderL`). Evaluating the highest field of that image at
`v : Fin n → E` gives the weak iterated line derivative along `v` as a continuous linear map on the
graph (`TauCeti.sobolevGraphIteratedLineDerivL`); it is the unique `Lᵖ` weak derivative and does not
depend on the order of the directions. For a basis `b` of `E` indexed by a linearly ordered finite
type, the weak partial derivatives `∂ᵅu`, `|α| ≤ k`, indexed by nondecreasing words in `b` so that
each multi-index occurs once, form the coordinate map `TauCeti.sobolevGraphCoordinatesL`. The sum
of their `Lᵖ` norms is equivalent to the graph norm, and the coordinate map has closed range in
the finite product of copies of `Lᵖ(Ω; X)`. The bound of the graph norm by the coordinates rests on
the control of a field of multilinear maps by its values on basis words
(`ContinuousMultilinearMap.eLpNorm_le_prod_mul_sum_eLpNorm_apply_basis`) and on the symmetry of
weak derivatives.

## Main declarations

* `TauCeti.MemWkp`: membership in `W^{k,p}(Ω; X)` through iterated weak derivatives.
* `TauCeti.MemWkp.mono`, `TauCeti.MemWkp.congr_ae`: restriction to smaller open sets and
  invariance under almost-everywhere changes.
* `TauCeti.MemWkp.add`, `TauCeti.MemWkp.clm_comp`: closure under sums and continuous real-linear
  maps of the fibre.
* `TauCeti.memWkp_prod_iff`, `TauCeti.memWkp_iff_re_im`: a function into a product of normed spaces
  is Sobolev exactly when its components are, and a complex function exactly when its real and
  imaginary parts are.
* `TauCeti.memWkp_of_le_iSup`, `TauCeti.memWkp_of_forall_mem_closure`: membership on a finite open
  cover, and on a relatively compact set from membership near each point of its closure.
* `ContDiffOn.memWkp`: a `Cᵏ` function on a neighbourhood of a compact closure is Sobolev.
* `TauCeti.memWkp_const`: a constant function is Sobolev on an open set of finite measure.
* `TauCeti.MemWkp.exists_memLp_hasWeakFDerivOn`: the first weak derivative lies in `Lᵖ`.
* `TauCeti.MemWkp.clm_comp`, `TauCeti.memWkp_prod_iff`, `TauCeti.memWkp_re_im_iff`: a continuous
  linear map of the fibre preserves membership, and a function with values in a product, or in
  `ℂ`, lies in `W^{k,p}` exactly when its components, or its real and imaginary parts, do.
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
* `TauCeti.sobolevGraphToOrderL`: the map from the graph of order `k` to the graph of order
  `n ≤ k`, with `TauCeti.norm_sq_eq_norm_sobolevGraphToOrderL_sq_add_norm_highest_sq`.
* `TauCeti.norm_sobolevGraph_zero_highest`, `TauCeti.SobolevGraphStage.norm_next_highest_apply`:
  the norm of the highest field at order zero and of the stage adjoining a weak derivative.
* `TauCeti.sobolevGraphIteratedLineDerivL`, `TauCeti.sobolevGraphIteratedLineDerivL_apply_eq_iff`,
  `TauCeti.sobolevGraphIteratedLineDerivL_comp_perm`: the weak iterated line derivative maps, their
  characterization and their symmetry.
* `TauCeti.sobolevGraph_highest_eq_iff`, `TauCeti.sobolevGraph_highest_eq_compLp_of_value_eq`: the
  highest field is the unique field giving the iterated weak derivatives of the value, so it is
  transported along any continuous linear map that transports the value.
* `TauCeti.norm_le_sum_pow_mul_sum_norm_sobolevGraphIteratedLineDerivL`: the graph norm is bounded
  by the weak derivatives along all words in a basis.
* `TauCeti.tendsto_sobolevGraph_iff_sobolevGraphIteratedLineDerivL`: convergence in the graph is
  convergence of all weak iterated line derivatives of order at most `k`.
* `TauCeti.exists_sobolevGraph_value_ae_eq_of_contDiffOn`: a `Cᵏ` function on `Ω` whose classical
  iterated derivatives of order at most `k` lie in `Lᵖ(Ω; X)` is the value of an element of the
  graph, with its classical iterated derivatives as weak ones.
* `TauCeti.sobolevGraphCoordinatesL`, `TauCeti.norm_le_mul_sum_norm_sobolevGraphCoordinatesL_apply`,
  `TauCeti.sum_norm_sobolevGraphCoordinatesL_apply_le`,
  `TauCeti.antilipschitz_sobolevGraphCoordinatesL`,
  `TauCeti.isClosed_range_sobolevGraphCoordinatesL`: the weak partial derivatives in the coordinates
  of a basis, the equivalence of their norm with the graph norm, and the closedness of their range.

## Implementation notes

As for the scalar `TauCeti.Wkp`, the stages are bundled in a structure so that the recursion can
change the carrier type. `TauCeti.SobolevGraphStage.base` and `TauCeti.SobolevGraphStage.next` are
reducible, so the carrier of `(sobolevGraph μ Ω p X k).next` is literally a `TauCeti.WeakDerivStep`
and its API applies. The body of the recursion `TauCeti.sobolevGraph` is not exposed; use
`TauCeti.sobolevGraph_zero` and `TauCeti.sobolevGraph_succ` to unfold it. In particular, other
files pass to lower orders through `TauCeti.sobolevGraphToOrderL`, which is defined here, where
the carrier of the graph of order `k + 1` is the `TauCeti.WeakDerivStep` over the graph of order
`k`.

## References

* L. C. Evans, *Partial Differential Equations*, Chapter 5, §5.2.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Section 2.5 (weak derivatives of Bochner functions).
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace

namespace TauCeti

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

/-- A function in `W^{k,p}(Ω; X)` is locally integrable on `Ω`, for every exponent `p`. -/
theorem MemWkp.locallyIntegrableOn (h : MemWkp k p Ω u μ) : LocallyIntegrableOn u Ω μ := by
  obtain ⟨_, -, hd⟩ := h.exists_hasWeakIteratedLineDerivOn (Nat.zero_le k) Fin.elim0
  exact hd.locallyIntegrableOn

/-- **Restriction.** `u ∈ W^{k,p}(Ω; X)` lies in `W^{k,p}(Ω'; X)` on every smaller open set. -/
theorem MemWkp.mono {Ω' : Opens E} (h : MemWkp k p Ω u μ) (hΩ : Ω' ≤ Ω) : MemWkp k p Ω' u μ := by
  have hμ : μ.restrict Ω' ≤ μ.restrict Ω :=
    Measure.restrict_mono (SetLike.coe_subset_coe.2 hΩ) le_rfl
  refine ⟨h.memLp.mono_measure hμ, fun n hn v => ?_⟩
  obtain ⟨u', hu', hd⟩ := h.exists_hasWeakIteratedLineDerivOn hn v
  exact ⟨u', hu'.mono_measure hμ, hd.mono hΩ⟩

/-- Membership in `W^{k,p}(Ω; X)` only depends on the almost-everywhere class of the function on
`Ω`. -/
theorem MemWkp.congr_ae {w : E → X} (h : MemWkp k p Ω u μ) (huw : u =ᵐ[μ.restrict Ω] w) :
    MemWkp k p Ω w μ :=
  ⟨h.1.ae_eq huw, fun n hn v =>
    let ⟨u', hu'Lp, hu'⟩ := h.2 n hn v
    ⟨u', hu'Lp, hu'.congr_ae huw⟩⟩

/-- Global Sobolev membership forces the fibre to be complete, even at order zero. -/
theorem MemWkp.completeSpace (h : MemWkp k p Ω u μ) : CompleteSpace X := by
  obtain ⟨_, _, hzero⟩ := h.exists_hasWeakIteratedLineDerivOn (Nat.zero_le _) Fin.elim0
  exact hzero.completeSpace

/-- `W^{k,p}(Ω; X)` is closed under addition. -/
theorem MemWkp.add [OpensMeasurableSpace E] {w : E → X} (hu : MemWkp k p Ω u μ)
    (hw : MemWkp k p Ω w μ) : MemWkp k p Ω (u + w) μ :=
  ⟨hu.memLp.add hw.memLp, fun n hn v =>
    let ⟨u', hu'Lp, hu'⟩ := hu.2 n hn v
    let ⟨w', hw'Lp, hw'⟩ := hw.2 n hn v
    ⟨u' + w', hu'Lp.add hw'Lp, hu'.add hw'⟩⟩

/-- A continuous real-linear map `L : X → Y` into a Banach space maps `W^{k,p}(Ω; X)` into
`W^{k,p}(Ω; Y)`. -/
theorem MemWkp.clm_comp [OpensMeasurableSpace E] {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] (h : MemWkp k p Ω u μ) (L : X →L[ℝ] Y) :
    MemWkp k p Ω (fun x => L (u x)) μ :=
  ⟨L.comp_memLp' h.memLp, fun n hn v =>
    let ⟨u', hu'Lp, hu'⟩ := h.2 n hn v
    ⟨fun x => L (u' x), L.comp_memLp' hu'Lp, hu'.clm_comp L⟩⟩

/-- A function into a product of real normed spaces lies in `W^{k,p}(Ω; X × Y)` if and only if
both of its components do. -/
theorem memWkp_prod_iff [OpensMeasurableSpace E] {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : E → X × Y} :
    MemWkp k p Ω f μ ↔ MemWkp k p Ω (fun x => (f x).1) μ ∧ MemWkp k p Ω (fun x => (f x).2) μ := by
  constructor
  · intro h
    let := h.completeSpace
    let : CompleteSpace X := CompleteSpace.fst_of_prod (β := Y)
    let : CompleteSpace Y := CompleteSpace.snd_of_prod (α := X)
    exact ⟨h.clm_comp (ContinuousLinearMap.fst ℝ X Y),
      h.clm_comp (ContinuousLinearMap.snd ℝ X Y)⟩
  rintro ⟨h₁, h₂⟩
  let := h₁.completeSpace
  let := h₂.completeSpace
  -- Reassemble `f = (f₁, 0) + (0, f₂)` from the two components.
  refine ((h₁.clm_comp (ContinuousLinearMap.inl ℝ X Y)).add
    (h₂.clm_comp (ContinuousLinearMap.inr ℝ X Y))).congr_ae
      (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
    Prod.mk_add_mk, add_zero, zero_add]

/-- **Complex Sobolev functions.** A complex function lies in `W^{k,p}(Ω; ℂ)` if and only if its
real and imaginary parts lie in `W^{k,p}(Ω)`. This holds when open sets are measurable, for every
measure and every exponent. -/
theorem memWkp_iff_re_im [OpensMeasurableSpace E] {f : E → ℂ} :
    MemWkp k p Ω f μ ↔
      MemWkp k p Ω (fun x => (f x).re) μ ∧ MemWkp k p Ω (fun x => (f x).im) μ := by
  -- Transport along the real-linear identification `ℂ ≃ ℝ × ℝ`.
  have h : MemWkp k p Ω f μ ↔ MemWkp k p Ω (fun x => Complex.equivRealProdCLM (f x)) μ :=
    ⟨fun h => h.clm_comp (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ), fun h => by
      simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using
        h.clm_comp (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)⟩
  rw [h, memWkp_prod_iff]
  simp only [Complex.equivRealProdCLM_apply]

/-- A function and its weak Fréchet derivative in `Lᵖ` satisfy the global order-one Sobolev
condition, without any restriction on the dimension of the domain. -/
theorem HasWeakFDerivOn.memWkp_one {D : E → E →L[ℝ] X} (hD : HasWeakFDerivOn μ Ω u D)
    (hu : MemLp u p (μ.restrict Ω)) (hDLp : MemLp D p (μ.restrict Ω)) :
    MemWkp 1 p Ω u μ := by
  have := hD.completeSpace
  refine memWkp_iff.2 ⟨hu, fun n hn v => ?_⟩
  interval_cases n
  · exact ⟨u, hu, hasWeakIteratedLineDerivOn_self hD.locallyIntegrableOn v⟩
  · exact ⟨fun x => D x (v 0), hDLp.continuousLinearMap_comp
      (ContinuousLinearMap.apply ℝ X (v 0)),
      (hasWeakIteratedLineDerivOn_one_iff v).2 (hD.hasWeakLineDerivOn _)⟩

/-- The first global Sobolev class is characterized by an `Lᵖ` weak Fréchet derivative.
The domain is finite-dimensional, while the fibre can be any real Banach space; completeness
of the fibre is already part of the weak derivative condition. -/
theorem memWkp_one_iff_exists_hasWeakFDerivOn
    [FiniteDimensional ℝ E] [OpensMeasurableSpace E] :
    MemWkp 1 p Ω u μ ↔ MemLp u p (μ.restrict Ω) ∧
      ∃ D : E → E →L[ℝ] X, HasWeakFDerivOn μ Ω u D ∧ MemLp D p (μ.restrict Ω) := by
  classical
  constructor
  · intro hu
    have := hu.completeSpace
    obtain ⟨_, _, hzero⟩ :=
      hu.exists_hasWeakIteratedLineDerivOn (Nat.zero_le _) Fin.elim0
    let b := Module.finBasis ℝ E
    choose g hgLp hg using fun i =>
      hu.exists_hasWeakIteratedLineDerivOn (n := 1) le_rfl (fun _ => b i)
    let c : Fin (Module.finrank ℝ E) → E →L[ℝ] ℝ :=
      fun i => (b.coord i).toContinuousLinearMap
    let D : E → E →L[ℝ] X := fun x => ∑ i, (c i).smulRight (g i x)
    refine ⟨hu.memLp, D, b.hasWeakFDerivOn_sum_smulRight hzero.locallyIntegrableOn
      (fun i => ?_), ?_⟩
    · exact (hasWeakIteratedLineDerivOn_one_iff _).1 (hg i)
    · exact memLp_finsetSum (f := fun i x => (c i).smulRight (g i x)) Finset.univ fun i _ =>
        (hgLp i).continuousLinearMap_comp (𝕜 := ℝ) (F := E →L[ℝ] X)
          (ContinuousLinearMap.smulRightL ℝ ℝ ℝ E X (c i))
  · rintro ⟨hu, D, hD, hDLp⟩
    exact hD.memWkp_one hu hDLp

/-- **The first weak derivative.** A function in `W^{k+1,p}(Ω; X)` has a weak Fréchet derivative
in `Lᵖ(Ω; E →L[ℝ] X)`. -/
theorem MemWkp.exists_memLp_hasWeakFDerivOn [FiniteDimensional ℝ E] [OpensMeasurableSpace E]
    (hu : MemWkp (k + 1) p Ω u μ) :
    ∃ D : E → E →L[ℝ] X, MemLp D p (μ.restrict Ω) ∧ HasWeakFDerivOn μ Ω u D :=
  let ⟨_, D, hD, hDLp⟩ := memWkp_one_iff_exists_hasWeakFDerivOn.1 (hu.of_le (Nat.le_add_left 1 k))
  ⟨D, hDLp, hD⟩

variable [OpensMeasurableSpace E] {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace Y]

/-- A continuous linear map of the fibre sends `W^{k,p}(Ω; X)` to `W^{k,p}(Ω; Y)`. -/
theorem MemWkp.clm_comp (h : MemWkp k p Ω u μ) (L : X →L[ℝ] Y) :
    MemWkp k p Ω (fun x => L (u x)) μ := by
  refine ⟨L.comp_memLp' h.memLp, fun n hn v => ?_⟩
  obtain ⟨u', hu', hd⟩ := h.exists_hasWeakIteratedLineDerivOn hn v
  exact ⟨fun x => L (u' x), L.comp_memLp' hu', hd.clm_comp L⟩

/-- An isomorphism of fibres identifies `W^{k,p}(Ω; X)` with `W^{k,p}(Ω; Y)`. -/
theorem _root_.ContinuousLinearEquiv.comp_memWkp_iff [CompleteSpace X] (e : X ≃L[ℝ] Y) :
    MemWkp k p Ω (fun x => e (u x)) μ ↔ MemWkp k p Ω u μ := by
  refine ⟨fun h => ?_, fun h => h.clm_comp (e : X →L[ℝ] Y)⟩
  simpa using h.clm_comp (e.symm : Y →L[ℝ] X)

/-- A function with values in a product lies in `W^{k,p}` exactly when both of its components do. -/
theorem memWkp_prod_iff [CompleteSpace X] {u : E → X × Y} :
    MemWkp k p Ω u μ ↔
      MemWkp k p Ω (fun x => (u x).1) μ ∧ MemWkp k p Ω (fun x => (u x).2) μ := by
  refine ⟨fun h => ⟨h.clm_comp (ContinuousLinearMap.fst ℝ X Y),
    h.clm_comp (ContinuousLinearMap.snd ℝ X Y)⟩, fun ⟨h₁, h₂⟩ =>
    ⟨MemLp.of_fst_snd ⟨h₁.memLp, h₂.memLp⟩, fun n hn v => ?_⟩⟩
  obtain ⟨u₁, hu₁, hd₁⟩ := h₁.exists_hasWeakIteratedLineDerivOn hn v
  obtain ⟨u₂, hu₂, hd₂⟩ := h₂.exists_hasWeakIteratedLineDerivOn hn v
  refine ⟨fun x => (u₁ x, u₂ x), MemLp.of_fst_snd ⟨hu₁, hu₂⟩, ?_⟩
  convert (hd₁.clm_comp (ContinuousLinearMap.inl ℝ X Y)).add
    (hd₂.clm_comp (ContinuousLinearMap.inr ℝ X Y)) using 1 <;> ext x <;> simp

/-- A complex-valued function lies in `W^{k,p}` exactly when its real and imaginary parts do. -/
theorem memWkp_re_im_iff {u : E → ℂ} :
    MemWkp k p Ω u μ ↔
      MemWkp k p Ω (fun x => (u x).re) μ ∧ MemWkp k p Ω (fun x => (u x).im) μ := by
  rw [← Complex.equivRealProdCLM.comp_memWkp_iff, memWkp_prod_iff]
  simp

end MemWkp

/-! ### Locality and smooth functions -/

section Locality

variable [FiniteDimensional ℝ E] [BorelSpace E] [CompleteSpace X] {k : ℕ} {p : ℝ≥0∞}
  {Ω : Opens E} {u : E → X} {μ : Measure E}

/-- **`W^{k,p}` over a finite open cover.** If `u ∈ W^{k,p}(V i; X)` for finitely many open sets
`V i` covering `Ω`, then `u ∈ W^{k,p}(Ω; X)`. The local weak derivatives glue by uniqueness. -/
theorem memWkp_of_le_iSup {ι : Type*} [Finite ι] (V : ι → Opens E) (hΩ : Ω ≤ ⨆ i, V i)
    (h : ∀ i, MemWkp k p (V i) u μ) : MemWkp k p Ω u μ := by
  have hΩV : (Ω : Set E) ⊆ ⋃ i, (V i : Set E) := by
    simpa only [← SetLike.coe_subset_coe, Opens.coe_iSup] using hΩ
  refine ⟨MemLp.restrict_of_subset_iUnion hΩV fun i => (h i).memLp, fun n hn v => ?_⟩
  choose w hwLp hw using fun i => (h i).exists_hasWeakIteratedLineDerivOn hn v
  obtain ⟨u', hu', hu'w⟩ := exists_hasWeakIteratedLineDerivOn_iSup V w hw
  exact ⟨u', MemLp.restrict_of_subset_iUnion hΩV fun i => (hwLp i).ae_eq (hu'w i).symm,
    hu'.mono hΩ⟩

/-- **`W^{k,p}` is local on relatively compact sets.** If the closure of `Ω` is compact and each of
its points has an open neighbourhood `V` with `u ∈ W^{k,p}(V; X)`, then `u ∈ W^{k,p}(Ω; X)`. -/
theorem memWkp_of_forall_mem_closure (hΩ : IsCompact (closure (Ω : Set E)))
    (h : ∀ x ∈ closure (Ω : Set E), ∃ V : Opens E, x ∈ V ∧ MemWkp k p V u μ) :
    MemWkp k p Ω u μ := by
  choose! V hxV hV using h
  obtain ⟨t, ht⟩ := hΩ.elim_finite_subcover (fun x : closure (Ω : Set E) => (V x : Set E))
    (fun x => (V x).isOpen) fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxV x hx⟩
  refine memWkp_of_le_iSup (fun i : t => V i) (fun x hx => ?_) fun i => hV _ i.val.property
  obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 (ht (subset_closure hx))
  exact Opens.mem_iSup.2 ⟨⟨i, hi⟩, hxi⟩

/-- **Smooth functions are Sobolev on relatively compact sets.** If `u` is `Cᵏ` on an open
neighbourhood `U` of the compact closure of `Ω`, then `u ∈ W^{k,p}(Ω; X)` for every `p`, for an
additive Haar measure. Its classical derivatives are its weak derivatives. -/
theorem _root_.ContDiffOn.memWkp [μ.IsAddHaarMeasure] {U : Set E} (hu : ContDiffOn ℝ k u U)
    (hU : IsOpen U) (hΩ : IsCompact (closure (Ω : Set E))) (hΩU : closure (Ω : Set E) ⊆ U) :
    MemWkp k p Ω u μ := by
  have hLp {w : E → X} (hw : ContinuousOn w U) : MemLp w p (μ.restrict Ω) :=
    (hw.mono hΩU).memLp_restrict_of_subset_isCompact hΩ Ω.isOpen.measurableSet subset_closure p
  refine ⟨hLp hu.continuousOn, fun n hn v => ⟨_, hLp ?_, ((hu.of_le (by exact_mod_cast hn)).mono
    (subset_closure.trans hΩU)).hasWeakIteratedLineDerivOn_iteratedFDeriv v⟩⟩
  -- On the open set `U` the iterated derivative is the iterated derivative within `U`.
  have hc : ContinuousOn (iteratedFDeriv ℝ n u) U :=
    (hu.continuousOn_iteratedFDerivWithin (by exact_mod_cast hn) hU.uniqueDiffOn).congr
      fun x hx => (iteratedFDerivWithin_of_isOpen n hU hx).symm
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) X v).continuous.comp_continuousOn hc

/-- **Constant functions are Sobolev on sets of finite measure.** For an additive Haar measure, a
constant `c` lies in `W^{k,p}(Ω; X)` for every `k` and `p` on every open `Ω` of finite measure. -/
theorem memWkp_const [μ.IsAddHaarMeasure] (c : X) (hΩ : μ Ω ≠ ∞) :
    MemWkp k p Ω (fun _ => c) μ := by
  have : IsFiniteMeasure (μ.restrict Ω) := isFiniteMeasure_restrict.2 hΩ
  refine ⟨memLp_const c, fun m _ v =>
    ⟨_, memLp_const (iteratedFDeriv ℝ m (fun _ : E => c) 0 v), ?_⟩⟩
  -- The iterated derivatives of a constant function are constant.
  have hd := (contDiffOn_const : ContDiffOn ℝ m (fun _ : E => c) Ω)
    |>.hasWeakIteratedLineDerivOn_iteratedFDeriv (μ := μ) v
  rcases m with _ | m
  · simpa using hd
  · simpa [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)] using hd

end Locality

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

/-- The highest field of the next stage has the norm of the adjoined weak derivative: uncurrying
is an isometry. -/
theorem SobolevGraphStage.norm_next_highest_apply (S : SobolevGraphStage μ Ω p X n)
    (u : S.next.Carrier) :
    ‖S.next.highest u‖ = ‖WeakDerivStep.weakFDeriv S.highest u‖ :=
  (ContinuousLinearMap.norm_compLp_of_isometry
    ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) X).symm.isometry) _).trans
    (congrArg norm (WeakDerivStep.weakFDerivL_apply _ u))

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

/-! ### Lower orders and coordinate derivatives -/

section Coordinates

variable [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {Ω : Opens E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [CompleteSpace X] {m n k : ℕ}

/-- Forgetting the weak derivatives of order above `n` maps the graph of order `k ≥ n` to the
graph of order `n`. -/
def sobolevGraphToOrderL (h : n ≤ k) :
    (sobolevGraph μ Ω p X k).Carrier →L[ℝ] (sobolevGraph μ Ω p X n).Carrier :=
  Nat.leRec (motive := fun k _ =>
      (sobolevGraph μ Ω p X k).Carrier →L[ℝ] (sobolevGraph μ Ω p X n).Carrier)
    (ContinuousLinearMap.id ℝ _)
    (fun k _ L => L.comp (WeakDerivStep.prevL (sobolevGraph μ Ω p X k).highest)) h

/-- Forgetting no derivatives is the identity. -/
@[simp]
theorem sobolevGraphToOrderL_self (n : ℕ) (u : (sobolevGraph μ Ω p X n).Carrier) :
    sobolevGraphToOrderL (le_refl n) u = u := by
  rw [sobolevGraphToOrderL, Nat.leRec_self, ContinuousLinearMap.id_apply]

/-- One step down, from order `k + 1` to order `k`, forgets the adjoined weak derivative. -/
private theorem sobolevGraphToOrderL_le_succ_apply
    (u : (sobolevGraph μ Ω p X (k + 1)).Carrier) :
    sobolevGraphToOrderL k.le_succ u =
      WeakDerivStep.prev (sobolevGraph μ Ω p X k).highest u := by
  rw [sobolevGraphToOrderL, Nat.leRec_succ']
  -- In this file `sobolevGraph μ Ω p X (k + 1)` unfolds to `(sobolevGraph μ Ω p X k).next`, whose
  -- carrier is a `WeakDerivStep`; there `id ∘ prevL` is applied by definition. The statement uses
  -- the same unfolding, so it typechecks only where the body of `sobolevGraph` is visible.
  exact WeakDerivStep.prevL_apply _ u

private theorem sobolevGraphToOrderL_succ_apply (h : n ≤ k)
    (u : (sobolevGraph μ Ω p X (k + 1)).Carrier) :
    sobolevGraphToOrderL (h.trans k.le_succ) u =
      sobolevGraphToOrderL h (sobolevGraphToOrderL k.le_succ u) := by
  rw [sobolevGraphToOrderL_le_succ_apply, sobolevGraphToOrderL, Nat.leRec_succ _ _ h]
  -- As above, the composite with `prevL` on the `WeakDerivStep` carrier is applied by definition.
  exact congrArg _ (WeakDerivStep.prevL_apply _ u)

/-- Forgetting derivatives in two stages is forgetting them at once. -/
@[simp]
theorem sobolevGraphToOrderL_toOrderL (hmn : m ≤ n) (hnk : n ≤ k)
    (u : (sobolevGraph μ Ω p X k).Carrier) :
    sobolevGraphToOrderL hmn (sobolevGraphToOrderL hnk u) =
      sobolevGraphToOrderL (hmn.trans hnk) u := by
  induction k, hnk using Nat.le_induction with
  | base => rw [sobolevGraphToOrderL_self]
  | succ k hnk ih =>
    rw [sobolevGraphToOrderL_succ_apply hnk, ih, ← sobolevGraphToOrderL_succ_apply]

/-- Forgetting derivatives does not change the underlying function. -/
@[simp]
theorem sobolevGraph_value_toOrderL (h : n ≤ k) (u : (sobolevGraph μ Ω p X k).Carrier) :
    (sobolevGraph μ Ω p X n).value (sobolevGraphToOrderL h u) =
      (sobolevGraph μ Ω p X k).value u := by
  induction k, h using Nat.le_induction with
  | base => rw [sobolevGraphToOrderL_self]
  | succ k h ih =>
    rw [sobolevGraphToOrderL_succ_apply h, ih, sobolevGraphToOrderL_le_succ_apply]
    exact ((sobolevGraph μ Ω p X k).next_value_apply u).symm

/-- Forgetting derivatives does not increase the graph norm. -/
theorem norm_sobolevGraphToOrderL_apply_le (h : n ≤ k) (u : (sobolevGraph μ Ω p X k).Carrier) :
    ‖sobolevGraphToOrderL h u‖ ≤ ‖u‖ := by
  induction k, h using Nat.le_induction with
  | base => rw [sobolevGraphToOrderL_self]
  | succ k h ih =>
    rw [sobolevGraphToOrderL_succ_apply h]
    refine (ih _).trans ?_
    rw [sobolevGraphToOrderL_le_succ_apply]
    exact WeakDerivStep.norm_prev_le _ u

/-- The highest field of the graph of order `k + 1` has the norm of the adjoined weak derivative. -/
private theorem norm_sobolevGraph_succ_highest (u : (sobolevGraph μ Ω p X (k + 1)).Carrier) :
    ‖(sobolevGraph μ Ω p X (k + 1)).highest u‖ =
      ‖WeakDerivStep.weakFDeriv (sobolevGraph μ Ω p X k).highest u‖ :=
  -- In this file `sobolevGraph μ Ω p X (k + 1)` unfolds to `(sobolevGraph μ Ω p X k).next`, so the
  -- stage lemma applies. (`rw [sobolevGraph_succ]` is not possible here: `u` depends on the graph,
  -- and the statement typechecks only where the body of `sobolevGraph` is visible, so it is
  -- private; `TauCeti.SobolevGraphStage.norm_next_highest_apply` is the public form.)
  (sobolevGraph μ Ω p X k).norm_next_highest_apply u

/-- At order zero the highest field is the function itself, with the same norm. -/
theorem norm_sobolevGraph_zero_highest (u : (sobolevGraph μ Ω p X 0).Carrier) :
    ‖(sobolevGraph μ Ω p X 0).highest u‖ = ‖u‖ :=
  -- In this file `sobolevGraph μ Ω p X 0` unfolds to `SobolevGraphStage.base`, whose highest field
  -- is by definition the function viewed as a field of `0`-linear maps, through an isometry.
  ContinuousLinearMap.norm_compLp_of_isometry
    (continuousMultilinearCurryFin0 ℝ E X).symm.isometry u

/-- The highest weak-derivative field has norm at most the graph norm. -/
theorem norm_sobolevGraph_highest_apply_le (u : (sobolevGraph μ Ω p X n).Carrier) :
    ‖(sobolevGraph μ Ω p X n).highest u‖ ≤ ‖u‖ := by
  cases n with
  | zero => exact (norm_sobolevGraph_zero_highest u).le
  | succ k =>
    rw [norm_sobolevGraph_succ_highest]
    exact WeakDerivStep.norm_weakFDeriv_le _ u

/-- **The graph norm of order `k + 1`**: the square of the norm is the square of the norm in the
graph of order `k` plus the square of the `Lᵖ` norm of the highest weak-derivative field. -/
theorem norm_sq_eq_norm_sobolevGraphToOrderL_sq_add_norm_highest_sq
    (u : (sobolevGraph μ Ω p X (k + 1)).Carrier) :
    ‖u‖ ^ 2 = ‖sobolevGraphToOrderL k.le_succ u‖ ^ 2 +
      ‖(sobolevGraph μ Ω p X (k + 1)).highest u‖ ^ 2 := by
  rw [sobolevGraphToOrderL_le_succ_apply, norm_sobolevGraph_succ_highest]
  exact WeakDerivStep.norm_sq_eq_norm_prev_sq_add_norm_weakFDeriv_sq _ u

/-- The graph norm of order `k + 1` is at most the norm in the graph of order `k` plus the `Lᵖ`
norm of the highest weak-derivative field. -/
theorem norm_le_norm_sobolevGraphToOrderL_add_norm_highest
    (u : (sobolevGraph μ Ω p X (k + 1)).Carrier) :
    ‖u‖ ≤ ‖sobolevGraphToOrderL k.le_succ u‖ +
      ‖(sobolevGraph μ Ω p X (k + 1)).highest u‖ := by
  rw [sobolevGraphToOrderL_le_succ_apply, norm_sobolevGraph_succ_highest]
  exact WeakDerivStep.norm_le_norm_prev_add_norm_weakFDeriv _ u

/-- The weak iterated line derivative along `v : Fin n → E` of an element of the graph of order
`k ≥ n`: the highest field of its image in the graph of order `n`, evaluated at `v`. -/
def sobolevGraphIteratedLineDerivL (h : n ≤ k) (v : Fin n → E) :
    (sobolevGraph μ Ω p X k).Carrier →L[ℝ] Lp X p (μ.restrict Ω) :=
  ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) X v).compLpL p (μ.restrict Ω)).comp
    ((sobolevGraph μ Ω p X n).highest.comp (sobolevGraphToOrderL h))

/-- The weak iterated line derivative along `v` is the highest field of the image in the graph of
order `n`, evaluated at `v`, almost everywhere. -/
theorem coeFn_sobolevGraphIteratedLineDerivL (h : n ≤ k) (v : Fin n → E)
    (u : (sobolevGraph μ Ω p X k).Carrier) :
    sobolevGraphIteratedLineDerivL h v u =ᵐ[μ.restrict Ω]
      fun x => (sobolevGraph μ Ω p X n).highest (sobolevGraphToOrderL h u) x v :=
  ContinuousLinearMap.coeFn_compLpL _ _

/-- The weak iterated line derivative of a lower-order image is computed in the original graph. -/
@[simp]
theorem sobolevGraphIteratedLineDerivL_toOrderL (hmn : m ≤ n) (hnk : n ≤ k) (v : Fin m → E)
    (u : (sobolevGraph μ Ω p X k).Carrier) :
    sobolevGraphIteratedLineDerivL hmn v (sobolevGraphToOrderL hnk u) =
      sobolevGraphIteratedLineDerivL (hmn.trans hnk) v u := by
  simp only [sobolevGraphIteratedLineDerivL, ContinuousLinearMap.comp_apply,
    sobolevGraphToOrderL_toOrderL]

/-- On the graph of order `n`, the weak iterated line derivative of order `n` evaluates the highest
field. -/
theorem sobolevGraphIteratedLineDerivL_self (v : Fin n → E)
    (u : (sobolevGraph μ Ω p X n).Carrier) :
    sobolevGraphIteratedLineDerivL (le_refl n) v u =
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) X v).compLpL p (μ.restrict Ω)
        ((sobolevGraph μ Ω p X n).highest u) := by
  rw [sobolevGraphIteratedLineDerivL, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, sobolevGraphToOrderL_self]

/-- The weak iterated line derivative of order zero is the value. -/
@[simp]
theorem sobolevGraphIteratedLineDerivL_zero (h : 0 ≤ k) (v : Fin 0 → E)
    (u : (sobolevGraph μ Ω p X k).Carrier) :
    sobolevGraphIteratedLineDerivL h v u = (sobolevGraph μ Ω p X k).value u := by
  rw [← sobolevGraph_value_toOrderL h u]
  refine Lp.ext ((coeFn_sobolevGraphIteratedLineDerivL h v u).trans ?_)
  -- In this file `sobolevGraph μ Ω p X 0` unfolds to `SobolevGraphStage.base`, whose value map is
  -- the identity.
  exact SobolevGraphStage.base_highest_apply_ae (sobolevGraphToOrderL h u) v

/-- The weak iterated line derivative along `v` has `Lᵖ` norm at most `∏ i, ‖v i‖` times the graph
norm. -/
theorem norm_sobolevGraphIteratedLineDerivL_apply_le (h : n ≤ k) (v : Fin n → E)
    (u : (sobolevGraph μ Ω p X k).Carrier) :
    ‖sobolevGraphIteratedLineDerivL h v u‖ ≤ (∏ i, ‖v i‖) * ‖u‖ := by
  set H := (sobolevGraph μ Ω p X n).highest (sobolevGraphToOrderL h u)
  calc ‖sobolevGraphIteratedLineDerivL h v u‖ ≤ (∏ i, ‖v i‖) * ‖H‖ := by
        refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
        filter_upwards [coeFn_sobolevGraphIteratedLineDerivL h v u] with x hx
        rw [hx, mul_comm]
        exact (H x).le_opNorm v
    _ ≤ (∏ i, ‖v i‖) * ‖u‖ := by
        gcongr
        exact (norm_sobolevGraph_highest_apply_le _).trans
          (norm_sobolevGraphToOrderL_apply_le h u)

/-- The highest field of the graph of order `n` is controlled by the weak iterated line derivatives
of order `n` along all words in a basis `b`. -/
private theorem norm_sobolevGraph_highest_le_pow_mul_sum {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ E) (u : (sobolevGraph μ Ω p X n).Carrier) :
    ‖(sobolevGraph μ Ω p X n).highest u‖ ≤ ‖(b.equivFunL : E →L[ℝ] ι → ℝ)‖ ^ n *
      ∑ w : Fin n → ι, ‖sobolevGraphIteratedLineDerivL (le_refl n) (b ∘ w) u‖ := by
  simp only [sobolevGraphIteratedLineDerivL_self]
  exact Lp.norm_le_pow_mul_sum_norm_compLpL_apply_basis _ b

/-- **The graph norm is controlled by the weak coordinate derivatives.** For a basis `b` of `E`, the
norm of an element `u` of the graph of order `k` is at most the sum over the orders `n ≤ k` of
`‖b.equivFunL‖ ^ n` times the sum of the `Lᵖ` norms of the weak iterated line derivatives of `u`
along all words of length `n` in `b`. -/
theorem norm_le_sum_pow_mul_sum_norm_sobolevGraphIteratedLineDerivL {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ E) (u : (sobolevGraph μ Ω p X k).Carrier) :
    ‖u‖ ≤ ∑ n : Fin (k + 1), ‖(b.equivFunL : E →L[ℝ] ι → ℝ)‖ ^ (n : ℕ) *
      ∑ w : Fin n → ι, ‖sobolevGraphIteratedLineDerivL n.is_le (b ∘ w) u‖ := by
  -- The last term, of order `k`, controls the highest field; the others come from order `k - 1`.
  induction k with
  | zero =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add, ← norm_sobolevGraph_zero_highest]
    exact norm_sobolevGraph_highest_le_pow_mul_sum b u
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    refine (norm_le_norm_sobolevGraphToOrderL_add_norm_highest u).trans
      (add_le_add ?_ (norm_sobolevGraph_highest_le_pow_mul_sum b u))
    refine (ih (sobolevGraphToOrderL k.le_succ u)).trans_eq (Finset.sum_congr rfl fun n _ => ?_)
    simp only [sobolevGraphIteratedLineDerivL_toOrderL]
    -- The order `Fin.castSucc n` is `n` by definition; `Fin.coe_castSucc` cannot rewrite it here,
    -- since the order also appears in the type of the words.
    rfl

section Uniqueness

variable [FiniteDimensional ℝ E]

/-- The weak iterated line derivative map gives a weak iterated line derivative of the value. -/
theorem hasWeakIteratedLineDerivOn_sobolevGraphIteratedLineDerivL (h : n ≤ k) (v : Fin n → E)
    (u : (sobolevGraph μ Ω p X k).Carrier) :
    HasWeakIteratedLineDerivOn μ Ω ((sobolevGraph μ Ω p X k).value u)
      (sobolevGraphIteratedLineDerivL h v u) v := by
  have hw := hasWeakIteratedLineDerivOn_sobolevGraph_highest (sobolevGraphToOrderL h u) v
  rw [sobolevGraph_value_toOrderL] at hw
  exact hw.congr_ae_deriv (coeFn_sobolevGraphIteratedLineDerivL h v u).symm

open Filter Topology in
/-- **Convergence in the graph.** A family converges in the graph of order `k` exactly when, for
every order `n ≤ k` and all directions `v : Fin n → E`, its weak iterated line derivatives along
`v` converge in `Lᵖ(Ω; X)`. -/
theorem tendsto_sobolevGraph_iff_sobolevGraphIteratedLineDerivL {I : Type*} {l : Filter I}
    {f : I → (sobolevGraph μ Ω p X k).Carrier} {u : (sobolevGraph μ Ω p X k).Carrier} :
    Tendsto f l (𝓝 u) ↔ ∀ n (h : n ≤ k) (v : Fin n → E),
      Tendsto (fun i => sobolevGraphIteratedLineDerivL h v (f i)) l
        (𝓝 (sobolevGraphIteratedLineDerivL h v u)) := by
  refine ⟨fun hf n h v => ((sobolevGraphIteratedLineDerivL h v).continuous.tendsto u).comp hf,
    fun hf => ?_⟩
  -- The graph norm of `f i - u` is controlled by its derivatives along the words in a basis.
  set b := Module.finBasis ℝ E
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _)
    (fun i => norm_le_sum_pow_mul_sum_norm_sobolevGraphIteratedLineDerivL b (f i - u)) ?_
  have hlim := tendsto_finsetSum (Finset.univ : Finset (Fin (k + 1))) fun n _ =>
    (tendsto_finsetSum (Finset.univ : Finset (Fin n → Fin (Module.finrank ℝ E))) fun w _ =>
      tendsto_iff_norm_sub_tendsto_zero.1 (hf n n.is_le (b ∘ w))).const_mul
        (‖(b.equivFunL : E →L[ℝ] Fin (Module.finrank ℝ E) → ℝ)‖ ^ (n : ℕ))
  simpa only [map_sub, Finset.sum_const_zero, mul_zero] using hlim

variable [BorelSpace E]

/-- **Characterization of the weak iterated line derivative map.** Its value at `u` is the unique
`g ∈ Lᵖ(Ω; X)` that is a weak iterated line derivative along `v` of the value of `u`. -/
theorem sobolevGraphIteratedLineDerivL_apply_eq_iff (h : n ≤ k) (v : Fin n → E)
    (u : (sobolevGraph μ Ω p X k).Carrier) (g : Lp X p (μ.restrict Ω)) :
    sobolevGraphIteratedLineDerivL h v u = g ↔
      HasWeakIteratedLineDerivOn μ Ω ((sobolevGraph μ Ω p X k).value u) g v := by
  refine ⟨fun hg => hg ▸ hasWeakIteratedLineDerivOn_sobolevGraphIteratedLineDerivL h v u,
    fun hg => Lp.ext ?_⟩
  exact (hasWeakIteratedLineDerivOn_sobolevGraphIteratedLineDerivL h v u).ae_eq hg

/-- **Symmetry of weak derivatives.** Reordering the directions does not change the weak iterated
line derivative map. -/
@[simp]
theorem sobolevGraphIteratedLineDerivL_comp_perm (h : n ≤ k) (v : Fin n → E)
    (σ : Equiv.Perm (Fin n)) :
    sobolevGraphIteratedLineDerivL (μ := μ) (Ω := Ω) (p := p) (X := X) h (v ∘ σ) =
      sobolevGraphIteratedLineDerivL h v := by
  ext1 u
  exact (sobolevGraphIteratedLineDerivL_apply_eq_iff h (v ∘ σ) u _).2
    ((hasWeakIteratedLineDerivOn_sobolevGraphIteratedLineDerivL h v u).comp_perm σ)

/-- **Characterization of the highest field.** The highest field of an element `u` of the graph of
order `n` is the unique `Lᵖ` field `H` of `n`-linear maps such that, for all directions `v`,
`x ↦ H x v` is a weak iterated line derivative along `v` of the value of `u`. -/
theorem sobolevGraph_highest_eq_iff (u : (sobolevGraph μ Ω p X n).Carrier)
    (H : Lp (E [×n]→L[ℝ] X) p (μ.restrict Ω)) :
    (sobolevGraph μ Ω p X n).highest u = H ↔ ∀ v : Fin n → E,
      HasWeakIteratedLineDerivOn μ Ω ((sobolevGraph μ Ω p X n).value u) (fun x => H x v) v := by
  refine ⟨fun hH => hH ▸ hasWeakIteratedLineDerivOn_sobolevGraph_highest u, fun hH => Lp.ext ?_⟩
  -- Both fields agree on the finitely many words in a basis, so they agree as multilinear maps.
  set b := Module.finBasis ℝ E
  have hae : ∀ᵐ x ∂μ.restrict Ω, ∀ i : Fin n → Fin (Module.finrank ℝ E),
      (sobolevGraph μ Ω p X n).highest u x (fun j => b (i j)) = H x (fun j => b (i j)) :=
    ae_all_iff.2 fun i =>
      (hasWeakIteratedLineDerivOn_sobolevGraph_highest u _).ae_eq (hH fun j => b (i j))
  filter_upwards [hae] with x hx
  exact ContinuousMultilinearMap.toMultilinearMap_injective
    (Module.Basis.ext_multilinear (fun _ => b) hx)

/-- **Transporting the highest field along a continuous linear map.** If the value of `u'` in the
`Y`-valued graph of order `n` is the image under `L : X →L[ℝ] Y` of the value of `u` in the
`X`-valued graph, then the highest field of `u'` is the highest field of `u` composed with `L`. -/
theorem sobolevGraph_highest_eq_compLp_of_value_eq {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] (L : X →L[ℝ] Y) {u : (sobolevGraph μ Ω p X n).Carrier}
    {u' : (sobolevGraph μ Ω p Y n).Carrier}
    (h : (sobolevGraph μ Ω p Y n).value u' = L.compLp ((sobolevGraph μ Ω p X n).value u)) :
    (sobolevGraph μ Ω p Y n).highest u' =
      (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin n => E) X Y L).compLp
        ((sobolevGraph μ Ω p X n).highest u) := by
  refine (sobolevGraph_highest_eq_iff u' _).2 fun v => ?_
  refine (((hasWeakIteratedLineDerivOn_sobolevGraph_highest u v).clm_comp L).congr_ae ?_)
    |>.congr_ae_deriv ?_
  · rw [h]
    exact (L.coeFn_compLp' ((sobolevGraph μ Ω p X n).value u)).symm
  · filter_upwards [(ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin n => E) X Y
      L).coeFn_compLp ((sobolevGraph μ Ω p X n).highest u)] with x hx
    simp [hx, ContinuousLinearMap.compContinuousMultilinearMapL_apply,
      ContinuousLinearMap.compContinuousMultilinearMap_coe]

end Uniqueness

section CoordinateWords

variable {ι : Type*} [LinearOrder ι]

/-- **The weak partial derivatives in the coordinates of a basis.** For a basis `b` of `E` indexed
by a linearly ordered type, this maps an element `u` of the graph of order `k` to its weak partial
derivatives `∂ᵅu`, `|α| ≤ k`. A multi-index of order `n` is listed once, as a nondecreasing word
`w : Fin n → ι`, and `∂ᵅu` is the weak iterated line derivative along `b ∘ w`; the empty word gives
the value of `u` (`TauCeti.sobolevGraphCoordinatesL_apply_of_fst_eq_zero`). -/
def sobolevGraphCoordinatesL (b : Module.Basis ι ℝ E) (k : ℕ) :
    (sobolevGraph μ Ω p X k).Carrier →L[ℝ]
      ((a : Σ n : Fin (k + 1), {w : Fin n → ι // Monotone w}) → Lp X p (μ.restrict Ω)) :=
  ContinuousLinearMap.pi fun a => sobolevGraphIteratedLineDerivL a.1.is_le (b ∘ a.2.val)

/-- Each coordinate is a weak iterated line derivative along a nondecreasing basis word. -/
@[simp]
theorem sobolevGraphCoordinatesL_apply (b : Module.Basis ι ℝ E)
    (u : (sobolevGraph μ Ω p X k).Carrier)
    (a : Σ n : Fin (k + 1), {w : Fin n → ι // Monotone w}) :
    sobolevGraphCoordinatesL b k u a = sobolevGraphIteratedLineDerivL a.1.is_le (b ∘ a.2.val) u :=
  (rfl)

/-- The coordinate of order zero, at the empty word, is the value. -/
theorem sobolevGraphCoordinatesL_apply_of_fst_eq_zero (b : Module.Basis ι ℝ E)
    (u : (sobolevGraph μ Ω p X k).Carrier)
    {a : Σ n : Fin (k + 1), {w : Fin n → ι // Monotone w}} (ha : (a.1 : ℕ) = 0) :
    sobolevGraphCoordinatesL b k u a = (sobolevGraph μ Ω p X k).value u := by
  obtain ⟨⟨n, hn⟩, w⟩ := a
  obtain rfl : n = 0 := ha
  exact sobolevGraphIteratedLineDerivL_zero _ _ u

variable [Fintype ι]

/-- The sum of the `Lᵖ` norms of the coordinate derivatives is at most a constant times the graph
norm. -/
theorem sum_norm_sobolevGraphCoordinatesL_apply_le (b : Module.Basis ι ℝ E)
    (u : (sobolevGraph μ Ω p X k).Carrier) :
    ∑ a, ‖sobolevGraphCoordinatesL b k u a‖ ≤
      (∑ a : Σ n : Fin (k + 1), {w : Fin n → ι // Monotone w}, ∏ j, ‖b (a.2.val j)‖) * ‖u‖ := by
  rw [Finset.sum_mul]
  gcongr with a
  exact norm_sobolevGraphIteratedLineDerivL_apply_le _ _ u

variable [BorelSpace E]

/-- Sorting the words: the weak iterated line derivatives along all words of length `n` in `b` are
controlled by those along the nondecreasing words. -/
private theorem sum_norm_sobolevGraphIteratedLineDerivL_le_card_pow_mul (b : Module.Basis ι ℝ E)
    (h : n ≤ k) (u : (sobolevGraph μ Ω p X k).Carrier) :
    ∑ w : Fin n → ι, ‖sobolevGraphIteratedLineDerivL h (b ∘ w) u‖ ≤
      (Fintype.card ι : ℝ) ^ n *
        ∑ m : {m : Fin n → ι // Monotone m}, ‖sobolevGraphIteratedLineDerivL h (b ∘ m.val) u‖ := by
  have := Module.Finite.of_basis b
  refine (Finset.sum_le_card_nsmul _ _ (∑ m : {m : Fin n → ι // Monotone m},
    ‖sobolevGraphIteratedLineDerivL h (b ∘ m.val) u‖) fun w _ => ?_).trans_eq ?_
  · -- Reordering `w` by the permutation sorting it does not change the derivative.
    have hle := Finset.single_le_sum (f := fun m : {m : Fin n → ι // Monotone m} =>
      ‖sobolevGraphIteratedLineDerivL h (b ∘ m.val) u‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ ⟨w ∘ Tuple.sort w, Tuple.monotone_sort w⟩)
    refine Eq.trans_le ?_ hle
    dsimp only
    rw [← Function.comp_assoc, sobolevGraphIteratedLineDerivL_comp_perm]
  · rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

/-- **Equivalence of the graph norm with the coordinate norm.** The graph norm of `u` is at most a
constant, depending only on `b` and `k`, times the sum of the `Lᵖ` norms of its weak partial
derivatives `∂ᵅu`, `|α| ≤ k`, each multi-index counted once. -/
theorem norm_le_mul_sum_norm_sobolevGraphCoordinatesL_apply (b : Module.Basis ι ℝ E)
    (u : (sobolevGraph μ Ω p X k).Carrier) :
    ‖u‖ ≤ (∑ n : Fin (k + 1), (‖(b.equivFunL : E →L[ℝ] ι → ℝ)‖ * Fintype.card ι) ^ (n : ℕ)) *
      ∑ a, ‖sobolevGraphCoordinatesL b k u a‖ := by
  calc ‖u‖ ≤ ∑ n : Fin (k + 1), ‖(b.equivFunL : E →L[ℝ] ι → ℝ)‖ ^ (n : ℕ) *
        ∑ w : Fin n → ι, ‖sobolevGraphIteratedLineDerivL n.is_le (b ∘ w) u‖ :=
        norm_le_sum_pow_mul_sum_norm_sobolevGraphIteratedLineDerivL b u
    _ ≤ ∑ n : Fin (k + 1), (‖(b.equivFunL : E →L[ℝ] ι → ℝ)‖ * Fintype.card ι) ^ (n : ℕ) *
        ∑ m : {m : Fin n → ι // Monotone m},
          ‖sobolevGraphIteratedLineDerivL n.is_le (b ∘ m.val) u‖ := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [mul_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (sum_norm_sobolevGraphIteratedLineDerivL_le_card_pow_mul b n.is_le u) (by positivity)
    _ ≤ ∑ n : Fin (k + 1),
        (∑ j : Fin (k + 1), (‖(b.equivFunL : E →L[ℝ] ι → ℝ)‖ * Fintype.card ι) ^ (j : ℕ)) *
          ∑ m : {m : Fin n → ι // Monotone m},
            ‖sobolevGraphIteratedLineDerivL n.is_le (b ∘ m.val) u‖ := by
        gcongr with n
        exact Finset.single_le_sum (f := fun j : Fin (k + 1) =>
          (‖(b.equivFunL : E →L[ℝ] ι → ℝ)‖ * Fintype.card ι) ^ (j : ℕ))
          (fun _ _ => by positivity) (Finset.mem_univ n)
    _ = _ := by simp only [← Finset.mul_sum, Fintype.sum_sigma, sobolevGraphCoordinatesL_apply]

/-- **The coordinate map is antilipschitz.** The graph norm of `u` is at most the constant of
`TauCeti.norm_le_mul_sum_norm_sobolevGraphCoordinatesL_apply`, times the number of coordinates,
times the norm of the family of weak partial derivatives `∂ᵅu`, `|α| ≤ k`. -/
theorem antilipschitz_sobolevGraphCoordinatesL (b : Module.Basis ι ℝ E) :
    AntilipschitzWith
      ((∑ n : Fin (k + 1), (‖(b.equivFunL : E →L[ℝ] ι → ℝ)‖ * Fintype.card ι) ^ (n : ℕ)) *
        Fintype.card (Σ n : Fin (k + 1), {w : Fin n → ι // Monotone w})).toNNReal
      (sobolevGraphCoordinatesL (μ := μ) (Ω := Ω) (p := p) (X := X) b k) :=
  ContinuousLinearMap.antilipschitz_of_bound _ fun u => by
    refine (norm_le_mul_sum_norm_sobolevGraphCoordinatesL_apply b u).trans ?_
    rw [Real.coe_toNNReal _ (by positivity), mul_assoc]
    gcongr
    exact (Pi.sum_norm_apply_le_norm _).trans_eq (nsmul_eq_mul _ _)

omit [Fintype ι] in
/-- **The coordinate map has closed range.** The weak partial derivatives `∂ᵅu`, `|α| ≤ k`, of the
elements `u` of the graph of order `k` form a closed subspace of the finite product of copies of
`Lᵖ(Ω; X)`. -/
theorem isClosed_range_sobolevGraphCoordinatesL [Finite ι] (b : Module.Basis ι ℝ E) (k : ℕ) :
    IsClosed (Set.range (sobolevGraphCoordinatesL (μ := μ) (Ω := Ω) (p := p) (X := X) b k)) :=
  have := Fintype.ofFinite ι
  (antilipschitz_sobolevGraphCoordinatesL b).isClosed_range
    (ContinuousLinearMap.uniformContinuous _)

end CoordinateWords

end Coordinates

/-! ### Smooth functions in the graph -/

section Classical

variable [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] [CompleteSpace X] {k : ℕ}

/-- **Smooth functions in the graph.** A `Cᵏ` function `f` on `Ω` whose classical iterated
derivatives along all directions of every order at most `k` lie in `Lᵖ(Ω; X)` is the value of an
element of the graph of order `k`, whose weak iterated line derivatives are the classical iterated
derivatives of `f`. -/
theorem exists_sobolevGraph_value_ae_eq_of_contDiffOn {f : E → X} (hf : ContDiffOn ℝ k f Ω)
    (hLp : ∀ n ≤ k, ∀ v : Fin n → E,
      MemLp (fun x => iteratedFDeriv ℝ n f x v) p (μ.restrict Ω)) :
    ∃ w : (sobolevGraph μ Ω p X k).Carrier,
      (sobolevGraph μ Ω p X k).value w =ᵐ[μ.restrict Ω] f ∧
      ∀ n (h : n ≤ k) (v : Fin n → E),
        sobolevGraphIteratedLineDerivL h v w =ᵐ[μ.restrict Ω]
          fun x => iteratedFDeriv ℝ n f x v := by
  have hf0 : MemLp f p (μ.restrict Ω) := by simpa using hLp 0 k.zero_le Fin.elim0
  -- The class of `f` has the classical iterated derivatives as weak iterated derivatives.
  have hweak (n : ℕ) (hn : n ≤ k) (v : Fin n → E) :
      HasWeakIteratedLineDerivOn μ Ω (hf0.toLp f) (fun x => iteratedFDeriv ℝ n f x v) v :=
    ((hf.of_le (by exact_mod_cast hn)).hasWeakIteratedLineDerivOn_iteratedFDeriv v).congr_ae
      hf0.coeFn_toLp.symm
  obtain ⟨w, hw, -⟩ := (memWkp_iff_existsUnique_sobolevGraph_value_eq (hf0.toLp f)).1
    (memWkp_iff.2 ⟨Lp.memLp _, fun n hn v => ⟨_, hLp n hn v, hweak n hn v⟩⟩)
  refine ⟨w, hw ▸ hf0.coeFn_toLp, fun n h v => ?_⟩
  exact (hasWeakIteratedLineDerivOn_sobolevGraphIteratedLineDerivL h v w).ae_eq (hw ▸ hweak n h v)

end Classical

end TauCeti
