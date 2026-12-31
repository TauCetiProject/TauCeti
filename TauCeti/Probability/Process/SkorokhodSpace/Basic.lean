/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Bornology.Real
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Order.Cadlag
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Metrizable.Uniformity
import TauCeti.Topology.Order.Cadlag.Jumps
import TauCeti.Topology.Order.LeftRight
import TauCeti.Topology.Order.LeftRightLim

/-!
# Càdlàg paths on the half-line

We bundle paths on `ℝ≥0` satisfying `IsCadlag` as `TauCeti.Cadlag` and define their
jump size using `Function.leftLim`. The rules `TauCeti.Cadlag.coe_const`,
`TauCeti.Cadlag.const_apply` and `TauCeti.Cadlag.jumpSize_const` compute the underlying functions,
values and jump sizes of constant paths. Two paths in a Hausdorff space that agree on a dense set of
times are equal (`Dense.cadlag_eq`).

`TauCeti.Cadlag.ofFun` turns an arbitrary function into a path, returning the function itself when
it is càdlàg and the constant path at its initial value otherwise. It returns the pointwise products
and sums of paths unchanged when multiplication or addition, respectively, is continuous
(`TauCeti.Cadlag.coe_ofFun_mul`, `TauCeti.Cadlag.coe_ofFun_add`).

`TauCeti.Cadlag.prodMk x y` is the path `t ↦ (x t, y t)` in the product of the state spaces.

Before a fixed time, a càdlàg path has only finitely many jumps larger than any `ε > 0`, and its
values have compact closure (`TauCeti.Cadlag.finite_setOf_jumpSize_gt`). A path with a limit at
infinity has only finitely many jumps of size at least `ε > 0` in all
(`TauCeti.Cadlag.finite_setOf_jumpSize_ge`). A uniform path-distance bound also bounds the
distance between corresponding left limits (`TauCeti.Cadlag.dist_leftLim_le`). Jump sizes tend
to zero from the right (`TauCeti.Cadlag.tendsto_jumpSize_nhdsGT`), and there are countably many jump
times (`TauCeti.Cadlag.countable_setOf_jumpSize_pos`). Its discontinuity times are countable
(`TauCeti.Cadlag.countable_setOf_not_continuousAt`), so its continuity times are dense
(`TauCeti.Cadlag.dense_setOf_continuousAt`). The underlying partition and compactness
statements hold for every càdlàg function and are in `TauCeti.Topology.Order.Cadlag.Jumps`.

## References

* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999, §12, p. 122.
* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley,
  1986, Chapter 3, Lemma 5.1.
-/

public section

open Filter
open scoped NNReal Topology

namespace TauCeti

/-- A path on `ℝ≥0` with values in `E` that is right-continuous and has left limits. -/
structure Cadlag (E : Type*) [TopologicalSpace E] where
  /-- The underlying function on the half-line. -/
  toFun : ℝ≥0 → E
  /-- The underlying function is right-continuous and has left limits. -/
  isCadlag' : IsCadlag toFun

namespace Cadlag

variable {E : Type*}

/-- View a càdlàg path as a function on `ℝ≥0`. -/
instance [TopologicalSpace E] : FunLike (Cadlag E) ℝ≥0 E where
  coe := Cadlag.toFun
  coe_injective x y h := by
    cases x
    cases y
    congr

/-- A path built with `Cadlag.mk` coerces to the function supplied to the constructor. -/
@[simp] theorem coe_mk [TopologicalSpace E] (f : ℝ≥0 → E) (hf : IsCadlag f) :
    ⇑(Cadlag.mk f hf) = f := rfl

/-- The `toFun` projection agrees with the function coercion. -/
@[simp] theorem toFun_eq_coe [TopologicalSpace E] (x : Cadlag E) : x.toFun = ⇑x := rfl

/-- The coordinate process on càdlàg path space evaluates each path at time `t`. -/
def coord [TopologicalSpace E] (t : ℝ≥0) (x : Cadlag E) : E := x t

/-- The coordinate process as a function of time and path. -/
theorem coord_def [TopologicalSpace E] : @coord E _ = fun t x ↦ x t := (rfl)

/-- The coordinate at time `t` is the path's value at `t`. -/
@[simp] theorem coord_apply [TopologicalSpace E] (t : ℝ≥0) (x : Cadlag E) :
    coord t x = x t := (rfl)

/-- The function underlying a bundled càdlàg path satisfies `IsCadlag`. -/
protected theorem isCadlag [TopologicalSpace E] (x : Cadlag E) : IsCadlag ⇑x :=
  x.isCadlag'

/-- Two càdlàg paths are equal when they agree at every time. -/
@[ext] theorem ext [TopologicalSpace E] {x y : Cadlag E} (h : ∀ t, x t = y t) : x = y :=
  DFunLike.ext x y h

/-- Two càdlàg paths in a Hausdorff space are equal when they agree on a dense set of times. -/
theorem _root_.Dense.cadlag_eq [TopologicalSpace E] [T2Space E] {S : Set ℝ≥0} (hS : Dense S)
    {x y : Cadlag E} (h : ∀ t ∈ S, x t = y t) : x = y := by
  ext t
  by_contra hne
  -- The pair `(x, y)` lies off the diagonal at `t`, hence at a later time of `S`.
  obtain ⟨s, hs, -, hxy⟩ := hS.exists_mem_Ici_apply_mem
    (fun ht ↦ (NeBot.ne inferInstance ht).elim)
    ((x.isCadlag.isRightContinuous t).prodMk (y.isCadlag.isRightContinuous t))
    (isClosed_diagonal.isOpen_compl.mem_nhds hne)
  exact hxy (h s hs)

/-- The constant càdlàg path with value `e`. -/
def const [TopologicalSpace E] (e : E) : Cadlag E :=
  ⟨fun _ ↦ e, IsCadlag.const⟩

/-- The function underlying the constant path at `e` is the constant function with value `e`. -/
@[simp] theorem coe_const [TopologicalSpace E] (e : E) : ⇑(const e) = fun _ ↦ e := by
  rfl

/-- The constant path at `e` takes the value `e` at each time. -/
@[simp] theorem const_apply [TopologicalSpace E] (e : E) (t : ℝ≥0) : const e t = e := by
  rfl

/-- Every càdlàg path is continuous at time `0`, where right-continuity is continuity. -/
@[simp] theorem continuousAt_zero [TopologicalSpace E] (x : Cadlag E) : ContinuousAt x 0 :=
  (x.isCadlag.isRightContinuous 0).continuousAt_of_isBot isBot_zero

section ProdMk

variable {F : Type*} [TopologicalSpace E] [TopologicalSpace F]

/-- The path `t ↦ (x t, y t)` in `E × F`. -/
def prodMk (x : Cadlag E) (y : Cadlag F) : Cadlag (E × F) :=
  ⟨fun t ↦ (x t, y t), x.isCadlag.prodMk y.isCadlag⟩

/-- The function underlying `prodMk x y` is `t ↦ (x t, y t)`. -/
@[simp] theorem coe_prodMk (x : Cadlag E) (y : Cadlag F) : ⇑(prodMk x y) = fun t ↦ (x t, y t) := by
  rfl

/-- The value of `prodMk x y` at `t` is `(x t, y t)`. -/
@[simp] theorem prodMk_apply (x : Cadlag E) (y : Cadlag F) (t : ℝ≥0) :
    prodMk x y t = (x t, y t) := by
  rfl

/-- A pair of constant paths is constant. -/
@[simp] theorem prodMk_const (e : E) (f : F) : prodMk (const e) (const f) = const (e, f) :=
  ext fun t ↦ by simp only [prodMk_apply, const_apply]

end ProdMk

section OfFun

variable [TopologicalSpace E] {f : ℝ≥0 → E}

open Classical in
/-- Make a function on `ℝ≥0` into a càdlàg path: the function itself when it is càdlàg, and the
constant path at its value at `0` otherwise (a junk value). -/
noncomputable def ofFun (f : ℝ≥0 → E) : Cadlag E :=
  if h : IsCadlag f then ⟨f, h⟩ else const (f 0)

/-- `ofFun` returns a càdlàg function unchanged. -/
theorem coe_ofFun (hf : IsCadlag f) : ⇑(ofFun f) = f := by
  simp [ofFun, hf]

/-- `ofFun` sends a function that is not càdlàg to the constant path at its value at `0`. -/
theorem ofFun_of_not_isCadlag (hf : ¬IsCadlag f) : ofFun f = const (f 0) := by
  simp [ofFun, hf]

/-- Turning a path into a function and back gives the same path. -/
@[simp] theorem ofFun_coe (x : Cadlag E) : ofFun ⇑x = x := by
  ext t
  rw [coe_ofFun x.isCadlag]

/-- `ofFun f` starts at `f 0`, whether or not `f` is càdlàg. -/
@[simp] theorem ofFun_apply_zero (f : ℝ≥0 → E) : ofFun f 0 = f 0 := by
  by_cases hf : IsCadlag f
  · rw [coe_ofFun hf]
  · rw [ofFun_of_not_isCadlag hf, const_apply]

/-- The underlying function of the pointwise product of two paths, for a continuous
multiplication. -/
@[to_additive (attr := simp) /-- The underlying function of the pointwise sum of two paths, for a
continuous addition. -/]
theorem coe_ofFun_mul {M : Type*} [TopologicalSpace M] [Mul M] [ContinuousMul M] (x y : Cadlag M) :
    ⇑(ofFun (⇑x * ⇑y)) = ⇑x * ⇑y :=
  coe_ofFun (x.isCadlag.mul y.isCadlag)

end OfFun

/-- The jump size at `t` is the distance from the left limit to the path's value at `t`. -/
noncomputable def jumpSize [PseudoMetricSpace E] (x : Cadlag E) (t : ℝ≥0) : ℝ :=
  dist (Function.leftLim x t) (x t)

/-- Express `jumpSize` as the distance between the left limit and the path value. -/
theorem jumpSize_eq_dist [PseudoMetricSpace E] (x : Cadlag E) (t : ℝ≥0) :
    x.jumpSize t = dist (Function.leftLim x t) (x t) := by
  rfl

/-- The jump size at `t > 0` is the distance to the value at `t` from any limit from the left. -/
theorem jumpSize_eq_dist_of_tendsto [PseudoMetricSpace E] {x : Cadlag E} {t : ℝ≥0} {e : E}
    (ht : 0 < t) (h : Tendsto x (𝓝[<] t) (𝓝 e)) : x.jumpSize t = dist e (x t) := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  rw [jumpSize_eq_dist, dist_congr_right h.inseparable_leftLim.dist_eq_zero]

/-- The jump size of a càdlàg path is nonnegative. -/
@[simp] theorem jumpSize_nonneg [PseudoMetricSpace E] (x : Cadlag E) (t : ℝ≥0) :
    0 ≤ x.jumpSize t := by
  rw [jumpSize_eq_dist]
  exact dist_nonneg

/-- A càdlàg path on the half-line has zero jump size at its initial time. -/
@[simp] theorem jumpSize_zero [PseudoMetricSpace E] (x : Cadlag E) : x.jumpSize 0 = 0 := by
  rw [jumpSize_eq_dist, leftLim_eq_of_isBot isBot_zero, dist_self]

/-- A càdlàg path continuous from the left at `t` has zero jump size there. -/
theorem jumpSize_eq_zero_of_continuousWithinAt [PseudoMetricSpace E] {x : Cadlag E} {t : ℝ≥0}
    (hx : ContinuousWithinAt x (Set.Iic t) t) : x.jumpSize t = 0 := by
  rw [jumpSize_eq_dist]
  rcases eq_or_neBot (𝓝[<] t) with ht | ht
  · rw [leftLim_eq_of_eq_bot _ ht, dist_self]
  · have hleft : Tendsto x (𝓝[<] t) (𝓝 (x t)) :=
      hx.tendsto.mono_left (nhdsWithin_mono _ Set.Iio_subset_Iic_self)
    exact Metric.inseparable_iff.mp
      (tendsto_nhds_unique_inseparable (x.isCadlag.tendsto_nhdsLT_leftLim t) hleft)

/-- A càdlàg path has zero jump size at `t` if and only if it is continuous there. -/
@[simp low] theorem jumpSize_eq_zero_iff [PseudoMetricSpace E] (x : Cadlag E) (t : ℝ≥0) :
    x.jumpSize t = 0 ↔ ContinuousAt x t := by
  rw [jumpSize_eq_dist, ← Metric.inseparable_iff, x.isCadlag.inseparable_leftLim_iff]

/-- A càdlàg path has positive jump size at `t` if and only if it is discontinuous there. -/
@[simp low] theorem jumpSize_pos_iff [PseudoMetricSpace E] (x : Cadlag E) (t : ℝ≥0) :
    0 < x.jumpSize t ↔ ¬ContinuousAt x t := by
  rw [(x.jumpSize_nonneg t).lt_iff_ne', ne_eq, jumpSize_eq_zero_iff]

/-- The `jumpSize` of a constant càdlàg path is zero at every time. -/
@[simp] theorem jumpSize_const [PseudoMetricSpace E] (e : E) (t : ℝ≥0) : (const e).jumpSize t = 0 :=
  jumpSize_eq_zero_of_continuousWithinAt continuousWithinAt_const

/-- A uniform path-distance bound also bounds the distance between corresponding left limits. -/
theorem dist_leftLim_le [PseudoMetricSpace E] {x y : Cadlag E} {T : ℝ≥0} {C : ℝ}
    (h : ∀ s ≤ T, dist (x s) (y s) ≤ C) {t : ℝ≥0} (ht : t ≤ T) :
    dist (Function.leftLim x t) (Function.leftLim y t) ≤ C :=
  x.isCadlag.dist_leftLim_le y.isCadlag h ht

/-- Before any time `T`, a càdlàg path has only finitely many jumps larger than `ε > 0`, and its
values on `[0, T]` have compact closure. -/
theorem finite_setOf_jumpSize_gt [PseudoMetricSpace E] (x : Cadlag E) (T : ℝ≥0) {ε : ℝ}
    (hε : 0 < ε) :
    {t | t ≤ T ∧ ε < x.jumpSize t}.Finite ∧ IsCompact (closure (x '' Set.Iic T)) := by
  simp only [jumpSize_eq_dist]
  exact ⟨x.isCadlag.finite_setOf_dist_leftLim_gt hε T,
    x.isCadlag.isCompact_closure_image (Set.Icc_bot (a := T) ▸ isCompact_Icc)⟩

/-- A càdlàg path with a limit at infinity has only finitely many jumps of size at least `ε > 0`. -/
theorem finite_setOf_jumpSize_ge [PseudoMetricSpace E] (x : Cadlag E) {l : E}
    (hx : Tendsto (fun t ↦ x t) atTop (𝓝 l)) {ε : ℝ} (hε : 0 < ε) :
    {t | ε ≤ x.jumpSize t}.Finite := by
  simp only [jumpSize_eq_dist]
  exact x.isCadlag.finite_setOf_dist_leftLim_ge hx hε

/-- Jump sizes tend to zero along strict right neighborhoods of any fixed time. -/
theorem tendsto_jumpSize_nhdsGT [PseudoMetricSpace E] (x : Cadlag E) (t : ℝ≥0) :
    Tendsto x.jumpSize (𝓝[>] t) (𝓝 0) := by
  have hleft := x.isCadlag.tendsto_nhdsGT_leftLim t
  have hright : Tendsto x (𝓝[>] t) (𝓝 (x t)) :=
    (x.isCadlag.isRightContinuous t).tendsto
  rw [funext x.jumpSize_eq_dist]
  simpa only [dist_self] using hleft.dist hright

/-- A càdlàg path has at most countably many jump times. -/
theorem countable_setOf_jumpSize_pos [PseudoMetricSpace E] (x : Cadlag E) :
    {t | 0 < x.jumpSize t}.Countable := by
  simp only [jumpSize_eq_dist]
  exact x.isCadlag.countable_setOf_dist_leftLim_pos

/-- A càdlàg path valued in a pseudo-metrizable space is continuous outside a countable set. -/
theorem countable_setOf_not_continuousAt [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] (x : Cadlag E) :
    {t | ¬ContinuousAt x t}.Countable := by
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric E
  simpa only [jumpSize_pos_iff] using x.countable_setOf_jumpSize_pos

/-- The continuity times of a càdlàg path valued in a pseudo-metrizable space are dense in the
half-line. -/
theorem dense_setOf_continuousAt [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    (x : Cadlag E) : Dense {t | ContinuousAt x t} := by
  have hD : Dense ((((↑) : ℝ≥0 → ℝ) '' {t | ¬ContinuousAt x t})ᶜ) :=
    (x.countable_setOf_not_continuousAt.image _).dense_compl ℝ
  refine dense_iff_inter_open.2 fun U hU ⟨a, ha⟩ ↦ ?_
  obtain ⟨b, hab, hbU⟩ := exists_Ico_subset_of_mem_nhds (hU.mem_nhds ha) ⟨a + 1, lt_add_one a⟩
  obtain ⟨r, hr, hrab⟩ := hD.exists_between (NNReal.coe_lt_coe.2 hab)
  have hr0 : 0 ≤ r := a.coe_nonneg.trans hrab.1.le
  refine ⟨r.toNNReal, hbU ⟨?_, ?_⟩, ?_⟩
  · exact (Real.le_toNNReal_iff_coe_le hr0).2 hrab.1.le
  · exact (Real.toNNReal_lt_iff_lt_coe hr0).2 hrab.2
  · by_contra hnot
    exact hr ⟨r.toNNReal, hnot, Real.coe_toNNReal r hr0⟩

end Cadlag
end TauCeti
