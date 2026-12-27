/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.UnitInterval
import TauCeti.Topology.Bases
import TauCeti.Topology.MetricSpace.Bounded
import TauCeti.Topology.Order.Cadlag
import TauCeti.Topology.Order.Cadlag.Jumps
import TauCeti.Topology.Order.LeftRightLim

/-!
# Càdlàg paths on the unit interval

`TauCeti.CadlagUnit E` is the space `D([0,1]; E)` of right-continuous paths with left limits on
the unit interval. It carries Billingsley's J1 metric
`d(f, g) = inf_r max (sup_t |r t - t|) (sup_t ρ(f t, g (r t)))`,
where the time change `r` ranges over the increasing homeomorphisms of `[0,1]`, that is, its order
automorphisms (`TauCeti.CadlagUnit.j1Dist`, `TauCeti.CadlagUnit.dist_eq_j1Dist`). They fix `0` and
`1`, so the two endpoint values of a path are continuous functions of the path
(`TauCeti.CadlagUnit.continuous_eval_zero`, `TauCeti.CadlagUnit.continuous_eval_one`), and so is
its left limit at `1` (`TauCeti.CadlagUnit.continuous_leftLim_one`), in contrast with the half-line
`D([0,∞); E)`, where evaluation at `1` is discontinuous at a path jumping at `1`.

The same formula with extended distances makes sense for an extended pseudometric state space, and
is where the triangle inequality is proved. For separated `E`, the metric `d` is complete only when
`E` has at most one point (`TauCeti.CadlagUnit.completeSpace_iff_subsingleton`, in
`TauCeti.Probability.Process.SkorokhodSpace.Unit.Complete`): for `a ≠ b`, the paths equal to `a`
before time `u` and to `b` from `u` on are Cauchy as `u ↓ 0` and do not converge. The topology is
nevertheless Polish when that of `E` is (`TauCeti.CadlagUnit.polishSpace_iff`, in
`TauCeti.Probability.Process.SkorokhodSpace.Unit.Polish`).

J1 convergence is expressed by time changes: `x i → y` exactly when some time changes `r i` tend
uniformly to the identity and `x i ∘ r i → y` uniformly
(`TauCeti.CadlagUnit.tendsto_iff_exists_orderIso`).

## Main declarations

* `TauCeti.CadlagUnit`: the bundled càdlàg paths on the unit interval.
* `TauCeti.CadlagUnit.const`, `TauCeti.CadlagUnit.ofFun`: constant paths, and the path of a
  function, with a junk value when the function is not càdlàg.
* `TauCeti.CadlagUnit.jumpSize`: the distance from the left limit to the value at a time.
* `TauCeti.CadlagUnit.j1Dist`: Billingsley's distance.
* `TauCeti.CadlagUnit.instMetricSpace`: the metric space structure with distance `j1Dist`.
* `TauCeti.CadlagUnit.dist_le_of_orderIso`, `TauCeti.CadlagUnit.exists_orderIso_of_dist_lt`: bounds
  on the distance from time changes, and time changes from bounds on the distance.
* `TauCeti.CadlagUnit.isClosedEmbedding_const`: the constant paths form a closed copy of a separated
  state space.
* `TauCeti.CadlagUnit.addConst`, `TauCeti.CadlagUnit.continuous_addConst`: adding a constant to a
  path, and its joint continuity.
* `TauCeti.CadlagUnit.tendsto_iff_exists_orderIso`: J1 convergence through time changes.

## References

* The bundled paths and `ofFun` follow the half-line versions `TauCeti.Cadlag` and
  `TauCeti.Cadlag.ofFun` of `TauCeti.Probability.Process.SkorokhodSpace.Basic`.
* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999, §12,
  pp. 121–125.
* I. Kortchemski, *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean,
  commit `3fe0ebb65a83f140bcdc288df6a00d659476cba3`, `BGW/Skorokhod/Basic.lean`: an earlier
  formalization on `[0,T]`, with the paths `BGW.Skorokhod.D`, the distance `BGW.Skorokhod.j1Dist`,
  its metric space structure and `BGW.Skorokhod.tendsto_iff_exists_timeChange` (statement
  reference only).
-/

public section

open Filter Set Topology
open scoped ENNReal unitInterval

namespace TauCeti

/-- A path on the unit interval with values in `E` that is right-continuous and has left
limits. -/
structure CadlagUnit (E : Type*) [TopologicalSpace E] where
  /-- The underlying function on the unit interval. -/
  toFun : I → E
  /-- The underlying function is right-continuous and has left limits. -/
  isCadlag' : IsCadlag toFun

namespace CadlagUnit

variable {E : Type*}

section Basic

variable [TopologicalSpace E]

/-- View a càdlàg path as a function on the unit interval. -/
instance : FunLike (CadlagUnit E) I E where
  coe := CadlagUnit.toFun
  coe_injective x y h := by
    cases x
    cases y
    congr

/-- A path built with `CadlagUnit.mk` coerces to the function supplied to the constructor. -/
@[simp] theorem coe_mk (f : I → E) (hf : IsCadlag f) : ⇑(CadlagUnit.mk f hf) = f := rfl

/-- The `toFun` projection agrees with the function coercion. -/
@[simp] theorem toFun_eq_coe (x : CadlagUnit E) : x.toFun = ⇑x := rfl

/-- The function underlying a bundled càdlàg path satisfies `IsCadlag`. -/
protected theorem isCadlag (x : CadlagUnit E) : IsCadlag ⇑x := x.isCadlag'

/-- Two càdlàg paths are equal when they agree at every time. -/
@[ext] theorem ext {x y : CadlagUnit E} (h : ∀ t, x t = y t) : x = y := DFunLike.ext x y h

/-- The constant path with value `e`. -/
def const (e : E) : CadlagUnit E := ⟨fun _ ↦ e, IsCadlag.const⟩

/-- The constant path at `e` takes the value `e` at each time. -/
@[simp] theorem const_apply (e : E) (t : I) : const e t = e := (rfl)

/-- A constant path determines its value. -/
theorem const_injective : Function.Injective (const : E → CadlagUnit E) :=
  Function.LeftInverse.injective (g := fun f ↦ f 0) fun e ↦ const_apply e 0

open Classical in
/-- Make a function on the unit interval into a càdlàg path: the function itself when it is
càdlàg, and the constant path at its value at `0` otherwise (a junk value). -/
noncomputable def ofFun (f : I → E) : CadlagUnit E :=
  if h : IsCadlag f then ⟨f, h⟩ else const (f 0)

variable {f : I → E}

/-- `ofFun` returns a càdlàg function unchanged. -/
theorem coe_ofFun (hf : IsCadlag f) : ⇑(ofFun f) = f := by simp [ofFun, hf]

/-- `ofFun` sends a function that is not càdlàg to the constant path at its value at `0`. -/
theorem ofFun_of_not_isCadlag (hf : ¬IsCadlag f) : ofFun f = const (f 0) := by simp [ofFun, hf]

/-- Turning a path into a function and back gives the same path. -/
@[simp] theorem ofFun_coe (x : CadlagUnit E) : ofFun ⇑x = x := by
  ext t
  rw [coe_ofFun x.isCadlag]

/-- `ofFun f` starts at `f 0`, whether or not `f` is càdlàg. -/
@[simp] theorem ofFun_apply_zero (f : I → E) : ofFun f 0 = f 0 := by
  by_cases hf : IsCadlag f
  · rw [coe_ofFun hf]
  · rw [ofFun_of_not_isCadlag hf, const_apply]

/-- The path `t ↦ f t + a`. -/
def addConst [Add E] [ContinuousAdd E] (f : CadlagUnit E) (a : E) : CadlagUnit E :=
  ⟨fun t ↦ f t + a, f.isCadlag.fun_add .const⟩

/-- Adding a constant to a path adds it to its values. -/
@[simp] theorem addConst_apply [Add E] [ContinuousAdd E] (f : CadlagUnit E) (a : E) (t : I) :
    f.addConst a t = f t + a := (rfl)

/-- The function of the path `f.addConst a`. -/
theorem coe_addConst [Add E] [ContinuousAdd E] (f : CadlagUnit E) (a : E) :
    ⇑(f.addConst a) = fun t ↦ f t + a := funext (f.addConst_apply a)

end Basic

section PseudoEMetric

variable [PseudoEMetricSpace E]

/-- The discrepancy of `f` and `g` for the time change `r`: the larger of the displacement of `r`
and of the uniform distance between `f` and `g ∘ r`. -/
private noncomputable def discrepancy (f g : CadlagUnit E) (r : I ≃o I) : ℝ≥0∞ :=
  max (⨆ t, edist (r t) t) (⨆ t, edist (f t) (g (r t)))

private theorem discrepancy_le_iff {f g : CadlagUnit E} {r : I ≃o I} {c : ℝ≥0∞} :
    discrepancy f g r ≤ c ↔ (∀ t, edist (r t) t ≤ c) ∧ ∀ t, edist (f t) (g (r t)) ≤ c := by
  simp [discrepancy, iSup_le_iff]

private theorem discrepancy_symm_le (f g : CadlagUnit E) (r : I ≃o I) :
    discrepancy g f r.symm ≤ discrepancy f g r := by
  obtain ⟨hr, hfg⟩ := discrepancy_le_iff.1 (le_refl (discrepancy f g r))
  refine discrepancy_le_iff.2 ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · simpa [edist_comm] using hr (r.symm t)
  · simpa [edist_comm] using hfg (r.symm t)

private theorem discrepancy_trans_le (f g h : CadlagUnit E) (r s : I ≃o I) :
    discrepancy f h (r.trans s) ≤ discrepancy f g r + discrepancy g h s := by
  obtain ⟨hr, hfg⟩ := discrepancy_le_iff.1 (le_refl (discrepancy f g r))
  obtain ⟨hs, hgh⟩ := discrepancy_le_iff.1 (le_refl (discrepancy g h s))
  refine discrepancy_le_iff.2 ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [add_comm]
    exact (edist_triangle _ (r t) _).trans (add_le_add (hs (r t)) (hr t))
  · exact (edist_triangle _ (g (r t)) _).trans (add_le_add (hfg t) (hgh (r t)))

-- The instance is `@[no_expose]` so that its body can name the private `discrepancy`; the public
-- formula is `edist_def`.
/-- The J1 extended pseudometric on càdlàg paths of the unit interval: the infimum over the time
changes `r` of `max (sup_t edist (r t) t) (sup_t edist (f t) (g (r t)))`. -/
@[no_expose]
noncomputable instance instPseudoEMetricSpace : PseudoEMetricSpace (CadlagUnit E) where
  edist f g := ⨅ r : I ≃o I, discrepancy f g r
  edist_self f := le_antisymm
    (iInf_le_of_le (OrderIso.refl I) (discrepancy_le_iff.2 ⟨by simp, by simp⟩)) zero_le
  edist_comm f g := le_antisymm
    (le_iInf fun r ↦ (iInf_le _ r.symm).trans (discrepancy_symm_le g f r))
    (le_iInf fun r ↦ (iInf_le _ r.symm).trans (discrepancy_symm_le f g r))
  edist_triangle f g h := ENNReal.le_iInf_add_iInf fun r s ↦
    (iInf_le _ (r.trans s)).trans (discrepancy_trans_le f g h r s)

private theorem edist_eq_iInf_discrepancy (f g : CadlagUnit E) :
    edist f g = ⨅ r : I ≃o I, discrepancy f g r := rfl

/-- The formula for the J1 extended distance. -/
theorem edist_def (f g : CadlagUnit E) :
    edist f g = ⨅ r : I ≃o I, max (⨆ t, edist (r t) t) (⨆ t, edist (f t) (g (r t))) := by
  simp only [edist_eq_iInf_discrepancy, discrepancy]

/-- Any time change bounds the J1 extended distance. -/
theorem edist_le_of_orderIso {f g : CadlagUnit E} {c : ℝ≥0∞} (r : I ≃o I)
    (hr : ∀ t, edist (r t) t ≤ c) (h : ∀ t, edist (f t) (g (r t)) ≤ c) : edist f g ≤ c := by
  rw [edist_eq_iInf_discrepancy]
  exact (iInf_le _ r).trans (discrepancy_le_iff.2 ⟨hr, h⟩)

/-- The J1 extended distance is at most the uniform one. -/
theorem edist_le_of_forall_edist_le {f g : CadlagUnit E} {c : ℝ≥0∞}
    (h : ∀ t, edist (f t) (g t) ≤ c) : edist f g ≤ c :=
  edist_le_of_orderIso (OrderIso.refl I) (by simp) h

/-- A strict bound on the J1 extended distance is realized by a time change. -/
theorem exists_orderIso_of_edist_lt {f g : CadlagUnit E} {c : ℝ≥0∞} (h : edist f g < c) :
    ∃ r : I ≃o I, (∀ t, edist (r t) t < c) ∧ ∀ t, edist (f t) (g (r t)) < c := by
  rw [edist_eq_iInf_discrepancy] at h
  obtain ⟨r, hr⟩ := iInf_lt_iff.1 h
  obtain ⟨h₁, h₂⟩ := discrepancy_le_iff.1 (le_refl (discrepancy f g r))
  exact ⟨r, fun t ↦ (h₁ t).trans_lt hr, fun t ↦ (h₂ t).trans_lt hr⟩

/-- Time changes fix the initial time, so initial values are at most the J1 distance apart. -/
theorem edist_apply_zero_le (f g : CadlagUnit E) : edist (f 0) (g 0) ≤ edist f g := by
  refine le_of_forall_gt fun c hc ↦ ?_
  obtain ⟨r, -, h⟩ := exists_orderIso_of_edist_lt hc
  have h0 : r 0 = 0 := r.map_bot
  simpa only [h0] using h 0

/-- Time changes fix the final time, so final values are at most the J1 distance apart. -/
theorem edist_apply_one_le (f g : CadlagUnit E) : edist (f 1) (g 1) ≤ edist f g := by
  refine le_of_forall_gt fun c hc ↦ ?_
  obtain ⟨r, -, h⟩ := exists_orderIso_of_edist_lt hc
  have h1 : r 1 = 1 := r.map_top
  simpa only [h1] using h 1

/-- Time changes fix the final time, so left limits there are at most the J1 distance apart. -/
theorem edist_leftLim_one_le (f g : CadlagUnit E) :
    edist (Function.leftLim f 1) (Function.leftLim g 1) ≤ edist f g := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  obtain ⟨r, -, h⟩ := exists_orderIso_of_edist_lt hc
  have h1 : r 1 = 1 := r.map_top
  have hg : Function.leftLim (g ∘ r) 1 = Function.leftLim g 1 := by rw [r.leftLim_comp, h1]
  rw [← hg]
  exact f.isCadlag.edist_leftLim_le (g.isCadlag.comp_strictMono r.strictMono r.continuous)
    (fun s _ ↦ (h s).le) le_rfl

/-- The initial value is a J1-continuous function of the path. -/
theorem continuous_eval_zero : Continuous fun f : CadlagUnit E ↦ f 0 :=
  (LipschitzWith.of_edist_le edist_apply_zero_le).continuous

/-- The final value is a J1-continuous function of the path, even at paths that jump at `1`. -/
theorem continuous_eval_one : Continuous fun f : CadlagUnit E ↦ f 1 :=
  (LipschitzWith.of_edist_le edist_apply_one_le).continuous

/-- The left limit at the final time is a J1-continuous function of the path, even at paths that
jump at `1`. -/
theorem continuous_leftLim_one : Continuous fun f : CadlagUnit E ↦ Function.leftLim f 1 :=
  (LipschitzWith.of_edist_le edist_leftLim_one_le).continuous

/-- The J1 extended distance between constant paths is that of their values. -/
@[simp] theorem edist_const_const (a b : E) : edist (const a) (const b) = edist a b :=
  le_antisymm (edist_le_of_forall_edist_le fun _ ↦ by simp)
    (by simpa using edist_apply_zero_le (const a) (const b))

/-- Constant paths embed the state space isometrically. -/
theorem isometry_const : Isometry (const : E → CadlagUnit E) := edist_const_const

/-- Paths at J1 distance zero have inseparable values at each time. -/
theorem edist_apply_eq_zero {f g : CadlagUnit E} (h : edist f g = 0) (t : I) :
    edist (f t) (g t) = 0 := by
  rcases eq_or_ne t 1 with rfl | ht
  · exact le_antisymm ((edist_apply_one_le f g).trans_eq h) zero_le
  have ht : t < 1 := lt_of_le_of_ne le_top ht
  refine le_antisymm (le_of_forall_gt fun ε hε ↦ ?_) zero_le
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by simp)
  -- Right of `t`, both paths stay close to their values at `t` up to some time `b`.
  have hev : ∀ᶠ s in 𝓝[>] t, edist (f s) (f t) < ε / 3 ∧ edist (g s) (g t) < ε / 3 :=
    ((f.isCadlag.isRightContinuous t).tendsto.eventually (Metric.eball_mem_nhds _ hε3)).and
      ((g.isCadlag.isRightContinuous t).tendsto.eventually (Metric.eball_mem_nhds _ hε3))
  obtain ⟨b, hb, hbs⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' ht).1 hev
  obtain ⟨s, hts, hsb⟩ : ∃ s : I, t < s ∧ s < b := exists_between hb
  -- A time change of small displacement keeps an intermediate time `s` in `(t, b)`.
  obtain ⟨δ, hδ, hball⟩ := EMetric.mem_nhds_iff.1 (Ioo_mem_nhds hts hsb)
  obtain ⟨r, hr, hfg⟩ := exists_orderIso_of_edist_lt (h.trans_lt (lt_min hε3 hδ))
  have hrs : r s ∈ Ioo t b := hball ((hr s).trans_le (min_le_right _ _))
  calc edist (f t) (g t)
      ≤ edist (f t) (f s) + edist (f s) (g (r s)) + edist (g (r s)) (g t) :=
        edist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        refine ENNReal.add_lt_add (ENNReal.add_lt_add ?_ ?_) (hbs hrs).2
        · rw [edist_comm]
          exact (hbs ⟨hts, hsb⟩).1
        · exact (hfg s).trans_le (min_le_left _ _)
    _ = ε := ENNReal.add_thirds ε

variable {ι : Type*} {l : Filter ι} {x : ι → CadlagUnit E} {y : CadlagUnit E}

/-- Some time change realizes the J1 extended distance up to a factor two. -/
private theorem exists_orderIso_le_two_mul_edist (f g : CadlagUnit E) :
    ∃ r : I ≃o I, (∀ t, edist (r t) t ≤ 2 * edist f g) ∧
      ∀ t, edist (f t) (g (r t)) ≤ 2 * edist f g := by
  rcases eq_or_ne (edist f g) 0 with h0 | h0
  · exact ⟨OrderIso.refl I, by simp, fun t ↦ by simp [edist_apply_eq_zero h0 t]⟩
  rcases eq_or_ne (edist f g) ∞ with htop | htop
  · exact ⟨OrderIso.refl I, by simp [htop], by simp [htop]⟩
  have hlt : edist f g < 2 * edist f g := by
    rw [two_mul]
    exact ENNReal.lt_add_right htop h0
  obtain ⟨r, hr, h⟩ := exists_orderIso_of_edist_lt hlt
  exact ⟨r, fun t ↦ (hr t).le, fun t ↦ (h t).le⟩

/-- **J1 convergence on the unit interval.** `x i → y` exactly when some time changes `r i` tend
uniformly to the identity while `x i ∘ r i → y` uniformly. -/
theorem tendsto_iff_exists_orderIso :
    Tendsto x l (𝓝 y) ↔ ∃ r : ι → I ≃o I,
      Tendsto (fun i ↦ ⨆ t, edist (r i t) t) l (𝓝 0) ∧
      Tendsto (fun i ↦ ⨆ t, edist (x i (r i t)) (y t)) l (𝓝 0) := by
  rw [tendsto_iff_edist_tendsto_0]
  constructor
  · intro h
    choose r hr hxy using fun i ↦ exists_orderIso_le_two_mul_edist y (x i)
    have h2 : Tendsto (fun i ↦ 2 * edist y (x i)) l (𝓝 0) := by
      simpa [edist_comm] using ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofNat_ne_top)
    refine ⟨r, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun _ ↦ zero_le) fun i ↦ iSup_le (hr i), tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds h2 (fun _ ↦ zero_le) fun i ↦ iSup_le fun t ↦ ?_⟩
    rw [edist_comm]
    exact hxy i t
  · rintro ⟨r, hr, hxy⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hr.max hxy) (fun _ ↦ zero_le) fun i ↦ ?_
    rw [edist_comm]
    refine edist_le_of_orderIso (r i) (fun t ↦ ?_) fun t ↦ ?_
    · exact (le_iSup (fun t ↦ edist (r i t) t) t).trans (le_max_left _ _)
    · rw [edist_comm]
      exact (le_iSup (fun t ↦ edist (x i (r i t)) (y t)) t).trans (le_max_right _ _)

/-- The Borel σ-algebra of the J1 topology. -/
noncomputable instance instMeasurableSpace : MeasurableSpace (CadlagUnit E) := borel _

/-- The σ-algebra on the path space is the Borel one. -/
instance instBorelSpace : BorelSpace (CadlagUnit E) := ⟨rfl⟩

end PseudoEMetric

/-- Paths valued in an extended metric space are separated by the J1 extended distance. -/
noncomputable instance instEMetricSpace [EMetricSpace E] : EMetricSpace (CadlagUnit E) where
  eq_of_edist_eq_zero h := ext fun t ↦ edist_eq_zero.1 (edist_apply_eq_zero h t)

/-- For a separated state space, the constant paths form a closed copy of it in the path space. -/
theorem isClosedEmbedding_const [PseudoEMetricSpace E] [T0Space E] :
    IsClosedEmbedding (const : E → CadlagUnit E) := by
  let _ : EMetricSpace E := .ofT0PseudoEMetricSpace E
  exact Function.LeftInverse.isClosedEmbedding (f := fun f : CadlagUnit E ↦ f 0)
    (fun e ↦ const_apply e 0) continuous_eval_zero isometry_const.continuous

section PseudoMetric

variable [PseudoMetricSpace E]

/-- Billingsley's J1 distance on càdlàg paths of the unit interval,
`d(f, g) = inf_r max (sup_t |r t - t|) (sup_t ρ(f t, g (r t)))`, with `r` ranging over the order
automorphisms of `[0,1]`. -/
noncomputable def j1Dist (f g : CadlagUnit E) : ℝ :=
  ⨅ r : I ≃o I, max (⨆ t, dist (r t) t) (⨆ t, dist (f t) (g (r t)))

/-- The formula for Billingsley's J1 distance. -/
theorem j1Dist_def (f g : CadlagUnit E) :
    j1Dist f g = ⨅ r : I ≃o I, max (⨆ t, dist (r t) t) (⨆ t, dist (f t) (g (r t))) := (rfl)

/-- Càdlàg paths on the unit interval are bounded. -/
theorem isBounded_range (f : CadlagUnit E) : Bornology.IsBounded (range f) := by
  simpa only [image_univ] using isBounded_image_of_isCadlag_of_isCompact f.isCadlag isCompact_univ

/-- The jump size at `t` is the distance from the left limit to the path's value at `t`. -/
noncomputable def jumpSize (f : CadlagUnit E) (t : I) : ℝ :=
  dist (Function.leftLim f t) (f t)

/-- Express `jumpSize` as the distance between the left limit and the path value. -/
theorem jumpSize_eq_dist (f : CadlagUnit E) (t : I) :
    f.jumpSize t = dist (Function.leftLim f t) (f t) := (rfl)

/-- The jump size at `t > 0` is the distance to the value at `t` from any limit from the left. -/
theorem jumpSize_eq_dist_of_tendsto {f : CadlagUnit E} {t : I} {e : E} (ht : 0 < t)
    (h : Tendsto f (𝓝[<] t) (𝓝 e)) : f.jumpSize t = dist e (f t) := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  rw [jumpSize_eq_dist, dist_congr_right h.inseparable_leftLim.dist_eq_zero]

/-- Jump sizes are nonnegative. -/
@[simp] theorem jumpSize_nonneg (f : CadlagUnit E) (t : I) : 0 ≤ f.jumpSize t := by
  rw [jumpSize_eq_dist]
  exact dist_nonneg

/-- A path has zero jump size at `t` exactly when it is continuous there. -/
@[simp low] theorem jumpSize_eq_zero_iff (f : CadlagUnit E) (t : I) :
    f.jumpSize t = 0 ↔ ContinuousAt f t := by
  rw [jumpSize_eq_dist, ← Metric.inseparable_iff, f.isCadlag.inseparable_leftLim_iff]

/-- A path has positive jump size at `t` exactly when it is discontinuous there. -/
@[simp low] theorem jumpSize_pos_iff (f : CadlagUnit E) (t : I) :
    0 < f.jumpSize t ↔ ¬ContinuousAt f t := by
  rw [(f.jumpSize_nonneg t).lt_iff_ne', ne_eq, jumpSize_eq_zero_iff]

/-- No path jumps at its initial time. -/
@[simp] theorem jumpSize_zero (f : CadlagUnit E) : f.jumpSize 0 = 0 := by
  rw [jumpSize_eq_dist, leftLim_eq_of_isBot fun _ ↦ unitInterval.nonneg', dist_self]

/-- Constant paths do not jump. -/
@[simp] theorem jumpSize_const (e : E) (t : I) : (const e).jumpSize t = 0 := by
  rw [jumpSize_eq_zero_iff, funext (const_apply e)]
  exact continuousAt_const

private theorem edist_eq_ofReal_j1Dist (f g : CadlagUnit E) :
    edist f g = ENNReal.ofReal (j1Dist f g) := by
  have hr (r : I ≃o I) : ⨆ t, edist (r t) t ≠ ∞ :=
    Metric.isBounded_of_compactSpace.iSup_edist_ne_top Metric.isBounded_of_compactSpace
  have hfg (r : I ≃o I) : ⨆ t, edist (f t) (g (r t)) ≠ ∞ :=
    f.isBounded_range.iSup_edist_ne_top (g.isBounded_range.subset (range_comp_subset_range r g))
  have hne (r : I ≃o I) : max (⨆ t, edist (r t) t) (⨆ t, edist (f t) (g (r t))) ≠ ∞ :=
    (max_lt (hr r).lt_top (hfg r).lt_top).ne
  have hreal : (edist f g).toReal = j1Dist f g := by
    rw [edist_def, ENNReal.toReal_iInf hne, j1Dist]
    refine iInf_congr fun r ↦ ?_
    rw [ENNReal.toReal_max (hr r) (hfg r),
      ENNReal.toReal_iSup fun t ↦ edist_ne_top _ _, ENNReal.toReal_iSup fun t ↦ edist_ne_top _ _]
    simp only [edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  rw [← hreal, ENNReal.ofReal_toReal]
  rw [edist_def]
  exact ne_top_of_le_ne_top (hne (OrderIso.refl I)) (iInf_le _ (OrderIso.refl I))

private theorem j1Dist_nonneg (f g : CadlagUnit E) : 0 ≤ j1Dist f g :=
  Real.iInf_nonneg fun _ ↦ le_max_of_le_left (Real.iSup_nonneg fun _ ↦ dist_nonneg)

/-- Càdlàg paths of the unit interval as a pseudometric space with Billingsley's distance. -/
noncomputable instance instPseudoMetricSpace : PseudoMetricSpace (CadlagUnit E) :=
  PseudoEMetricSpace.toPseudoMetricSpaceOfDist j1Dist (by exact j1Dist_nonneg)
    (by exact edist_eq_ofReal_j1Dist)

/-- The distance between paths is Billingsley's J1 distance. -/
theorem dist_eq_j1Dist (f g : CadlagUnit E) : dist f g = j1Dist f g := (rfl)

/-- Any time change bounds the J1 distance. -/
theorem dist_le_of_orderIso {f g : CadlagUnit E} {c : ℝ} (r : I ≃o I)
    (hr : ∀ t, dist (r t) t ≤ c) (h : ∀ t, dist (f t) (g (r t)) ≤ c) : dist f g ≤ c := by
  have hc : 0 ≤ c := dist_nonneg.trans (hr 0)
  rw [← edist_le_ofReal hc]
  exact edist_le_of_orderIso r (fun t ↦ (edist_le_ofReal hc).2 (hr t))
    fun t ↦ (edist_le_ofReal hc).2 (h t)

/-- The J1 distance is at most the uniform one. -/
theorem dist_le_of_forall_dist_le {f g : CadlagUnit E} {c : ℝ}
    (h : ∀ t, dist (f t) (g t) ≤ c) : dist f g ≤ c :=
  dist_le_of_orderIso (OrderIso.refl I) (by simpa using dist_nonneg.trans (h 0)) h

/-- A strict bound on the J1 distance is realized by a time change. -/
theorem exists_orderIso_of_dist_lt {f g : CadlagUnit E} {c : ℝ} (h : dist f g < c) :
    ∃ r : I ≃o I, (∀ t, dist (r t) t < c) ∧ ∀ t, dist (f t) (g (r t)) < c := by
  simpa only [edist_lt_ofReal] using exists_orderIso_of_edist_lt (edist_lt_ofReal.2 h)

/-- Time changes fix the initial time, so initial values are at most the J1 distance apart. -/
theorem dist_apply_zero_le (f g : CadlagUnit E) : dist (f 0) (g 0) ≤ dist f g := by
  rw [← edist_le_ofReal dist_nonneg, ← edist_dist]
  exact edist_apply_zero_le f g

/-- Time changes fix the final time, so final values are at most the J1 distance apart. -/
theorem dist_apply_one_le (f g : CadlagUnit E) : dist (f 1) (g 1) ≤ dist f g := by
  rw [← edist_le_ofReal dist_nonneg, ← edist_dist]
  exact edist_apply_one_le f g

/-- Time changes fix the final time, so left limits there are at most the J1 distance apart. -/
theorem dist_leftLim_one_le (f g : CadlagUnit E) :
    dist (Function.leftLim f 1) (Function.leftLim g 1) ≤ dist f g := by
  rw [← edist_le_ofReal dist_nonneg, ← edist_dist]
  exact edist_leftLim_one_le f g

/-- The infimum of a real path is at most each of its values. -/
theorem iInf_le_apply (f : CadlagUnit ℝ) (t : I) : ⨅ s, f s ≤ f t :=
  ciInf_le f.isBounded_range.bddBelow t

/-- The J1 distance between constant paths is the distance of their values. -/
@[simp] theorem dist_const_const (a b : E) : dist (const a) (const b) = dist a b :=
  isometry_const.dist_eq a b

/-- Adding constants to two paths increases their J1 distance by at most the distance of the
constants. -/
theorem dist_addConst_addConst_le {E : Type*} [SeminormedAddCommGroup E] (f g : CadlagUnit E)
    (a b : E) : dist (f.addConst a) (g.addConst b) ≤ dist f g + dist a b := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  obtain ⟨r, hr, hfg⟩ := exists_orderIso_of_dist_lt (lt_sub_iff_add_lt.2 hc)
  refine dist_le_of_orderIso r (fun t ↦ (hr t).le.trans (sub_le_self c dist_nonneg)) fun t ↦ ?_
  rw [addConst_apply, addConst_apply]
  exact (dist_add_add_le _ _ _ _).trans (le_sub_iff_add_le.1 (hfg t).le)

/-- Adding a constant to a path is jointly J1 continuous in the path and the constant. -/
theorem continuous_addConst {E : Type*} [SeminormedAddCommGroup E] :
    Continuous fun p : CadlagUnit E × E ↦ p.1.addConst p.2 := by
  refine continuous_iff_continuousAt.2 fun p ↦ tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun q ↦ dist_addConst_addConst_le _ _ _ _) ?_
  simpa using (tendsto_iff_dist_tendsto_zero.1 continuousAt_fst).add
    (tendsto_iff_dist_tendsto_zero.1 (continuousAt_snd (p := p)))

/-- The J1 topology is generated by the balls of Billingsley's distance. -/
theorem toTopologicalSpace_eq_generateFrom :
    (UniformSpace.toTopologicalSpace : TopologicalSpace (CadlagUnit E)) =
      TopologicalSpace.generateFrom
        {U | ∃ f : CadlagUnit E, ∃ ε : ℝ, 0 < ε ∧ U = {g | j1Dist f g < ε}} := by
  have hball (f : CadlagUnit E) (ε : ℝ) : {g | j1Dist f g < ε} = Metric.ball f ε := by
    ext g
    rw [Metric.mem_ball', dist_eq_j1Dist, mem_ofPred]
  simp only [hball]
  exact (isTopologicalBasis_of_hasBasis_nhds (fun _ ↦ Metric.nhds_basis_ball)
    fun _ _ _ ↦ Metric.isOpen_ball).eq_generateFrom

end PseudoMetric

/-- **`D([0,1]; E)` as a metric space**, with Billingsley's distance. -/
noncomputable instance instMetricSpace [MetricSpace E] : MetricSpace (CadlagUnit E) where
  eq_of_dist_eq_zero h := eq_of_edist_eq_zero (by rw [edist_dist, h, ENNReal.ofReal_zero])

end CadlagUnit

end TauCeti
