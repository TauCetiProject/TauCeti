/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import TauCeti.Dynamics.Flow.ClosedOrbit
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.UniformSpace.CompactConvergence
import TauCeti.Topology.CompactOpen

/-!
# Translation flows on spaces of maps, and periods of cylinders with a constant end

For a real topological vector space `G` which is locally compact and a vector `v : G`, translating
the domain along `v` is a flow on the space `C(G, X)` of continuous maps with the compact-open
topology: at time `t` a map `u` is sent to `z ↦ u (z + t • v)` (`TauCeti.translationFlow`). Its
periods at `u` are the times `t` for which `t • v` is a period of `u`
(`TauCeti.mem_periods_translationFlow`).

On the cylinder `ℝ × ℝ`, with coordinates `(s, t)` and maps `1`-periodic in `t`, the flows along
`(1, 0)` and `(0, 1)` are the commuting translation `u ↦ u(· + a, ·)` and time rotation
`u ↦ u(·, · + θ)` acting on Floer cylinders. This file computes their joint stabilizer for a map
`u` into a Hausdorff space with a *constant end*, a point `x` with `u (s, t) → x` as `s → -∞`
uniformly in `t`, that is, along the filter `atBot ×ˢ ⊤`.

* A period `c` of `u` with nonzero `s`-component forces `u` to be constant: iterating `c` towards
  the constant end, the value of `u` at each point is the limit `x`
  (`Function.Periodic.eq_of_tendsto_atBot`). So if `u` is not invariant under all time rotations,
  each of its periods has zero `s`-component (`Function.Periodic.fst_eq_zero_of_tendsto_atBot`).
* If `X` is a T₁ space and `u` is continuous, `1`-periodic in `t` and not invariant under all time
  rotations, its time periods are the multiples of `1 / n` for some `n ≥ 1`
  (`Function.Periodic.exists_periods_translationFlow_eq_zmultiples_inv`): modulo `1`, the stabilizer
  of `u` for the rotation action of the circle `ℝ / ℤ` is the finite cyclic group of order `n`.
* Hence, with a constant end, the periods of such a map are exactly `{0} × (1 / n) ℤ`
  (`Function.Periodic.exists_periodic_iff_of_tendsto_atBot`): translations act freely, and the
  stabilizer of the action of `ℝ × ℝ / ℤ` is finite.

Translation along `s` alone sends `u` to `z ↦ u (z + (τ, 0))`
(`ContinuousMap.coe_translationFlow_one_zero`), and it acts on the maps that are periodic in `s`.
Its rest points are the maps that do not depend on `s`
(`ContinuousMap.forall_translationFlow_apply_eq_iff`). If the translates of `u` converge to `v` as
the time runs along a filter `l`, then the loops of `u` converge to the loop of `v` along `l`
(`ContinuousMap.tendsto_of_tendsto_translationFlow`). For `G` as above and any vector of `G`,
converging translates of maps `G → X` converge pointwise, and locally uniformly after a continuous
map into a uniform space (`ContinuousMap.tendsto_apply_add_of_tendsto_translationFlow`,
`ContinuousMap.tendstoLocallyUniformly_comp_of_tendsto_translationFlow`). Let `X` be a T₁
space, so that a periodic map that depends on `s` has a least positive period. A map `u` of period
`T > 0` in `s` that depends on `s` is a periodic trajectory of this flow
(`ContinuousMap.translationTrajectory`), so its closed orbit has a multiplicity `m`
(`Flow.ClosedOrbit.multiplicity`). The periods of `u` in `s` are the integer multiples of `T / m`
(`ContinuousMap.periods_translationFlow_eq_zmultiples`), and the translations of the circle `ℝ ⧸ Tℤ`
that fix `u` form the reparametrization subgroup of its trajectory
(`ContinuousMap.coe_mem_reparamSubgroup_translationTrajectory_iff`), cyclic of order `m`
(`Flow.ClosedOrbit.natCard_reparamSubgroup`). So `u`, read with the period `T`, is the `m`-fold
cover of `u` read with its least period `T / m`. In terms of the flow, the periods along `(1, 0)` at
`u` are the periods of `u` in `s` (`TauCeti.mem_periods_translationFlow_fst_iff`), so the minimal
period of the flow at `u` is a period of `u` in `s`
(`TauCeti.apply_add_minimalPeriod_translationFlow_fst`). This is how the closed formal flows of
Floer–Novikov theory, seamed Floer cylinders periodic in `s`, split into simple flows and their
multiple covers.

These are the topological facts about stabilizers used in the dimension count for autonomous Floer
cylinders: on the cylinders with a constant end that are not time-invariant, the translation and
rotation action has finite stabilizers. Only continuity is used; no equation is involved.

## Main definitions

* `TauCeti.translationFlow v`: the flow on `C(G, X)` translating the domain along `v`.

## Main results

The target `X` is a Hausdorff space in the results on the periods of maps with limits or constant
ends, and a T₁ space in the other results that describe all periods or use the multiplicity `m`. The
remaining results, among them those on converging translates, hold for any topological space `X`.

* `TauCeti.translationFlow_comm`: translation flows along two vectors commute.
* `TauCeti.mem_periods_translationFlow`: the periods of the translation flow at `u` are the
  times `t` with `Function.Periodic u (t • v)`.
* `Function.Periodic.eq_or_eq_of_tendsto`: a map on `ℝ` with a nonzero period takes only its
  limits at `-∞` and `+∞` as values.
* `Function.Periodic.eq_of_tendsto_atBot`: a map on `ℝ × Y` with a constant end at `-∞` and a
  period with nonzero first component is constant.
* `Function.Periodic.exists_periods_translationFlow_eq_zmultiples_inv`: the time-rotation periods
  of a cylinder which is not time-invariant are `(1 / n) ℤ`.
* `Function.Periodic.exists_periodic_iff_of_tendsto_atBot`: the periods of a cylinder with a
  constant end which is not time-invariant are `{0} × (1 / n) ℤ`.
* `TauCeti.mem_periods_translationFlow_fst_iff`: the periods along `(1, 0)` are the periods in the
  first coordinate.
* `ContinuousMap.forall_translationFlow_apply_eq_iff`: the rest points of the translation in `s`
  are the maps that do not depend on `s`.
* `ContinuousMap.tendsto_of_tendsto_translationFlow`: the loops of a map converge to the loop of a
  limit of its translates.
* `ContinuousMap.tendsto_translationFlow_iff`: the translates of a map converge to a rest point
  exactly when its loops converge locally uniformly to the loop of the rest point.
* `ContinuousMap.tendsto_apply_add_of_tendsto_translationFlow` and
  `ContinuousMap.tendstoLocallyUniformly_comp_of_tendsto_translationFlow`: converging translates
  converge pointwise, and locally uniformly after a continuous map.
* `ContinuousMap.translationTrajectory`: a map periodic in `s` that depends on `s`, as a periodic
  trajectory of the translation in `s`.
* `ContinuousMap.periods_translationFlow_eq_zmultiples`: its periods in `s` are the multiples of
  `T / m`, for the multiplicity `m` of its closed orbit.
* `ContinuousMap.apply_add_div_multiplicity`: `T / m` is a period of it in `s`.
* `ContinuousMap.coe_mem_reparamSubgroup_translationTrajectory_iff`: its stabilizer in the circle of
  translations is the reparametrization subgroup of its trajectory.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.
* M. Hutchings, Y.-J. Lee, *Circle-valued Morse theory, Reidemeister torsion, and Seiberg–Witten
  invariants of 3-manifolds*, Topology 38 (1999), 861–888, §2, on closed orbits of a flow, their
  multiplicities and the weights `1 / m` in the zeta function.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on the translation action on connecting trajectories.
-/

public section

open Filter Function Topology

/-! ### Periods and constant ends

In this section the target `X` is a Hausdorff space. -/

namespace Function.Periodic

variable {α X : Type*} [AddMonoid α] [TopologicalSpace X] [T2Space X] {u : α → X} {c : α}

/-- If `c` is a period of `u`, `u` tends to `x` along a filter `l`, and the iterated translates
`z + n • c` tend to `l`, then `u z = x`. -/
theorem eq_of_tendsto_of_tendsto_add_nsmul (h : Periodic u c) {l : Filter α} {x : X}
    (hu : Tendsto u l (𝓝 x)) {z : α} (hz : Tendsto (fun n : ℕ ↦ z + n • c) atTop l) :
    u z = x := by
  exact tendsto_nhds_unique (tendsto_const_nhds (x := u z))
    ((hu.comp hz).congr fun n ↦ h.nsmul n z)

/-- **A nonzero period moves every point to an end.** If `f : ℝ → X` has a period `a ≠ 0` and tends
to `xm` and `xp` at `-∞` and `+∞`, then each value `f s` is `xm` or `xp`. -/
theorem eq_or_eq_of_tendsto {f : ℝ → X} {a : ℝ} (h : Periodic f a) (ha : a ≠ 0) {xm xp : X}
    (hm : Tendsto f atBot (𝓝 xm)) (hp : Tendsto f atTop (𝓝 xp)) (s : ℝ) : f s = xm ∨ f s = xp := by
  -- Iterate the period towards the end that it points to.
  rcases ha.lt_or_gt with ha | ha
  · refine .inl (h.eq_of_tendsto_of_tendsto_add_nsmul hm ?_)
    simp only [nsmul_eq_mul]
    exact tendsto_atBot_add_const_left _ _
      (Tendsto.atTop_mul_const_of_neg ha tendsto_natCast_atTop_atTop)
  · refine .inr (h.eq_of_tendsto_of_tendsto_add_nsmul hp ?_)
    simp only [nsmul_eq_mul]
    exact tendsto_atTop_add_const_left _ _
      (Tendsto.atTop_mul_const ha tendsto_natCast_atTop_atTop)

variable {Y : Type*} [AddGroup Y] {u : ℝ × Y → X} {c : ℝ × Y} {x : X}

/-- **A period moving towards a constant end.** If `u : ℝ × Y → X` tends to `x` as the first
coordinate tends to `-∞`, uniformly in the second, then every period `c` of `u` with `c.1 ≠ 0`
forces `u` to be constant equal to `x`. -/
theorem eq_of_tendsto_atBot (h : Periodic u c) (hc : c.1 ≠ 0)
    (hu : Tendsto u (atBot ×ˢ ⊤) (𝓝 x)) (z : ℝ × Y) : u z = x := by
  -- Replace `c` by `-c` if necessary, so that its first component is negative.
  obtain ⟨d, hd, hd₀⟩ : ∃ d, Periodic u d ∧ d.1 < 0 := by
    rcases hc.lt_or_gt with hc | hc
    · exact ⟨c, h, hc⟩
    · exact ⟨-c, h.neg, by simpa using hc⟩
  refine hd.eq_of_tendsto_of_tendsto_add_nsmul hu (tendsto_prod_iff'.2 ⟨?_, tendsto_top⟩)
  simp only [Prod.fst_add, Prod.smul_fst, nsmul_eq_mul]
  exact tendsto_atBot_add_const_left _ _
    (Tendsto.atTop_mul_const_of_neg hd₀ tendsto_natCast_atTop_atTop)

/-- For a map with a constant end at `-∞` which is not invariant under every translation `(0, θ)`
of the second coordinate, every period has zero first component. -/
theorem fst_eq_zero_of_tendsto_atBot (h : Periodic u c) (hu : Tendsto u (atBot ×ˢ ⊤) (𝓝 x))
    (hθ : ∃ θ : Y, ¬Periodic u (0, θ)) : c.1 = 0 := by
  -- A period with nonzero first component makes `u` constant, hence invariant.
  by_contra hc
  obtain ⟨θ, hθ⟩ := hθ
  exact hθ fun z ↦ by rw [h.eq_of_tendsto_atBot hc hu, h.eq_of_tendsto_atBot hc hu]

end Function.Periodic

namespace TauCeti

/-! ### The translation flow -/

section TranslationFlow

variable {G X : Type*} [TopologicalSpace G] [AddCommGroup G] [IsTopologicalAddGroup G]
  [Module ℝ G] [ContinuousSMul ℝ G] [LocallyCompactSpace G] [TopologicalSpace X]

/-- The flow on the continuous maps `G → X` translating the domain along `v`: at time `t` it sends
`u` to `z ↦ u (z + t • v)`. -/
noncomputable def translationFlow (v : G) : Flow ℝ C(G, X) where
  toFun t u := u.comp (ContinuousMap.addRight (t • v))
  cont' := by
    have h : Continuous fun t : ℝ ↦ ContinuousMap.addRight (t • v) :=
      ContinuousMap.continuous_of_continuous_uncurry _
        (continuous_snd.add (continuous_fst.smul continuous_const))
    exact ContinuousMap.continuous_comp'.comp ((h.comp continuous_fst).prodMk continuous_snd)
  map_add' t₁ t₂ u := by
    ext z
    simp [add_smul, add_assoc, add_comm (t₁ • v)]
  map_zero' u := by
    ext z
    simp

@[simp]
theorem translationFlow_apply (v : G) (t : ℝ) (u : C(G, X)) (z : G) :
    translationFlow v t u z = u (z + t • v) :=
  (rfl)

/-- The translation flows along any two vectors commute. -/
theorem translationFlow_comm (v w : G) (s t : ℝ) (u : C(G, X)) :
    translationFlow v s (translationFlow w t u) = translationFlow w t (translationFlow v s u) := by
  ext z
  simp only [translationFlow_apply, add_right_comm]

/-- The periods of the translation flow along `v` at `u` are the times `t` for which `t • v` is a
period of `u`. -/
theorem mem_periods_translationFlow {v : G} {t : ℝ} {u : C(G, X)} :
    t ∈ (translationFlow v).periods u ↔ Periodic u (t • v) := by
  simp [Periodic, ContinuousMap.ext_iff]

end TranslationFlow

end TauCeti

/-! ### Converging translates -/

namespace ContinuousMap

open TauCeti

section Translates

variable {G X ι : Type*} [TopologicalSpace G] [AddCommGroup G] [IsTopologicalAddGroup G]
  [Module ℝ G] [ContinuousSMul ℝ G] [LocallyCompactSpace G] [TopologicalSpace X] {l : Filter ι}
  {v : G} {o : ι → ℝ} {w : ι → C(G, X)} {f : C(G, X)}

/-- **Converging translates converge pointwise.** If the translates of `w n` by `o n` along `v`
converge to `f`, then their values at `z` converge to `f z`. -/
theorem tendsto_apply_add_of_tendsto_translationFlow
    (h : Tendsto (fun n ↦ translationFlow v (o n) (w n)) l (𝓝 f)) (z : G) :
    Tendsto (fun n ↦ w n (z + o n • v)) l (𝓝 (f z)) := by
  simpa [Function.comp_def] using ((continuous_eval_const z).tendsto f).comp h

/-- **Converging translates converge locally uniformly after a continuous map.** If the translates
of `w n` by `o n` along `v` converge to `f`, then their compositions with a continuous map `e` into
a uniform space converge locally uniformly to `e ∘ f`. -/
theorem tendstoLocallyUniformly_comp_of_tendsto_translationFlow
    (h : Tendsto (fun n ↦ translationFlow v (o n) (w n)) l (𝓝 f)) {F : Type*}
    [UniformSpace F] {e : X → F} (he : Continuous e) :
    TendstoLocallyUniformly (fun n ↦ e ∘ fun z ↦ w n (z + o n • v)) (e ∘ f) l := by
  have h' := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1
    (((ContinuousMap.continuous_postcomp ⟨e, he⟩).tendsto f).comp h)
  simpa [Function.comp_def] using h'

end Translates

end ContinuousMap

/-! ### Periods of cylinders -/

namespace Function.Periodic

open TauCeti

variable {X : Type*} [TopologicalSpace X] {u : C(ℝ × ℝ, X)}

/-- **Time-rotation periods of a cylinder.** If a continuous map `u` from the cylinder to a T₁ space
is `1`-periodic in `t` but not invariant under every time rotation `(s, t) ↦ (s, t + θ)`, then its
time-rotation periods are the integer multiples of `1 / n` for some `n ≥ 1`. So modulo `1`, the
stabilizer of `u` for the rotation action of the circle is finite cyclic of order `n`. -/
theorem exists_periods_translationFlow_eq_zmultiples_inv [T1Space X] (h₁ : Periodic u (0, 1))
    (hu : ∃ θ : ℝ, ¬Periodic u (0, θ)) :
    ∃ n : ℕ, 0 < n ∧
      (translationFlow ((0, 1) : ℝ × ℝ)).periods u = AddSubgroup.zmultiples ((n : ℝ)⁻¹) := by
  have hθ (θ : ℝ) : θ • ((0, 1) : ℝ × ℝ) = (0, θ) := by simp
  refine (translationFlow ((0, 1) : ℝ × ℝ)).exists_periods_eq_zmultiples_inv ?_ ?_
  · rwa [← Flow.mem_periods, mem_periods_translationFlow, hθ]
  · obtain ⟨θ, hθu⟩ := hu
    refine ⟨θ, fun h ↦ hθu ?_⟩
    rw [← hθ, ← mem_periods_translationFlow]
    exact (translationFlow _).mem_periods.2 h

/-- **The stabilizer of a cylinder with a constant end.** Let `u` be a continuous map from the
cylinder to a Hausdorff space, `1`-periodic in `t`, tending to `x` as `s → -∞` uniformly in `t`, and
not invariant under every time rotation. Then for some `n ≥ 1` the periods of `u` are exactly the
pairs `(0, θ)` with `θ` an integer multiple of `1 / n`: no nontrivial translation in `s`, combined
with any rotation, fixes `u`. -/
theorem exists_periodic_iff_of_tendsto_atBot [T2Space X] (h₁ : Periodic u (0, 1))
    (hu : ∃ θ : ℝ, ¬Periodic u (0, θ)) {x : X} (hx : Tendsto u (atBot ×ˢ ⊤) (𝓝 x)) :
    ∃ n : ℕ, 0 < n ∧
      ∀ c : ℝ × ℝ, Periodic u c ↔ c.1 = 0 ∧ c.2 ∈ AddSubgroup.zmultiples ((n : ℝ)⁻¹) := by
  obtain ⟨n, hn, hP⟩ := h₁.exists_periods_translationFlow_eq_zmultiples_inv hu
  -- A vector with zero `s`-component is a multiple of `(0, 1)`.
  have hc₂ (c : ℝ × ℝ) (hc₁ : c.1 = 0) : c.2 • ((0, 1) : ℝ × ℝ) = c := by
    ext <;> simp [hc₁]
  refine ⟨n, hn, fun c ↦ ⟨fun hc ↦ ?_, fun ⟨hc₁, hc₂'⟩ ↦ ?_⟩⟩
  · have hc₁ := hc.fst_eq_zero_of_tendsto_atBot hx hu
    refine ⟨hc₁, ?_⟩
    rwa [← hP, mem_periods_translationFlow, hc₂ c hc₁]
  · rwa [← hP, mem_periods_translationFlow, hc₂ c hc₁] at hc₂'

end Function.Periodic

/-! ### Periods in the first coordinate of the plane -/

namespace TauCeti

section FirstCoordinate

variable {Y : Type*} [TopologicalSpace Y] {u : C(ℝ × ℝ, Y)} {c : ℝ}

/-- The periods of the translation flow along `(1, 0)` at a map `u` of the plane are the periods of
`u` in its first coordinate. -/
theorem mem_periods_translationFlow_fst_iff :
    c ∈ (translationFlow ((1, 0) : ℝ × ℝ)).periods u ↔ ∀ s t, u (s + c, t) = u (s, t) := by
  rw [mem_periods_translationFlow, Periodic, Prod.forall]
  simp

/-- The minimal period of the translation flow along `(1, 0)` at `u` is a period of `u` in its
first coordinate. -/
theorem apply_add_minimalPeriod_translationFlow_fst :
    ∀ s t, u (s + (translationFlow ((1, 0) : ℝ × ℝ)).minimalPeriod u, t) = u (s, t) :=
  mem_periods_translationFlow_fst_iff.1 ((Flow.mem_periods _).2 (Flow.apply_minimalPeriod _ u))

end FirstCoordinate

end TauCeti

/-! ### Maps periodic in the first coordinate of the cylinder -/

namespace ContinuousMap

open TauCeti

section CylinderTranslation

variable {X : Type*} [TopologicalSpace X] {u : C(ℝ × ℝ, X)} {T : ℝ}

/-- The translate of a map on the cylinder by `τ` along the first coordinate `s`, as a function:
`z ↦ u (z + (τ, 0))`. -/
theorem coe_translationFlow_one_zero (τ : ℝ) :
    ⇑(translationFlow ((1, 0) : ℝ × ℝ) τ u) = fun z ↦ u (z + (τ, 0)) :=
  funext fun z ↦ by simp

/-- The translation by `τ` along the first coordinate `s` of the cylinder fixes a map exactly when
`τ` is a period of the map in `s`. -/
theorem translationFlow_one_zero_apply_eq_self_iff {τ : ℝ} :
    translationFlow ((1, 0) : ℝ × ℝ) τ u = u ↔ ∀ s t, u (s + τ, t) = u (s, t) := by
  refine ⟨fun h s t ↦ by simpa using DFunLike.congr_fun h (s, t), fun h ↦ ?_⟩
  ext ⟨s, t⟩
  simp [h]

/-- The translation flow along the first coordinate `s` of the cylinder fixes a map exactly when
the map does not depend on `s`: its rest points are the maps constant in `s`. -/
theorem forall_translationFlow_apply_eq_iff :
    (∀ τ, translationFlow ((1, 0) : ℝ × ℝ) τ u = u) ↔ ∀ s t, u (s, t) = u (0, t) := by
  simp_rw [translationFlow_one_zero_apply_eq_self_iff]
  exact ⟨fun h s t ↦ by simpa using h s 0 t, fun h τ s t ↦ by rw [h (s + τ) t, h s t]⟩

/-- **The loops of a limit of translates.** If the translates of `u` along `s` converge to `v` as
the time runs along `l`, then `u (s, t')` tends to `v (0, t)` as `s` runs along `l` and `t'` tends
to `t`. -/
theorem tendsto_of_tendsto_translationFlow {l : Filter ℝ} {v : C(ℝ × ℝ, X)}
    (h : Tendsto (fun c ↦ translationFlow ((1, 0) : ℝ × ℝ) c u) l (𝓝 v)) (t : ℝ) :
    Tendsto u (l ×ˢ 𝓝 t) (𝓝 (v (0, t))) := by
  have h₁ : Tendsto (fun z : ℝ × ℝ ↦ (translationFlow ((1, 0) : ℝ × ℝ) z.1 u, ((0 : ℝ), z.2)))
      (l ×ˢ 𝓝 t) (𝓝 (v, (0, t))) :=
    (h.comp tendsto_fst).prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_snd)
  exact ((continuous_eval.tendsto (v, ((0 : ℝ), t))).comp h₁).congr fun z ↦ by simp

/-- **Convergence of the translates to a rest point.** Let `v` be a map that does not depend on `s`,
and let `l` be a filter such as `atBot` or `atTop`, which is preserved by bounded translations. The
translates of `u` along `s` converge to `v` along `l` exactly when, for every `t`, `u (s, t')` tends
to `v (0, t)` as `s` runs along `l` and `t'` tends to `t`. -/
theorem tendsto_translationFlow_iff {l : Filter ℝ}
    (hl : ∀ s, Tendsto (fun p : ℝ × ℝ ↦ p.1 + p.2) (l ×ˢ 𝓝 s) l) {v : C(ℝ × ℝ, X)}
    (hv : ∀ s t, v (s, t) = v (0, t)) :
    Tendsto (fun c ↦ translationFlow ((1, 0) : ℝ × ℝ) c u) l (𝓝 v) ↔
      ∀ t, Tendsto u (l ×ˢ 𝓝 t) (𝓝 (v (0, t))) := by
  refine ⟨tendsto_of_tendsto_translationFlow, fun h ↦ tendsto_nhds_of_forall_tendsto_prod ?_⟩
  rintro ⟨s, t⟩
  rw [hv, nhds_prod_eq]
  -- At `(s', t')` the translate by `c` is `u (c + s', t')`.
  refine ((h t).comp (((hl s).comp (tendsto_fst.prodMk (tendsto_fst.comp tendsto_snd))).prodMk
    (tendsto_snd.comp tendsto_snd))).congr fun p ↦ ?_
  simp [Prod.add_def, add_comm]

/-- **A map periodic in `s` as a periodic trajectory of the translation in `s`.** A map `u` of the
cylinder `ℝ × ℝ` that is periodic of period `T > 0` in its first coordinate `s` and depends on `s`
is a periodic trajectory, of period `T`, of the translation flow along `s`. For `X` a T₁ space, the
multiplicity of its closed orbit,
`(Flow.ClosedOrbit.mk (translationTrajectory u hT hper hne)).multiplicity`, is the order of the
stabilizer of `u` in the circle `ℝ ⧸ Tℤ` of translations. -/
def translationTrajectory (u : C(ℝ × ℝ, X)) (hT : 0 < T) (hper : ∀ s t, u (s + T, t) = u (s, t))
    (hne : ∃ s t, u (s, t) ≠ u (0, t)) :
    Flow.PeriodicTrajectory (translationFlow (X := X) ((1, 0) : ℝ × ℝ)) where
  point := u
  period := T
  period_pos := hT
  apply_period := by
    ext ⟨s, t⟩
    simp [hper]
  exists_apply_ne := by
    by_contra h
    simp only [not_exists, not_not] at h
    obtain ⟨s, t, hst⟩ := hne
    exact hst (forall_translationFlow_apply_eq_iff.1 h s t)

variable (hT : 0 < T) (hper : ∀ s t, u (s + T, t) = u (s, t)) (hne : ∃ s t, u (s, t) ≠ u (0, t))

@[simp]
theorem translationTrajectory_point : (translationTrajectory u hT hper hne).point = u :=
  (rfl)

@[simp]
theorem translationTrajectory_period : (translationTrajectory u hT hper hne).period = T :=
  (rfl)

/-- **The periods in `s` of a periodic map of the cylinder.** If `X` is a T₁ space and `u` is
periodic of period `T > 0` in `s` and depends on `s`, then its periods in `s` are exactly the
integer multiples of `T / m`, where `m` is the multiplicity of its closed orbit under the
translation in `s`. -/
theorem periods_translationFlow_eq_zmultiples [T1Space X] :
    (translationFlow ((1, 0) : ℝ × ℝ)).periods u = AddSubgroup.zmultiples
      (T / (Flow.ClosedOrbit.mk (translationTrajectory u hT hper hne)).multiplicity) := by
  have h := (Flow.ClosedOrbit.mk
    (translationTrajectory u hT hper hne)).minimalPeriod_eq_period_div_multiplicity
  rw [Flow.ClosedOrbit.minimalPeriod_mk, Flow.ClosedOrbit.period_mk,
    translationTrajectory_point, translationTrajectory_period] at h
  rw [← h]
  exact Flow.periods_eq_zmultiples_minimalPeriod _
    (translationTrajectory u hT hper hne).exists_apply_ne

/-- **The least period in `s` of a periodic map of the cylinder.** If `X` is a T₁ space and `u` is
periodic of period `T > 0` in `s` and depends on `s`, then `T / m` is a period of `u` in `s`, where
`m` is the multiplicity of its closed orbit under the translation in `s`. -/
theorem apply_add_div_multiplicity [T1Space X] (s t : ℝ) :
    u (s + T / (Flow.ClosedOrbit.mk (translationTrajectory u hT hper hne)).multiplicity, t) =
      u (s, t) := by
  refine translationFlow_one_zero_apply_eq_self_iff.1 ((Flow.mem_periods _).1 ?_) s t
  rw [periods_translationFlow_eq_zmultiples hT hper hne]
  exact AddSubgroup.mem_zmultiples _

/-- **The stabilizer of a periodic map of the cylinder in the circle of translations.** If `X` is a
T₁ space and `u` is periodic of period `T > 0` in `s` and depends on `s`, a translation `τ` fixes
`u` exactly when its class modulo `T` lies in the reparametrization subgroup of the trajectory of
`u`, the cyclic subgroup of `ℝ ⧸ Tℤ` whose order is the multiplicity of its closed orbit
(`Flow.ClosedOrbit.natCard_reparamSubgroup`). -/
theorem coe_mem_reparamSubgroup_translationTrajectory_iff [T1Space X] {τ : ℝ} :
    (τ : AddCircle (translationTrajectory u hT hper hne).period) ∈
        (translationTrajectory u hT hper hne).reparamSubgroup ↔
      ∀ s t, u (s + τ, t) = u (s, t) := by
  set γ := translationTrajectory u hT hper hne
  rw [Flow.PeriodicTrajectory.mem_reparamSubgroup_iff_forall_circleMap_add,
    ← translationFlow_one_zero_apply_eq_self_iff]
  refine ⟨fun h ↦ ?_, fun h θ ↦ ?_⟩
  · simpa [γ, ← AddCircle.coe_add, Flow.PeriodicTrajectory.circleMap_coe] using h ((0 : ℝ) : _)
  · induction θ using QuotientAddGroup.induction_on with | H a => ?_
    rw [← AddCircle.coe_add, Flow.PeriodicTrajectory.circleMap_coe,
      Flow.PeriodicTrajectory.circleMap_coe, Flow.map_add, translationTrajectory_point, h]

end CylinderTranslation

end ContinuousMap
