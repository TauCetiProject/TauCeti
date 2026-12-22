/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.Process.SimpleProcess.MapTime
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Topology.Order.Grid

/-!
# Approximating simple processes from the right

Let `Z` be a process with right-continuous paths, dominated by an integrable random variable, and
let `V` be a simple process. If the endpoints of the intervals of `V`, stopped at a time `T`, are
moved to the right in `[⊥, T]` by monotone maps `φ n` which converge pointwise to the identity on
`[⊥, T]`, then the elementary integrals `(V.mapTime (φ n) _ ●[B] Z) T` converge to `(V ●[B] Z) T`,
pointwise and in expectation. The moved processes satisfy the same bounds as `V`.

The main application takes for `φ n` the map which rounds a time up to a finite grid `D n`. It
shows that a bound on the expectations `E[(V ●[B] Z) T]`, uniform over the simple processes `V`
bounded by `1`, only has to be proved for the `V` whose endpoints belong to one of the grids. On a
grid, such expectations are controlled by discrete-time arguments. This is the passage from
discrete to continuous time in the proof of the Bichteler–Dellacherie theorem by Beiglböck and
Siorpaes.

## Main statements

* `TauCeti.SimpleProcess.tendsto_integral_mapTime_apply`: pointwise convergence of the elementary
  integrals.
* `TauCeti.SimpleProcess.tendsto_integral_integral_mapTime`: convergence of their expectations.
* `TauCeti.SimpleProcess.integral_integral_le_of_forall_grid`: a bound on the expectations of the
  elementary integrals along grids extends to all simple processes.

## References

* M. Beiglböck, P. Siorpaes, *Riemann-integration and a new proof of the Bichteler–Dellacherie
  theorem*, Stochastic Processes and their Applications 124 (2014), 1226–1235.

## Provenance

`integral_integral_le_of_forall_grid` is adapted from brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/BichtelerDellacherie/Approximation.lean` by Rémy Degenne, declaration
`integral_integral_le_of_forall_grid`. There the approximating processes are built on the
intervals between consecutive endpoints of `V`; here the intervals of `V` are moved directly.
-/

public section

noncomputable section

open MeasureTheory Filter Topology

namespace TauCeti

/-- A monotone map with values in `Set.Iic T` which moves the times before `T` to the right only
fails to move a time to the right if it is constant after that time. -/
private theorem le_of_apply_lt_apply {ι : Type*} [LinearOrder ι] {φ : ι → ι} {T : ι}
    (hφ : Monotone φ) (hφT : ∀ s, φ s ≤ T) (hle : ∀ s ≤ T, s ≤ φ s) ⦃s t : ι⦄ (h : φ s < φ t) :
    s ≤ φ s := by
  refine hle s (not_lt.1 fun hTs ↦ h.not_ge ?_)
  exact (hφT t).trans ((hle T le_rfl).trans (hφ hTs.le))

/-- Rounding up to a finite set `D`: the map sending `s` to the least point of `D` above
`min s T`, for `T ∈ D`. -/
private theorem exists_monotone_isLeast {ι : Type*} [LinearOrder ι] {D : Finset ι} {T : ι}
    (hT : T ∈ D) :
    ∃ φ : ι → ι, Monotone φ ∧ ∀ s, IsLeast (↑D ∩ Set.Ici (min s T)) (φ s) := by
  have h (s : ι) : ∃ x, IsLeast (↑D ∩ Set.Ici (min s T)) x := by
    have hne : (D.filter fun d ↦ min s T ≤ d).Nonempty :=
      ⟨T, Finset.mem_filter.2 ⟨hT, min_le_right _ _⟩⟩
    have := Finset.isLeast_min' _ hne
    rw [Finset.coe_filter] at this
    exact ⟨_, this⟩
  choose φ hφ using h
  exact ⟨φ, fun s t hst ↦ (hφ s).2
    ⟨(hφ t).1.1, (min_le_min_right T hst).trans (hφ t).1.2⟩, hφ⟩

namespace SimpleProcess

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {B : E →L[ℝ] F →L[ℝ] G}

section Tendsto

variable [TopologicalSpace ι] {α : Type*} {l : Filter α} {φ : α → ι → ι} {T : ι}

/-- **Pointwise approximation from the right**: if monotone maps `φ n` with values in `[⊥, T]` move
the times of `[⊥, T]` to the right and converge pointwise to the identity on `[⊥, T]`, then for a
right-continuous path of `X` the elementary integrals at `T` of the processes `V.mapTime (φ n) _`
converge to the elementary integral of `V`. -/
theorem tendsto_integral_mapTime_apply (V : SimpleProcess E 𝓕) {X : ι → Ω → F} {ω : Ω}
    (hX : IsRightContinuous (X · ω)) (hφ : ∀ n, Monotone (φ n)) (hφT : ∀ n s, φ n s ≤ T)
    (hle : ∀ n, ∀ s ≤ T, s ≤ φ n s) (hlim : ∀ s ≤ T, Tendsto (φ · s) l (𝓝 s)) :
    Tendsto (fun n ↦ (V.mapTime (φ n) (hφ n) ●[B] X) T ω) l (𝓝 ((V ●[B] X) T ω)) := by
  have key (s : ι) : Tendsto (fun n ↦ X (φ n s) ω) l (𝓝 (X (min s T) ω)) := by
    rcases le_total s T with hs | hs
    · rw [min_eq_left hs]
      exact (continuousWithinAt_Ioi_iff_Ici.1 (hX s)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hlim s hs, .of_forall fun n ↦ hle n s hs⟩)
    · have h (n : α) : φ n s = T := (hφT n s).antisymm ((hle n T le_rfl).trans (hφ n hs))
      simpa only [h, min_eq_right hs] using tendsto_const_nhds
  simp only [V.integral_mapTime_apply (hφ _) (le_of_apply_lt_apply (hφ _) (hφT _) (hle _)),
    min_eq_left (hφT _ _), integral_apply V X]
  exact tendsto_finsetSum _ fun p _ ↦
    ((B (V.value p ω)).continuous.tendsto _).comp ((key _).sub (key _))

/-- **Approximation from the right, in expectation**: if monotone maps `φ n` with values in
`[⊥, T]` move the times of `[⊥, T]` to the right and converge pointwise to the identity on
`[⊥, T]`, and if `Z` has right-continuous paths and is dominated on `[⊥, T]` by an integrable
function, then the expectations of the elementary integrals at `T` of the processes
`V.mapTime (φ n) _` converge to the expectation of the elementary integral of `V`. -/
theorem tendsto_integral_integral_mapTime [l.IsCountablyGenerated] (V : SimpleProcess E 𝓕)
    {Z : ι → Ω → F} {g : Ω → ℝ} (hg : Integrable g P)
    (hZ_meas : ∀ t ≤ T, AEStronglyMeasurable (Z t) P)
    (hZ_le : ∀ t ≤ T, ∀ᵐ ω ∂P, ‖Z t ω‖ ≤ g ω) (hZ : ∀ᵐ ω ∂P, IsRightContinuous (Z · ω))
    (hφ : ∀ n, Monotone (φ n)) (hφT : ∀ n s, φ n s ≤ T) (hle : ∀ n, ∀ s ≤ T, s ≤ φ n s)
    (hlim : ∀ s ≤ T, Tendsto (φ · s) l (𝓝 s)) :
    Tendsto (fun n ↦ ∫ ω, (V.mapTime (φ n) (hφ n) ●[B] Z) T ω ∂P) l
      (𝓝 (∫ ω, (V ●[B] Z) T ω ∂P)) := by
  obtain ⟨C, hC⟩ := V.exists_norm_value_le
  refine tendsto_integral_filter_of_dominated_convergence
    (fun ω ↦ ∑ _p ∈ V.value.support, ‖B‖ * C * (g ω + g ω)) (.of_forall fun n ↦ ?_)
    (.of_forall fun n ↦ ?_) (integrable_finsetSum _ fun p _ ↦ (hg.add hg).const_mul _)
    (hZ.mono fun ω hω ↦ V.tendsto_integral_mapTime_apply hω hφ hφT hle hlim)
  · exact (memLp_integral_apply _ fun s hs ↦
      memLp_one_iff_integrable.2 (hg.mono' (hZ_meas s hs) (hZ_le s hs))).aestronglyMeasurable
  · have h_ae : ∀ᵐ ω ∂P, ∀ p ∈ V.value.support,
        ‖Z (φ n p.2) ω‖ ≤ g ω ∧ ‖Z (φ n p.1) ω‖ ≤ g ω :=
      (ae_ball_iff V.value.support.countable_toSet).2 fun p _ ↦
        (hZ_le _ (hφT n _)).and (hZ_le _ (hφT n _))
    filter_upwards [h_ae] with ω hω
    rw [V.integral_mapTime_apply (hφ n) (le_of_apply_lt_apply (hφ n) (hφT n) (hle n))]
    refine norm_sum_le_of_le _ fun p hp ↦ ?_
    rw [min_eq_left (hφT n _), min_eq_left (hφT n _)]
    refine (B.le_opNorm₂ _ _).trans ?_
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC p ω)
    gcongr
    · exact hC p ω
    · exact (norm_sub_le _ _).trans (add_le_add (hω p hp).1 (hω p hp).2)

end Tendsto

/-- **Approximation of simple processes by simple processes on grids.** Let `Z` be a process with
right-continuous paths, dominated on `[⊥, T]` by an integrable function (for instance a constant,
if `P` is finite). Let `D n` be finite sets of times containing `T`, such that every interval
`[t, b)` with `t ≤ T` contains a point of `D n` for `n` large; see `TauCeti.exists_grids`.
If the expectations of the elementary integrals at `T` against `Z` of the simple processes
bounded by `1` and with endpoints in one of the `D n` are at most `C`, then so is the expectation
of `(V ●[B] Z) T` for every simple process `V` bounded by `1`.

With `B` the evaluation, the `V` are the simple processes with values in the unit ball of the dual
of the space of values of `Z`. -/
theorem integral_integral_le_of_forall_grid [TopologicalSpace ι] [OrderTopology ι]
    {B : E →L[ℝ] F →L[ℝ] ℝ} {Z : ι → Ω → F} {g : Ω → ℝ} {C : ℝ} {D : ℕ → Finset ι} {T : ι}
    (hg : Integrable g P) (hZ_meas : ∀ t ≤ T, AEStronglyMeasurable (Z t) P)
    (hZ_le : ∀ t ≤ T, ∀ᵐ ω ∂P, ‖Z t ω‖ ≤ g ω) (hZ : ∀ᵐ ω ∂P, IsRightContinuous (Z · ω))
    (hTD : ∀ n, T ∈ D n)
    (hD : ∀ t ≤ T, ∀ b, t < b → ∀ᶠ n in atTop, ∃ d ∈ D n, d ∈ Set.Ico t b)
    (h : ∀ n, ∀ V : SimpleProcess E 𝓕, (∀ p ∈ V.value.support, p.1 ∈ D n ∧ p.2 ∈ D n) →
      (∀ t ω, ‖V t ω‖ ≤ 1) → ∫ ω, (V ●[B] Z) T ω ∂P ≤ C)
    (V : SimpleProcess E 𝓕) (hV : ∀ t ω, ‖V t ω‖ ≤ 1) :
    ∫ ω, (V ●[B] Z) T ω ∂P ≤ C := by
  choose φ hφ hφD using fun n ↦ exists_monotone_isLeast (hTD n)
  have hφT (n : ℕ) (s : ι) : φ n s ≤ T := (hφD n s).2 ⟨hTD n, min_le_right _ _⟩
  have hle (n : ℕ) (s : ι) (hs : s ≤ T) : s ≤ φ n s := by
    simpa only [min_eq_left hs, Set.mem_Ici] using (hφD n s).1.2
  have hlim (s : ι) (hs : s ≤ T) : Tendsto (φ · s) atTop (𝓝 s) :=
    tendsto_of_forall_isLeast (D := fun n ↦ ↑(D n)) (hD s hs) fun n ↦ by
      simpa only [min_eq_left hs] using hφD n s
  refine le_of_tendsto' (V.tendsto_integral_integral_mapTime hg hZ_meas hZ_le hZ hφ hφT hle hlim)
    fun n ↦ h n _ (fun q hq ↦ ?_) fun t ω ↦ ?_
  · obtain ⟨p, -, rfl⟩ := exists_of_mem_support_value_mapTime hq
    exact ⟨(hφD n _).1.1, (hφD n _).1.1⟩
  · exact V.norm_mapTime_apply_le (hφ n) (le_of_apply_lt_apply (hφ n) (hφT n) (hle n))
      (fun t ↦ hV t ω) t

end SimpleProcess

end TauCeti
