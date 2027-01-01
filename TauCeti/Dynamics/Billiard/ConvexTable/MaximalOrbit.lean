/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.FirstVariation
public import TauCeti.Dynamics.Billiard.ConvexTable.PeriodicConfiguration
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Birkhoff's maximal periodic orbits

Let `γ` be a convex table of perimeter `ℓ` and let `0 < p < q`. The perimeter `W`
(`TauCeti.ConvexTable.configurationPerimeter`) attains its maximum on the space `cl D_{p,q}`
(`TauCeti.closedBirkhoffConfigurations`) of possibly degenerate configurations
(`TauCeti.ConvexTable.exists_isMaxOn_configurationPerimeter`), because this space is compact modulo
translation. At a local maximiser the first variation of `W` towards every point of the convex set
`cl D_{p,q}` is nonpositive (`TauCeti.ConvexTable.perimeterVariation_nonpos_of_isLocalMaxOn`), and
the points with this property are the periodic configurations
(`TauCeti.ConvexTable.isPeriodicConfiguration_iff_forall_perimeterVariation_nonpos`). So **every
local maximiser is a periodic configuration**
(`TauCeti.ConvexTable.isPeriodicConfiguration_of_isLocalMaxOn`), in particular nondegenerate
(`TauCeti.ConvexTable.mem_birkhoffConfigurations_of_isLocalMaxOn`), and every convex table of class
`C¹` has periodic billiard orbits of every type `(p, q)`
(`TauCeti.ConvexTable.exists_isPeriodicConfiguration_isMaxOn`), with least period `q` when `p` and
`q` are coprime (`TauCeti.ConvexTable.exists_minimalPeriod_billiardMap_eq`).

## References

* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*, Cambridge
  University Press, 1995, Section 9.3.
-/

public section

noncomputable section

open Function Set Filter Topology
open scoped RealInnerProductSpace

namespace TauCeti

namespace ConvexTable

variable {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ) {p q : ℕ} {s : ℤ → ℝ}

/-- **The perimeter attains its maximum** on `cl D_{p,q}`, for `0 < p < q`. -/
theorem exists_isMaxOn_configurationPerimeter (hp : 0 < p) (hpq : p < q) :
    ∃ s ∈ closedBirkhoffConfigurations ℓ p q,
      IsMaxOn (T.configurationPerimeter q) (closedBirkhoffConfigurations ℓ p q) s := by
  have hℓ : 0 < ℓ := Fact.out
  have hne : (closedBirkhoffConfigurations ℓ p q ∩ {s | s 0 ∈ Icc 0 ℓ}).Nonempty :=
    ⟨equalGapConfiguration ℓ p q 0, birkhoffConfigurations_subset_closedBirkhoffConfigurations
      (equalGapConfiguration_mem_birkhoffConfigurations hℓ hp hpq 0), by simp [hℓ.le]⟩
  obtain ⟨s, hs, hmax⟩ := isCompact_closedBirkhoffConfigurations_inter.exists_isMaxOn hne
    T.continuous_configurationPerimeter.continuousOn
  refine ⟨s, hs.1, fun s' hs' => ?_⟩
  obtain ⟨n, hn⟩ := exists_configurationShift_zero_mem_Icc hℓ s'
  rw [mem_ofPred_eq, ← T.configurationPerimeter_configurationShift
    (mem_closedBirkhoffConfigurations.1 hs').1 0 n]
  exact hmax ⟨configurationShift_mem_closedBirkhoffConfigurations 0 n hs', hn⟩

/-- At a local maximiser of the perimeter on `cl D_{p,q}`, the first variation of the perimeter
towards every point of `cl D_{p,q}` is nonpositive. -/
theorem perimeterVariation_nonpos_of_isLocalMaxOn {s' : ℤ → ℝ}
    (hs : s ∈ closedBirkhoffConfigurations ℓ p q)
    (hmax : IsLocalMaxOn (T.configurationPerimeter q) (closedBirkhoffConfigurations ℓ p q) s)
    (hs' : s' ∈ closedBirkhoffConfigurations ℓ p q) :
    T.perimeterVariation q s (s' - s) ≤ 0 := by
  -- Differentiate the perimeter along the segment from `s` to `s'`.
  let S : ℝ → ℤ → ℝ := fun t => s + t • (s' - s)
  have hS₀ : S 0 = s := by simp [S]
  have hS (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : S t ∈ closedBirkhoffConfigurations ℓ p q :=
    convex_closedBirkhoffConfigurations.add_smul_sub_mem hs hs' ht
  have hd (j : ℤ) : HasDerivWithinAt (fun t => S t j) ((s' - s) j) (Icc 0 1) 0 := by
    simp only [S, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((hasDerivAt_mul_const ((s' - s) j)).const_add (s j)).hasDerivWithinAt
  have h := T.hasDerivWithinAt_configurationPerimeter_comp hd hS (by rwa [hS₀])
  have hloc : IsLocalMaxOn (fun t => T.configurationPerimeter q (S t)) (Icc 0 1) 0 :=
    IsLocalMaxOn.comp_continuousOn (by rwa [hS₀]) hS (by fun_prop) ⟨le_rfl, zero_le_one⟩
  have hcone : (1 : ℝ) ∈ posTangentConeAt (Icc (0 : ℝ) 1) 0 :=
    mem_posTangentConeAt_of_segment_subset (by rw [zero_add, segment_eq_Icc zero_le_one])
  simpa [hS₀] using hloc.hasFDerivWithinAt_nonpos h.hasFDerivWithinAt hcone

/-- **Birkhoff's maximal orbit.** For `0 < p < q`, every local maximiser of the perimeter on
`cl D_{p,q}` is a periodic configuration of type `(p, q)`. -/
theorem isPeriodicConfiguration_of_isLocalMaxOn (hp : 0 < p) (hpq : p < q)
    (hs : s ∈ closedBirkhoffConfigurations ℓ p q)
    (hmax : IsLocalMaxOn (T.configurationPerimeter q) (closedBirkhoffConfigurations ℓ p q) s) :
    T.IsPeriodicConfiguration p q s :=
  (T.isPeriodicConfiguration_iff_forall_perimeterVariation_nonpos hp hpq hs).2
    fun _ => T.perimeterVariation_nonpos_of_isLocalMaxOn hs hmax

/-- **Local maximisers of the perimeter are nondegenerate**: for `0 < p < q`, a local
maximiser of `W` on `cl D_{p,q}` lies in `D_{p,q}`. -/
theorem mem_birkhoffConfigurations_of_isLocalMaxOn (hp : 0 < p) (hpq : p < q)
    (hs : s ∈ closedBirkhoffConfigurations ℓ p q)
    (hmax : IsLocalMaxOn (T.configurationPerimeter q) (closedBirkhoffConfigurations ℓ p q) s) :
    s ∈ birkhoffConfigurations ℓ p q :=
  (T.isPeriodicConfiguration_of_isLocalMaxOn hp hpq hs hmax).mem_birkhoffConfigurations

/-- **Periodic billiard orbits of every type.** For `0 < p < q`, every convex table has a periodic
configuration of type `(p, q)`, of maximal perimeter among all configurations of this type. -/
theorem exists_isPeriodicConfiguration_isMaxOn (hp : 0 < p) (hpq : p < q) :
    ∃ s, T.IsPeriodicConfiguration p q s ∧
      IsMaxOn (T.configurationPerimeter q) (closedBirkhoffConfigurations ℓ p q) s := by
  obtain ⟨s, hs, hmax⟩ := T.exists_isMaxOn_configurationPerimeter hp hpq
  exact ⟨s, T.isPeriodicConfiguration_of_isLocalMaxOn hp hpq hs hmax.isLocalMaxOn, hmax⟩

/-- For coprime `0 < p < q`, the billiard map of every convex table has a point of least period `q`
in the open phase cylinder, whose orbit winds `p` times around the table: `F^q(x) = x + (p ℓ, 0)`
for a lift `x`. -/
theorem exists_minimalPeriod_billiardMap_eq (hp : 0 < p) (hpq : p < q) (hc : p.Coprime q) :
    ∃ (s : ℝ) (δ : ℝ), δ ∈ Ioo 0 Real.pi ∧
      T.billiardLift^[q] (s, δ) = (s + p * ℓ, δ) ∧
      minimalPeriod T.billiardMap ((s : AddCircle ℓ), δ) = q := by
  obtain ⟨s, hs, -⟩ := T.exists_isPeriodicConfiguration_isMaxOn hp hpq
  have h := hs.iterate_billiardLift_configurationState_period 0
  rw [configurationState_def, Prod.mk_add_mk, add_zero] at h
  have hmin := hs.minimalPeriod_billiardMap hc 0
  rw [configurationPhase_def] at hmin
  exact ⟨s 0, _, T.chordAngle_mem_Ioo _ _, h, hmin⟩

end ConvexTable

end TauCeti
