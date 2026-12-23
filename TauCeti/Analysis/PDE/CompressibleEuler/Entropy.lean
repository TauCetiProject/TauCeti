/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.Solution
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.ODE.BoundedSlab

/-!
# Entropy propagation in compressible Euler flow

The transport equation makes entropy constant along each material curve. On a time slab
with velocity bounded up to each intermediate time, every particle can be traced back to
the initial slice. Thus constant initial entropy persists, allowing the pressure law to be
restricted to a single entropy level throughout the flow.

## References

* D. Christodoulou and S. Miao, *Compressible Flow and Euler's Equations*, Surveys of Modern
  Mathematics 9, 2014, arXiv:1212.2867v2, introduction, transport of entropy.
-/

public section

open Set

namespace TauCeti.CompressibleEuler.EquationOfState.IsSolution

variable {n : ℕ} {e : EquationOfState}
  {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}

private theorem entropy_transport {D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    (h : e.IsSolution D U) (q : ℝ × EuclideanSpace ℝ (Fin n)) (hq : q ∈ D) :
    fderivWithin ℝ (fun r ↦ (U r).2.2) D q (1, (U q).2.1) = 0 := by
  have hd := h.contDiffOn.differentiableOn one_ne_zero q hq
  rw [fderivWithin_snd_apply (h.uniqueDiffOn q hq) hd.snd,
    fderivWithin_snd_apply (h.uniqueDiffOn q hq) hd, h.entropy q hq]

/-- Entropy takes the same value at any two times on a material curve in the solution
region. The curve may include endpoints on the boundary of the region. -/
theorem entropy_eq_of_material_curve {D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    (h : e.IsSolution D U) {I : Set ℝ} (hI : IsPreconnected I)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hxD : ∀ t ∈ I, (t, x t) ∈ D)
    (hx : ∀ t ∈ I, HasDerivWithinAt x (U (t, x t)).2.1 I t)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    (U (a, x a)).2.2 = (U (b, x b)).2.2 := by
  exact (h.contDiffOn.snd.snd.differentiableOn one_ne_zero).eq_of_material_curve
    (v := fun q ↦ (U q).2.1) h.entropy_transport hI hxD hx ha hb

/-- Through every point of a closed slab with bounded velocity there is a material curve
defined throughout the slab, along which entropy equals its value at the given point. -/
theorem exists_material_curve_of_mem_slab {D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    (h : e.IsSolution D U) {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (y : EuclideanSpace ℝ (Fin n)) (hsub : Icc a b ×ˢ univ ⊆ D)
    (hbdd : ∃ M : ℝ, ∀ q ∈ Icc a b ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))), ‖(U q).2.1‖ ≤ M) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin n), x t₀ = y ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt x (U (t, x t)).2.1 (Icc a b) t) ∧
      ∀ t ∈ Icc a b, (U (t, x t)).2.2 = (U (t₀, y)).2.2 := by
  obtain ⟨M, hM⟩ := hbdd
  have hv := (h.contDiffOn.snd.fst.mono hsub).locallyLipschitzOn
    ((convex_Icc a b).prod convex_univ)
  exact hv.exists_material_curve_of_mem_slab (h.contDiffOn.snd.snd.differentiableOn one_ne_zero)
    h.entropy_transport hsub ht₀ M.toNNReal
    (fun t ht z ↦ (hM (t, z) ⟨ht, mem_univ _⟩).trans (Real.le_coe_toNNReal _)) y

/-- Constant initial entropy propagates throughout a half-open slab if the velocity
is bounded on each closed subslab starting at the initial time. -/
theorem entropy_eq_of_mem_slab {a b : ℝ} (h : e.IsSolution (Ico a b ×ˢ univ) U)
    (hbdd : ∀ c < b, ∃ M : ℝ, ∀ q ∈ Icc a c ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))),
      ‖(U q).2.1‖ ≤ M)
    {s : ℝ} (hs : ∀ y, (U (a, y)).2.2 = s) {p : ℝ × EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ Ico a b ×ˢ univ) : (U p).2.2 = s := by
  obtain ⟨x, _, _, heq⟩ := h.exists_material_curve_of_mem_slab (right_mem_Icc.mpr hp.1.1) p.2
    (prod_mono (Icc_subset_Ico_right hp.1.2) le_rfl) (hbdd _ hp.1.2)
  exact (heq a (left_mem_Icc.mpr hp.1.1)).symm.trans (hs (x a))

end TauCeti.CompressibleEuler.EquationOfState.IsSolution
