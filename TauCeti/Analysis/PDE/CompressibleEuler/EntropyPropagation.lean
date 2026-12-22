/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.Solution
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.ODE.BoundedSlab

/-!
# Entropy propagation for the compressible Euler equations

The entropy equation `Bs = 0` of the full compressible Euler system, with `B = ∂ₜ + v · ∇` the
material derivative, says that the entropy is transported by the flow: it is constant along every
material curve `x' = v (t, x)` of a classical solution. On a time slab `I × ℝⁿ`, for a velocity
which is bounded on `[t₀, t] × ℝⁿ` for every `t ∈ I`, a material curve runs from every point of the
slab to the initial slice `{t₀} × ℝⁿ`. So the entropy takes only values which it takes on the
initial slice, and a solution with constant initial entropy has constant entropy: it is a
barotropic flow.

## Main declarations

* `TauCeti.CompressibleEuler.EquationOfState.IsSolution.entropy_eq_of_material_curve`: the entropy
  is constant along material curves.
* `TauCeti.CompressibleEuler.EquationOfState.IsSolution.exists_material_curve`: on a slab on which
  the velocity is bounded, a material curve joins every point to the initial slice.
* `TauCeti.CompressibleEuler.EquationOfState.IsSolution.exists_entropy_eq_initial`: every value of
  the entropy on the slab is a value of the initial entropy.
* `TauCeti.CompressibleEuler.EquationOfState.IsSolution.entropy_eq_of_initial`: **entropy
  propagation**, constant initial entropy stays constant.

See Demetrios Christodoulou and Shuang Miao, *Compressible Flow and Euler's Equations*,
Introduction.
-/

public section

open Set

namespace TauCeti.CompressibleEuler.EquationOfState

variable {n : ℕ} {e : EquationOfState}
  {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}

/-- **The entropy is constant along material curves.** Let `(ρ, v, s)` be a classical solution of
the full Euler system on `D`, and `x' = v (t, x)` a material curve in `D` over a set `J` of times
without gaps. Then `s (t, x t)` is the same for all `t ∈ J`. -/
theorem IsSolution.entropy_eq_of_material_curve {D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    (h : e.IsSolution D U) {J : Set ℝ} (hJ : J.OrdConnected) {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hxD : ∀ t ∈ J, (t, x t) ∈ D) (hx : ∀ t ∈ J, HasDerivWithinAt x (U (t, x t)).2.1 J t)
    {t t' : ℝ} (ht : t ∈ J) (ht' : t' ∈ J) : (U (t, x t)).2.2 = (U (t', x t')).2.2 := by
  have hd (r) (hr : r ∈ J) : HasDerivWithinAt (fun r ↦ (U (r, x r)).2.2) 0 J r := by
    have hU := (h.contDiffOn.differentiableOn one_ne_zero _ (hxD r hr)).hasFDerivWithinAt
    have hc := hU.snd.snd.comp_hasDerivWithinAt r ((hasDerivWithinAt_id r J).prodMk (hx r hr)) hxD
    rw [← h.entropy _ (hxD r hr)]
    exact hc
  have hle := hJ.convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
    (fun r _ ↦ norm_zero.le) ht' ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle

variable {I : Set ℝ} {t₀ : ℝ}

/-- **Material curves reach the initial slice.** Let `(ρ, v, s)` be a classical solution of the
full Euler system on the time slab `I × ℝⁿ`, let `t₀ ∈ I`, and let `p` be a point of the slab such
that `v` is bounded between the times `t₀` and `p.1`. Then a material curve `x' = v (t, x)`
defined between these times passes through `p`. -/
theorem IsSolution.exists_material_curve (h : e.IsSolution (I ×ˢ univ) U) (hI : I.OrdConnected)
    (ht₀ : t₀ ∈ I) {p : ℝ × EuclideanSpace ℝ (Fin n)} (hp : p.1 ∈ I)
    (hbdd : ∃ M, ∀ t ∈ uIcc t₀ p.1, ∀ y, ‖(U (t, y)).2.1‖ ≤ M) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin n), x p.1 = p.2 ∧
      ∀ t ∈ uIcc t₀ p.1, HasDerivWithinAt x (U (t, x t)).2.1 (uIcc t₀ p.1) t := by
  obtain ⟨M, hM⟩ := hbdd
  have hsub : uIcc t₀ p.1 ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))) ⊆ I ×ˢ univ :=
    prod_mono_left (hI.uIcc_subset ht₀ hp)
  exact LocallyLipschitzOn.exists_eq_forall_mem_Icc_hasDerivWithinAt_of_bounded
    (v := fun q ↦ (U q).2.1)
    ((h.contDiffOn.snd.fst.mono hsub).locallyLipschitzOn ((convex_uIcc t₀ p.1).prod convex_univ))
    right_mem_uIcc M.toNNReal (fun t ht y ↦ (hM t ht y).trans (Real.le_coe_toNNReal M)) p.2

/-- **The entropy takes only its initial values.** Let `(ρ, v, s)` be a classical solution of the
full Euler system on the time slab `I × ℝⁿ`, let `t₀ ∈ I`, and let `p` be a point of the slab such
that `v` is bounded between the times `t₀` and `p.1`. Then `s p = s (t₀, y)` for some `y`. -/
theorem IsSolution.exists_entropy_eq_initial (h : e.IsSolution (I ×ˢ univ) U)
    (hI : I.OrdConnected) (ht₀ : t₀ ∈ I) {p : ℝ × EuclideanSpace ℝ (Fin n)} (hp : p.1 ∈ I)
    (hbdd : ∃ M, ∀ t ∈ uIcc t₀ p.1, ∀ y, ‖(U (t, y)).2.1‖ ≤ M) :
    ∃ y, (U p).2.2 = (U (t₀, y)).2.2 := by
  obtain ⟨x, hxp, hx⟩ := h.exists_material_curve hI ht₀ hp hbdd
  refine ⟨x t₀, ?_⟩
  rw [← h.entropy_eq_of_material_curve ordConnected_uIcc
    (fun t ht ↦ ⟨hI.uIcc_subset ht₀ hp ht, mem_univ _⟩) hx right_mem_uIcc left_mem_uIcc, hxp]

/-- **Entropy propagation.** Let `(ρ, v, s)` be a classical solution of the full Euler system on
the time slab `I × ℝⁿ`, for example `I = [t₀, t₁)`, with `v` bounded on `[t₀, t] × ℝⁿ` for every
`t ∈ I`. If `s = s₀` on the initial slice `{t₀} × ℝⁿ`, then `s = s₀` on the slab. -/
theorem IsSolution.entropy_eq_of_initial (h : e.IsSolution (I ×ˢ univ) U) (hI : I.OrdConnected)
    (ht₀ : t₀ ∈ I) (hbdd : ∀ t ∈ I, ∃ M, ∀ r ∈ uIcc t₀ t, ∀ y, ‖(U (r, y)).2.1‖ ≤ M) {s₀ : ℝ}
    (hs : ∀ y, (U (t₀, y)).2.2 = s₀) {p : ℝ × EuclideanSpace ℝ (Fin n)} (hp : p.1 ∈ I) :
    (U p).2.2 = s₀ := by
  obtain ⟨y, hy⟩ := h.exists_entropy_eq_initial hI ht₀ hp (hbdd _ hp)
  rw [hy, hs]

end TauCeti.CompressibleEuler.EquationOfState
