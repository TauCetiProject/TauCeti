/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Reaction.Ricci.Pinching
public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.RicciPinching

/-!
# Contact for three-dimensional Ricci pinching

For an algebraic curvature tensor with positive scalar curvature, at a unit direction `v`
attaining a normalized Ricci bound with nonzero parameter `s`,
`Ric(Q)(v,v) ≤ (s/3) Scal(Q)` for the curvature reaction `Q` forces `s = 1`.
This is the algebraic step in applying the elliptic maximum principle to positive Ricci solitons.

## References

* R. S. Hamilton, *Three-manifolds with positive Ricci curvature*, J. Differential Geom. 17
  (1982), 255–306, §§9–10.
* P. Topping, *Lectures on the Ricci Flow*, Theorem 9.7.5.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Filter Module
open scoped Topology

namespace TauCeti.FourTensor

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- For an algebraic curvature tensor in dimension three with positive scalar curvature,
at contact with a normalized Ricci bound with nonzero parameter `s`, the curvature reaction `Q`
can satisfy `Ric(Q)(v,v) ≤ (s/3) Scal(Q)` only at `s = 1`. -/
theorem eq_one_of_ricciPinching_contact_reaction_le
    (hn : finrank ℝ V = 3) {r : algebraicCurvatureSubmodule V} {s : ℝ} (hs : s ≠ 0)
    (hR : 0 < scalar r.val) (hpin : r ∈ ricciPinchingCone V s) {v : V} (hv : ‖v‖ = 1)
    (hcontact : ricci r.val v v = (s / 3) * scalar r.val)
    (hreaction : ricci (reactionTensor r.val) v v ≤ (s / 3) * scalar (reactionTensor r.val)) :
    s = 1 := by
  have hs_le : s ≤ 1 := (mul_le_mul_iff_left₀ hR).mp
    (by simpa only [one_mul] using mul_scalar_le_scalar_of_mem_ricciPinchingCone hpin)
  refine hs_le.eq_of_not_lt fun hs_lt ↦ ?_
  have hpin' (u : V) : (s / 3) * scalar r.val * ‖u‖ ^ 2 ≤ ricci r.val u u := by
    simpa only [hn, Nat.cast_ofNat] using mem_ricciPinchingCone.mp hpin u
  have hr := (mem_algebraicCurvatureSubmodule.mp r.property).isBivectorSymmetric
  have hstep := hr.eventually_scalar_mul_norm_sq_lt_ricci_add_smul_reactionTensor
    hn hs hs_lt hR.ne' hpin'
  obtain ⟨t, hsmall, ht⟩ := (hstep.and (eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  have hv' : v ≠ 0 := by
    intro heq
    simp [heq] at hv
  have hstrict := hsmall v hv'
  simp only [hv, one_pow, mul_one, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, hcontact] at hstrict
  exact (not_lt_of_ge (mul_nonneg (le_of_lt ht) (sub_nonneg.mpr hreaction))) (by linarith)

end TauCeti.FourTensor
