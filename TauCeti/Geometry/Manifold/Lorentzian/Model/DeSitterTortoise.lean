/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Tortoise coordinates in the de Sitter static patch

For the static coefficient `D(r) = 1 - r²`, the primitive of `1 / D` normalized at
zero is `Real.artanh`. Even if the coordinate is defined only near the cosmological
horizon, its additive normalization does not affect divergence there.
-/

public section

open Filter Real Set Topology

/-- The inverse hyperbolic tangent tends to infinity from inside its real domain. -/
theorem Real.tendsto_artanh_nhdsLT_one : Tendsto artanh (𝓝[<] 1) atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [Ioo_mem_nhdsLT (tanh_lt_one b)] with x hx
  exact (artanh_tanh b).symm.le.trans
    (artanh_le_artanh (neg_one_lt_tanh b) hx.2 hx.1.le)

namespace TauCeti.Manifold

/-- On any open interval inside the static patch, the value at one radius fixes the
de Sitter tortoise coordinate. The formula extends to negative radial parameters. -/
theorem deSitterTortoise_eqOn {f : ℝ → ℝ} {a b r : ℝ}
    (h : Ioo a b ⊆ Ioo (-1 : ℝ) 1) (hr : r ∈ Ioo a b)
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (1 - x ^ 2)⁻¹ x) :
    EqOn f (fun x => artanh x + (f r - artanh r)) (Ioo a b) := by
  have hg := fun x hx => (hasDerivAt_artanh (h (a := x) hx)).add_const (f r - artanh r)
  refine isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
    (fun x hx => (hf x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hg x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hf x hx).deriv.trans (hg x hx).deriv.symm) hr ?_
  exact (add_sub_cancel _ _).symm

/-- Every de Sitter tortoise coordinate diverges at the cosmological horizon.
Only the derivative on a left neighborhood of the horizon is prescribed. -/
theorem tendsto_deSitterTortoise {f : ℝ → ℝ}
    (hf : ∀ᶠ x in 𝓝[<] (1 : ℝ), HasDerivAt f (1 - x ^ 2)⁻¹ x) :
    Tendsto f (𝓝[<] 1) atTop := by
  obtain ⟨a, ha, h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (inter_mem (Ioo_mem_nhdsLT (neg_lt_self (zero_lt_one : (0 : ℝ) < 1))) hf)
  obtain ⟨r, hr⟩ := exists_between ha
  have he := deSitterTortoise_eqOn (fun _ hx => (h hx).1) hr (fun _ hx => (h hx).2)
  refine (tendsto_atTop_add_const_right _ (f r - artanh r)
    Real.tendsto_artanh_nhdsLT_one).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT ha] with x hx using (he hx).symm

end TauCeti.Manifold
