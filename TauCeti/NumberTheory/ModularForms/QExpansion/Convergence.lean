/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Convergence of Laurent expansions throughout the upper half-plane

The Laurent expansion of a periodic function meromorphic at infinity converges
sufficiently high in the upper half-plane. If the function is holomorphic on all
of the upper half-plane, the expansion converges there too. This extends
`UpperHalfPlane.hasSum_qExpansion` to allow a pole at the cusp.
-/

public section

open UpperHalfPlane Filter Function
open scoped Manifold

namespace TauCeti.UpperHalfPlane

/-- The Laurent expansion in the parameter of width `h` converges to `f` everywhere
on the upper half-plane if `f` is periodic, holomorphic there and meromorphic at infinity. -/
theorem hasSum_laurentQExpansion_of_mdifferentiable {h : ℝ} {f : ℍ → ℂ}
    (hh : 0 < h) (hper : Periodic (f ∘ ofComplex) h) (hhol : MDiff f)
    (hmer : MeromorphicAt (cuspFunction h f) 0) (τ : ℍ) :
    HasSum (fun n : ℤ ↦ (laurentQExpansion h f).coeff n * Periodic.qParam h τ ^ n) (f τ) := by
  obtain ⟨k, hk⟩ := exists_neg_le_meromorphicOrderAt_cuspFunction h f
  let g : ℍ → ℂ := fun z ↦ Periodic.qParam h z ^ k * f z
  have hgp := periodic_qParam_pow_mul_comp_ofComplex hper k
  have hgh : MDiff g :=
    ((Periodic.differentiable_qParam.mdifferentiable.comp mdifferentiable_coe).pow k).mul hhol
  have hga := analyticAt_cuspFunction_qParam_pow_mul hmer hk
  have hgb : IsBoundedAtImInfty g :=
    ((isBoundedAtImInfty_iff_orderTop_laurentQExpansion_nonneg hh hgp hga.meromorphicAt).mpr
      ((analyticAt_cuspFunction_iff_orderTop_laurentQExpansion_nonneg hga.meromorphicAt).mp hga))
  apply (TauCeti.hasSum_int_iff_natCast_sub fun j hj ↦ by
    rw [laurentQExpansion_coeff_eq_zero_of_lt_neg hk hj, zero_mul]).mpr
  apply (TauCeti.hasSum_mul_zpow_natCast_sub_iff (Periodic.qParam_ne_zero _) (k : ℤ)).mpr
  simpa only [laurentQExpansion_coeff_natCast_sub hh hmer hk, zpow_natCast, smul_eq_mul,
    mul_comm (Periodic.qParam h τ ^ k), g] using hasSum_qExpansion hh hgp hgh hgb τ

end TauCeti.UpperHalfPlane
