/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Operator
import TauCeti.Analysis.Complex.QuasiPeriodic.Basic
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

/-!
# The kernels of the twisted `∂bar`-operators of a torus

Let `L ⊆ ℂ` be a full lattice and `C = ℂ ⧸ L` the torus. In Taubes's count of pseudoholomorphic
curves, an embedded square-zero torus is labelled by its normal Cauchy–Riemann operator twisted by
each of its four real sign characters `χ : L → ZMod 2`, and the labels are oriented determinant
signs, read along a path from a complex-linear reference operator. The simplest complex-linear
operator is `∂bar` on the trivial line, twisted by `χ`: it acts on the maps `v : ℂ → ℂ` with
`v (z + ω) = (-1) ^ χ ω v z` (`TauCeti.signTwisted`). This file computes the kernels of these four
operators.

**On the plane.** A real-differentiable map `v` twisted by `χ` with `∂bar v = 0` is entire, and its
modulus is `L`-periodic, so by Liouville's theorem on the compact torus
(`Differentiable.apply_eq_apply_of_norm_add_eq`) `v` is constant
(`TauCeti.exists_eq_const_of_mem_signTwisted_inf_cauchyRiemannKernel_zero`). A nonzero
constant is only twisted by the trivial character, so:

* for `χ ≠ 0` the twisted operator has no nonzero solution
  (`TauCeti.signTwisted_inf_cauchyRiemannKernel_zero_eq_bot`);
* for `χ = 0` the solutions are exactly the constants
  (`TauCeti.constLinearEquivSignTwistedZeroInfCauchyRiemannKernelZero`), a real vector space of
  dimension two (`TauCeti.finrank_signTwisted_zero_inf_cauchyRiemannKernel_zero`).

**On the torus.** For `1 < p`, the realization `W^{1,p}(C, ℂ) → Lᵖ(C, Λ^{0,1})` of `∂bar`
(`TauCeti.torusCauchyRiemannSobolevL` with zero coefficients) has a kernel of real dimension two,
since the lift of its kernel to periodic solutions on the plane
(`TauCeti.kerTorusCauchyRiemannSobolevLLift`) is onto the constants
(`TauCeti.finrank_ker_torusCauchyRiemannSobolevL_zero`). For a nonzero sign
character `χ`, lifted to a real linear form `c` with `exp (2π i c ω) = (-1) ^ χ ω` on `L`, the
twisted operator becomes, in the phase frame of `c` (`TauCeti.phaseKernelEquiv`), the periodic
operator `∂bar + π i (c 1 + i c i)` with a constant coefficient, and its realization on `C` is
injective (`TauCeti.ker_torusCauchyRiemannSobolevL_eq_bot_of_signTwisted_ne_zero`).

The cokernels, and with them the index `0` that the Riemann–Roch theorem gives for the trivial line
over a torus, are not computed here.

## Main results

* `TauCeti.exists_eq_const_of_mem_signTwisted_inf_cauchyRiemannKernel_zero`: twisted solutions of
  `∂bar v = 0` are constant.
* `TauCeti.signTwisted_inf_cauchyRiemannKernel_zero_eq_bot`: for a nonzero sign character there is
  no nonzero twisted solution.
* `TauCeti.constLinearEquivSignTwistedZeroInfCauchyRiemannKernelZero`,
  `TauCeti.finrank_signTwisted_zero_inf_cauchyRiemannKernel_zero`: the periodic solutions are the
  constants, of real dimension two.
* `TauCeti.finrank_ker_torusCauchyRiemannSobolevL_zero`: the kernel of the realization of `∂bar` on
  `ℂ ⧸ L` has real dimension two.
* `TauCeti.ker_torusCauchyRiemannSobolevL_eq_bot_of_signTwisted_ne_zero`: the realization of
  `∂bar` twisted by a nonzero sign character, in its phase frame, is injective.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix C.1 (real Cauchy–Riemann operators).
-/

public section

noncomputable section

open Bundle Complex Module
open scoped ENNReal Real

namespace TauCeti

variable {L : Submodule ℤ ℂ} [DiscreteTopology L] [IsZLattice ℝ L]

/-! ### Twisted solutions on the plane -/

/-- **Twisted holomorphic maps are constant.** A real-differentiable map `v : ℂ → ℂ` twisted by a
sign character `χ` of a full lattice `L`, `v (z + ω) = (-1) ^ χ ω v z`, with `∂bar v = 0` is
constant: it is entire, and its modulus is `L`-periodic, hence bounded. -/
theorem exists_eq_const_of_mem_signTwisted_inf_cauchyRiemannKernel_zero
    {χ : L.toAddSubgroup →+ ZMod 2} {v : ℂ → ℂ}
    (hv : v ∈ signTwisted ℝ L.toAddSubgroup.subtype χ ⊓ cauchyRiemannKernel 0 0) :
    ∃ c : ℂ, v = fun _ ↦ c := by
  obtain ⟨htw, hker⟩ := Submodule.mem_inf.1 hv
  obtain ⟨hdiff, hdbar⟩ := mem_cauchyRiemannKernel.1 hker
  have hhol : Differentiable ℂ v := fun z ↦
    (differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero (hdiff z)).2 (by simpa using hdbar z)
  -- The modulus of `v` is `L`-periodic, since the twist only changes the sign.
  refine ⟨v 0, funext fun z ↦ hhol.apply_eq_apply_of_norm_add_eq L (fun z w hw ↦ ?_) z 0⟩
  have hz := mem_signTwisted.1 htw ⟨w, hw⟩ z
  simp only [AddSubgroup.coe_subtype] at hz
  rw [hz]
  rcases Int.units_eq_one_or (hilbertSign (χ ⟨w, hw⟩)) with h | h <;> simp [h]

/-- **No twisted holomorphic maps for a nonzero sign character.** If `χ ≠ 0`, the only
real-differentiable map twisted by `χ` with `∂bar v = 0` is zero: such a map is constant, and a
constant `a` with `a = -a` vanishes. -/
theorem signTwisted_inf_cauchyRiemannKernel_zero_eq_bot {χ : L.toAddSubgroup →+ ZMod 2}
    (hχ : χ ≠ 0) : signTwisted ℝ L.toAddSubgroup.subtype χ ⊓ cauchyRiemannKernel 0 0 = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun v hv ↦ ?_
  obtain ⟨a, rfl⟩ := exists_eq_const_of_mem_signTwisted_inf_cauchyRiemannKernel_zero hv
  obtain ⟨g, hg⟩ : ∃ g, χ g ≠ 0 := by
    by_contra! h
    exact hχ (AddMonoidHom.ext h)
  have hg1 : χ g = 1 := (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ hg
  have h := mem_signTwisted.1 (Submodule.mem_inf.1 hv).1 g 0
  simp only [hg1, hilbertSign_one, Units.neg_smul, one_smul] at h
  funext z
  rw [Pi.zero_apply]
  linear_combination (1 / 2 : ℂ) * h

omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- The constant map `fun _ ↦ a` is a periodic solution of `∂bar v = 0`. -/
private theorem const_mem_signTwisted_zero_inf_cauchyRiemannKernel_zero (a : ℂ) :
    (fun _ : ℂ ↦ a) ∈ signTwisted ℝ L.toAddSubgroup.subtype 0 ⊓ cauchyRiemannKernel 0 0 :=
  Submodule.mem_inf.2 ⟨mem_signTwisted_zero.2 fun _ _ ↦ rfl,
    mem_cauchyRiemannKernel.2 ⟨differentiable_const a, fun _ ↦ by simp⟩⟩

variable (L) in
/-- **The periodic solutions of `∂bar v = 0` are the constants.** The real linear isomorphism from
`ℂ` onto the real-differentiable `L`-periodic maps `v` with `∂bar v = 0`, sending `a` to the
constant map `fun _ ↦ a`; its inverse evaluates at `0`. -/
def constLinearEquivSignTwistedZeroInfCauchyRiemannKernelZero :
    ℂ ≃ₗ[ℝ] ↥(signTwisted ℝ L.toAddSubgroup.subtype 0 ⊓ cauchyRiemannKernel 0 0) where
  toFun a := ⟨fun _ ↦ a, const_mem_signTwisted_zero_inf_cauchyRiemannKernel_zero a⟩
  invFun v := (v : ℂ → ℂ) 0
  left_inv _ := rfl
  right_inv v := by
    obtain ⟨a, ha⟩ := exists_eq_const_of_mem_signTwisted_inf_cauchyRiemannKernel_zero v.property
    exact Subtype.ext (by simp [ha])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `TauCeti.constLinearEquivSignTwistedZeroInfCauchyRiemannKernelZero` sends `a` to the constant
map. -/
@[simp]
theorem coe_constLinearEquivSignTwistedZeroInfCauchyRiemannKernelZero_apply (a : ℂ) :
    (constLinearEquivSignTwistedZeroInfCauchyRiemannKernelZero L a : ℂ → ℂ) = fun _ ↦ a :=
  (rfl)

/-- The inverse of `TauCeti.constLinearEquivSignTwistedZeroInfCauchyRiemannKernelZero` evaluates
at `0`. -/
@[simp]
theorem constLinearEquivSignTwistedZeroInfCauchyRiemannKernelZero_symm_apply
    (v : ↥(signTwisted ℝ L.toAddSubgroup.subtype 0 ⊓ cauchyRiemannKernel 0 0)) :
    (constLinearEquivSignTwistedZeroInfCauchyRiemannKernelZero L).symm v = (v : ℂ → ℂ) 0 :=
  (rfl)

variable (L) in
/-- **The periodic solutions of `∂bar v = 0` form a real plane.** -/
theorem finrank_signTwisted_zero_inf_cauchyRiemannKernel_zero :
    finrank ℝ ↥(signTwisted ℝ L.toAddSubgroup.subtype 0 ⊓ cauchyRiemannKernel 0 0) = 2 := by
  rw [← (constLinearEquivSignTwistedZeroInfCauchyRiemannKernelZero L).finrank_eq,
    Complex.finrank_real_complex]

/-! ### The realizations on the torus -/

section Sobolev

variable (A : FiniteBundleAtlas ℂ (ℂ ⧸ L.toAddSubgroup) ℂ (Trivial (ℂ ⧸ L.toAddSubgroup) ℂ))
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The kernel of `∂bar` on a torus.** For `1 < p`, the realization
`W^{1,p}(ℂ ⧸ L, ℂ) → Lᵖ(ℂ ⧸ L, Λ^{0,1})` of `∂bar` on the trivial line over the torus `ℂ ⧸ L`
has a kernel of real dimension two, that of the constant functions. -/
theorem finrank_ker_torusCauchyRiemannSobolevL_zero (hp : 1 < p) :
    finrank ℝ (torusCauchyRiemannSobolevL A (ν := fun _ ↦ 0) (μ := fun _ ↦ 0) contMDiff_const
      contMDiff_const p).ker = 2 := by
  -- The lift to periodic solutions on the plane is onto, since these are constant, hence `C¹`.
  have hsurj : Function.Surjective
      (kerTorusCauchyRiemannSobolevLLift A (ν := fun _ ↦ 0) (μ := fun _ ↦ 0) contMDiff_const
        contMDiff_const hp) := fun v ↦ by
    refine (mem_range_kerTorusCauchyRiemannSobolevLLift_iff A _ _ hp).2 ?_
    obtain ⟨a, ha⟩ := exists_eq_const_of_mem_signTwisted_inf_cauchyRiemannKernel_zero v.property
    rw [ha]
    exact contDiff_const
  rw [(LinearEquiv.ofBijective _
    ⟨kerTorusCauchyRiemannSobolevLLift_injective A _ _ hp, hsurj⟩).finrank_eq]
  exact finrank_signTwisted_zero_inf_cauchyRiemannKernel_zero L

/-- **The twisted `∂bar`-operators of a torus are injective.** Let `χ` be a nonzero sign character
of `L`, lifted to a real linear form `c` with `exp (2π i c ω) = (-1) ^ χ ω` on `L`. In the phase
frame of `c`, `∂bar` twisted by `χ` is the periodic operator `∂bar + π i (c 1 + i c i)`
(`TauCeti.phaseKernelEquiv`), and for `1 < p` its realization on `ℂ ⧸ L` is injective. -/
theorem ker_torusCauchyRiemannSobolevL_eq_bot_of_signTwisted_ne_zero (c : ℂ →L[ℝ] ℝ)
    {χ : L.toAddSubgroup →+ ZMod 2} (hχ : χ ≠ 0)
    (hc : ∀ g, cexp (2 * π * I * c (L.toAddSubgroup.subtype g)) = ((hilbertSign (χ g) : ℤ) : ℂ))
    (hp : 1 < p) :
    (torusCauchyRiemannSobolevL A (ν := fun _ ↦ π * I * (c 1 + I * c I)) (μ := fun _ ↦ 0)
      contMDiff_const contMDiff_const p).ker = ⊥ :=
  ker_torusCauchyRiemannSobolevL_eq_bot_of_signTwisted A _ _ c hc (ν₀ := 0) (μ₀ := 0)
    (fun _ ↦ by simp) (fun _ ↦ by simp) hp (signTwisted_inf_cauchyRiemannKernel_zero_eq_bot hχ)

end Sobolev

end TauCeti
