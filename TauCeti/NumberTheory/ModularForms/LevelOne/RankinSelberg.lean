/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.Eigenbasis
public import TauCeti.NumberTheory.ModularForms.Petersson.RankinSelberg

/-!
# The Rankin–Selberg residue at level one

For a cusp form `f ∈ S_k(SL₂(ℤ))` put
$$I(s) = \int_{0 \le \operatorname{Re}\tau < 1}
  |f(\tau)|^2 (\operatorname{Im}\tau)^{k+s}\, d\mu(\tau),$$
where `dμ = dx dy / y²` is the hyperbolic measure on `ℍ`. This file proves
$$\lim_{s \to 1^+} (s - 1)\, I(s)
  = \frac{3}{\pi} \operatorname{Re}\langle f, f \rangle_{\mathcal D},$$
where `⟨f, f⟩_𝒟 = CuspForm.peterssonInnerFd f f` integrates `|f(τ)|² (Im τ)^k` over the standard
fundamental domain `𝒟` of `SL₂(ℤ)`, of hyperbolic area `π / 3`. No Hecke hypothesis is needed.

This is the level-one case of the Rankin–Selberg residue formula
`CuspForm.tendsto_sub_one_mul_setIntegral_norm_sq_mul_im` for `S_k(Γ₁(N), χ)`. At level one the
subgroup `Γ₁(1)` is all of `SL₂(ℤ)` (`CongruenceSubgroup.Gamma1_one_top`), every form has trivial
nebentypus (`CuspForm.mem_cuspFormCharSpace_one_level_one`), the index `[SL₂(ℤ) : Γ₁(1)·{±I}]` is
one, and the coset sum defining the Petersson product `CuspForm.peterssonInnerCosets` has the single
term `peterssonInnerFd` (`CuspForm.peterssonInnerCosets_eq_peterssonInnerFd_of_withCenter_eq_top`).

Combined with the Mellin evaluation of `I(s)` through the `q`-expansion of `f`, this residue is what
expresses the Petersson norm of a level-one eigenform through the value at `s = 1` of its adjoint
`L`-function.

## Main results

* `CuspForm.peterssonInnerCosets_Gamma1_one`: the Petersson product of two `Γ₁(1)` cusp forms is
  their pairing over `𝒟`.
* `CuspForm.tendsto_sub_one_mul_setIntegral_norm_sq_mul_im_levelOne`: the Rankin–Selberg residue
  formula for `S_k(SL₂(ℤ))`.

## References

* D. Bump, *Automorphic Forms and Representations* (1997), §1.6.
* H. Iwaniec, *Spectral Methods of Automorphic Forms* (2002), Chapter 3.
-/

public section

open MeasureTheory Filter Topology Real UpperHalfPlane ModularGroup CongruenceSubgroup TauCeti
open Matrix.SpecialLinearGroup (mapGL)
open TauCeti.ModularGroup (unitVerticalStrip)
open scoped MatrixGroups ModularForm

namespace CuspForm

variable {k : ℤ}

/-- **The Petersson product at level `Γ₁(1)` is the pairing over `𝒟`**: since `Γ₁(1) = SL₂(ℤ)`,
the coset sum defining `peterssonInnerCosets` has a single term. -/
theorem peterssonInnerCosets_Gamma1_one (f g : CuspForm ((Gamma1 1).map (mapGL ℝ)) k) :
    peterssonInnerCosets f g = peterssonInnerFd f g :=
  peterssonInnerCosets_eq_peterssonInnerFd_of_withCenter_eq_top
    (top_unique (Gamma1_one_top ▸ (Gamma1 1).le_withCenter)) f g

/-- **Rankin–Selberg residue formula at level one**: for `f ∈ S_k(SL₂(ℤ))`,
$$\lim_{s \to 1^+} (s - 1) \int_{0 \le \operatorname{Re}\tau < 1}
    |f(\tau)|^2 (\operatorname{Im}\tau)^{k + s}\, d\mu(\tau)
  = \frac{3}{\pi} \operatorname{Re}\langle f, f \rangle_{\mathcal D},$$
the integral being against the hyperbolic measure `dx dy / y²`, and `⟨f, f⟩_𝒟` the integral of
`|f(τ)|² (Im τ)^k` over the standard fundamental domain `𝒟` (`peterssonInnerFd`). The pairing
`peterssonInnerFd f f` is real (`peterssonInnerFd_self_im`), so its real part determines it. -/
theorem tendsto_sub_one_mul_setIntegral_norm_sq_mul_im_levelOne (f : CuspForm 𝒮ℒ k) :
    Tendsto
      (fun s : ℝ ↦ (s - 1) * ∫ τ in unitVerticalStrip, ‖f τ‖ ^ 2 * τ.im ^ k * τ.im ^ s)
      (𝓝[>] 1) (𝓝 (3 / π * (peterssonInnerFd f f).re)) := by
  let F := (cuspFormGamma1OneEquiv k).symm f
  have hidx : (Gamma1 1).withCenter.index = 1 := by
    simp [Gamma1_one_top, Subgroup.withCenter_def]
  have h := tendsto_sub_one_mul_setIntegral_norm_sq_mul_im F.mem_cuspFormCharSpace_one_level_one
  rw [hidx, Nat.cast_one, mul_one, peterssonInnerCosets_Gamma1_one] at h
  simpa only [F, coe_cuspFormGamma1OneEquiv_symm_apply, peterssonInnerFd_def] using h

end CuspForm
