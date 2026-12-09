/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Derivatives of theta functions of one variable

Let `D = (B, χ)` be an Appell–Humbert datum for a subgroup `L` of `ℂ`, with factor of automorphy
`e_l (z) = χ (l) exp (B (l, z) + B (l, l) / 2)`. Differentiating the law `f (z + l) = e_l (z) f (z)`
of a theta function `f` of `D` gives `f' (z + l) = e_l (z) (f' (z) + B (l, 1) f (z))`
(`TauCeti.AppellHumbertData.deriv_apply_add_of_mem_thetaSpace`). The correction term `B (l, 1)`
depends only on the form, so for theta functions `f`, `g` of two data whose forms agree at `(l, 1)`
for every period `l`, for instance two data with the same form, the Wronskian `f' g - f g'` is a
theta function of the sum of the data
(`TauCeti.AppellHumbertData.deriv_mul_sub_mul_deriv_mem_thetaSpace_add`). This applies to the
reduced sigma function `σ` of a lattice (`PeriodPair.reducedSigma`) and its translate `θ` by a
point `t` (`PeriodPair.translatedTheta`), whose data differ by the datum of a character and so have
the same form (`TauCeti.AppellHumbertData.form_add_ofAddChar`). Their Wronskian `σ' θ - σ θ'`
enters the degree-three section `G = σ (σ' θ - σ θ') - (a₁ / 2) σ² θ` (`PeriodPair.cubicSection`).

## References

* A. Weil, *Elliptic Functions according to Eisenstein and Kronecker*, Springer, 1976.
-/

public section

open Complex

namespace TauCeti.AppellHumbertData

variable {L : Submodule ℤ ℂ} {D D' : AppellHumbertData L} {f g : ℂ → ℂ}

/-- **The derivative of a theta function** of one variable transforms by
`f' (z + l) = e_l (z) (f' (z) + B (l, 1) f (z))`. -/
theorem deriv_apply_add_of_mem_thetaSpace (hf : f ∈ D.thetaSpace) (l : L) (z : ℂ) :
    deriv f (z + l) = D.factor l z * (deriv f z + D.form l 1 * f z) := by
  have hfac : HasDerivAt (D.factor l) (D.factor l z * D.form l 1) z := by
    have h := (((D.form l).hasDerivAt (x := z)).add_const (D.form l l / 2)).cexp.const_mul
      (D.semichar l : ℂ)
    rw [funext (D.factor_def l)]
    convert h using 1
    beta_reduce
    ring
  have hfun : (fun w ↦ f (w + l)) = D.factor l * f :=
    funext fun w ↦ apply_add_of_mem_thetaSpace hf l w
  rw [← deriv_comp_add_const, hfun,
    (hfac.mul ((differentiable_of_mem_thetaSpace hf) z).hasDerivAt).deriv]
  ring

/-- **The Wronskian of theta functions**: if `f` and `g` are theta functions of one variable for
two data whose forms agree at `(l, 1)` for every period `l`, then `f' g - f g'` is a theta function
of the sum of the data. -/
theorem deriv_mul_sub_mul_deriv_mem_thetaSpace_add (h : ∀ l : L, D.form l 1 = D'.form l 1)
    (hf : f ∈ D.thetaSpace) (hg : g ∈ D'.thetaSpace) :
    deriv f * g - f * deriv g ∈ (D + D').thetaSpace := by
  have hf' := differentiable_of_mem_thetaSpace hf
  have hg' := differentiable_of_mem_thetaSpace hg
  refine (mem_thetaSpace_iff _).mpr ⟨(hf'.deriv.mul hg').sub (hf'.mul hg'.deriv), fun l z ↦ ?_⟩
  simp only [Pi.sub_apply, Pi.mul_apply, deriv_apply_add_of_mem_thetaSpace hf,
    deriv_apply_add_of_mem_thetaSpace hg, apply_add_of_mem_thetaSpace hf,
    apply_add_of_mem_thetaSpace hg, factor_add, h]
  ring

end TauCeti.AppellHumbertData
