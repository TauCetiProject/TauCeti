/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Derivatives of theta functions

Let `D = (B, χ)` be an Appell–Humbert datum for a subgroup `L` of a complex normed space `V`, with
factor of automorphy `e_l (z) = χ (l) exp (B (l, z) + B (l, l) / 2)`. The factor has derivative
`e_l (z) B (l, ·)` in `z` (`TauCeti.AppellHumbertData.hasFDerivAt_factor`), so differentiating
the law `f (z + l) = e_l (z) f (z)` of a theta function `f` of `D` in a direction `v` gives
`f' (z + l) v = e_l (z) (f' (z) v + B (l, v) f (z))`
(`TauCeti.AppellHumbertData.fderiv_apply_add_of_mem_thetaSpace`). The correction term `B (l, v)`
depends only on the form, so for theta functions `f`, `g` of two data whose forms agree at `(l, v)`
for every period `l`, for instance two data with the same form, the directional Wronskian
`f' v g - f g' v` is a theta function of the sum of the data when `V` is finite-dimensional
(`TauCeti.AppellHumbertData.fderiv_mul_sub_mul_fderiv_mem_thetaSpace_add`). For `V = ℂ` and
`v = 1` these are the laws `f' (z + l) = e_l (z) (f' (z) + B (l, 1) f (z))` and
`f' g - f g' ∈ Θ (D + D')` (`TauCeti.AppellHumbertData.deriv_apply_add_of_mem_thetaSpace`,
`TauCeti.AppellHumbertData.deriv_mul_sub_mul_deriv_mem_thetaSpace_add`).

The one-variable Wronskian applies to the reduced sigma function `σ` of a lattice `Λ`
(`PeriodPair.reducedSigma`) and to `θ = PeriodPair.translatedTheta`, the twisted translate of `σ`
by a point `t`, normalized to `θ (0) = 1` when `t ∉ Λ`. The data of `σ` and `θ` differ by the
datum of a character and so have the same form (`TauCeti.AppellHumbertData.form_add_ofAddChar`).
So `σ' θ - σ θ'` is a theta function, and so is the degree-three section
`G = σ (σ' θ - σ θ') - (a₁ / 2) σ² θ` (`PeriodPair.cubicSection`), of degree three as soon as
`2 t ∈ Λ` (`PeriodPair.cubicSection_mem_thetaSpace`).

## References

* A. Weil, *Elliptic Functions according to Eisenstein and Kronecker*, Springer, 1976.
* The one-variable derivative law at a zero of a theta function is
  `New.CMLattice.deriv_add_of_mem_sections` in `Lib/CM/Sigma/ThetaSections.lean` of the folder
  `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207 (Apache 2.0, Copyright 2026 Anthropic, PBC);
  `TauCeti.AppellHumbertData.fderiv_apply_add_of_mem_thetaSpace` generalizes it to every point
  and every direction.
* The one-variable derivative law and the Wronskian lemma, with their proofs, come from the closed
  Tau Ceti pull request https://github.com/TauCetiProject/TauCeti/pull/48472.
-/

public section

open Complex

namespace TauCeti.AppellHumbertData

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}
  {D D' : AppellHumbertData L} {f g : V → ℂ}

/-- The factor of automorphy `e_l (z) = χ (l) exp (B (l, z) + B (l, l) / 2)` has derivative
`e_l (z) B (l, ·)` in `z`. -/
theorem hasFDerivAt_factor (D : AppellHumbertData L) (l : L) (z : V) :
    HasFDerivAt (D.factor l) (D.factor l z • D.form l) z := by
  have h := (((D.form l).hasFDerivAt (x := z)).add_const (D.form l l / 2)).cexp.const_mul
    (D.semichar l : ℂ)
  simp only [smul_smul, ← factor_def] at h
  exact h

/-- The factor of automorphy of a datum on `ℂ` has derivative `e_l (z) B (l, 1)`. -/
theorem hasDerivAt_factor {L : Submodule ℤ ℂ} (D : AppellHumbertData L) (l : L) (z : ℂ) :
    HasDerivAt (D.factor l) (D.factor l z * D.form l 1) z := by
  simpa using (D.hasFDerivAt_factor l z).hasDerivAt

/-- **The derivative of a theta function** transforms by
`f' (z + l) v = e_l (z) (f' (z) v + B (l, v) f (z))`. -/
theorem fderiv_apply_add_of_mem_thetaSpace (hf : f ∈ D.thetaSpace) (l : L) (z v : V) :
    fderiv ℂ f (z + l) v = D.factor l z * (fderiv ℂ f z v + D.form l v * f z) := by
  have hfun : (fun w ↦ f (w + l)) = fun w ↦ D.factor l w * f w :=
    funext fun w ↦ apply_add_of_mem_thetaSpace hf l w
  rw [← fderiv_comp_add_right, hfun,
    ((D.hasFDerivAt_factor l z).fun_mul
      ((differentiable_of_mem_thetaSpace hf) z).hasFDerivAt).fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-- **The derivative of a theta function** of one variable transforms by
`f' (z + l) = e_l (z) (f' (z) + B (l, 1) f (z))`. -/
theorem deriv_apply_add_of_mem_thetaSpace {L : Submodule ℤ ℂ} {D : AppellHumbertData L}
    {f : ℂ → ℂ} (hf : f ∈ D.thetaSpace) (l : L) (z : ℂ) :
    deriv f (z + l) = D.factor l z * (deriv f z + D.form l 1 * f z) := by
  simpa only [fderiv_apply_one_eq_deriv] using fderiv_apply_add_of_mem_thetaSpace hf l z 1

/-- **The directional Wronskian of theta functions**: if `f` and `g` are theta functions on a
finite-dimensional space for two data whose forms agree at `(l, v)` for every period `l`, then
`f' v g - f g' v` is a theta function of the sum of the data. -/
theorem fderiv_mul_sub_mul_fderiv_mem_thetaSpace_add [FiniteDimensional ℂ V] {v : V}
    (h : ∀ l : L, D.form l v = D'.form l v) (hf : f ∈ D.thetaSpace) (hg : g ∈ D'.thetaSpace) :
    (fun z ↦ fderiv ℂ f z v * g z - f z * fderiv ℂ g z v) ∈ (D + D').thetaSpace := by
  have hf' := differentiable_of_mem_thetaSpace hf
  have hg' := differentiable_of_mem_thetaSpace hg
  have hf'' := hf'.fderiv_of_finiteDimensional
  have hg'' := hg'.fderiv_of_finiteDimensional
  refine (mem_thetaSpace_iff _).mpr ⟨by fun_prop, fun l z ↦ ?_⟩
  simp only [fderiv_apply_add_of_mem_thetaSpace hf, fderiv_apply_add_of_mem_thetaSpace hg,
    apply_add_of_mem_thetaSpace hf, apply_add_of_mem_thetaSpace hg, factor_add, h]
  ring

/-- **The Wronskian of theta functions** of one variable: if `f` and `g` are theta functions for
two data whose forms agree at `(l, 1)` for every period `l`, then `f' g - f g'` is a theta function
of the sum of the data. -/
theorem deriv_mul_sub_mul_deriv_mem_thetaSpace_add {L : Submodule ℤ ℂ}
    {D D' : AppellHumbertData L} {f g : ℂ → ℂ} (h : ∀ l : L, D.form l 1 = D'.form l 1)
    (hf : f ∈ D.thetaSpace) (hg : g ∈ D'.thetaSpace) :
    deriv f * g - f * deriv g ∈ (D + D').thetaSpace := by
  simpa only [fderiv_apply_one_eq_deriv, Pi.sub_def, Pi.mul_def] using
    fderiv_mul_sub_mul_fderiv_mem_thetaSpace_add (v := 1) h hf hg

end TauCeti.AppellHumbertData
