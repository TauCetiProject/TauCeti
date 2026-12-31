/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import TauCeti.Analysis.Calculus.Bilinear
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.Topology.Algebra.Module.BilinearForm
import TauCeti.GroupTheory.QuotientGroup.LiftPeriodic
import TauCeti.LinearAlgebra.BilinearForm.Dual.Integral

/-!
# Appell–Humbert data and their factors of automorphy

Let `V` be a complex normed space and `L ⊆ V` an additive subgroup (for a complex torus `V ⧸ L`,
the period lattice). An Appell–Humbert datum `D` for `L` (`TauCeti.AppellHumbertData`) consists of

* a continuous form `B (u, z)` on `V`, real linear in `u` and complex linear in `z`, whose real part
  is symmetric, and
* a map `χ : L → U(1)` that is a semicharacter for the Riemann form
  `E (u, v) = Im (B (v, u) - B (u, v)) / (2π)` of `B`:
  `χ (l + m) = exp (π i E (l, m)) χ (l) χ (m)`.

Its factor of automorphy is `e_l (z) = χ (l) exp (B (l, z) + B (l, l) / 2)`, and its theta functions
(`TauCeti.AppellHumbertData.thetaSpace`) are the entire functions `f` with
`f (z + l) = e_l (z) f (z)` for `l ∈ L`. When `V` is finite-dimensional and `L` is a full lattice,
these identify with the holomorphic sections of the line bundle on the complex torus `V ⧸ L`
that `e` defines. The geometric interpretations below assume these classical hypotheses;
the analytic definitions and results do not require them.

The semicharacter law forces `E` to be integral on `L`
(`TauCeti.AppellHumbertData.exists_riemannForm_eq_intCast`), so it reads
`χ (l + m) = (-1) ^ E (l, m) χ (l) χ (m)`, and it makes `e` a cocycle:
`e_(l + m) (z) = e_l (z + m) e_m (z)` (`TauCeti.AppellHumbertData.factor_cocycle`).

**Hermitian data.** For a Hermitian form `H` on `V`, complex linear in the first variable, with
`E = Im H` integral on `L`, and a semicharacter `α : L → U(1)` with
`α (l + m) = (-1) ^ E (l, m) α (l) α (m)`, the form `B (u, z) = π H (z, u)` gives an Appell–Humbert
datum (`TauCeti.AppellHumbertData.ofHermitian`) whose Riemann form is `Im H` and whose factor of
automorphy is the classical `α (l) exp (π H (z, l) + π H (l, l) / 2)`
(`TauCeti.AppellHumbertData.factor_ofHermitian`). Every datum differs from a Hermitian one by a
complex bilinear symmetric part of `B` (`TauCeti.AppellHumbertData.toHermitian`), which changes the
factor by the coboundary of a quadratic exponential
(`TauCeti.AppellHumbertData.differentiable_exp_and_automorphyFactor_eq_changeFrame`).
Correspondingly, multiplication by `exp ((B' (z, z) - B (z, z)) / 2)` identifies the theta functions
of two data with the same Riemann form and semicharacter
(`TauCeti.AppellHumbertData.exp_mul_mem_thetaSpace`). This is why `B` is not required to be
Hermitian: the classical factors used to write theta functions as Fourier series are of this more
general shape.

**The canonical multiplier.** For a form `B` with Riemann form `E` and a complex linear
endomorphism `b` of `V` with `E (b u, w) + E (u, b w) = E (u, w)` and `E (b l, m)` integral on `L`,
the canonical multiplier `χ_b (l) = exp (πi E (l, b l))` is a semicharacter for `B`, which gives the
datum `(B, χ_b)` (`TauCeti.AppellHumbertData.ofCanonicalSemichar`).
Its values satisfy `χ_b (l)² = 1`
(`TauCeti.AppellHumbertData.semichar_ofCanonicalSemichar_apply_sq_eq_one`).

The data form an additive group (`B` adds, `χ` multiplies), which corresponds to the tensor product
of line bundles; on theta functions, products and powers land in the theta functions of the sum
and of the multiple (`TauCeti.AppellHumbertData.mul_mem_thetaSpace_add`,
`TauCeti.AppellHumbertData.pow_mem_thetaSpace_nsmul`), and the inverse of a nowhere-vanishing
theta function is one of the negative (`TauCeti.AppellHumbertData.inv_mem_thetaSpace_neg`).

The convention for `H`, complex linear in the first variable with `E = Im H`, is that of
`TauCeti.AlmostComplexStructure.RiemannForm.hermitian`, which builds `H` from an integral
Riemann form on the realification of a lattice. Here `V` is a complex normed space and `L` a
subgroup of it, the carrier on which theta functions are holomorphic functions. For `V = ℂ`, the
lattice `ℤ + τℤ` with `Im τ ≠ 0` and an integer `k`, the level-`k` factor `TauCeti.thetaFactor` of
`TauCeti.Analysis.Complex.ThetaLine.Basic` has this shape, with
`B (l, z) = -2πik (Im l / Im τ) z`; this comparison is not formalized here.

## Main declarations

* `TauCeti.AppellHumbertData`: Appell–Humbert data for a subgroup `L`.
* `ContinuousLinearMap.riemannForm`: the Riemann form `E` of a continuous `(ℝ, ℂ)`-bilinear form,
  as a real linear map in the form and bounded by `‖B‖ ‖u‖ ‖v‖ / π`
  (`ContinuousLinearMap.abs_riemannForm_le`); if the real part of `B` is symmetric, then
  `E (i u, v) = E (i v, u)` (`ContinuousLinearMap.riemannForm_I_smul_comm`).
* `ContinuousLinearMap.circleExp_riemannForm_eq_of_sub_mem`: for `w` in the dual of a subgroup
  `L`, `exp (2πi E (a, w))` only depends on `a` modulo `L`; with
  `ContinuousLinearMap.circleExp_riemannForm_eq_one_of_mem_dualSubmodule` and
  `ContinuousLinearMap.circleExp_riemannForm_pow_eq_one_of_nsmul_mem`, from the integrality of a
  bilinear form on a subgroup and its dual
  (`LinearMap.BilinForm.exists_apply_eq_intCast_of_mem_dualSubmodule`, in
  `TauCeti.LinearAlgebra.BilinearForm.Dual.Integral`).
* `ContinuousLinearMap.pullbackForm`: the pull-back `(u, w) ↦ B (g u, g w)` of a form along a
  continuous complex linear map `g : V →L[ℂ] W`, additive in the form
  (`ContinuousLinearMap.pullbackForm_add`) and contravariant in `g`
  (`ContinuousLinearMap.pullbackForm_comp`), whose Riemann form is the pull-back of `E`
  (`ContinuousLinearMap.riemannForm_pullbackForm`).
* `TauCeti.AppellHumbertData.riemannForm`: the Riemann form `E` of a datum, as an additive
  homomorphism in the datum.
* `TauCeti.AppellHumbertData.factor`: the factor of automorphy `e_l (z)`.
* `TauCeti.AppellHumbertData.factor_cocycle`: the cocycle law.
* `TauCeti.AppellHumbertData.tsum_factor_inv_mul_add`: the translation law of a series
  `∑_l e_l (z)⁻¹ h (z + l)` of translates, for any function `h`.
* `TauCeti.AppellHumbertData.le_dualSubmodule`: `E` is integral on `L`.
* `TauCeti.AppellHumbertData.torusChar`: for `l ∈ L`, the character `x ↦ exp (2πi E (l, x))` of
  the torus `V ⧸ L`.
* `TauCeti.AppellHumbertData.thetaSpace`: the theta functions of a datum.
* `TauCeti.AppellHumbertData.ofHermitian`: the datum of a Hermitian form and a semicharacter.
* `TauCeti.AppellHumbertData.ofCanonicalSemichar`: the datum of a form and its canonical
  multiplier.

## Provenance

`TauCeti.AppellHumbertData`, `TauCeti.AppellHumbertData.riemannForm` (with `riemannForm_apply`,
`riemannForm_self`, `riemannForm_swap`, `form_sub_form`), `TauCeti.AppellHumbertData.thetaSpace`
(with `mem_thetaSpace_iff`, `differentiable_of_mem_thetaSpace`, `apply_add_of_mem_thetaSpace`),
`TauCeti.AppellHumbertData.le_dualSubmodule`, `TauCeti.AppellHumbertData.exp_mul_mem_thetaSpace`,
the sum, negative and multiples of data,
`TauCeti.AppellHumbertData.mul_mem_thetaSpace_add` and
`TauCeti.AppellHumbertData.pow_mem_thetaSpace_nsmul` are adapted from `New.IsAppellHumbert`,
`New.RealComplexForm.riemannForm`, `New.riemannForm_def`, `New.riemannForm_self`,
`New.riemannForm_swap`, `New.IsAppellHumbert.sub_eq_riemannForm`,
`New.RealComplexForm.thetaSpace`, `New.mem_thetaSpace_iff`, `New.differentiable_of_mem_thetaSpace`,
`New.apply_add_of_mem_thetaSpace`, `New.IsAppellHumbert.le_dualLattice`,
`New.IsAppellHumbert.exp_mul_mem_thetaSpace`,
`New.IsAppellHumbert.add`, `New.IsAppellHumbert.neg`, `New.IsAppellHumbert.nsmul`,
`New.thetaSpace.mul` and `New.thetaSpace.pow` (file
`src/Lib/Shimura/ComplexTheta/AppellHumbertData.lean`) in grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC). The Riemann form here is the negative of the source's,
so that `E = Im H`, and the semicharacter is a map
`L → U(1)` rather than a function on `V` of modulus one on `L`. The bundled datum and its group
structure, the cocycle law `TauCeti.AppellHumbertData.factor_cocycle`, the integrality
statement in `(-1) ^ E` form and the Hermitian constructor
`TauCeti.AppellHumbertData.ofHermitian` are new here.
`TauCeti.AppellHumbertData.ofCanonicalSemichar` is adapted from `New.ThetaTori.canonicalMultiplier`
and `New.ThetaTori.isAppellHumbert_canonicalMultiplier` (file
`src/Lib/Shimura/ComplexTheta/DimensionFormula.lean`) in grh-lean, at the same commit; the
semicharacter is stated with the Riemann form `E = Im H` and as a map `L → U(1)`.
`TauCeti.AppellHumbertData.comp_two_smul_pow_mem_thetaSpace` is adapted from the proof of
`New.ThetaTori.bddAbove_of_mem_sizes` (file `src/Lib/Shimura/GoodReduction/TorsionSizes.lean`) in
grh-lean, at the same commit.
`TauCeti.AppellHumbertData.apply_coe_eq_zero_of_mem_thetaSpace` is adapted from
`New.theta_eq_zero_of_mem_lattice` (file `src/Lib/CM/Sigma/Basic.lean`) in grh-lean, at the same
commit. There it is stated for the Hermitian form of a period pair in `ℂ`; here it holds for every
Appell–Humbert datum.

## References

* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, 2nd ed., Grundlehren 302, Springer, 2004,
  Chapter 2 (factors of automorphy, the Appell–Humbert theorem) and Chapter 3 (canonical and
  classical factors).
* D. Mumford, *Abelian Varieties*, Tata Institute of Fundamental Research, 1970, Chapter I, §2
  (line bundles on a complex torus, the Appell–Humbert theorem).
-/

public section

open Complex
open scoped Real ComplexConjugate

namespace ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-! ### The Riemann form of a continuous `(ℝ, ℂ)`-bilinear form -/

/-- The **Riemann form** `E (u, v) = Im (B (v, u) - B (u, v)) / (2π)` associated to a continuous
`(ℝ, ℂ)`-bilinear form `B : V →L[ℝ] V →L[ℂ] ℂ`, an alternating real bilinear form on `V`. It is
real linear in `B`. -/
noncomputable def riemannForm : (V →L[ℝ] V →L[ℂ] ℂ) →ₗ[ℝ] LinearMap.BilinForm ℝ V where
  toFun B :=
    let F : V →ₗ[ℝ] V →ₗ[ℝ] ℂ :=
      ContinuousLinearMap.toLinearMap₁₂
        ((ContinuousLinearMap.restrictScalarsL ℂ V ℂ ℝ ℝ).comp B)
    (2 * π)⁻¹ • (F.flip - F).compr₂ Complex.imLm
  map_add' B B' := by
    ext u v
    simp
    ring
  map_smul' r B := by
    ext u v
    simp
    ring

/-- The defining formula `E (u, v) = Im (B (v, u) - B (u, v)) / (2π)` of
`ContinuousLinearMap.riemannForm`. -/
theorem riemannForm_apply (B : V →L[ℝ] V →L[ℂ] ℂ) (u v : V) :
    B.riemannForm u v = (B v u - B u v).im / (2 * π) := by
  simp [riemannForm, div_eq_inv_mul]

/-- The Riemann form of a continuous `(ℝ, ℂ)`-bilinear form is alternating. -/
@[simp]
theorem riemannForm_self (B : V →L[ℝ] V →L[ℂ] ℂ) (u : V) : B.riemannForm u u = 0 := by
  simp [riemannForm_apply]

/-- The Riemann form of a continuous `(ℝ, ℂ)`-bilinear form is antisymmetric. -/
theorem riemannForm_swap (B : V →L[ℝ] V →L[ℂ] ℂ) (u v : V) :
    B.riemannForm v u = -B.riemannForm u v := by
  simp only [riemannForm_apply, ← neg_div, ← Complex.neg_im, neg_sub]

/-- If the real part of `B` is symmetric, then so is the real bilinear form `(u, v) ↦ E (i u, v)`
of the Riemann form `E` of `B`: `E (i u, v) = E (i v, u)`. -/
theorem riemannForm_I_smul_comm (B : V →L[ℝ] V →L[ℂ] ℂ) (hB : ∀ u v, (B u v).re = (B v u).re)
    (u v : V) : B.riemannForm (I • u) v = B.riemannForm (I • v) u := by
  -- `Im B (i u, v) = Im B (i v, u)`, from `Re B (i u, i v) = Re B (i v, i u)`
  have h := hB (I • u) (I • v)
  simp only [ContinuousLinearMap.map_smul, smul_eq_mul, I_mul_re, neg_inj] at h
  simp only [riemannForm_apply, ContinuousLinearMap.map_smul, smul_eq_mul, sub_im, I_mul_im,
    hB u v, h]

/-- The Riemann form is bounded by the operator norm: `|E (u, v)| ≤ ‖B‖ ‖u‖ ‖v‖ / π`. -/
theorem abs_riemannForm_le (B : V →L[ℝ] V →L[ℂ] ℂ) (u v : V) :
    |B.riemannForm u v| ≤ ‖B‖ * ‖u‖ * ‖v‖ / π := by
  rw [riemannForm_apply, abs_div, abs_of_pos Real.two_pi_pos, div_le_div_iff₀ Real.two_pi_pos
    Real.pi_pos]
  have h1 : ‖B v u‖ ≤ ‖B‖ * ‖u‖ * ‖v‖ := by
    rw [mul_right_comm]
    exact (B v).le_of_opNorm_le (B.le_opNorm v) u
  have h2 : ‖B u v‖ ≤ ‖B‖ * ‖u‖ * ‖v‖ := (B u).le_of_opNorm_le (B.le_opNorm u) v
  have h3 := (Complex.abs_im_le_norm (B v u - B u v)).trans (norm_sub_le _ _)
  nlinarith [Real.pi_pos]

/-! ### Phases of the Riemann form on a subgroup and its dual -/

/-- For `a` in the dual of a subgroup `L ⊆ V` for the Riemann form `E` of `B` and `l ∈ L`,
`exp (2πi E (a, l)) = 1`, as `E (a, l)` is an integer. -/
theorem circleExp_riemannForm_eq_one_of_mem_dualSubmodule (B : V →L[ℝ] V →L[ℂ] ℂ)
    {L : Submodule ℤ V} {a l : V} (ha : a ∈ B.riemannForm.dualSubmodule L) (hl : l ∈ L) :
    Circle.exp (2 * π * B.riemannForm a l) = 1 := by
  obtain ⟨k, hk⟩ := LinearMap.BilinForm.exists_apply_eq_intCast_of_mem_dualSubmodule ha hl
  rw [hk, Circle.exp_two_pi_mul_int]

/-- For `w` in the dual of a subgroup `L ⊆ V` for the Riemann form `E` of `B`,
`exp (2πi E (a, w))` only depends on `a` modulo `L`. -/
theorem circleExp_riemannForm_eq_of_sub_mem (B : V →L[ℝ] V →L[ℂ] ℂ) {L : Submodule ℤ V}
    {a a' w : V} (hw : w ∈ B.riemannForm.dualSubmodule L) (h : a - a' ∈ L) :
    Circle.exp (2 * π * B.riemannForm a w) = Circle.exp (2 * π * B.riemannForm a' w) := by
  -- `E (a, w) = E (a', w) - E (w, a - a')`, and `exp (2πi E (w, a - a')) = 1`
  have hsub : B.riemannForm a w = B.riemannForm a' w - B.riemannForm w (a - a') := by
    rw [map_sub, B.riemannForm_swap w a, B.riemannForm_swap w a']
    ring
  rw [hsub, mul_sub, Circle.exp_sub, B.circleExp_riemannForm_eq_one_of_mem_dualSubmodule hw h,
    div_one]

/-- For `w` in the dual of a subgroup `L ⊆ V` for the Riemann form `E` of `B` and `N • a ∈ L`,
`exp (2πi E (a, w))` is an `N`-th root of unity. -/
theorem circleExp_riemannForm_pow_eq_one_of_nsmul_mem (B : V →L[ℝ] V →L[ℂ] ℂ)
    {L : Submodule ℤ V} {a w : V} {N : ℕ} (hw : w ∈ B.riemannForm.dualSubmodule L)
    (ha : N • a ∈ L) : Circle.exp (2 * π * B.riemannForm a w) ^ N = 1 := by
  -- `N (2π E (a, w)) = -2π E (w, N a)`, and `exp (2πi E (w, N a)) = 1`
  have hN : N • (2 * π * B.riemannForm a w) = -(2 * π * B.riemannForm w (N • a)) := by
    rw [B.riemannForm_swap (N • a), map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, nsmul_eq_mul]
    ring
  rw [← Circle.exp_nsmul, hN, Circle.exp_neg,
    B.circleExp_riemannForm_eq_one_of_mem_dualSubmodule hw ha, inv_one]

/-! `simp` does not rewrite `riemannForm (B - B')`, `riemannForm (-B)` or `riemannForm (n • B)` by
`map_sub`, `map_neg` or `map_nsmul`: the subtraction, negation and `ℕ`-action on
`V →L[ℝ] V →L[ℂ] ℂ` are not reducibly the ones of its additive group, so these three are stated
separately. `riemannForm_nsmul` is not `simp`: on `riemannForm (n • B)` the simplifier times out
synthesizing `AddCommMonoid (V →L[ℝ] V →L[ℂ] ℂ)`, so the lemma is for `rw` and `simp only`. -/

/-- The Riemann form of a negative form is the negative Riemann form. -/
@[simp]
theorem riemannForm_neg (B : V →L[ℝ] V →L[ℂ] ℂ) : (-B).riemannForm = -B.riemannForm :=
  map_neg riemannForm B

/-- The Riemann form of a difference of forms is the difference of the Riemann forms. -/
@[simp]
theorem riemannForm_sub (B B' : V →L[ℝ] V →L[ℂ] ℂ) :
    (B - B').riemannForm = B.riemannForm - B'.riemannForm :=
  map_sub riemannForm B B'

/-- The Riemann form of a natural multiple of a form is the same multiple of the Riemann form. -/
theorem riemannForm_nsmul (n : ℕ) (B : V →L[ℝ] V →L[ℂ] ℂ) :
    (n • B).riemannForm = n • B.riemannForm :=
  map_nsmul riemannForm n B

/-! ### Pull-back of a continuous `(ℝ, ℂ)`-bilinear form -/

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The **pull-back** `(u, w) ↦ B (g u, g w)` of a continuous `(ℝ, ℂ)`-bilinear form `B` along a
continuous complex linear map `g`. -/
noncomputable def pullbackForm (B : W →L[ℝ] W →L[ℂ] ℂ) (g : V →L[ℂ] W) : V →L[ℝ] V →L[ℂ] ℂ :=
  ((ContinuousLinearMap.precomp ℂ g).restrictScalars ℝ).comp (B.comp (g.restrictScalars ℝ))

/-- The defining formula of the pull-back of a form. -/
@[simp]
theorem pullbackForm_apply (B : W →L[ℝ] W →L[ℂ] ℂ) (g : V →L[ℂ] W) (u w : V) :
    B.pullbackForm g u w = B (g u) (g w) := (rfl)

/-- The pull-back of the zero form is zero. -/
@[simp]
theorem pullbackForm_zero (g : V →L[ℂ] W) : (0 : W →L[ℝ] W →L[ℂ] ℂ).pullbackForm g = 0 := by
  ext u w
  simp

/-- Pull-back is additive in the form. -/
@[simp]
theorem pullbackForm_add (B B' : W →L[ℝ] W →L[ℂ] ℂ) (g : V →L[ℂ] W) :
    (B + B').pullbackForm g = B.pullbackForm g + B'.pullbackForm g := by
  ext u w
  simp

/-- Pull-back commutes with subtraction of forms. -/
@[simp]
theorem pullbackForm_sub (B B' : W →L[ℝ] W →L[ℂ] ℂ) (g : V →L[ℂ] W) :
    (B - B').pullbackForm g = B.pullbackForm g - B'.pullbackForm g := by
  ext u w
  simp

/-- Pull-back commutes with natural multiples of forms. -/
@[simp]
theorem pullbackForm_nsmul (n : ℕ) (B : W →L[ℝ] W →L[ℂ] ℂ) (g : V →L[ℂ] W) :
    (n • B).pullbackForm g = n • B.pullbackForm g := by
  ext u w
  simp

/-- The pull-back along the identity is the form itself. -/
@[simp]
theorem pullbackForm_id (B : V →L[ℝ] V →L[ℂ] ℂ) : B.pullbackForm (.id ℂ V) = B := by
  ext u w
  simp

/-- The pull-back along the zero map is zero. -/
@[simp]
theorem pullbackForm_zero_map (B : W →L[ℝ] W →L[ℂ] ℂ) : B.pullbackForm (0 : V →L[ℂ] W) = 0 := by
  ext u w
  simp

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]

/-- Pull-back along a composition is the iterated pull-back. -/
theorem pullbackForm_comp (B : U →L[ℝ] U →L[ℂ] ℂ) (g : W →L[ℂ] U) (g' : V →L[ℂ] W) :
    B.pullbackForm (g.comp g') = (B.pullbackForm g).pullbackForm g' := by
  ext u w
  simp

/-- The Riemann form of the pull-back of a form is the pull-back of its Riemann form. -/
@[simp]
theorem riemannForm_pullbackForm (B : W →L[ℝ] W →L[ℂ] ℂ) (g : V →L[ℂ] W) (u w : V) :
    (B.pullbackForm g).riemannForm u w = B.riemannForm (g u) (g w) := by
  simp only [riemannForm_apply, pullbackForm_apply]

end ContinuousLinearMap

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}

variable (L) in
/-- **Appell–Humbert data** for a subgroup `L` of a complex normed space `V`: a continuous form
`B (u, z)` (`form`), real linear in `u` and complex linear in `z`, with symmetric real part, and a
semicharacter `χ : L → U(1)` (`semichar`) for the Riemann form
`E (u, v) = Im (B (v, u) - B (u, v)) / (2π)` of `B`, that is
`χ (l + m) = exp (π i E (l, m)) χ (l) χ (m)`. The factor of automorphy of the datum is
`χ (l) exp (B (l, z) + B (l, l) / 2)` (`TauCeti.AppellHumbertData.factor`). -/
@[ext]
structure AppellHumbertData where
  /-- The form `B (u, z)`, real linear in `u` and complex linear in `z`. -/
  form : V →L[ℝ] V →L[ℂ] ℂ
  /-- The real part of `B` is symmetric. -/
  re_form_comm (u v : V) : (form u v).re = (form v u).re
  /-- The semicharacter `χ : L → U(1)`. -/
  semichar : L → Circle
  /-- The semicharacter law `χ (l + m) = exp (π i E (l, m)) χ (l) χ (m)`, where
  `π E (l, m) = Im (B (m, l) - B (l, m)) / 2`. -/
  semichar_add_eq_circleExp_mul_mul (l m : L) :
    semichar (l + m) = Circle.exp ((form m l - form l m).im / 2) * semichar l * semichar m

namespace AppellHumbertData

variable (D D' : AppellHumbertData L)

/-! ### The group of Appell–Humbert data -/

/-- The datum with `B = 0` and `χ = 1`, whose factor of automorphy is `1`. -/
noncomputable instance : Zero (AppellHumbertData L) where
  zero :=
    { form := 0
      re_form_comm _ _ := rfl
      semichar := 1
      semichar_add_eq_circleExp_mul_mul _ _ := by simp }

/-- The sum of two data: the forms add and the semicharacters multiply. -/
noncomputable instance : Add (AppellHumbertData L) where
  add D D' :=
    { form := D.form + D'.form
      re_form_comm u v := by simp [D.re_form_comm u v, D'.re_form_comm u v]
      semichar := D.semichar * D'.semichar
      semichar_add_eq_circleExp_mul_mul l m := by
        simp only [Pi.mul_apply, D.semichar_add_eq_circleExp_mul_mul,
          D'.semichar_add_eq_circleExp_mul_mul, _root_.add_apply, add_sub_add_comm, Complex.add_im,
          add_div, Circle.exp_add]
        simp only [mul_comm, mul_assoc, mul_left_comm] }

/-- The negative of a datum: `(-B, χ⁻¹)`. -/
noncomputable instance : Neg (AppellHumbertData L) where
  neg D :=
    { form := -D.form
      re_form_comm u v := by simp [D.re_form_comm u v]
      semichar := D.semichar⁻¹
      semichar_add_eq_circleExp_mul_mul l m := by
        have h : ((-D.form) m l - (-D.form) l m).im / 2 =
            -((D.form m l - D.form l m).im / 2) := by
          simp only [_root_.neg_apply, neg_sub_neg, ← neg_sub (D.form m l), Complex.neg_im,
            neg_div]
        rw [h, Circle.exp_neg, Pi.inv_apply, Pi.inv_apply, Pi.inv_apply,
          D.semichar_add_eq_circleExp_mul_mul, mul_inv, mul_inv] }

/-- The difference of two data: `(B - B', χ / χ')`. -/
noncomputable instance : Sub (AppellHumbertData L) where
  sub D D' := D + -D'

/-- The `n`-th multiple of a datum: `(n • B, χ ^ n)`. -/
noncomputable instance : SMul ℕ (AppellHumbertData L) where
  smul n D :=
    { form := n • D.form
      re_form_comm u v := by simp [D.re_form_comm u v]
      semichar := D.semichar ^ n
      semichar_add_eq_circleExp_mul_mul l m := by
        simp only [Pi.pow_apply, D.semichar_add_eq_circleExp_mul_mul, _root_.smul_apply, ← smul_sub,
          Complex.smul_im, smul_div_assoc, Circle.exp_nsmul, mul_pow] }

/-- The `n`-th multiple of a datum, for an integer `n`: `(n • B, χ ^ n)`. -/
noncomputable instance : SMul ℤ (AppellHumbertData L) where
  smul n D :=
    { form := n • D.form
      re_form_comm u v := by simp [D.re_form_comm u v]
      semichar := D.semichar ^ n
      semichar_add_eq_circleExp_mul_mul l m := by
        simp only [Pi.pow_apply, D.semichar_add_eq_circleExp_mul_mul, _root_.smul_apply, ← smul_sub,
          Complex.smul_im, smul_div_assoc, Circle.exp_zsmul, mul_zpow] }

/-- The form of the zero datum is `0`. -/
@[simp] theorem form_zero : (0 : AppellHumbertData L).form = 0 := rfl

/-- The semicharacter of the zero datum is `1`. -/
@[simp] theorem semichar_zero : (0 : AppellHumbertData L).semichar = 1 := rfl

/-- The form of a sum is the sum of the forms. -/
@[simp] theorem form_add : (D + D').form = D.form + D'.form := rfl

/-- The semicharacter of a sum is the product of the semicharacters. -/
@[simp] theorem semichar_add : (D + D').semichar = D.semichar * D'.semichar := rfl

/-- The form of `-D` is `-B`. -/
@[simp] theorem form_neg : (-D).form = -D.form := rfl

/-- The semicharacter of `-D` is `χ⁻¹`. -/
@[simp] theorem semichar_neg : (-D).semichar = D.semichar⁻¹ := rfl

/-- The form of a difference is the difference of the forms. -/
@[simp] theorem form_sub : (D - D').form = D.form - D'.form := by
  rw [sub_eq_add_neg D.form]
  rfl

/-- The semicharacter of a difference is the quotient of the semicharacters. -/
@[simp] theorem semichar_sub : (D - D').semichar = D.semichar / D'.semichar := by
  rw [div_eq_mul_inv D.semichar]
  rfl

/-- The form of `n • D` is `n • B`. -/
@[simp] theorem form_nsmul (n : ℕ) : (n • D).form = n • D.form := rfl

/-- The semicharacter of `n • D` is `χ ^ n`. -/
@[simp] theorem semichar_nsmul (n : ℕ) : (n • D).semichar = D.semichar ^ n := rfl

/-- The form of `n • D` is `n • B`, for an integer `n`. -/
@[simp] theorem form_zsmul (n : ℤ) : (n • D).form = n • D.form := rfl

/-- The semicharacter of `n • D` is `χ ^ n`, for an integer `n`. -/
@[simp] theorem semichar_zsmul (n : ℤ) : (n • D).semichar = D.semichar ^ n := rfl

/-- Appell–Humbert data for `L` form an additive commutative group, the group of factors of
automorphy of Appell–Humbert type, in which the sum corresponds to the tensor product of line
bundles. -/
noncomputable instance : AddCommGroup (AppellHumbertData L) :=
  Function.Injective.addCommGroup
    (fun D : AppellHumbertData L ↦ (D.form, Additive.ofMul D.semichar))
    (fun _ _ h ↦ AppellHumbertData.ext (congrArg Prod.fst h)
      (Additive.ofMul.injective (congrArg Prod.snd h)))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun D D' ↦ Prod.ext (form_sub D D') (congrArg Additive.ofMul (semichar_sub D D')))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-! ### The Riemann form -/

/-- The **Riemann form** `E (u, v) = Im (B (v, u) - B (u, v)) / (2π)` of an Appell–Humbert datum,
an alternating real bilinear form on `V`. For a Hermitian datum `B (u, z) = π H (z, u)` it is
`Im H` (`TauCeti.AppellHumbertData.riemannForm_ofHermitian_apply`). -/
noncomputable def riemannForm : AppellHumbertData L →+ LinearMap.BilinForm ℝ V where
  toFun D := D.form.riemannForm
  map_zero' := by simp
  map_add' D D' := by simp

/-- The Riemann form of `D` is the Riemann form `ContinuousLinearMap.riemannForm` of `D.form`. -/
theorem riemannForm_eq_form_riemannForm : D.riemannForm = D.form.riemannForm := (rfl)

/-- The Riemann form only depends on the form: data on two lattices with the same form have the
same Riemann form. -/
theorem riemannForm_eq_of_form_eq {L' : Submodule ℤ V} {D' : AppellHumbertData L'}
    (h : D.form = D'.form) : D.riemannForm = D'.riemannForm := by
  rw [riemannForm_eq_form_riemannForm, riemannForm_eq_form_riemannForm, h]

/-- The defining formula `E (u, v) = Im (B (v, u) - B (u, v)) / (2π)` of the Riemann form. -/
theorem riemannForm_apply (u v : V) :
    D.riemannForm u v = (D.form v u - D.form u v).im / (2 * π) :=
  D.form.riemannForm_apply u v

/-- The Riemann form is alternating. -/
@[simp]
theorem riemannForm_self (u : V) : D.riemannForm u u = 0 :=
  D.form.riemannForm_self u

/-- The Riemann form is antisymmetric. -/
theorem riemannForm_swap (u v : V) : D.riemannForm v u = -D.riemannForm u v :=
  D.form.riemannForm_swap u v

/-- As the real part of `B` is symmetric, `B (v, u) - B (u, v) = 2πi E (u, v)`. -/
theorem form_sub_form (u v : V) :
    D.form v u - D.form u v = 2 * π * I * D.riemannForm u v := by
  apply Complex.ext
  · simp [D.re_form_comm u v]
  · have h : 2 * π * I * (D.riemannForm u v : ℂ) = ((2 * π * D.riemannForm u v : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [h, Complex.mul_I_im, Complex.ofReal_re, riemannForm_apply]
    field_simp

/-- The semicharacter law `χ (l + m) = exp (π i E (l, m)) χ (l) χ (m)`. -/
theorem semichar_add_eq_circleExp_mul (l m : L) :
    D.semichar (l + m) = Circle.exp (π * D.riemannForm l m) * D.semichar l * D.semichar m := by
  rw [D.semichar_add_eq_circleExp_mul_mul, riemannForm_apply]
  congr 3
  field_simp

/-- The semicharacter is `1` at the zero period. -/
@[simp]
theorem semichar_apply_zero : D.semichar 0 = 1 := by
  simpa using D.semichar_add_eq_circleExp_mul_mul 0 0

/-- The semicharacter at `-l` is the inverse of its value at `l`, as `E (l, -l) = 0`. -/
@[simp]
theorem semichar_apply_neg (l : L) : D.semichar (-l) = (D.semichar l)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  simpa using (D.semichar_add_eq_circleExp_mul l (-l)).symm

/-- The semicharacter at `n • l` (`n : ℕ`) is `D.semichar l ^ n`, as `E (k • l, l) = 0`. -/
@[simp]
theorem semichar_apply_nsmul (n : ℕ) (l : L) : D.semichar (n • l) = D.semichar l ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp [succ_nsmul, D.semichar_add_eq_circleExp_mul, ← Nat.cast_smul_eq_nsmul ℝ, ih, pow_succ]

/-- The semicharacter at `n • l` (`n : ℤ`) is `D.semichar l ^ n`. -/
@[simp]
theorem semichar_apply_zsmul (n : ℤ) (l : L) : D.semichar (n • l) = D.semichar l ^ n := by
  cases n with
  | ofNat k => simp
  | negSucc k => rw [negSucc_zsmul, D.semichar_apply_neg, D.semichar_apply_nsmul, zpow_negSucc]

/-- If `D.semichar l ^ 2 = 1`, then `D.semichar (n • l) = D.semichar l ^ (n.natAbs ^ 2)` for every
integer `n`. -/
theorem semichar_apply_zsmul_eq_pow_natAbs_sq {l : L} (hsq : D.semichar l ^ 2 = 1) (n : ℤ) :
    D.semichar (n • l) = D.semichar l ^ (n.natAbs ^ 2) := by
  -- `n.natAbs ^ 2 = n ^ 2` and `n` have the same parity, and `D.semichar l` has order dividing
  -- `2`, so only the parity of the exponent matters.
  obtain ⟨r, hr⟩ : Even (((n.natAbs ^ 2 : ℕ) : ℤ) - n) := by
    push_cast [Int.natAbs_sq]
    exact Int.even_sub.mpr (by simp [Int.even_pow])
  rw [D.semichar_apply_zsmul, ← zpow_natCast, show ((n.natAbs ^ 2 : ℕ) : ℤ) = n + 2 * r by linarith,
    zpow_add, zpow_mul]
  simp [hsq]

/-- **The Riemann form is integral on `L`**: for `l, m ∈ L`, `E (l, m)` is an integer. Comparing
`χ (l + m)` with `χ (m + l)` gives `exp (2πi E (l, m)) = 1`. -/
theorem exists_riemannForm_eq_intCast (l m : L) : ∃ n : ℤ, D.riemannForm l m = n := by
  have h := D.semichar_add_eq_circleExp_mul l m
  rw [add_comm, D.semichar_add_eq_circleExp_mul m l, D.riemannForm_swap,
    mul_right_comm _ (D.semichar m)] at h
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp (mul_right_cancel (mul_right_cancel h))
  exact ⟨-k, mul_left_cancel₀ Real.pi_ne_zero (by push_cast; linear_combination (-1 / 2 : ℝ) * hk)⟩

/-- **`L` lies in its dual for the Riemann form**: `E` is integral on `L`. -/
theorem le_dualSubmodule : L ≤ D.riemannForm.dualSubmodule L := fun l hl m hm ↦ by
  obtain ⟨n, hn⟩ := D.exists_riemannForm_eq_intCast ⟨l, hl⟩ ⟨m, hm⟩
  exact Submodule.mem_one.mpr ⟨n, by simpa using hn.symm⟩

/-- `exp (2πi E (l, m)) = 1` for `l, m ∈ L`. -/
theorem circleExp_two_pi_mul_riemannForm_eq_one (l m : L) :
    Circle.exp (2 * π * D.riemannForm l m) = 1 := by
  obtain ⟨n, hn⟩ := D.exists_riemannForm_eq_intCast l m
  rw [hn]
  exact Circle.exp_two_pi_mul_int n

/-- For `l ∈ L`, the character `x ↦ exp (2πi E (l, x))` of the torus `V ⧸ L`; it is well defined
because `E` is integral on `L`. -/
noncomputable def torusChar (l : L) : AddChar (V ⧸ L.toAddSubgroup) Circle where
  toFun := QuotientAddGroup.liftPeriodic _ (fun x ↦ Circle.exp (2 * π * D.riemannForm l x))
    fun x m hm ↦ by
      rw [map_add, mul_add, Circle.exp_add, D.circleExp_two_pi_mul_riemannForm_eq_one l ⟨m, hm⟩,
        mul_one]
  map_zero_eq_one' := by
    rw [← QuotientAddGroup.mk_zero, QuotientAddGroup.liftPeriodic_mk]
    simp
  map_add_eq_mul' p q := by
    induction p using QuotientAddGroup.induction_on with | H x => ?_
    induction q using QuotientAddGroup.induction_on with | H y => ?_
    simp only [← QuotientAddGroup.mk_add, QuotientAddGroup.liftPeriodic_mk, map_add, mul_add,
      Circle.exp_add]

@[simp]
theorem torusChar_mk (l : L) (x : V) :
    D.torusChar l x = Circle.exp (2 * π * D.riemannForm l x) :=
  QuotientAddGroup.liftPeriodic_mk _ _ _ x

/-- The semicharacter law in the form `χ (l + m) = (-1) ^ E (l, m) χ (l) χ (m)`, with the integer
`n = E (l, m)`. -/
theorem semichar_add_eq_neg_one_zpow_mul (l m : L) {n : ℤ} (hn : D.riemannForm l m = n) :
    (D.semichar (l + m) : ℂ) = (-1) ^ n * D.semichar l * D.semichar m := by
  rw [D.semichar_add_eq_circleExp_mul, hn]
  simp only [Circle.coe_mul, mul_comm π (n : ℝ), Circle.exp_intCast_mul, Circle.coe_zpow,
    Circle.coe_exp, exp_pi_mul_I]

/-! ### The factor of automorphy -/

/-- The **factor of automorphy** `e_l (z) = χ (l) exp (B (l, z) + B (l, l) / 2)` of an
Appell–Humbert datum, for `l ∈ L` and `z ∈ V`. -/
noncomputable def factor (l : L) (z : V) : ℂ :=
  D.semichar l * exp (D.form l z + D.form l l / 2)

/-- The defining formula of the factor of automorphy. -/
theorem factor_def (l : L) (z : V) :
    D.factor l z = D.semichar l * exp (D.form l z + D.form l l / 2) := (rfl)

/-- The factor of automorphy is `1` at the zero period. -/
@[simp]
theorem factor_zero_period (z : V) : D.factor 0 z = 1 := by
  simp [factor_def]

/-- The factor of automorphy does not vanish. -/
theorem factor_ne_zero (l : L) (z : V) : D.factor l z ≠ 0 :=
  mul_ne_zero (Circle.coe_ne_zero _) (exp_ne_zero _)

/-- The absolute value of the factor of automorphy is `exp (Re B (l, z) + Re B (l, l) / 2)`. -/
@[simp]
theorem norm_factor (l : L) (z : V) :
    ‖D.factor l z‖ = Real.exp ((D.form l z).re + (D.form l l).re / 2) := by
  rw [factor_def, norm_mul, Circle.norm_coe, one_mul, norm_exp, add_re, div_ofNat_re]

/-- **The cocycle law** `e_(l + m) (z) = e_l (z + m) e_m (z)` of the factor of automorphy, which
makes `(z, w) ↦ (z + l, e_l (z) w)` an action of `L` on `V × ℂ`. -/
theorem factor_cocycle (l m : L) (z : V) :
    D.factor (l + m) z = D.factor l (z + m) * D.factor m z := by
  -- The exponents differ by `2πi E (l, m)`, by `form_sub_form`; this is `1` by integrality.
  have h_exp : ((π * D.riemannForm l m : ℝ) : ℂ) * I +
      (D.form (l + m : L) z + D.form (l + m : L) (l + m : L) / 2) =
        (D.form l (z + m) + D.form l l / 2) + (D.form m z + D.form m m / 2) +
          2 * π * I * D.riemannForm l m := by
    simp only [Submodule.coe_add, map_add, _root_.add_apply]
    push_cast
    linear_combination (1 / 2 : ℂ) * D.form_sub_form l m
  have h_one : exp (2 * π * I * D.riemannForm l m) = 1 := by
    have := congrArg ((↑) : Circle → ℂ) (D.circleExp_two_pi_mul_riemannForm_eq_one l m)
    rw [Circle.coe_exp, Circle.coe_one] at this
    rw [← this]
    congr 1
    push_cast
    ring
  rw [factor_def, factor_def, factor_def, D.semichar_add_eq_circleExp_mul, Circle.coe_mul,
    Circle.coe_mul, Circle.coe_exp]
  calc _ = D.semichar l * D.semichar m * exp (((π * D.riemannForm l m : ℝ) : ℂ) * I +
        (D.form (l + m : L) z + D.form (l + m : L) (l + m : L) / 2)) := by
        rw [exp_add (((π * D.riemannForm l m : ℝ) : ℂ) * I)]
        ring
    _ = _ := by
        rw [h_exp, exp_add, exp_add, h_one]
        ring

/-- **Translation law of a series of translates.** For any function `h`, the series
`∑_{m ∈ L} e_m (z)⁻¹ h (z + m)` satisfies the translation law of a theta function,
`∑_m e_m (z + l)⁻¹ h (z + l + m) = e_l (z) ∑_m e_m (z)⁻¹ h (z + m)` for `l ∈ L`, by the cocycle law;
no convergence is needed. -/
theorem tsum_factor_inv_mul_add (h : V → ℂ) (z : V) (l : L) :
    ∑' m : L, (D.factor m (z + l))⁻¹ * h (z + l + m) =
      D.factor l z * ∑' m : L, (D.factor m z)⁻¹ * h (z + m) := by
  have key (m : L) : (D.factor m (z + l))⁻¹ * h (z + l + m) =
      D.factor l z * ((D.factor (m + l) z)⁻¹ * h (z + ↑(m + l))) := by
    rw [D.factor_cocycle m l z, Submodule.coe_add, add_comm (m : V) l, ← add_assoc]
    field_simp [D.factor_ne_zero]
  simp only [key, tsum_mul_left]
  congr 1
  exact (Equiv.addRight l).tsum_eq fun m ↦ (D.factor m z)⁻¹ * h (z + m)

/-- Evaluation of the factor of automorphy is a homomorphism from addition of data to
multiplication of nonzero complex numbers. -/
noncomputable def factorHom (l : L) (z : V) : AppellHumbertData L →+ Additive ℂˣ where
  toFun D := Additive.ofMul (Units.mk0 (D.factor l z) (D.factor_ne_zero l z))
  map_zero' := by
    apply Additive.toMul.injective
    apply Units.ext
    simp [factor_def]
  map_add' D D' := by
    apply Additive.toMul.injective
    apply Units.ext
    -- Reduce the unit and additive wrappers before rewriting the complex-valued formula.
    change (D + D').factor l z = D.factor l z * D'.factor l z
    simp only [factor_def, form_add, semichar_add, Pi.mul_apply, Circle.coe_mul,
      _root_.add_apply, add_div]
    rw [add_add_add_comm, exp_add]
    ring

/-- The value of the factor homomorphism is the factor of automorphy. -/
@[simp]
theorem factorHom_apply (l : L) (z : V) (D : AppellHumbertData L) :
    ((factorHom l z D).toMul : ℂ) = D.factor l z := (rfl)

/-- The factor of automorphy of the zero datum is `1`. -/
@[simp]
theorem factor_zero (l : L) (z : V) : (0 : AppellHumbertData L).factor l z = 1 := by
  simpa only [toMul_zero, Units.val_one, factorHom_apply] using
    congrArg (fun u : Additive ℂˣ ↦ (u.toMul : ℂ)) (map_zero (factorHom l z))

/-- The factor of automorphy of a sum is the product of the factors. -/
@[simp]
theorem factor_add (l : L) (z : V) : (D + D').factor l z = D.factor l z * D'.factor l z := by
  simpa only [toMul_add, Units.val_mul, factorHom_apply] using
    congrArg (fun u : Additive ℂˣ ↦ (u.toMul : ℂ)) (map_add (factorHom l z) D D')

/-- The factor of automorphy of a negative datum is the inverse factor. -/
@[simp]
theorem factor_neg (l : L) (z : V) : (-D).factor l z = (D.factor l z)⁻¹ := by
  simpa only [toMul_neg, Units.val_inv_eq_inv_val, factorHom_apply] using
    congrArg (fun u : Additive ℂˣ ↦ (u.toMul : ℂ)) (map_neg (factorHom l z) D)

/-- The factor of automorphy of a difference is the quotient of the factors. -/
@[simp]
theorem factor_sub (l : L) (z : V) : (D - D').factor l z = D.factor l z / D'.factor l z := by
  simpa only [toMul_sub, Units.val_div_eq_div_val, factorHom_apply] using
    congrArg (fun u : Additive ℂˣ ↦ (u.toMul : ℂ)) (map_sub (factorHom l z) D D')

/-- Natural multiples of a datum give natural powers of its factor of automorphy. -/
@[simp]
theorem factor_nsmul (n : ℕ) (l : L) (z : V) : (n • D).factor l z = D.factor l z ^ n := by
  simpa only [toMul_nsmul, Units.val_pow_eq_pow_val, factorHom_apply] using
    congrArg (fun u : Additive ℂˣ ↦ (u.toMul : ℂ)) (map_nsmul (factorHom l z) n D)

/-- Integer multiples of a datum give integer powers of its factor of automorphy. -/
@[simp]
theorem factor_zsmul (n : ℤ) (l : L) (z : V) : (n • D).factor l z = D.factor l z ^ n := by
  simpa only [toMul_zsmul, Units.val_zpow_eq_zpow_val, factorHom_apply] using
    congrArg (fun u : Additive ℂˣ ↦ (u.toMul : ℂ)) (map_zsmul (factorHom l z) n D)

/-! ### Theta functions -/

/-- The space of **theta functions** of an Appell–Humbert datum: the entire functions `f : V → ℂ`
with `f (z + l) = e_l (z) f (z)` for `l ∈ L`, where `e` is the factor of automorphy. -/
noncomputable def thetaSpace : Submodule ℂ (V → ℂ) where
  carrier := {f | Differentiable ℂ f ∧ ∀ (l : L) (z : V), f (z + l) = D.factor l z * f z}
  add_mem' hf hg := ⟨hf.1.add hg.1, fun l z ↦ by simp [hf.2 l z, hg.2 l z, mul_add]⟩
  zero_mem' := ⟨differentiable_const 0, by simp⟩
  smul_mem' c _ hf := ⟨hf.1.const_smul c, fun l z ↦ by simp [hf.2 l z, mul_left_comm]⟩

/-- Membership in the theta functions, written out. -/
theorem mem_thetaSpace_iff {f : V → ℂ} :
    f ∈ D.thetaSpace ↔ Differentiable ℂ f ∧ ∀ (l : L) (z : V), f (z + l) = D.factor l z * f z :=
  Iff.rfl

variable {D} in
/-- A theta function is entire. -/
theorem differentiable_of_mem_thetaSpace {f : V → ℂ} (hf : f ∈ D.thetaSpace) :
    Differentiable ℂ f :=
  hf.1

variable {D} in
/-- The automorphy law `f (z + l) = e_l (z) f (z)` of a theta function. -/
theorem apply_add_of_mem_thetaSpace {f : V → ℂ} (hf : f ∈ D.thetaSpace) (l : L) (z : V) :
    f (z + l) = D.factor l z * f z :=
  hf.2 l z

variable {D} in
/-- A theta function that vanishes at `0` vanishes on the lattice. -/
theorem apply_coe_eq_zero_of_mem_thetaSpace {f : V → ℂ} (hf : f ∈ D.thetaSpace) (hf0 : f 0 = 0)
    (l : L) : f l = 0 := by
  simpa [hf0] using apply_add_of_mem_thetaSpace hf l 0

variable {D D'} in
/-- **The product of theta functions** of two data is a theta function of their sum. -/
theorem mul_mem_thetaSpace_add {f g : V → ℂ} (hf : f ∈ D.thetaSpace) (hg : g ∈ D'.thetaSpace) :
    f * g ∈ (D + D').thetaSpace :=
  ⟨(differentiable_of_mem_thetaSpace hf).mul (differentiable_of_mem_thetaSpace hg), fun l z ↦ by
    simp only [Pi.mul_apply, hf.2 l z, hg.2 l z, factor_add]
    ring⟩

variable {D} in
/-- **The `n`-th power of a theta function** of `D` is a theta function of `n • D`. -/
theorem pow_mem_thetaSpace_nsmul {f : V → ℂ} (hf : f ∈ D.thetaSpace) (n : ℕ) :
    f ^ n ∈ (n • D).thetaSpace :=
  ⟨Differentiable.pow (differentiable_of_mem_thetaSpace hf) n, fun l z ↦ by
    simp only [Pi.pow_apply, hf.2 l z, factor_nsmul, mul_pow]⟩

variable {D} in
/-- If `f` is a nowhere-vanishing theta function of an Appell–Humbert datum `D`, then `f⁻¹` is a
theta function of `-D`. -/
theorem inv_mem_thetaSpace_neg {f : V → ℂ} (hf : f ∈ D.thetaSpace) (hf_ne : ∀ z : V, f z ≠ 0) :
    f⁻¹ ∈ (-D).thetaSpace :=
  ⟨(differentiable_of_mem_thetaSpace hf).inv hf_ne, fun l z ↦ by
    rw [Pi.inv_apply, Pi.inv_apply, apply_add_of_mem_thetaSpace hf l z, factor_neg, mul_inv]⟩

variable {D D'} in
/-- **Change of the symmetric part.** If two Appell–Humbert data have the same Riemann form and the
same semicharacter, then `B' - B` is complex bilinear and symmetric, and multiplication by
`exp ((B' (z, z) - B (z, z)) / 2)` sends theta functions of the first datum to theta functions of
the second. -/
theorem exp_mul_mem_thetaSpace (h_riem : D.riemannForm = D'.riemannForm)
    (h_semichar : D.semichar = D'.semichar) {f : V → ℂ} (hf : f ∈ D.thetaSpace) :
    (fun z ↦ exp ((D'.form z z - D.form z z) / 2) * f z) ∈ D'.thetaSpace := by
  -- `B' - B` is symmetric, as both forms have the Riemann form `E`.
  have h_symm (u v : V) : (D'.form - D.form) u v = (D'.form - D.form) v u := by
    have h := D'.form_sub_form u v
    rw [← h_riem] at h
    simp only [_root_.sub_apply]
    linear_combination D.form_sub_form u v - h
  have h_diff : Differentiable ℂ fun z ↦ (D'.form z z - D.form z z) / 2 := by
    simpa only [_root_.sub_apply, div_eq_mul_inv] using
      (ContinuousLinearMap.differentiable_apply_self_of_symm _ h_symm).mul_const (2⁻¹ : ℂ)
  refine ⟨h_diff.cexp.mul (differentiable_of_mem_thetaSpace hf), fun l z ↦ ?_⟩
  have h_exp : (D'.form (z + l) (z + l) - D.form (z + l) (z + l)) / 2 +
      (D.form l z + D.form l l / 2) =
      (D'.form l z + D'.form l l / 2) + (D'.form z z - D.form z z) / 2 := by
    have := h_symm z l
    simp only [map_add, _root_.add_apply, _root_.sub_apply] at this ⊢
    linear_combination this / 2
  simp only [hf.2 l z, factor_def, h_semichar]
  rw [← mul_assoc, mul_left_comm, ← exp_add, h_exp, exp_add]
  ring

/-! ### Hermitian data -/

/-- The Appell–Humbert datum `(B, α)` of a **Hermitian form** `H` on `V`, complex linear in the
first variable and conjugate linear in the second, whose imaginary part `E = Im H` is integral on
`L`, and of a semicharacter `α : L → U(1)` with `α (l + m) = (-1) ^ E (l, m) α (l) α (m)`. The form
is `B (u, z) = π H (z, u)`, so the factor of automorphy is `α (l) exp (π H (z, l) + π H (l, l) / 2)`
(`TauCeti.AppellHumbertData.factor_ofHermitian`) and the Riemann form is `Im H`
(`TauCeti.AppellHumbertData.riemannForm_ofHermitian_apply`). -/
noncomputable def ofHermitian (H : V →L[ℂ] V →L⋆[ℂ] ℂ) (hH : ∀ u v, conj (H u v) = H v u)
    (h_int : ∀ l m : L, ∃ n : ℤ, (H l m).im = n) (α : L → Circle)
    (hα : ∀ (l m : L) (n : ℤ), (H l m).im = n → (α (l + m) : ℂ) = (-1) ^ n * α l * α m) :
    AppellHumbertData L where
  form := (π : ℂ) • AddMonoidHom.toRealLinearMap (H.flip : V →+ V →L[ℂ] ℂ) H.flip.continuous
  re_form_comm u v := by
    simp [← hH u v]
  semichar := α
  semichar_add_eq_circleExp_mul_mul l m := by
    obtain ⟨n, hn⟩ := h_int l m
    have h_im : ((π : ℂ) * H l m - π * H m l).im / 2 = n * π := by
      rw [← hH l m, ← hn]
      simp only [Complex.sub_im, Complex.im_ofReal_mul, Complex.conj_im]
      ring
    ext1
    simp only [_root_.smul_apply, AddMonoidHom.coe_toRealLinearMap, AddMonoidHom.coe_ofClass,
      ContinuousLinearMap.flip_apply, smul_eq_mul, h_im, Circle.coe_mul,
      hα l m n hn]
    simp only [Circle.exp_intCast_mul, Circle.coe_zpow, Circle.coe_exp, exp_pi_mul_I]

variable (H : V →L[ℂ] V →L⋆[ℂ] ℂ) (hH : ∀ u v, conj (H u v) = H v u)
  (h_int : ∀ l m : L, ∃ n : ℤ, (H l m).im = n) (α : L → Circle)
  (hα : ∀ (l m : L) (n : ℤ), (H l m).im = n → (α (l + m) : ℂ) = (-1) ^ n * α l * α m)

/-- The form of the datum of a Hermitian form `H` is `B (u, z) = π H (z, u)`. -/
@[simp]
theorem form_ofHermitian_apply (u z : V) :
    (ofHermitian H hH h_int α hα).form u z = π * H z u := (rfl)

/-- The semicharacter of the datum of a Hermitian form is the given `α`. -/
@[simp]
theorem semichar_ofHermitian : (ofHermitian H hH h_int α hα).semichar = α := (rfl)

/-- The Riemann form of the datum of a Hermitian form `H` is `Im H`. -/
@[simp]
theorem riemannForm_ofHermitian_apply (u v : V) :
    (ofHermitian H hH h_int α hα).riemannForm u v = (H u v).im := by
  rw [riemannForm_apply, form_ofHermitian_apply, form_ofHermitian_apply, ← hH u v]
  simp only [Complex.sub_im, Complex.im_ofReal_mul, Complex.conj_im]
  field_simp
  ring

/-- **The factor of automorphy of a Hermitian datum** is the classical
`α (l) exp (π H (z, l) + π H (l, l) / 2)`. -/
@[simp]
theorem factor_ofHermitian (l : L) (z : V) :
    (ofHermitian H hH h_int α hα).factor l z = α l * exp (π * H z l + π * H l l / 2) := by
  rw [factor_def, form_ofHermitian_apply, form_ofHermitian_apply, semichar_ofHermitian]

/-! ### The datum of the canonical multiplier -/

/-- The **Appell–Humbert datum of the canonical multiplier.** Let `B` be a form, real linear in its
first and complex linear in its second variable, with symmetric real part, and let
`E (u, v) = Im (B (v, u) - B (u, v)) / 2π` be its Riemann form. Let `b` be a complex linear
endomorphism of `V` with `E (b u, w) + E (u, b w) = E (u, w)` and `E (b l, m) ∈ ℤ` for `l, m ∈ L`.
Then `χ_b (l) = exp (πi E (l, b l))` is a semicharacter for `B`, and `(B, χ_b)` is an
Appell–Humbert datum, whose Riemann form is `E`
(`TauCeti.AppellHumbertData.riemannForm_ofCanonicalSemichar_apply`). -/
noncomputable def ofCanonicalSemichar (B : V →L[ℝ] V →L[ℂ] ℂ)
    (hB : ∀ u v, (B u v).re = (B v u).re) (b : V →L[ℂ] V)
    (hadj : ∀ u w, (B w (b u) - B (b u) w).im / (2 * π) + (B (b w) u - B u (b w)).im / (2 * π) =
      (B w u - B u w).im / (2 * π))
    (hint : ∀ l m : L, ∃ k : ℤ, (B m (b l) - B (b l) m).im / (2 * π) = k) :
    AppellHumbertData L where
  form := B
  re_form_comm := hB
  semichar l := Circle.exp (π * ((B (b l) l - B l (b l)).im / (2 * π)))
  semichar_add_eq_circleExp_mul_mul l m := by
    -- With `E` the Riemann form of `B`,
    -- `E (l + m, b (l + m)) = E (l, b l) + E (m, b m) + E (l, m) - 2 E (b l, m)`.
    set E : V → V → ℝ := fun u v ↦ (B v u - B u v).im / (2 * π)
    obtain ⟨k, hk⟩ := hint l m
    have hk' : E (b l) m = k := by simpa only [E] using hk
    have h_adj : E (b l) m + E l (b m) = E l m := by simpa only [E] using hadj l m
    have hE_add_left (u u' v : V) : E (u + u') v = E u v + E u' v := by
      simp only [E, map_add, _root_.add_apply, Complex.sub_im, Complex.add_im]
      ring
    have hE_add_right (u v v' : V) : E u (v + v') = E u v + E u v' := by
      simp only [E, map_add, _root_.add_apply, Complex.sub_im, Complex.add_im]
      ring
    have hE_swap (u v : V) : E v u = -E u v := by
      simp only [E, ← neg_div, ← Complex.neg_im, neg_sub]
    have h_quad : E (l + m) (b (l + m)) = E l (b l) + E m (b m) + E l m - 2 * k := by
      simp only [map_add, hE_add_left, hE_add_right]
      rw [hE_swap (b l) m]
      linarith [hk', h_adj]
    have h_im : (B m l - B l m).im / 2 = π * E l m := by
      simp only [E]
      field_simp
    -- The semicharacter being defined is `l ↦ Circle.exp (π * E l (b l))` by definition, so the
    -- goal unfolds to this statement in terms of `E`.
    change Circle.exp (π * E (l + m) (b (l + m))) =
      Circle.exp ((B m l - B l m).im / 2) * Circle.exp (π * E l (b l)) *
        Circle.exp (π * E m (b m))
    rw [h_im, h_quad, ← Circle.exp_add, ← Circle.exp_add,
      show π * (E l (b l) + E m (b m) + E l m - 2 * k) =
        π * E l m + π * E l (b l) + π * E m (b m) + -(2 * π * k) by ring, Circle.exp_add,
      Circle.exp_neg, Circle.exp_two_pi_mul_int, inv_one, mul_one]

section CanonicalSemichar

variable (B : V →L[ℝ] V →L[ℂ] ℂ) (hB : ∀ u v, (B u v).re = (B v u).re) (b : V →L[ℂ] V)
  (hadj : ∀ u w, (B w (b u) - B (b u) w).im / (2 * π) + (B (b w) u - B u (b w)).im / (2 * π) =
    (B w u - B u w).im / (2 * π))
  (hint : ∀ l m : L, ∃ k : ℤ, (B m (b l) - B (b l) m).im / (2 * π) = k)

/-- The form of the datum of the canonical multiplier is `B`. -/
@[simp]
theorem form_ofCanonicalSemichar : (ofCanonicalSemichar B hB b hadj hint).form = B := (rfl)

/-- The semicharacter of the datum of the canonical multiplier is
`χ_b (l) = exp (πi Im (B (b l, l) - B (l, b l)) / 2π)`. -/
@[simp]
theorem semichar_ofCanonicalSemichar_apply (l : L) :
    (ofCanonicalSemichar B hB b hadj hint).semichar l =
      Circle.exp (π * ((B (b l) l - B l (b l)).im / (2 * π))) := (rfl)

/-- The Riemann form of the datum of the canonical multiplier is that of `B`,
`E (u, v) = Im (B (v, u) - B (u, v)) / 2π`. -/
@[simp]
theorem riemannForm_ofCanonicalSemichar_apply (u v : V) :
    (ofCanonicalSemichar B hB b hadj hint).riemannForm u v = (B v u - B u v).im / (2 * π) := by
  rw [riemannForm_apply, form_ofCanonicalSemichar]

/-- The semicharacter of the datum of the canonical multiplier is `χ_b (l) = exp (πi E (l, b l))`,
for its Riemann form `E`. -/
theorem semichar_ofCanonicalSemichar_eq_circleExp (l : L) :
    (ofCanonicalSemichar B hB b hadj hint).semichar l =
      Circle.exp (π * (ofCanonicalSemichar B hB b hadj hint).riemannForm l (b l)) := by
  rw [semichar_ofCanonicalSemichar_apply, riemannForm_ofCanonicalSemichar_apply]

/-- **The canonical multiplier squares to one** on `L`: `χ_b (l)² = exp (2πi E (l, b l)) = 1`, as
`E (l, b l) = -E (b l, l)` is an integer. -/
theorem semichar_ofCanonicalSemichar_apply_sq_eq_one (l : L) :
    (ofCanonicalSemichar B hB b hadj hint).semichar l ^ 2 = 1 := by
  obtain ⟨k, hk⟩ := hint l l
  -- The phase is `2π` times the integer `-k`.
  have hphase : π * ((B (b l) l - B l (b l)).im / (2 * π)) +
      π * ((B (b l) l - B l (b l)).im / (2 * π)) = 2 * π * (-k : ℤ) := by
    rw [← neg_sub, Complex.neg_im, neg_div, hk]
    push_cast
    ring
  rw [semichar_ofCanonicalSemichar_apply, sq, ← Circle.exp_add, hphase, Circle.exp_two_pi_mul_int]

end CanonicalSemichar

/-- When `D.semichar` has order dividing `n`, the automorphy factor of `(4 * n) • D` at `(l, z)`
equals the `n`-th power of the automorphy factor of `D` at `(2 • l, 2 • z)`. -/
private theorem factor_four_mul_nsmul {D : AppellHumbertData L} {n : ℕ}
    (hχn : ∀ l : L, D.semichar l ^ n = 1) (l : L) (z : V) :
    ((4 * n) • D).factor l z = D.factor (2 • l) ((2 : ℂ) • z) ^ n := by
  have hχ2 : (D.semichar (2 • l) : ℂ) ^ n = 1 := by
    rw [← Circle.coe_pow, hχn, Circle.coe_one]
  have hχ4 : (D.semichar l : ℂ) ^ (4 * n) = 1 := by
    have h4 : D.semichar l ^ (4 * n) = 1 := by rw [pow_mul', hχn l, one_pow]
    simpa using congrArg ((↑) : Circle → ℂ) h4
  have hexp : ((4 * n : ℕ) : ℂ) * (D.form l z + D.form l l / 2) =
      (n : ℂ) * (D.form ((2 • l : L) : V) ((2 : ℂ) • z) +
        D.form ((2 • l : L) : V) ((2 • l : L) : V) / 2) := by
    rw [AddSubmonoidClass.coe_nsmul, ofNat_smul_eq_nsmul ℂ, D.form.map_nsmul_nsmul 2 2,
      D.form.map_nsmul_nsmul 2 2, nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  rw [factor_nsmul]
  simp only [factor_def, mul_pow, hχ2, hχ4, one_mul, ← exp_natCast_mul, hexp]

/-- For an Appell–Humbert datum `D` whose semicharacter has order dividing `n`, the rescaled power
`z ↦ g (2 • z) ^ n` of a theta function `g` of `D` is a theta function of `(4 * n) • D`. -/
theorem comp_two_smul_pow_mem_thetaSpace {D : AppellHumbertData L} {g : V → ℂ} {n : ℕ}
    (hχn : ∀ l : L, D.semichar l ^ n = 1) (hg : g ∈ D.thetaSpace) :
    (fun z ↦ g ((2 : ℂ) • z) ^ n) ∈ ((4 * n) • D).thetaSpace := by
  refine (mem_thetaSpace_iff _).mpr ⟨?_, fun l z ↦ ?_⟩
  · have hdiff := differentiable_of_mem_thetaSpace hg
    exact (hdiff.comp (differentiable_id.const_smul (2 : ℂ))).pow n
  · have h2l : (2 : ℂ) • (l : V) = ((2 • l : L) : V) := by
      rw [AddSubmonoidClass.coe_nsmul, ofNat_smul_eq_nsmul ℂ]
    rw [smul_add, h2l, apply_add_of_mem_thetaSpace hg (2 • l), mul_pow, factor_four_mul_nsmul hχn]

end AppellHumbertData

end TauCeti
