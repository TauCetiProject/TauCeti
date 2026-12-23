/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.TwistSign
public import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Regularization
public import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Weight
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.ZMod.IntUnitsPower
import TauCeti.Analysis.Complex.Inner
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic

/-!
# The degenerate twists of the normal operator of an orbit torus

Let `γ` be a closed orbit of period `d` of the suspension flow of a surface diffeomorphism and
`C = S¹ × γ` its orbit torus. In a unitary trivialization of the normal line of `C`, identified with
`ℂ` by its complex structure `J₀ = i`, the normal operator of `C` is the model operator

`D u = ∂s u + (i ∂t u + S(t) u)`

of `TauCeti.orbitTorusOperator`, with `S` a `d`-periodic path of symmetric real-linear maps of
`ℂ`, acting on maps of the coordinates `(s, t)` periodic in `s` with period `ℓ` and in `t` with
period `d`. With `z = s + i t` it is an operator on the torus `ℂ ⧸ Λ` for the lattice `Λ` spanned
by `ℓ` and `d i`. Every real-linear map of `ℂ` has the form `w ↦ a w + b conj w`, so
`S(t) = 2 (ν + μ conj)` for unique coefficients `ν`, `μ` depending on `Im z` only, and

`D u = 2 (∂bar v + ν v + μ conj v)`,  `v = u ∘ (z ↦ (Re z, Im z))⁻¹`

(`TauCeti.orbitTorusOperator_comp_equivRealProdCLM_symm_apply`). So the normal operator of the
orbit torus, in the form `∂s + J₀ ∂t + S(t)` in which its kernel is computed by the return map, is
the operator `∂bar + ν + μ conj` on `ℂ ⧸ Λ` whose twisted determinant signs are
`TauCeti.torusTwistSign`.

This file compares the two descriptions of degeneracy, on the orbit torus and on each of its
finite covers. A finite connected cover of `ℂ ⧸ Λ` is a torus `ℂ ⧸ Λ'` for a sublattice `Λ'` of
`Λ`, which has a basis `e : ℤ × ℤ ≃+ Λ'` with `e (1, 0) = k ℓ` and `e (0, 1) = a ℓ + n d i` for
some `k, n > 0` and `a ∈ ℤ`: the cover winds `k` times around the circle `S¹` and `n` times along
`γ`, and for `a ≠ 0` it is a skew cover, whose second generator also moves along `S¹`. The normal
operator of the cover is the same operator `∂bar + ν + μ conj`, on `ℂ ⧸ Λ'`, and its return map is
`P ^ n`, where `P = Ψ(d)` is the linearized return map of `γ`, the propagator of the loop equation
`w' = i S(t) w` at time `d`. The orbit torus itself is the cover with `k = n = 1` and `a = 0`. A
sign character `χ` of `Λ'` is read on `ℤ × ℤ` through `e`. Then the operator twisted by `χ` has a
nonzero `C¹` solution exactly when the sign prescribed by the return map `P ^ n`
(`TauCeti.orbitTorusTwistSign`) vanishes
(`TauCeti.signTwisted_inf_contDiffCauchyRiemannKernel_ne_bot_iff_orbitTorusTwistSign_eq_zero`):

* a character nontrivial on `e (1, 0)` never has a nonzero solution, and
* a character trivial on `e (1, 0)` has one exactly when `det (1 - P ^ n) = 0` or
  `det (1 + P ^ n) = 0`, according as it is trivial on `e (0, 1)` or not.

Consequently the twisted determinant sign `TauCeti.torusTwistSign` of the cover vanishes exactly
when the sign prescribed by its return map does
(`TauCeti.torusTwistSign_eq_zero_iff_orbitTorusTwistSign_eq_zero`), and the four twisted operators
are all nondegenerate, so that the label `(σ, i)` of the cover is defined, exactly when
`det (1 - P ^ n) ≠ 0` and `det (1 + P ^ n) ≠ 0` (`TauCeti.forall_torusTwistSign_ne_zero_iff`).
Since `det (1 - P ^ (2 n)) = det (1 - P ^ n) det (1 + P ^ n)`, this holds as soon as
`det (1 - P ^ (2 n)) ≠ 0` (`TauCeti.torusTwistSign_ne_zero_of_det_one_sub_pow_ne_zero`): an orbit
whose iterates up to period `2 N` are nondegenerate has regular twisted normal operators on all the
covers of its orbit torus of period at most `N` along `γ`, the twists by `-1` along the orbit
included.

The kernel of `D` on the covers is described by the return map for `C²` maps
(`TauCeti.exists_ne_zero_orbitTorusOperator_eq_zero_iff_eq_one_and_det_eq_zero`), and the Fredholm
realizations see `C¹` solutions; averaging in `s` produces a `C²` kernel element from a `C¹` one,
with the twists along every translation, those of the skew covers included
(`TauCeti.exists_contDiff_two_ne_zero_orbitTorusOperator_eq_zero_of_contDiff_one`).

These statements compare where the signs vanish. For the two characters nontrivial on `e (1, 0)`
the nonzero signs agree as well: both are `+`
(`TauCeti.torusTwistSign_eq_orbitTorusTwistSign_of_apply_ne_zero`). The determinant sign of the
twisted operator is the orientation transported from the complex-linear operator `∂bar + ν`
along the segment `∂bar + ν + τ μ conj`, `0 ≤ τ ≤ 1`, read against the orientation given by
bijectivity. Each loop `2 (ν + τ μ conj)` of this segment is again symmetric, so by the kernel
criterion above no operator of the segment has a nonzero solution twisted nontrivially on
`e (1, 0)`. The whole segment is therefore invertible, and the sign is `+`
(`TauCeti.torusTwistSign_eq_one_of_apply_ne_zero`). For the two characters trivial on `e (1, 0)`
the operators may degenerate along such a segment. For them this file proves the identification
with `sgn det (1 ∓ P ^ n)` by deformation, from complex-linear loops:

* **Deformation.** Along a segment of loops `S + t (S' - S)`, `0 ≤ t ≤ 1`, whose prescribed signs
  never vanish, the twisted operators stay nondegenerate, so the twisted determinant signs are
  constant (`TauCeti.torusTwistSign_eq_of_forall_orbitTorusTwistSign_ne_zero`, from
  `TauCeti.torusTwistSign_eq_of_forall_eq_bot`). The return maps depend continuously on `t`, so by
  the intermediate value theorem the prescribed signs are constant as well
  (`TauCeti.orbitTorusTwistSign_eq_of_forall_ne_zero`). Hence the identification of the twisted
  signs with the prescribed signs propagates along such a segment
  (`TauCeti.torusTwistSign_eq_orbitTorusTwistSign_of_forall_ne_zero`).
* **Continuous families.** The same holds along a family of loops `x ↦ S x` depending continuously
  on `(x, t)` and indexed by a preconnected set of parameters at which the prescribed signs never
  vanish (`TauCeti.torusTwistSign_eq_of_isPreconnected_of_continuous`,
  `TauCeti.torusTwistSign_eq_orbitTorusTwistSign_of_isPreconnected_of_continuous`). The return map
  of the segment from `S x` to `S y` depends continuously on `y` and on the parameter of the
  segment, which ranges over a compact interval, so for `y` near `x` the whole segment prescribes
  nonzero signs, and the segment statements apply near every point. Such families need not be
  affine in the parameter, as deformations of a loop through its fundamental solution are not.
* **Complex-linear loops.** If `μ = 0` the loop `2 ν` commutes with multiplication by `i`, and so
  does its return map (`TauCeti.commute_dysonSeriesLeft`), which is therefore multiplication by a
  complex number `λ`, with `det (1 ∓ P ^ n) = |1 ∓ λ ^ n|² ≥ 0`
  (`TauCeti.orbitTorusTwistSign_ne_neg_one_of_commute`). The twisted operators are complex linear,
  so their signs are not `-1` either, and the two signs vanish together; so they agree
  (`TauCeti.torusTwistSign_eq_orbitTorusTwistSign_of_complexLinear`).

So the twisted determinant signs of a loop joined to a complex-linear loop by a segment along
which the prescribed signs never vanish are the signs prescribed by its return map. This does not
reach the untwisted sign of a positive hyperbolic loop, `sgn det (1 - P) = -1`: along a segment
from a complex-linear loop, where that sign is `+`, it would have to vanish.

* **Rotating the frame.** Reading a loop `S(t) = 2 (ν + μ conj)` in the frame rotating by
  `e^(k π i t / d)`, `k ∈ ℤ`, gives the loop
  `S'(t) = 2 ((ν + k π / (2 d)) + μ e^(2 k π i t / d) conj)`. Its propagator is that of `S`
  followed by the rotation (`TauCeti.dysonSeriesLeft_apply_of_rotate`), so its return map is
  `(-1) ^ k P` (`TauCeti.dysonSeriesLeft_apply_eq_cexp_mul_of_rotate`), and that of the cover
  with periods `q ℓ` and `a ℓ + n d i` is `(-1) ^ (k n) P ^ n`; `-P` prescribes on `χ` the sign
  that `P` prescribes on `χ + ι`, for the character `ι` nontrivial on the orbit only
  (`TauCeti.orbitTorusTwistSign_neg`). For odd `k n` the frame changes sign along the period
  `a ℓ + n d i`, and the twisted sign of `S'` at `χ` is that of `S` at `χ + k n ι`
  (`TauCeti.torusTwistSign_eq_torusTwistSign_add_zsmul`). Hence the identification of the twisted
  signs with the prescribed signs passes from `S` to `S'`
  (`TauCeti.torusTwistSign_eq_orbitTorusTwistSign_of_rotate`). Applied to a hyperbolic model,
  this reaches hyperbolic loops of every Conley–Zehnder index, which segments of nondegenerate
  loops from that model do not.

## Main results

* `TauCeti.orbitTorusOperator_comp_equivRealProdCLM_symm_apply`: on `V = ℂ` with `J₀ = i`, the
  orbit-torus operator is twice `∂bar + ν + μ conj`.
* `TauCeti.signTwisted_inf_contDiffCauchyRiemannKernel_ne_bot_iff_orbitTorusTwistSign_eq_zero`:
  on a finite cover of the orbit torus, the operator twisted by `χ` is degenerate exactly when the
  sign prescribed by the return map `P ^ n` of the cover vanishes.
* `TauCeti.torusTwistSign_eq_zero_iff_orbitTorusTwistSign_eq_zero`: the same for the twisted
  determinant signs of the realizations.
* `TauCeti.forall_torusTwistSign_ne_zero_iff`: all four twisted signs of the cover are nonzero
  exactly when `det (1 - P ^ n) ≠ 0` and `det (1 + P ^ n) ≠ 0`.
* `TauCeti.torusTwistSign_ne_zero_of_det_one_sub_pow_ne_zero`: they are nonzero when
  `det (1 - P ^ (2 n)) ≠ 0`.
* `TauCeti.torusTwistSign_eq_one_of_apply_ne_zero`,
  `TauCeti.torusTwistSign_eq_orbitTorusTwistSign_of_apply_ne_zero`: the twisted sign of a
  character nontrivial on the circle period `e (1, 0)` of the cover is `+`, the sign prescribed by
  the return map.
* `TauCeti.torusTwistSign_eq_of_forall_orbitTorusTwistSign_ne_zero`: the twisted signs are constant
  along a segment of loops whose prescribed signs never vanish.
* `TauCeti.continuous_toMatrix_dysonSeriesLeft_pow`: the matrix of the return map `P_x ^ n` of a
  family of loops depending continuously on `(x, t)` depends continuously on `x`.
* `TauCeti.torusTwistSign_eq_orbitTorusTwistSign_of_forall_ne_zero`: the identification of the
  twisted signs with the prescribed signs propagates along such a segment.
* `TauCeti.torusTwistSign_eq_of_isPreconnected_of_continuous`,
  `TauCeti.torusTwistSign_eq_orbitTorusTwistSign_of_isPreconnected_of_continuous`: the twisted
  signs, and their identification with the prescribed signs, are constant along continuous families
  of loops on a preconnected set of parameters whose prescribed signs never vanish.
* `TauCeti.torusTwistSign_eq_orbitTorusTwistSign_of_complexLinear`: for a complex-linear loop the
  twisted signs are the prescribed signs.
* `TauCeti.torusTwistSign_eq_orbitTorusTwistSign_of_isPreconnected`: in a family of loops affine in
  a parameter, the identification propagates through every preconnected set of parameters inside
  an open set of nondegenerate loops.
* `TauCeti.torusTwistSign_eq_torusTwistSign_add_zsmul`: in the frame rotating by
  `e^(k π i t / d)`, the twisted sign at `χ` on the cover with periods `q ℓ` and `a ℓ + n d i` is
  the twisted sign of the original operator at `χ + k n ι`.
* `TauCeti.dysonSeriesLeft_apply_eq_cexp_mul_of_rotate`: in the frame rotating by
  `e^(k π i t / d)`, the return map is multiplied by `e^(k π i)`.
* `TauCeti.torusTwistSign_eq_orbitTorusTwistSign_of_rotate`: the identification of the twisted
  signs with the prescribed signs passes to the loop read in a rotating frame.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818--893.
* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127--158, Lemma 3.2 (the operators of the orbit tori and the signs of `det (1 ∓ P)`).
-/

public section

noncomputable section

open Bundle Complex ComplexConjugate
open scoped Manifold ContDiff ENNReal RealInnerProductSpace

namespace TauCeti

/-! ### The orbit-torus operator on the complex line -/

section Plane

variable {S : ℝ → ℂ →L[ℝ] ℂ} {ν μ : ℂ → ℂ}

/-- **The orbit-torus operator on `ℂ` is twice a normal Cauchy–Riemann operator.** Let `J₀ = i`
and let `S(t) = 2 (ν + μ conj)` at the points of imaginary part `t`. For `u = v ∘ e⁻¹`, where
`e z = (Re z, Im z)`, the operator `D u = ∂s u + (i ∂t u + S(t) u)` at `e z` is
`2 (∂bar v + ν v + μ conj v)` at `z`. -/
theorem orbitTorusOperator_comp_equivRealProdCLM_symm_apply
    (hνμ : ∀ z w, S z.im w = 2 * (ν z * w + μ z * conj w)) (v : ℂ → ℂ) (z : ℂ) :
    orbitTorusOperator (I • ContinuousLinearMap.id ℝ ℂ) S (v ∘ equivRealProdCLM.symm)
        (equivRealProdCLM z) =
      2 * (conjWirtingerDeriv v z 1 + ν z * v z + μ z * conj (v z)) := by
  rw [orbitTorusOperator_apply, equivRealProdCLM.symm.comp_right_fderiv,
    ContinuousLinearEquiv.symm_apply_apply, conjWirtingerDeriv_apply]
  simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
    equivRealProdCLM_symm_apply, stdComplexLineReal_eq, stdComplexLineImag_eq,
    smul_apply, ContinuousLinearMap.id_apply, equivRealProdCLM_apply, Complex.re_add_im,
    Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero, one_mul, zero_add, smul_eq_mul,
    mul_one, hνμ z]
  field_simp
  ring

variable {v : ℂ → ℂ}

/-- On `V = ℂ` with `J₀ = i`, the kernel of the orbit-torus operator, read on the plane, is the
kernel of `∂bar + ν + μ conj`. -/
theorem forall_orbitTorusOperator_comp_equivRealProdCLM_symm_eq_zero_iff
    (hνμ : ∀ z w, S z.im w = 2 * (ν z * w + μ z * conj w)) :
    (∀ p, orbitTorusOperator (I • ContinuousLinearMap.id ℝ ℂ) S (v ∘ equivRealProdCLM.symm) p =
        0) ↔ ∀ z, conjWirtingerDeriv v z 1 + ν z * v z + μ z * conj (v z) = 0 := by
  refine ⟨fun h z ↦ ?_, fun h p ↦ ?_⟩
  · have := h (equivRealProdCLM z)
    rwa [orbitTorusOperator_comp_equivRealProdCLM_symm_apply hνμ, mul_eq_zero,
      or_iff_right two_ne_zero] at this
  · rw [← equivRealProdCLM.apply_symm_apply p,
      orbitTorusOperator_comp_equivRealProdCLM_symm_apply hνμ, h, mul_zero]

/-- Twists of a map on the plane along a translation `a`, read in the real coordinates: `v` is
twisted by `ε` along `a` exactly when `v ∘ equivRealProdCLM.symm` is twisted by `ε` along the
translation by `(Re a, Im a)`. -/
theorem comp_equivRealProdCLM_symm_twist_iff {a : ℂ} {ε : ℝ} :
    (∀ p, (v ∘ equivRealProdCLM.symm) (p + (a.re, a.im)) =
        ε • (v ∘ equivRealProdCLM.symm) p) ↔ ∀ z, v (z + a) = ε • v z := by
  have h (p : ℝ × ℝ) : equivRealProdCLM.symm (p + (a.re, a.im)) =
      equivRealProdCLM.symm p + a := by
    rw [map_add, equivRealProdCLM_symm_apply (a.re, a.im), Complex.re_add_im]
  simp only [Function.comp_apply, h]
  refine ⟨fun H z ↦ ?_, fun H p ↦ H _⟩
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using H (equivRealProdCLM z)

variable {ℓ d : ℝ}

/-- **The `C¹` kernel of the orbit-torus operator on `ℂ`.** Let `S` be a `C¹`, `d`-periodic path
of symmetric real-linear maps of `ℂ`, written `S(t) = 2 (ν + μ conj)` at the points of imaginary
part `t`, and let `Ψ = dysonSeriesLeft (i ∘ S)` be the propagator of `w' = i S(t) w`. On the
finite cover of the torus `ℂ ⧸ (ℓ ℤ + d i ℤ)` with deck group spanned by `k ℓ` and `a ℓ + n d i`,
`k, n > 0`, and for signs `ε₁` and `ε₂`, the operator `∂bar + ν + μ conj` has a nonzero `C¹`
solution `v` on the plane with `v (z + k ℓ) = ε₁ v z` and `v (z + a ℓ + n d i) = ε₂ v z` exactly
when `ε₁ = 1` and `det (ε₂ - Ψ(d) ^ n) = 0`. -/
theorem exists_ne_zero_mem_contDiffCauchyRiemannKernel_iff (hℓ : 0 < ℓ) (hd : 0 < d)
    (hS : ∀ t x y, ⟪S t x, y⟫ = ⟪x, S t y⟫) (hS1 : ContDiff ℝ 1 S) (hper : Function.Periodic S d)
    (hνμ : ∀ z w, S z.im w = 2 * (ν z * w + μ z * conj w)) {ε₁ ε₂ : ℝ} (hε₁ : ε₁ ^ 2 = 1)
    (hε₂ : ε₂ ^ 2 = 1) {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (a : ℤ) :
    (∃ v ∈ contDiffCauchyRiemannKernel ν μ, v ≠ 0 ∧ (∀ z, v (z + k * ℓ) = ε₁ • v z) ∧
        ∀ z, v (z + (a * ℓ + n * d * I)) = ε₂ • v z) ↔
      ε₁ = 1 ∧ LinearMap.det ((ε₂ • 1 - dysonSeriesLeft
        (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d ^ n : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = 0 := by
  -- `J₀ = i` is skew-adjoint and squares to `-1`.
  have hJ₀ (x y : ℂ) : ⟪(I • ContinuousLinearMap.id ℝ ℂ) x, y⟫ =
      -⟪x, (I • ContinuousLinearMap.id ℝ ℂ) y⟫ := by
    simpa using Complex.real_inner_I_mul_left x y
  have hJ₀sq (x : ℂ) :
      (I • ContinuousLinearMap.id ℝ ℂ) ((I • ContinuousLinearMap.id ℝ ℂ) x) = -x := by
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Complex.I_mul_I_mul]
  -- The two twists, read in the real coordinates `(s, t)`.
  have htw₁ (v : ℂ → ℂ) :=
    comp_equivRealProdCLM_symm_twist_iff (v := v) (a := k * ℓ) (ε := ε₁)
  have htw₂ (v : ℂ → ℂ) :=
    comp_equivRealProdCLM_symm_twist_iff (v := v) (a := a * ℓ + n * d * I) (ε := ε₂)
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.natCast_re,
    Complex.natCast_im, Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero,
    add_zero, zero_add] at htw₁ htw₂
  rw [← exists_ne_zero_orbitTorusOperator_eq_zero_iff_eq_one_and_det_eq_zero hℓ hd hJ₀ hJ₀sq hS
    hS1 hper hε₁ hε₂ hk hn a]
  constructor
  · rintro ⟨v, hvk, hv0, h₁, h₂⟩
    obtain ⟨hvk, hC1⟩ := mem_contDiffCauchyRiemannKernel.1 hvk
    have hv := (mem_cauchyRiemannKernel.1 hvk).2
    have hu0 : v ∘ equivRealProdCLM.symm ≠ 0 := fun h ↦ hv0 <| funext fun z ↦ by
      have hz := congr_fun h (equivRealProdCLM z)
      rwa [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] at hz
    -- A `C²` kernel element with the same twists, by averaging in `s`.
    obtain ⟨w, hw, hw0, htw, hDw⟩ :=
      exists_contDiff_two_ne_zero_orbitTorusOperator_eq_zero_of_contDiff_one hJ₀sq hS1
        (hC1.comp equivRealProdCLM.symm.contDiff) hu0
        ((forall_orbitTorusOperator_comp_equivRealProdCLM_symm_eq_zero_iff hνμ).2 hv)
    refine ⟨w, hw, hw0, fun s t ↦ ?_, fun s t ↦ ?_, hDw⟩
    · simpa using htw _ _ ((htw₁ v).2 h₁) (s, t)
    · simpa using htw _ _ ((htw₂ v).2 h₂) (s, t)
  · rintro ⟨w, hw, hw0, hs, ht, hD⟩
    have hvw : (w ∘ equivRealProdCLM) ∘ equivRealProdCLM.symm = w := by
      funext p
      simp
    have hv1 : ContDiff ℝ 1 (w ∘ equivRealProdCLM) :=
      (hw.of_le (by norm_num)).comp equivRealProdCLM.contDiff
    refine ⟨w ∘ equivRealProdCLM, mem_contDiffCauchyRiemannKernel.2
      ⟨mem_cauchyRiemannKernel.2 ⟨hv1.differentiable one_ne_zero,
        (forall_orbitTorusOperator_comp_equivRealProdCLM_symm_eq_zero_iff hνμ).1 (by rwa [hvw])⟩,
        hv1⟩, fun h ↦ hw0 ?_, (htw₁ _).1 ?_, (htw₂ _).1 ?_⟩
    · rw [← hvw, h, Pi.zero_comp]
    · rw [hvw]
      rintro ⟨s, t⟩
      simpa using hs s t
    · rw [hvw]
      rintro ⟨s, t⟩
      simpa using ht s t

end Plane

/-! ### Sign characters and the return map -/

section Characters

variable {S : ℝ → ℂ →L[ℝ] ℂ} {ν μ : ℂ → ℂ} {ℓ d : ℝ} {Λ : AddSubgroup ℂ}

/-- A finite cover of the orbit torus with the period `e (1, 0) = q ℓ` winds at least once around
the circle, `q > 0`: the basis `e` is injective. -/
theorem circleDegree_pos_of_orbitTorusCover {e : ℤ × ℤ ≃+ Λ} {q : ℕ}
    (he₁ : (e (1, 0) : ℂ) = q * ℓ) : 0 < q :=
  Nat.pos_of_ne_zero fun hq ↦ by
    have h : e (1, 0) = e 0 := Subtype.ext (by simp [he₁, hq])
    simpa using e.injective h

/-- A finite cover of the orbit torus with periods `e (1, 0) = q ℓ` and `e (0, 1) = a ℓ + n d i`
winds at least once along the orbit, `n > 0`: for `n = 0` the periods satisfy
`q e (0, 1) = a e (1, 0)`, but `e` is injective and `q > 0`. -/
theorem orbitDegree_pos_of_orbitTorusCover {e : ℤ × ℤ ≃+ Λ} {q n : ℕ} {a : ℤ}
    (he₁ : (e (1, 0) : ℂ) = q * ℓ) (he₂ : (e (0, 1) : ℂ) = a * ℓ + n * d * I) : 0 < n :=
  Nat.pos_of_ne_zero fun hn ↦ by
    have h : q • e (0, 1) = a • e (1, 0) := Subtype.ext (by simp [he₁, he₂, hn]; ring)
    rw [← map_nsmul, ← map_zsmul] at h
    have hq : q = 0 := by simpa using congrArg Prod.snd (e.injective h)
    exact (circleDegree_pos_of_orbitTorusCover he₁).ne' hq

/-- **The degenerate twists of an orbit torus and of its finite covers.** Let `S` be a `C¹`,
`d`-periodic path of symmetric real-linear maps of `ℂ`, written `S(t) = 2 (ν + μ conj)` at the
points of imaginary part `t`, and let `P` be the matrix, in the basis `(1, i)`, of the return map
`Ψ(d)`, where `Ψ = dysonSeriesLeft (i ∘ S)` is the propagator of `w' = i S(t) w`. Let
`e : ℤ × ℤ ≃+ Λ` be a basis of the lattice `Λ` with `e (1, 0) = k ℓ` and `e (0, 1) = a ℓ + n d i`
(so `k, n > 0`): the torus `ℂ ⧸ Λ` is the finite cover of the orbit torus `ℂ ⧸ (ℓ ℤ + d i ℤ)` with
this deck group, and the orbit torus itself is the case `k = n = 1`, `a = 0`. Then for every sign
character `χ` of `Λ`, the operator `∂bar + ν + μ conj` has a nonzero `C¹` solution on the plane
twisted by `χ` exactly when the sign `TauCeti.orbitTorusTwistSign (P ^ n) (χ ∘ e)` prescribed by
the return map `P ^ n` of the cover vanishes. -/
theorem signTwisted_inf_contDiffCauchyRiemannKernel_ne_bot_iff_orbitTorusTwistSign_eq_zero
    (hℓ : 0 < ℓ) (hd : 0 < d) (hS : ∀ t x y, ⟪S t x, y⟫ = ⟪x, S t y⟫) (hS1 : ContDiff ℝ 1 S)
    (hper : Function.Periodic S d) (hνμ : ∀ z w, S z.im w = 2 * (ν z * w + μ z * conj w))
    {k n : ℕ} (a : ℤ) (e : ℤ × ℤ ≃+ Λ)
    (he₁ : (e (1, 0) : ℂ) = k * ℓ) (he₂ : (e (0, 1) : ℂ) = a * ℓ + n * d * I)
    (χ : Λ →+ ZMod 2) :
    signTwisted ℝ Λ.subtype χ ⊓ contDiffCauchyRiemannKernel ν μ ≠ ⊥ ↔
      orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
        ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d : ℂ →L[ℝ] ℂ) :
          ℂ →ₗ[ℝ] ℂ) ^ n) (χ.comp e.toAddMonoidHom) = 0 := by
  set ψ := χ.comp e.toAddMonoidHom with hψ
  set ε₁ : ℝ := ((((-1 : ℤˣ) ^ ψ (1, 0) : ℤˣ) : ℤ) : ℝ) with hε₁
  set ε₂ : ℝ := ((((-1 : ℤˣ) ^ ψ (0, 1) : ℤˣ) : ℤ) : ℝ) with hε₂
  have hsq (u : ℤˣ) : ((u : ℤ) : ℝ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num
  -- Twisted maps along `Λ` are those twisted by `ε₁` along `e (1, 0)` and by `ε₂` along `e (0, 1)`.
  have htw (v : ℂ → ℂ) : v ∈ signTwisted ℝ Λ.subtype χ ↔
      (∀ z, v (z + k * ℓ) = ε₁ • v z) ∧ ∀ z, v (z + (a * ℓ + n * d * I)) = ε₂ • v z := by
    rw [← signTwisted_comp_of_surjective (f := e.toAddMonoidHom) e.surjective,
      mem_signTwisted_int_prod_iff]
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddSubgroup.coe_subtype,
      AddEquiv.coe_toAddMonoidHom, he₁, he₂, Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, hε₁, hε₂,
      hψ]
  have hne : signTwisted ℝ Λ.subtype χ ⊓ contDiffCauchyRiemannKernel ν μ ≠ ⊥ ↔
      ∃ v ∈ contDiffCauchyRiemannKernel ν μ, v ≠ 0 ∧ (∀ z, v (z + k * ℓ) = ε₁ • v z) ∧
        ∀ z, v (z + (a * ℓ + n * d * I)) = ε₂ • v z := by
    rw [Submodule.ne_bot_iff]
    refine ⟨fun ⟨v, hv, hv0⟩ ↦ ?_, fun ⟨v, hv, hv0, h⟩ ↦ ⟨v, ⟨(htw v).2 h, hv⟩, hv0⟩⟩
    exact ⟨v, hv.2, hv0, (htw v).1 hv.1⟩
  rw [hne, exists_ne_zero_mem_contDiffCauchyRiemannKernel_iff hℓ hd hS hS1 hper hνμ (hsq _)
    (hsq _) (circleDegree_pos_of_orbitTorusCover he₁) (orbitDegree_pos_of_orbitTorusCover he₁ he₂)
    a, orbitTorusTwistSign_def, ← LinearMap.det_toMatrix basisOneI]
  simp only [ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.toLinearMap_one, ContinuousLinearMap.toLinearMap_pow, map_sub, map_smul,
    LinearMap.toMatrix_one, LinearMap.toMatrix_pow]
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h01 (ψ (1, 0)) with h₁ | h₁ <;> rcases h01 (ψ (0, 1)) with h₂ | h₂ <;>
    simp only [h₁, h₂, uzpow_zero, uzpow_one, Units.val_one, Units.val_neg, Int.cast_one,
      Int.cast_neg, neg_one_smul, one_smul, ← neg_add', Matrix.det_neg, ite_true, one_ne_zero,
      ite_false, sign_eq_zero_iff, true_and] <;> norm_num

/-- **The segment to the complex-linear part of a symmetric loop.** If the loop
`S(t) = 2 (ν + μ conj)` is symmetric, `C¹` and `d`-periodic, then so is `2 (ν + τ μ conj)` for
every real `τ`. With `J₀ = i` it is `((1 + τ) / 2) S + ((τ - 1) / 2) J₀ S J₀`, since
`J₀ S J₀ = 2 (-ν + μ conj)`, and `J₀ S J₀` is symmetric because `J₀` is skew-adjoint. -/
private theorem exists_symm_loop_ofReal_mul (hS : ∀ t x y, ⟪S t x, y⟫ = ⟪x, S t y⟫)
    (hS1 : ContDiff ℝ 1 S) (hper : Function.Periodic S d)
    (hνμ : ∀ z w, S z.im w = 2 * (ν z * w + μ z * conj w)) (τ : ℝ) :
    ∃ S' : ℝ → ℂ →L[ℝ] ℂ, (∀ t x y, ⟪S' t x, y⟫ = ⟪x, S' t y⟫) ∧ ContDiff ℝ 1 S' ∧
      Function.Periodic S' d ∧ ∀ z w, S' z.im w = 2 * (ν z * w + τ * μ z * conj w) := by
  set J : ℂ →L[ℝ] ℂ := I • ContinuousLinearMap.id ℝ ℂ with hJ
  have hJ_apply (x : ℂ) : J x = I * x := by simp [hJ]
  have hJ_inner (x y : ℂ) : ⟪J x, y⟫ = -⟪x, J y⟫ := by
    simpa [hJ_apply] using Complex.real_inner_I_mul_left x y
  refine ⟨fun t ↦ ((1 + τ) / 2) • S t + ((τ - 1) / 2) • (J ∘L S t ∘L J), fun t x y ↦ ?_,
    ?_, fun t ↦ ?_, fun z w ↦ ?_⟩
  · simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, inner_add_left,
      inner_add_right, real_inner_smul_left, real_inner_smul_right, hS, hJ_inner, neg_neg]
  · fun_prop
  · simp only [hper t]
  · simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, hJ_apply, hνμ,
      Complex.real_smul, map_mul, Complex.conj_I]
    push_cast
    linear_combination ((τ - 1) * (ν z * w - μ z * conj w)) * Complex.I_sq

end Characters

/-- The exponential identity behind a rotating frame:
`e^(2 k π i t / d) conj (e^(k π i t / d)) = e^(k π i t / d)`. -/
theorem cexp_mul_conj_cexp {d : ℝ} (hd : d ≠ 0) (k : ℤ) (t : ℝ) :
    cexp (2 * k * Real.pi * I * t / d) * conj (cexp ((k * Real.pi / d : ℝ) * t * I)) =
      cexp ((k * Real.pi / d : ℝ) * t * I) := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd
  push_cast
  field_simp
  ring

/-! ### Loops with coefficients on the torus -/

section Regularity

variable {S : ℝ → ℂ →L[ℝ] ℂ} {Λ : AddSubgroup ℂ} [DiscreteTopology Λ]

/-- **A loop with `Cⁿ` coefficients is `Cⁿ`.** A loop written
`S (Im z) w = 2 (ν z w + μ z conj w)` with `Cⁿ` coefficients `ν`, `μ` on `ℂ ⧸ Λ` is `Cⁿ`: the
converse of `TauCeti.exists_contMDiff_apply_im_eq_two_mul`. -/
theorem contDiff_of_apply_im_eq_two_mul {n : ℕ∞ω} {ν μ : ℂ ⧸ Λ → ℂ}
    (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n μ)
    (hνμ : ∀ (z : ℂ) w, S z.im w = 2 * (ν z * w + μ z * conj w)) : ContDiff ℝ n S := by
  have hc {f : ℂ ⧸ Λ → ℂ} (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n f) :
      ContDiff ℝ n fun t : ℝ ↦ 2 * f (t * I : ℂ) :=
    contDiff_const.mul ((contMDiff_iff_contDiff.1
      ((Λ.contMDiff_quotient_iff (I := 𝓘(ℝ, ℂ)) (n := ω) le_top f).1 hf)).comp
        (Complex.ofRealCLM.contDiff.mul contDiff_const))
  have hS : S = fun t : ℝ ↦ (2 * ν (t * I : ℂ)) • ContinuousLinearMap.id ℝ ℂ +
      (2 * μ (t * I : ℂ)) • (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
    funext t
    refine ContinuousLinearMap.ext fun w ↦ ?_
    have h := hνμ (t * I) w
    rw [Complex.mul_I_im, Complex.ofReal_re] at h
    simp only [h, FunLike.coe_add, FunLike.coe_smul, ContinuousLinearMap.coe_id',
      ContinuousLinearEquiv.coe_coe, Pi.add_apply, Pi.smul_apply, id_eq, Complex.conjCLE_apply,
      smul_eq_mul]
    ring
  rw [hS]
  exact ((hc hν).smul contDiff_const).add ((hc hμ).smul contDiff_const)

end Regularity

/-! ### The twisted determinant signs of an orbit torus -/

section Sobolev

variable {S : ℝ → ℂ →L[ℝ] ℂ} {ℓ d : ℝ} {Λ : AddSubgroup ℂ} [DiscreteTopology Λ]
  [IsZLattice ℝ Λ.toIntSubmodule] (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ))
  {ν μ : ℂ ⧸ Λ → ℂ} (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The twisted signs of an orbit torus and of its finite covers vanish where the return map
says.** Let the normal operator `∂bar + ν + μ conj` of the torus `ℂ ⧸ Λ`, with smooth coefficients,
be the orbit-torus operator `∂s + i ∂t + S(t)`: `S(t) = 2 (ν + μ conj)` at the points of imaginary
part `t`, for a `d`-periodic path `S` of symmetric real-linear maps of `ℂ`, which is then smooth
(`TauCeti.contDiff_of_apply_im_eq_two_mul`). Let
`e : ℤ × ℤ ≃+ Λ` be a basis with `e (1, 0) = k ℓ` and `e (0, 1) = a ℓ + n d i`, so that
`ℂ ⧸ Λ` is a finite cover of the orbit torus `ℂ ⧸ (ℓ ℤ + d i ℤ)` (the orbit torus itself for
`k = n = 1`, `a = 0`), and let `P` be the matrix of the return map `Ψ(d)` in the basis `(1, i)`.
Then for `1 < p < ∞` the twisted determinant sign of `χ` vanishes exactly when the sign
`TauCeti.orbitTorusTwistSign (P ^ n) (χ ∘ e)` prescribed by the return map `P ^ n` of the cover
does. -/
theorem torusTwistSign_eq_zero_iff_orbitTorusTwistSign_eq_zero (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hℓ : 0 < ℓ) (hd : 0 < d) (hS : ∀ t x y, ⟪S t x, y⟫ = ⟪x, S t y⟫)
    (hper : Function.Periodic S d)
    (hνμ : ∀ (z : ℂ) w, S z.im w = 2 * (ν z * w + μ z * conj w))
    {k n : ℕ} (a : ℤ) (e : ℤ × ℤ ≃+ Λ)
    (he₁ : (e (1, 0) : ℂ) = k * ℓ) (he₂ : (e (0, 1) : ℂ) = a * ℓ + n * d * I)
    (χ : Λ →+ ZMod 2) :
    torusTwistSign A hν hμ hp hp_top χ = 0 ↔
      orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
        ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d : ℂ →L[ℝ] ℂ) :
          ℂ →ₗ[ℝ] ℂ) ^ n) (χ.comp e.toAddMonoidHom) = 0 := by
  have hS1 : ContDiff ℝ 1 S :=
    (contDiff_of_apply_im_eq_two_mul hν hμ hνμ).of_le (by simp)
  rw [torusTwistSign_eq_zero_iff]
  exact signTwisted_inf_contDiffCauchyRiemannKernel_ne_bot_iff_orbitTorusTwistSign_eq_zero hℓ hd
    hS hS1 hper hνμ a e he₁ he₂ χ

/-- **Regular orbit tori and covers.** Under the hypotheses of
`TauCeti.torusTwistSign_eq_zero_iff_orbitTorusTwistSign_eq_zero`, the four twisted determinant
signs of the cover `ℂ ⧸ Λ` of the orbit torus are all nonzero, so that its label `(σ, i)` is
defined, exactly when the return map `P ^ n` of the cover has neither `1` nor `-1` as an
eigenvalue: `det (1 - P ^ n) ≠ 0` and `det (1 + P ^ n) ≠ 0`. -/
theorem forall_torusTwistSign_ne_zero_iff (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hℓ : 0 < ℓ) (hd : 0 < d) (hS : ∀ t x y, ⟪S t x, y⟫ = ⟪x, S t y⟫)
    (hper : Function.Periodic S d)
    (hνμ : ∀ (z : ℂ) w, S z.im w = 2 * (ν z * w + μ z * conj w))
    {k n : ℕ} (a : ℤ) (e : ℤ × ℤ ≃+ Λ)
    (he₁ : (e (1, 0) : ℂ) = k * ℓ) (he₂ : (e (0, 1) : ℂ) = a * ℓ + n * d * I) :
    (∀ χ, torusTwistSign A hν hμ hp hp_top χ ≠ 0) ↔
      (1 - LinearMap.toMatrix basisOneI basisOneI
        ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d : ℂ →L[ℝ] ℂ) :
          ℂ →ₗ[ℝ] ℂ) ^ n).det ≠ 0 ∧
      (1 + LinearMap.toMatrix basisOneI basisOneI
        ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d : ℂ →L[ℝ] ℂ) :
          ℂ →ₗ[ℝ] ℂ) ^ n).det ≠ 0 := by
  rw [← forall_orbitTorusTwistSign_ne_zero_iff]
  simp_rw [ne_eq, torusTwistSign_eq_zero_iff_orbitTorusTwistSign_eq_zero A hν hμ hp hp_top hℓ hd
    hS hper hνμ a e he₁ he₂]
  refine ⟨fun h ψ ↦ ?_, fun h χ ↦ h _⟩
  have hψ : (ψ.comp e.symm.toAddMonoidHom).comp e.toAddMonoidHom = ψ := by
    ext g
    simp
  have hχ := h (ψ.comp e.symm.toAddMonoidHom)
  rwa [hψ] at hχ

/-- **Covers of an orbit torus whose doubled return map is nondegenerate are regular.** Under the
hypotheses of `TauCeti.torusTwistSign_eq_zero_iff_orbitTorusTwistSign_eq_zero`, if the return map
`P ^ (2 n)` of the doubled cover has no eigenvalue `1`, `det (1 - P ^ (2 n)) ≠ 0`, then the four
twisted determinant signs of the cover `ℂ ⧸ Λ` are nonzero. Since
`det (1 - P ^ (2 n)) = det (1 - P ^ n) det (1 + P ^ n)`, nondegeneracy of the orbit up to the
period `2 n d` controls the twists by `-1` along the orbit of every cover of period `n d`. -/
theorem torusTwistSign_ne_zero_of_det_one_sub_pow_ne_zero (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hℓ : 0 < ℓ) (hd : 0 < d) (hS : ∀ t x y, ⟪S t x, y⟫ = ⟪x, S t y⟫)
    (hper : Function.Periodic S d)
    (hνμ : ∀ (z : ℂ) w, S z.im w = 2 * (ν z * w + μ z * conj w))
    {k n : ℕ} (a : ℤ) (e : ℤ × ℤ ≃+ Λ)
    (he₁ : (e (1, 0) : ℂ) = k * ℓ) (he₂ : (e (0, 1) : ℂ) = a * ℓ + n * d * I)
    (hdet : (1 - LinearMap.toMatrix basisOneI basisOneI
        ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d : ℂ →L[ℝ] ℂ) :
          ℂ →ₗ[ℝ] ℂ) ^ (2 * n)).det ≠ 0)
    (χ : Λ →+ ZMod 2) : torusTwistSign A hν hμ hp hp_top χ ≠ 0 := by
  refine (forall_torusTwistSign_ne_zero_iff A hν hμ hp hp_top hℓ hd hS hper hνμ a e he₁
    he₂).2 ?_ χ
  set Q := LinearMap.toMatrix basisOneI basisOneI
    ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d : ℂ →L[ℝ] ℂ) :
      ℂ →ₗ[ℝ] ℂ)
  rw [pow_mul', show 1 - (Q ^ n) ^ 2 = (1 - Q ^ n) * (1 + Q ^ n) by noncomm_ring,
    Matrix.det_mul] at hdet
  exact mul_ne_zero_iff.1 hdet

/-- **The twisted signs of an orbit torus and of its covers along the circle are `+`.** Under the
hypotheses of `TauCeti.torusTwistSign_eq_zero_iff_orbitTorusTwistSign_eq_zero`, let the sign
character `χ` of `Λ` be nontrivial on the period `k ℓ = e (1, 0)` of the circle factor of the cover.
Then the twisted determinant sign of `χ` is `+`: the orientation transported from the complex
orientation of the complex-linear reference is the orientation given by bijectivity. -/
theorem torusTwistSign_eq_one_of_apply_ne_zero (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hℓ : 0 < ℓ) (hd : 0 < d) (hS : ∀ t x y, ⟪S t x, y⟫ = ⟪x, S t y⟫)
    (hper : Function.Periodic S d)
    (hνμ : ∀ (z : ℂ) w, S z.im w = 2 * (ν z * w + μ z * conj w))
    {k n : ℕ} (a : ℤ) (e : ℤ × ℤ ≃+ Λ)
    (he₁ : (e (1, 0) : ℂ) = k * ℓ) (he₂ : (e (0, 1) : ℂ) = a * ℓ + n * d * I)
    {χ : Λ →+ ZMod 2} (hχ : χ (e (1, 0)) ≠ 0) :
    torusTwistSign A hν hμ hp hp_top χ = 1 := by
  have hS1 : ContDiff ℝ 1 S :=
    (contDiff_of_apply_im_eq_two_mul hν hμ hνμ).of_le (by simp)
  rw [torusTwistSign_def]
  refine detLineSign_torusCanonicalDetLineOrientation_of_forall_bijective hp hp_top
    fun τ _ ↦ ?_
  rw [← torusCauchyRiemannSobolevL_ofReal_mul]
  refine bijective_torusCauchyRiemannSobolevL_of_ker_eq_bot A _ _ hp hp_top ?_
  -- `∂bar + ν + τ μ conj` is the orbit-torus operator of a symmetric loop, so its kernel twisted
  -- by `χ` is trivial: the sign the return map prescribes for `χ` is `+`.
  obtain ⟨S', hS', hS'1, hper', hνμ'⟩ := exists_symm_loop_ofReal_mul hS hS1 hper hνμ τ
  have hbot := (signTwisted_inf_contDiffCauchyRiemannKernel_ne_bot_iff_orbitTorusTwistSign_eq_zero
    hℓ hd hS' hS'1 hper' hνμ' a e he₁ he₂ χ).not.2
    (by rw [orbitTorusTwistSign_eq_one_of_apply_ne_zero _ (by simpa using hχ)]; decide)
  rw [ne_eq, not_not] at hbot
  -- The kernel of the realization is that twisted kernel, in the phase frame of `χ`.
  rw [← Submodule.subsingleton_iff_eq_bot]
  exact ((kerTorusCauchyRiemannSobolevLEquivSignTwisted A _ _ (signCharacterLift χ)
    (cexp_signCharacterLift χ) (ν₀ := fun z : ℂ ↦ ν z) (μ₀ := fun z : ℂ ↦ τ * μ z)
    (fun z ↦ by rfl) (fun z ↦ by rw [torusLinearPhase_mk, mul_assoc]) hp).trans
    (LinearEquiv.ofEq _ _ hbot)).toEquiv.subsingleton

/-- **The twisted signs of an orbit torus and of its covers along the circle are those of the
return map.** Under the hypotheses of
`TauCeti.torusTwistSign_eq_zero_iff_orbitTorusTwistSign_eq_zero`, for a sign character `χ`
nontrivial on the period `e (1, 0)` of the circle factor of the cover, the twisted determinant
sign of `χ` is the sign `TauCeti.orbitTorusTwistSign (P ^ n) (χ ∘ e)` prescribed by the return map
`P ^ n` of the cover, namely `+`. -/
theorem torusTwistSign_eq_orbitTorusTwistSign_of_apply_ne_zero (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hℓ : 0 < ℓ) (hd : 0 < d) (hS : ∀ t x y, ⟪S t x, y⟫ = ⟪x, S t y⟫)
    (hper : Function.Periodic S d)
    (hνμ : ∀ (z : ℂ) w, S z.im w = 2 * (ν z * w + μ z * conj w))
    {k n : ℕ} (a : ℤ) (e : ℤ × ℤ ≃+ Λ)
    (he₁ : (e (1, 0) : ℂ) = k * ℓ) (he₂ : (e (0, 1) : ℂ) = a * ℓ + n * d * I)
    {χ : Λ →+ ZMod 2} (hχ : χ (e (1, 0)) ≠ 0) :
    torusTwistSign A hν hμ hp hp_top χ =
      orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
        ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d : ℂ →L[ℝ] ℂ) :
          ℂ →ₗ[ℝ] ℂ) ^ n) (χ.comp e.toAddMonoidHom) := by
  rw [torusTwistSign_eq_one_of_apply_ne_zero A hν hμ hp hp_top hℓ hd hS hper hνμ a e he₁
    he₂ hχ, orbitTorusTwistSign_eq_one_of_apply_ne_zero _ (by simpa using hχ)]

/-- **The twisted signs of orbit tori are constant along nondegenerate segments of loops.** Let
`S` and `S'` be two loops as in `TauCeti.torusTwistSign_eq_zero_iff_orbitTorusTwistSign_eq_zero`,
written `2 (ν + μ conj)` and `2 (ν' + μ' conj)`, and `χ` a sign character of the cover `ℂ ⧸ Λ`. If
for every `0 ≤ t ≤ 1` the sign prescribed by the return map `P_t ^ n` of the loop
`S + t (S' - S)` is nonzero, then the twisted determinant signs of `χ` for `S` and `S'` agree: the
twisted operators along the segment are nondegenerate, so this is
`TauCeti.torusTwistSign_eq_of_forall_eq_bot`. -/
theorem torusTwistSign_eq_of_forall_orbitTorusTwistSign_ne_zero {S' : ℝ → ℂ →L[ℝ] ℂ}
    {ν' μ' : ℂ ⧸ Λ → ℂ} (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν')
    (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ') (hp : 1 < p) (hp_top : p ≠ ⊤) (hℓ : 0 < ℓ) (hd : 0 < d)
    (hS : ∀ t x y, ⟪S t x, y⟫ = ⟪x, S t y⟫) (hper : Function.Periodic S d)
    (hνμ : ∀ (z : ℂ) w, S z.im w = 2 * (ν z * w + μ z * conj w))
    (hS' : ∀ t x y, ⟪S' t x, y⟫ = ⟪x, S' t y⟫)
    (hper' : Function.Periodic S' d)
    (hνμ' : ∀ (z : ℂ) w, S' z.im w = 2 * (ν' z * w + μ' z * conj w))
    {k n : ℕ} (a : ℤ) (e : ℤ × ℤ ≃+ Λ)
    (he₁ : (e (1, 0) : ℂ) = k * ℓ) (he₂ : (e (0, 1) : ℂ) = a * ℓ + n * d * I) (χ : Λ →+ ZMod 2)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
      ((dysonSeriesLeft (fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L (S s + t • (S' s - S s))) d :
        ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) ^ n) (χ.comp e.toAddMonoidHom) ≠ 0) :
    torusTwistSign A hν hμ hp hp_top χ = torusTwistSign A hν' hμ' hp hp_top χ := by
  have hS1 : ContDiff ℝ 1 S :=
    (contDiff_of_apply_im_eq_two_mul hν hμ hνμ).of_le (by simp)
  have hS1' : ContDiff ℝ 1 S' :=
    (contDiff_of_apply_im_eq_two_mul hν' hμ' hνμ').of_le (by simp)
  refine torusTwistSign_eq_of_forall_eq_bot A hν hμ hν' hμ' hp hp_top χ fun t ht ↦ ?_
  by_contra hne
  -- The loop `S + t (S' - S)` is again a `C¹`, `d`-periodic loop of symmetric maps, written
  -- `2 (ν_t + μ_t conj)` with the coefficients of the segment.
  refine h t ht ((signTwisted_inf_contDiffCauchyRiemannKernel_ne_bot_iff_orbitTorusTwistSign_eq_zero
    (S := fun s ↦ S s + t • (S' s - S s)) (ν := fun z : ℂ ↦ ν z + t * (ν' z - ν z))
    (μ := fun z : ℂ ↦ μ z + t * (μ' z - μ z)) hℓ hd (fun s x y ↦ ?_)
    (hS1.add ((hS1'.sub hS1).const_smul t)) (fun s ↦ by simp only [hper s, hper' s])
    (fun z w ↦ ?_) a e he₁ he₂ χ).1 hne)
  · simp only [add_apply, smul_apply, sub_apply, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right, hS, hS']
  · simp only [add_apply, smul_apply, sub_apply, hνμ, hνμ', Complex.real_smul]
    ring

/-- The matrix in the basis `(1, i)` of the return map `P_x ^ n` of a family of loops `x ↦ G x`
depends continuously on the parameter `x` when the loops depend continuously on `(x, t)`. -/
theorem continuous_toMatrix_dysonSeriesLeft_pow {Y : Type*} [TopologicalSpace Y]
    {G : Y → ℝ → ℂ →L[ℝ] ℂ} (hG : Continuous (Function.uncurry G)) (d : ℝ) (n : ℕ) :
    Continuous fun y ↦ LinearMap.toMatrix basisOneI basisOneI
      ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L G y t) d : ℂ →L[ℝ] ℂ) :
        ℂ →ₗ[ℝ] ℂ) ^ n := by
  have hmat : Continuous fun f : ℂ →L[ℝ] ℂ ↦
      LinearMap.toMatrix basisOneI basisOneI (f : ℂ →ₗ[ℝ] ℂ) :=
    ((LinearMap.toMatrix basisOneI basisOneI).toLinearMap ∘ₗ
      ContinuousLinearMap.coeLM ℝ).continuous_of_finiteDimensional
  exact (hmat.comp ((continuous_parametric_dysonSeriesLeft
    (p := fun y t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L G y t) (continuous_const.clm_comp hG)).comp
      (continuous_id.prodMk (continuous_const (y := d))))).pow n

/-- **The identification of the twisted signs with the return map propagates along nondegenerate
segments.** Under the hypotheses of
`TauCeti.torusTwistSign_eq_of_forall_orbitTorusTwistSign_ne_zero`, if the twisted determinant sign
of `χ` for the loop `S` is the sign prescribed by its return map, then so is the twisted
determinant sign of `χ` for the loop `S'`: along the segment from `S` to `S'` both the twisted
determinant sign and the prescribed sign are constant
(`TauCeti.orbitTorusTwistSign_eq_of_forall_ne_zero`). -/
theorem torusTwistSign_eq_orbitTorusTwistSign_of_forall_ne_zero {S' : ℝ → ℂ →L[ℝ] ℂ}
    {ν' μ' : ℂ ⧸ Λ → ℂ} (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν')
    (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ') (hp : 1 < p) (hp_top : p ≠ ⊤) (hℓ : 0 < ℓ) (hd : 0 < d)
    (hS : ∀ t x y, ⟪S t x, y⟫ = ⟪x, S t y⟫) (hper : Function.Periodic S d)
    (hνμ : ∀ (z : ℂ) w, S z.im w = 2 * (ν z * w + μ z * conj w))
    (hS' : ∀ t x y, ⟪S' t x, y⟫ = ⟪x, S' t y⟫)
    (hper' : Function.Periodic S' d)
    (hνμ' : ∀ (z : ℂ) w, S' z.im w = 2 * (ν' z * w + μ' z * conj w))
    {k n : ℕ} (a : ℤ) (e : ℤ × ℤ ≃+ Λ)
    (he₁ : (e (1, 0) : ℂ) = k * ℓ) (he₂ : (e (0, 1) : ℂ) = a * ℓ + n * d * I) (χ : Λ →+ ZMod 2)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
      ((dysonSeriesLeft (fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L (S s + t • (S' s - S s))) d :
        ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) ^ n) (χ.comp e.toAddMonoidHom) ≠ 0)
    (h₀ : torusTwistSign A hν hμ hp hp_top χ =
      orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
        ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d : ℂ →L[ℝ] ℂ) :
          ℂ →ₗ[ℝ] ℂ) ^ n) (χ.comp e.toAddMonoidHom)) :
    torusTwistSign A hν' hμ' hp hp_top χ =
      orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
        ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S' t) d : ℂ →L[ℝ] ℂ) :
          ℂ →ₗ[ℝ] ℂ) ^ n) (χ.comp e.toAddMonoidHom) := by
  have hS1 : ContDiff ℝ 1 S :=
    (contDiff_of_apply_im_eq_two_mul hν hμ hνμ).of_le (by simp)
  have hS1' : ContDiff ℝ 1 S' :=
    (contDiff_of_apply_im_eq_two_mul hν' hμ' hνμ').of_le (by simp)
  rw [← torusTwistSign_eq_of_forall_orbitTorusTwistSign_ne_zero A hν hμ hν' hμ' hp hp_top hℓ hd hS
    hper hνμ hS' hper' hνμ' a e he₁ he₂ χ h, h₀]
  -- The return map of the segment depends continuously on the parameter.
  have hM := orbitTorusTwistSign_eq_of_forall_ne_zero isPreconnected_Icc
    (continuous_toMatrix_dysonSeriesLeft_pow (G := fun (t s : ℝ) ↦ S s + t • (S' s - S s))
      ((hS1.continuous.comp continuous_snd).add (continuous_fst.smul
        ((hS1'.continuous.comp continuous_snd).sub (hS1.continuous.comp continuous_snd)))) d
      n).continuousOn h
    (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
  have h₀S (s : ℝ) : S s + (0 : ℝ) • (S' s - S s) = S s := by
    rw [zero_smul ℝ (S' s - S s), add_zero]
  simp only [h₀S, one_smul, add_sub_cancel] at hM
  exact hM

/-- **The twisted signs of a complex-linear orbit torus are those of its return map.** Under the
hypotheses of `TauCeti.torusTwistSign_eq_zero_iff_orbitTorusTwistSign_eq_zero`, suppose that
`μ = 0`, so that the loop `S(t) = 2 ν` is complex linear. Then for every sign character `χ` of the
cover `ℂ ⧸ Λ` the twisted determinant sign of `χ` is the sign
`TauCeti.orbitTorusTwistSign (P ^ n) (χ ∘ e)` prescribed by the return map `P ^ n` of the cover. The
two signs vanish together, and neither is ever `-1`: the twisted operators are complex linear
(`TauCeti.torusTwistSign_ne_neg_one`), and the return map commutes with multiplication by `i`
(`TauCeti.orbitTorusTwistSign_ne_neg_one_of_commute`). With
`TauCeti.torusTwistSign_eq_orbitTorusTwistSign_of_forall_ne_zero`, the same identification holds
for every loop joined to such a loop by a segment along which the prescribed sign never
vanishes. -/
theorem torusTwistSign_eq_orbitTorusTwistSign_of_complexLinear (hμ₀ : ∀ x, μ x = 0)
    (hp : 1 < p) (hp_top : p ≠ ⊤) (hℓ : 0 < ℓ) (hd : 0 < d)
    (hS : ∀ t x y, ⟪S t x, y⟫ = ⟪x, S t y⟫) (hper : Function.Periodic S d)
    (hνμ : ∀ (z : ℂ) w, S z.im w = 2 * (ν z * w + μ z * conj w))
    {k n : ℕ} (a : ℤ) (e : ℤ × ℤ ≃+ Λ)
    (he₁ : (e (1, 0) : ℂ) = k * ℓ) (he₂ : (e (0, 1) : ℂ) = a * ℓ + n * d * I) (χ : Λ →+ ZMod 2) :
    torusTwistSign A hν hμ hp hp_top χ =
      orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
        ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d : ℂ →L[ℝ] ℂ) :
          ℂ →ₗ[ℝ] ℂ) ^ n) (χ.comp e.toAddMonoidHom) := by
  have hS1 : ContDiff ℝ 1 S :=
    (contDiff_of_apply_im_eq_two_mul hν hμ hνμ).of_le (by simp)
  -- The loop commutes with multiplication by `i`, and so does its return map.
  have hSI (s : ℝ) (w : ℂ) : S s (I * w) = I * S s w := by
    have h := hνμ (s * I)
    have hz : ((s : ℂ) * I).im = s := by simp
    simp only [hz, hμ₀, zero_mul, add_zero] at h
    rw [h, h]
    ring
  have hc (s : ℝ) : Commute (I • ContinuousLinearMap.id ℝ ℂ)
      ((I • ContinuousLinearMap.id ℝ ℂ) ∘L S s) :=
    ContinuousLinearMap.ext fun w ↦ by simp [hSI]
  have h₀ := torusTwistSign_eq_zero_iff_orbitTorusTwistSign_eq_zero A hν hμ hp hp_top hℓ hd hS
    hper hνμ a e he₁ he₂ χ
  have h₁ := torusTwistSign_ne_neg_one A hν hμ hμ₀ hp hp_top χ
  have h₂ := orbitTorusTwistSign_ne_neg_one_of_commute
    (commute_dysonSeriesLeft (continuous_const.clm_comp hS1.continuous) hc d) n
    (χ.comp e.toAddMonoidHom)
  -- Two signs which vanish together and are never `-1` agree.
  have key : ∀ σ τ : SignType, (σ = 0 ↔ τ = 0) → σ ≠ -1 → τ ≠ -1 → σ = τ := by decide
  exact key _ _ h₀ h₁ h₂

/-! ### Rotating the frame along the orbit -/

omit [DiscreteTopology Λ] [IsZLattice ℝ Λ.toIntSubmodule] in
/-- On the cover with periods `e (1, 0) = q ℓ` and `e (0, 1) = a ℓ + n d i` of the orbit torus, the
period `e (m, n')` has imaginary part `n' n d`. -/
theorem im_coe_addEquiv_of_orbitTorusCover {e : ℤ × ℤ ≃+ Λ} {q n : ℕ} {a : ℤ}
    (he₁ : (e (1, 0) : ℂ) = q * ℓ) (he₂ : (e (0, 1) : ℂ) = a * ℓ + n * d * I) (m n' : ℤ) :
    ((e (m, n') : Λ) : ℂ).im = n' * n * d := by
  have h := Λ.subtype.apply_addEquiv_prod_int e m n'
  rw [AddSubgroup.subtype_apply, AddSubgroup.subtype_apply, AddSubgroup.subtype_apply, he₁,
    he₂] at h
  simp [h, mul_assoc]

omit [DiscreteTopology Λ] [IsZLattice ℝ Λ.toIntSubmodule] in
/-- The cover with periods `e (1, 0) = q ℓ` and `e (0, 1) = a ℓ + n d i` of the orbit torus has the
real period `q ℓ` and the imaginary period `q n d i = q (a ℓ + n d i) - a (q ℓ)`. -/
theorem mem_of_orbitTorusCover {e : ℤ × ℤ ≃+ Λ} {q n : ℕ} {a : ℤ}
    (he₁ : (e (1, 0) : ℂ) = q * ℓ) (he₂ : (e (0, 1) : ℂ) = a * ℓ + n * d * I) :
    ((q * ℓ : ℝ) : ℂ) ∈ Λ ∧ ((q * n * d : ℝ) * I : ℂ) ∈ Λ := by
  refine ⟨by simpa [he₁] using (e (1, 0)).property, ?_⟩
  have h := Λ.sub_mem (Λ.nsmul_mem (e (0, 1)).property q) (Λ.zsmul_mem (e (1, 0)).property a)
  rw [nsmul_eq_mul, zsmul_eq_mul, he₁, he₂] at h
  convert h using 1
  push_cast
  ring

omit [DiscreteTopology Λ] [IsZLattice ℝ Λ.toIntSubmodule] in
/-- **The lift of a rotated twist.** On the cover with periods `e (1, 0) = q ℓ` and
`e (0, 1) = a ℓ + n d i` of the orbit torus, if the real linear form `c` lifts the sign character
`χ`, then `c - k Im / (2 d)` lifts `χ + k n ι`, where `ι` is the sign character nontrivial on
`e (0, 1)` only. -/
private theorem cexp_sub_intCast_smul_imCLM {e : ℤ × ℤ ≃+ Λ} {q n : ℕ} {a : ℤ} (hd : d ≠ 0)
    (he₁ : (e (1, 0) : ℂ) = q * ℓ) (he₂ : (e (0, 1) : ℂ) = a * ℓ + n * d * I) (k : ℤ)
    {c : ℂ →L[ℝ] ℝ} {χ : Λ →+ ZMod 2}
    (hc : ∀ g, cexp (2 * Real.pi * I * c (Λ.subtype g)) = (((-1 : ℤˣ) ^ χ g : ℤˣ) : ℂ)) (g : Λ) :
    cexp (2 * Real.pi * I * (c - (k : ℝ) • ((2 * d)⁻¹ • Complex.imCLM)) (Λ.subtype g)) =
      (((-1 : ℤˣ) ^ (χ + (k * n : ℤ) • (prodIntAddMonoidHomEquiv (ZMod 2) (0, 1)).comp
        e.symm.toAddMonoidHom) g : ℤˣ) : ℂ) := by
  obtain ⟨⟨m, n'⟩, rfl⟩ := e.surjective g
  have hι : ((k * n : ℤ) • (prodIntAddMonoidHomEquiv (ZMod 2) (0, 1)).comp e.symm.toAddMonoidHom)
      (e (m, n')) = ((k * n * n' : ℤ) : ZMod 2) := by
    simp [prodIntAddMonoidHomEquiv_apply, zsmul_eq_mul]
  have hexp : 2 * Real.pi * I *
      ((c - (k : ℝ) • ((2 * d)⁻¹ • Complex.imCLM)) (Λ.subtype (e (m, n'))) : ℂ) =
        2 * Real.pi * I * c (Λ.subtype (e (m, n'))) +
          ((-(k * n * n') : ℤ) : ℂ) * (Real.pi * I) := by
    have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd
    simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply,
      Complex.imCLM_apply, smul_eq_mul, AddSubgroup.subtype_apply,
      im_coe_addEquiv_of_orbitTorusCover he₁ he₂]
    push_cast
    field_simp
    ring
  -- The rotation contributes the sign `exp (-k n n' π i) = (-1) ^ (k n n')`.
  have hsign : cexp (((-(k * n * n') : ℤ) : ℂ) * (Real.pi * I)) =
      (((-1 : ℤˣ) ^ ((k * n * n' : ℤ) : ZMod 2) : ℤˣ) : ℂ) := by
    rw [← Complex.neg_one_zpow_eq_exp_intCast_mul_pi_mul_I, uzpow_intCast_eq_negOnePow,
      ← Int.negOnePow_neg, Int.cast_negOnePow]
  rw [hexp, Complex.exp_add, hc, hsign, add_apply, hι, uzpow_add, Units.val_mul]
  exact (Int.cast_mul _ _).symm

/-- **The twisted signs in a rotating frame.** Let `ℂ ⧸ Λ` be the cover with periods
`e (1, 0) = q ℓ` and `e (0, 1) = a ℓ + n d i` of the orbit torus, and `k` an integer. Read in the
frame rotating by `e^(k π i t / d)` along the orbit, the normal operator `∂bar + ν + μ conj`
becomes `∂bar + ν' + μ' conj` with `ν' = ν + k π / (2 d)` and `μ' = μ e^(2 k π i Im z / d)`. For
odd `k n` this frame is not periodic on the cover: it changes sign along `e (0, 1)`. So the
operator of `ν'`, `μ'` twisted by `χ` has the determinant sign of the operator of `ν`, `μ` twisted
by `χ + k n ι`, where `ι` is the sign character nontrivial on `e (0, 1)` only. Both are the
determinant sign of one operator read in the phase frames of two lifts of these characters
(`TauCeti.torusTwistSign_eq_detLineSign`). -/
theorem torusTwistSign_eq_torusTwistSign_add_zsmul (hp : 1 < p) (hp_top : p ≠ ⊤) (hd : d ≠ 0)
    {q n : ℕ} (a : ℤ) (e : ℤ × ℤ ≃+ Λ) (he₁ : (e (1, 0) : ℂ) = q * ℓ)
    (he₂ : (e (0, 1) : ℂ) = a * ℓ + n * d * I) (k : ℤ)
    {ν' μ' : ℂ ⧸ Λ → ℂ} (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν')
    (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ')
    (hν'ν : ∀ z : ℂ, ν' z = ν z + (k * Real.pi / (2 * d) : ℝ))
    (hμ'μ : ∀ z : ℂ, μ' z = μ z * cexp (2 * k * Real.pi * I * z.im / d)) (χ : Λ →+ ZMod 2) :
    torusTwistSign A hν' hμ' hp hp_top χ = torusTwistSign A hν hμ hp hp_top
      (χ + (k * n : ℤ) • (prodIntAddMonoidHomEquiv (ZMod 2) (0, 1)).comp
        e.symm.toAddMonoidHom) := by
  have hc := cexp_signCharacterLift χ
  have hph := cexp_neg_two_smul_signCharacterLift χ
  -- Both signs are determinant signs of the operator of `ν'`, `μ'` in the phase frame of the
  -- chosen lift `c` of `χ`; for `χ + k n ι` the lift is `c - k Im / (2 d)`.
  rw [torusTwistSign_eq_detLineSign A hν' hμ' hp hp_top (signCharacterLift χ) hc
      (ν' := fun x ↦ ν' x + Real.pi * I * (signCharacterLift χ 1 + I * signCharacterLift χ I))
      (μ' := fun x ↦ μ' x * torusLinearPhase Λ (-2 • signCharacterLift χ) hph x)
      (hν'.add contMDiff_const)
      (contDiff_mul.comp_contMDiff (hμ'.prodMk_space (contMDiff_torusLinearPhase hph)))
      (fun z ↦ rfl) (fun z ↦ by rw [torusLinearPhase_mk]),
    torusTwistSign_eq_detLineSign A hν hμ hp hp_top _
      (cexp_sub_intCast_smul_imCLM hd he₁ he₂ k hc)
      (ν' := fun x ↦ ν' x + Real.pi * I * (signCharacterLift χ 1 + I * signCharacterLift χ I))
      (μ' := fun x ↦ μ' x * torusLinearPhase Λ (-2 • signCharacterLift χ) hph x)
      (hν'.add contMDiff_const)
      (contDiff_mul.comp_contMDiff (hμ'.prodMk_space (contMDiff_torusLinearPhase hph)))
      (fun z ↦ ?_) (fun z ↦ ?_)]
  · rw [hν'ν]
    simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply,
      Complex.imCLM_apply, Complex.one_im, Complex.I_im, smul_eq_mul]
    push_cast
    linear_combination (k * Real.pi / (2 * d) : ℂ) * Complex.I_sq
  · rw [torusLinearPhase_mk, hμ'μ, linearPhase_apply, linearPhase_apply, mul_assoc,
      ← Complex.exp_add]
    congr 2
    have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd
    simp only [smul_sub, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply,
      Complex.imCLM_apply, smul_eq_mul]
    simp only [zsmul_eq_mul]
    push_cast
    field_simp
    ring

omit [DiscreteTopology Λ] [IsZLattice ℝ Λ.toIntSubmodule] in
/-- **A loop in a rotating frame.** If `S(t) = 2 (ν + μ conj)` and `S'(t) = 2 (ν' + μ' conj)` at the
points of imaginary part `t`, with `ν' = ν + k π / (2 d)` and `μ' = μ e^(2 k π i Im z / d)`, then
`S'` is `S` read in the frame rotating by `e^(θ t i)`, `θ = k π / d`:
`S'(t) (e^(θ t i) w) = e^(θ t i) (S(t) w + θ w)`. -/
private theorem apply_cexp_mul_of_rotate (hd : d ≠ 0) (k : ℤ) {ν' μ' : ℂ ⧸ Λ → ℂ}
    (hν'ν : ∀ z : ℂ, ν' z = ν z + (k * Real.pi / (2 * d) : ℝ))
    (hμ'μ : ∀ z : ℂ, μ' z = μ z * cexp (2 * k * Real.pi * I * z.im / d))
    {S' : ℝ → ℂ →L[ℝ] ℂ} (hνμ : ∀ (z : ℂ) w, S z.im w = 2 * (ν z * w + μ z * conj w))
    (hνμ' : ∀ (z : ℂ) w, S' z.im w = 2 * (ν' z * w + μ' z * conj w)) (t : ℝ) (w : ℂ) :
    S' t (cexp ((k * Real.pi / d : ℝ) * t * I) * w) =
      cexp ((k * Real.pi / d : ℝ) * t * I) * (S t w + (k * Real.pi / d : ℝ) * w) := by
  have hz : ((t : ℂ) * I).im = t := by simp
  have h' := hνμ' (t * I) (cexp ((k * Real.pi / d : ℝ) * t * I) * w)
  have h₀ := hνμ (t * I) w
  rw [hz] at h' h₀
  rw [h', h₀, hν'ν, hμ'μ, hz]
  have hkey := cexp_mul_conj_cexp hd k t
  rw [map_mul]
  push_cast at hkey ⊢
  linear_combination (2 * μ (t * I : ℂ) * conj w) * hkey

omit [DiscreteTopology Λ] [IsZLattice ℝ Λ.toIntSubmodule] in
/-- **The return map in a rotating frame.** If `S(t) = 2 (ν + μ conj)` and
`S'(t) = 2 (ν' + μ' conj)` at the points of imaginary part `t`, with `ν' = ν + k π / (2 d)` and
`μ' = μ e^(2 k π i Im z / d)`, so that `S'` is `S` read in the frame rotating by
`e^(k π i t / d)`, then the return map of `S'` at time `d` is `e^(k π i)` times that of `S`. -/
theorem dysonSeriesLeft_apply_eq_cexp_mul_of_rotate (hd : d ≠ 0) (k : ℤ) {ν' μ' : ℂ ⧸ Λ → ℂ}
    (hν'ν : ∀ z : ℂ, ν' z = ν z + (k * Real.pi / (2 * d) : ℝ))
    (hμ'μ : ∀ z : ℂ, μ' z = μ z * cexp (2 * k * Real.pi * I * z.im / d))
    {S' : ℝ → ℂ →L[ℝ] ℂ} (hS : Continuous S) (hS' : Continuous S')
    (hνμ : ∀ (z : ℂ) w, S z.im w = 2 * (ν z * w + μ z * conj w))
    (hνμ' : ∀ (z : ℂ) w, S' z.im w = 2 * (ν' z * w + μ' z * conj w)) (z : ℂ) :
    dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S' t) d z =
      cexp (k * (Real.pi * I)) *
        dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d z := by
  have hP := dysonSeriesLeft_apply_of_rotate (continuous_const.clm_comp hS)
    (continuous_const.clm_comp hS') (M := fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S s)
    (M' := fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S' s) (θ := k * Real.pi / d)
    (fun t w ↦ by
      simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul,
        apply_cexp_mul_of_rotate hd k hν'ν hμ'μ hνμ hνμ']
      ring) d z
  -- The rotation is `e^(k π i)` at `t = d`.
  have hdk : ((k * Real.pi / d : ℝ) : ℂ) * d * I = k * (Real.pi * I) := by
    have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd
    push_cast
    field_simp
  rwa [hdk, smul_eq_mul] at hP

/-- **The signs prescribed by a power of a return map times `e^(k π i)`.** If `f' = e^(k π i) f`,
which is `(-1) ^ k f`, then `f' ^ n` prescribes on `ψ` the sign that `f ^ n` prescribes on
`ψ + k n ι`, for the character `ι` nontrivial on the orbit only. -/
private theorem orbitTorusTwistSign_pow_add_zsmul_of_eq_cexp_mul {f f' : ℂ →L[ℝ] ℂ} (k : ℤ)
    (hf : ∀ z, f' z = cexp (k * (Real.pi * I)) * f z) (n : ℕ) (ψ : ℤ × ℤ →+ ZMod 2) :
    orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI (f : ℂ →ₗ[ℝ] ℂ) ^ n)
        (ψ + (k * n : ℤ) • prodIntAddMonoidHomEquiv (ZMod 2) (0, 1)) =
      orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI (f' : ℂ →ₗ[ℝ] ℂ) ^ n) ψ := by
  -- `f' = (-1) ^ k f`, so `f' ^ n = (-1) ^ (k n) f ^ n`.
  have hf' : (f' : ℂ →ₗ[ℝ] ℂ) = ((-1 : ℝ) ^ k) • (f : ℂ →ₗ[ℝ] ℂ) := by
    refine LinearMap.ext fun z ↦ ?_
    rw [ContinuousLinearMap.coe_coe, hf, ← Complex.neg_one_zpow_eq_exp_intCast_mul_pi_mul_I,
      LinearMap.smul_apply, ContinuousLinearMap.coe_coe, Complex.real_smul, Complex.ofReal_zpow,
      Complex.ofReal_neg, Complex.ofReal_one]
  rw [hf', map_smul, smul_pow, ← zpow_natCast ((-1 : ℝ) ^ k) n, ← zpow_mul, ← Int.cast_negOnePow,
    Int.cast_smul_eq_zsmul, ← Units.smul_def, orbitTorusTwistSign_negOnePow_smul]

/-- **The identification of the twisted signs with the return map survives rotating the frame.**
Let `ℂ ⧸ Λ` be the cover with periods `e (1, 0) = q ℓ` and `e (0, 1) = a ℓ + n d i` of the orbit
torus, and `S`, `S'` continuous loops of real-linear maps of `ℂ` written `S(t) = 2 (ν + μ conj)`
and `S'(t) = 2 (ν' + μ' conj)` at the points of imaginary part `t`, where `S'` is `S` read in the
frame rotating by `e^(k π i t / d)`: `ν' = ν + k π / (2 d)` and `μ' = μ e^(2 k π i Im z / d)`.
Write `P` and `P'` for the matrices of their return maps, so that `P' = (-1) ^ k P` and the return
maps of the cover are `P ^ n` and `P' ^ n = (-1) ^ (k n) P ^ n`. If the twisted sign of `S` at
`χ + k n ι` is the sign that `P ^ n` prescribes there, `ι` being the sign character nontrivial on
`e (0, 1)` only, then the twisted sign of `S'` at `χ` is the sign that `P' ^ n` prescribes. So a
model loop whose signs are identified with its return map gives identified models in the frames
of every winding number `k` along the orbit, which are in general not joined to it by segments of
nondegenerate loops. -/
theorem torusTwistSign_eq_orbitTorusTwistSign_of_rotate (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hd : d ≠ 0) {q n : ℕ} (a : ℤ) (e : ℤ × ℤ ≃+ Λ) (he₁ : (e (1, 0) : ℂ) = q * ℓ)
    (he₂ : (e (0, 1) : ℂ) = a * ℓ + n * d * I)
    (k : ℤ) {ν' μ' : ℂ ⧸ Λ → ℂ} (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν')
    (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ')
    (hν'ν : ∀ z : ℂ, ν' z = ν z + (k * Real.pi / (2 * d) : ℝ))
    (hμ'μ : ∀ z : ℂ, μ' z = μ z * cexp (2 * k * Real.pi * I * z.im / d))
    {S' : ℝ → ℂ →L[ℝ] ℂ} (hS : Continuous S) (hS' : Continuous S')
    (hνμ : ∀ (z : ℂ) w, S z.im w = 2 * (ν z * w + μ z * conj w))
    (hνμ' : ∀ (z : ℂ) w, S' z.im w = 2 * (ν' z * w + μ' z * conj w)) {χ : Λ →+ ZMod 2}
    (h : torusTwistSign A hν hμ hp hp_top
        (χ + (k * n : ℤ) • (prodIntAddMonoidHomEquiv (ZMod 2) (0, 1)).comp
          e.symm.toAddMonoidHom) =
      orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
        ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d : ℂ →L[ℝ] ℂ) :
          ℂ →ₗ[ℝ] ℂ) ^ n)
        ((χ + (k * n : ℤ) • (prodIntAddMonoidHomEquiv (ZMod 2) (0, 1)).comp
          e.symm.toAddMonoidHom).comp e.toAddMonoidHom)) :
    torusTwistSign A hν' hμ' hp hp_top χ =
      orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
        ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S' t) d : ℂ →L[ℝ] ℂ) :
          ℂ →ₗ[ℝ] ℂ) ^ n) (χ.comp e.toAddMonoidHom) := by
  have hP := dysonSeriesLeft_apply_eq_cexp_mul_of_rotate hd k hν'ν hμ'μ hS hS' hνμ hνμ'
  have hcomp : (χ + (k * n : ℤ) • (prodIntAddMonoidHomEquiv (ZMod 2) (0, 1)).comp
      e.symm.toAddMonoidHom).comp e.toAddMonoidHom =
        χ.comp e.toAddMonoidHom + (k * n : ℤ) • prodIntAddMonoidHomEquiv (ZMod 2) (0, 1) := by
    ext x
    simp
  rw [torusTwistSign_eq_torusTwistSign_add_zsmul A hν hμ hp hp_top hd a e he₁ he₂ k hν' hμ' hν'ν
    hμ'μ, h, hcomp, orbitTorusTwistSign_pow_add_zsmul_of_eq_cexp_mul k hP]

end Sobolev

/-! ### Preconnected families of loops -/

section Family

variable {ℓ d : ℝ} {Λ : AddSubgroup ℂ} [DiscreteTopology Λ] [IsZLattice ℝ Λ.toIntSubmodule]
  (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The identification of the twisted signs with the return map propagates through
preconnected families of nondegenerate loops.** Let `x ↦ S x` be a family of loops as in
`TauCeti.torusTwistSign_eq_zero_iff_orbitTorusTwistSign_eq_zero`, written `2 (ν x + μ x conj)`,
indexed by a real normed space `E` and affine in the parameter. Let `U ⊆ E` be an open set of
parameters at which the return map `P_x ^ n` of the cover prescribes a nonzero sign for the
character `χ`, and let `s ⊆ U` be preconnected. If the twisted determinant sign of `χ` is the
prescribed sign at one point of `s`, then it is at every point of `s`. Unlike
`TauCeti.torusTwistSign_eq_orbitTorusTwistSign_of_forall_ne_zero`, this needs no single segment
of nondegenerate loops between the two points. -/
theorem torusTwistSign_eq_orbitTorusTwistSign_of_isPreconnected {S : E → ℝ → ℂ →L[ℝ] ℂ}
    {ν μ : E → ℂ ⧸ Λ → ℂ} (hν : ∀ x, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (ν x))
    (hμ : ∀ x, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (μ x)) (hp : 1 < p) (hp_top : p ≠ ⊤) (hℓ : 0 < ℓ)
    (hd : 0 < d) (hS : ∀ x t v w, ⟪S x t v, w⟫ = ⟪v, S x t w⟫)
    (hper : ∀ x, Function.Periodic (S x) d)
    (hνμ : ∀ x (z : ℂ) w, S x z.im w = 2 * (ν x z * w + μ x z * conj w))
    (hSaff : ∀ x y (τ t : ℝ), S (x + τ • (y - x)) t = S x t + τ • (S y t - S x t))
    {k n : ℕ} (a : ℤ) (e : ℤ × ℤ ≃+ Λ)
    (he₁ : (e (1, 0) : ℂ) = k * ℓ) (he₂ : (e (0, 1) : ℂ) = a * ℓ + n * d * I) (χ : Λ →+ ZMod 2)
    {U s : Set E} (hU : IsOpen U) (hs : IsPreconnected s) (hsU : s ⊆ U)
    (hne : ∀ x ∈ U, orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
      ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S x t) d : ℂ →L[ℝ] ℂ) :
        ℂ →ₗ[ℝ] ℂ) ^ n) (χ.comp e.toAddMonoidHom) ≠ 0)
    {x₀ x : E} (hx₀ : x₀ ∈ s) (hx : x ∈ s)
    (h₀ : torusTwistSign A (hν x₀) (hμ x₀) hp hp_top χ =
      orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
        ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S x₀ t) d : ℂ →L[ℝ] ℂ) :
          ℂ →ₗ[ℝ] ℂ) ^ n) (χ.comp e.toAddMonoidHom)) :
    torusTwistSign A (hν x) (hμ x) hp hp_top χ =
      orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
        ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S x t) d : ℂ →L[ℝ] ℂ) :
          ℂ →ₗ[ℝ] ℂ) ^ n) (χ.comp e.toAddMonoidHom) := by
  -- `Id y`: at the loop `S y`, the twisted sign is the sign prescribed by the return map.
  let Id (y : E) : Prop := torusTwistSign A (hν y) (hμ y) hp hp_top χ =
    orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
      ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S y t) d : ℂ →L[ℝ] ℂ) :
        ℂ →ₗ[ℝ] ℂ) ^ n) (χ.comp e.toAddMonoidHom)
  -- Along a segment inside `U` the identification passes from one end to the other. Segments
  -- to nearby points stay in a ball inside `U`, so the identification holds on an open and closed
  -- part of `s` (`IsPreconnected.induction₂'`).
  have hseg (y y' : E) (hyy' : ∀ τ ∈ Set.Icc (0 : ℝ) 1, y + τ • (y' - y) ∈ U) : Id y → Id y' :=
    torusTwistSign_eq_orbitTorusTwistSign_of_forall_ne_zero A (hν y) (hμ y) (hν y') (hμ y') hp
      hp_top hℓ hd (hS y) (hper y) (hνμ y) (hS y') (hper y') (hνμ y') a e
      he₁ he₂ χ fun τ hτ ↦ by simpa only [← hSaff] using hne _ (hyy' τ hτ)
  refine hs.induction₂' (fun y y' ↦ Id y → Id y') (fun y hy ↦ ?_)
    (fun _ _ _ _ _ _ h h' ↦ h' ∘ h) hx₀ hx h₀
  -- The segments from `y` to the points of a ball around `y` inside `U` stay in that ball.
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU y (hsU hy)
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds y hr)] with y' hy'
  have hconv := convex_ball y r
  exact ⟨hseg y y' fun τ hτ ↦ hball (hconv.add_smul_sub_mem (Metric.mem_ball_self hr) hy' hτ),
    hseg y' y fun τ hτ ↦ hball (hconv.add_smul_sub_mem hy' (Metric.mem_ball_self hr) hτ)⟩

variable {X : Type*} [TopologicalSpace X]

open scoped Topology in
/-- Near a loop `S y` of a continuous family whose return map prescribes a nonzero sign for `χ`,
the segments from `S y` to the nearby loops `S y'` consist of loops whose return maps prescribe a
nonzero sign for `χ` as well: the return map of the segment depends continuously on its endpoint
`y'` and its parameter `τ`, it is the return map of `S y` at `y' = y`, and `τ` ranges over the
compact interval `[0, 1]`. -/
private theorem eventually_forall_orbitTorusTwistSign_segment_ne_zero {S : X → ℝ → ℂ →L[ℝ] ℂ}
    (hcont : Continuous (Function.uncurry S)) (d : ℝ) (n : ℕ) {χ : ℤ × ℤ →+ ZMod 2} {y : X}
    (hy : orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
      ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S y t) d : ℂ →L[ℝ] ℂ) :
        ℂ →ₗ[ℝ] ℂ) ^ n) χ ≠ 0) :
    ∀ᶠ y' in 𝓝 y, ∀ τ ∈ Set.Icc (0 : ℝ) 1, orbitTorusTwistSign (LinearMap.toMatrix basisOneI
      basisOneI ((dysonSeriesLeft (fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L
        (S y s + τ • (S y' s - S y s))) d : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) ^ n) χ ≠ 0 := by
  -- The segment from `S y` to `S y'` at the parameter `τ`, for `q = (y', τ)`.
  have hM := continuous_toMatrix_dysonSeriesLeft_pow
    (G := fun (q : X × ℝ) (s : ℝ) ↦ S y s + q.2 • (S q.1 s - S y s))
    ((hcont.comp (continuous_const.prodMk continuous_snd)).add
      ((continuous_snd.comp continuous_fst).smul
        ((hcont.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).sub
          (hcont.comp (continuous_const.prodMk continuous_snd))))) d n
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun τ _ ↦ ?_
  refine hM.continuousAt.preimage_mem_nhds
    ((isOpen_setOf_orbitTorusTwistSign_ne_zero χ).mem_nhds ?_)
  -- At `y' = y` the segment is the constant family `S y`.
  simpa only [Set.mem_ofPred_eq, sub_self, smul_zero, add_zero] using hy

/-- **The twisted signs of orbit tori are constant along continuous families of nondegenerate
loops.** Let `x ↦ S x` be a family of loops as in
`TauCeti.torusTwistSign_eq_zero_iff_orbitTorusTwistSign_eq_zero`, written `2 (ν x + μ x conj)`,
indexed by a topological space `X` and continuous in `(x, t)`. If at every point of a preconnected
set `s ⊆ X` the return map `P_x ^ n` of the cover prescribes a nonzero sign for the character `χ`,
then the twisted determinant sign of `χ` takes the same value at all points of `s`. Unlike
`TauCeti.torusTwistSign_eq_of_forall_orbitTorusTwistSign_ne_zero`, the family need not be a
segment, nor, unlike `TauCeti.torusTwistSign_eq_orbitTorusTwistSign_of_isPreconnected`, affine in
its parameter: deformations of loops through their fundamental solutions, such as homotopies of
paths of symplectic matrices, are continuous but not affine. -/
theorem torusTwistSign_eq_of_isPreconnected_of_continuous {S : X → ℝ → ℂ →L[ℝ] ℂ}
    {ν μ : X → ℂ ⧸ Λ → ℂ} (hν : ∀ x, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (ν x))
    (hμ : ∀ x, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (μ x)) (hp : 1 < p) (hp_top : p ≠ ⊤) (hℓ : 0 < ℓ)
    (hd : 0 < d) (hS : ∀ x t v w, ⟪S x t v, w⟫ = ⟪v, S x t w⟫)
    (hper : ∀ x, Function.Periodic (S x) d)
    (hνμ : ∀ x (z : ℂ) w, S x z.im w = 2 * (ν x z * w + μ x z * conj w))
    (hcont : Continuous (Function.uncurry S))
    {k n : ℕ} (a : ℤ) (e : ℤ × ℤ ≃+ Λ)
    (he₁ : (e (1, 0) : ℂ) = k * ℓ) (he₂ : (e (0, 1) : ℂ) = a * ℓ + n * d * I) (χ : Λ →+ ZMod 2)
    {s : Set X} (hs : IsPreconnected s)
    (hne : ∀ x ∈ s, orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
      ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S x t) d : ℂ →L[ℝ] ℂ) :
        ℂ →ₗ[ℝ] ℂ) ^ n) (χ.comp e.toAddMonoidHom) ≠ 0)
    {x₀ x : X} (hx₀ : x₀ ∈ s) (hx : x ∈ s) :
    torusTwistSign A (hν x₀) (hμ x₀) hp hp_top χ = torusTwistSign A (hν x) (hμ x) hp hp_top χ := by
  -- The relation "same twisted sign" is an equivalence relation which holds near every point of
  -- `s`, through the segments of `eventually_forall_orbitTorusTwistSign_segment_ne_zero`.
  refine hs.induction₂ (fun y y' ↦ torusTwistSign A (hν y) (hμ y) hp hp_top χ =
      torusTwistSign A (hν y') (hμ y') hp hp_top χ) (fun y hy ↦ ?_)
    (fun _ _ _ _ _ _ h h' ↦ h.trans h') (fun _ _ _ _ h ↦ h.symm) hx₀ hx
  filter_upwards [nhdsWithin_le_nhds
    (eventually_forall_orbitTorusTwistSign_segment_ne_zero hcont d n (hne y hy))] with y' hy'
  exact torusTwistSign_eq_of_forall_orbitTorusTwistSign_ne_zero A (hν y) (hμ y) (hν y') (hμ y') hp
    hp_top hℓ hd (hS y) (hper y) (hνμ y) (hS y') (hper y') (hνμ y') a e
    he₁ he₂ χ hy'

/-- **The identification of the twisted signs with the return map propagates through continuous
families of nondegenerate loops.** Under the hypotheses of
`TauCeti.torusTwistSign_eq_of_isPreconnected_of_continuous`, if the twisted determinant sign of
`χ` is the sign prescribed by the return map at one point of `s`, then it is at every point of
`s`: both signs are constant on `s`, the prescribed one because the return map depends
continuously on the parameter (`TauCeti.orbitTorusTwistSign_eq_of_forall_ne_zero`). -/
theorem torusTwistSign_eq_orbitTorusTwistSign_of_isPreconnected_of_continuous
    {S : X → ℝ → ℂ →L[ℝ] ℂ} {ν μ : X → ℂ ⧸ Λ → ℂ}
    (hν : ∀ x, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (ν x))
    (hμ : ∀ x, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (μ x)) (hp : 1 < p) (hp_top : p ≠ ⊤) (hℓ : 0 < ℓ)
    (hd : 0 < d) (hS : ∀ x t v w, ⟪S x t v, w⟫ = ⟪v, S x t w⟫)
    (hper : ∀ x, Function.Periodic (S x) d)
    (hνμ : ∀ x (z : ℂ) w, S x z.im w = 2 * (ν x z * w + μ x z * conj w))
    (hcont : Continuous (Function.uncurry S))
    {k n : ℕ} (a : ℤ) (e : ℤ × ℤ ≃+ Λ)
    (he₁ : (e (1, 0) : ℂ) = k * ℓ) (he₂ : (e (0, 1) : ℂ) = a * ℓ + n * d * I) (χ : Λ →+ ZMod 2)
    {s : Set X} (hs : IsPreconnected s)
    (hne : ∀ x ∈ s, orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
      ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S x t) d : ℂ →L[ℝ] ℂ) :
        ℂ →ₗ[ℝ] ℂ) ^ n) (χ.comp e.toAddMonoidHom) ≠ 0)
    {x₀ x : X} (hx₀ : x₀ ∈ s) (hx : x ∈ s)
    (h₀ : torusTwistSign A (hν x₀) (hμ x₀) hp hp_top χ =
      orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
        ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S x₀ t) d : ℂ →L[ℝ] ℂ) :
          ℂ →ₗ[ℝ] ℂ) ^ n) (χ.comp e.toAddMonoidHom)) :
    torusTwistSign A (hν x) (hμ x) hp hp_top χ =
      orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
        ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S x t) d : ℂ →L[ℝ] ℂ) :
          ℂ →ₗ[ℝ] ℂ) ^ n) (χ.comp e.toAddMonoidHom) := by
  rw [← torusTwistSign_eq_of_isPreconnected_of_continuous A hν hμ hp hp_top hℓ hd hS hper hνμ
    hcont a e he₁ he₂ χ hs hne hx₀ hx, h₀]
  exact orbitTorusTwistSign_eq_of_forall_ne_zero hs
    (continuous_toMatrix_dysonSeriesLeft_pow hcont d n).continuousOn hne hx₀ hx

end Family

end TauCeti
