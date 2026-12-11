/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.Expansion
public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.PhysicalSection
public import TauCeti.Analysis.PDE.SeibergWitten.RescaledNorm
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import TauCeti.Analysis.Calculus.IteratedFDeriv.Postcomposition
import TauCeti.Analysis.Sobolev.Semiclassical.TameProduct

/-!
# The quadratic estimate of the flat Seiberg–Witten nonlinearity in the rescaled norms

The flat limiting Seiberg–Witten equations on an oriented Euclidean four-space `V` are exactly
quadratic (`TauCeti.Analysis.PDE.SeibergWitten.NormalModel.Expansion`): at a pair `(b, ψ)` the
Dirac row and the curvature row at `(b + b', ψ + ζ)` are the rows at `(b, ψ)`, plus the
deformation rows of the normal model applied to `(b', ζ)`, plus the nonlinear remainders

* `i c(b') ζ`, the flat Dirac operator of the constant field `ζ x` for the connection `b'`
  (`TauCeti.SeibergWitten.flatDirac_add_eq_add_flatDeformationDirac_add`), and
* `q(ζ) / 2`, with `q` the quadratic two-form (`TauCeti.SeibergWitten.flatCurvature_add`).

Taubes's gluing construction solves the equations at parameter `r` by a contraction in the
rescaled Hilbert norms `E_(r,s)` of the increments and `F_(r,s-1)` of the values
(`TauCeti.SeibergWitten.rescaledFieldNormSq`, `TauCeti.SeibergWitten.rescaledTargetNormSq`), at
the length scale `h = (2r)^(-1/2)`. The contraction needs a quadratic estimate on the nonlinear
part `N`, of the form `‖N(x₁) - N(x₂)‖ ≤ (L / 2) (‖x₁‖ + ‖x₂‖) ‖x₁ - x₂‖`, with an explicit
dependence of `L` on `r`. This file proves it for the two remainders in a flat chart.

The flat equations are written in the unit-scale coordinate `w = y / h`, in which a connection
increment `b` and a spinor increment `ζ` of the physical coordinate `y` have the plane
coefficients `b_w(w) = h b(h w)` and `ζ_w(w) = ζ(h w)`, as in the scaling check
`TauCeti.SeibergWitten.rescaledFieldNormSq_eq_rpow_mul`. So, read at `y`, the remainders are
`i c(h b) ζ` and `q(ζ) / 2`. For an integer `k ≥ 3`, so that `2k` exceeds the dimension four,
there is a constant `C`, independent of `h`, with

`‖N(x₁) - N(x₂)‖_(F_(r,k)) ≤ (C / h²) (‖x₁‖_(E_(r,k)) + ‖x₂‖_(E_(r,k))) ‖x₁ - x₂‖_(E_(r,k))`

for each of the two remainders and all increments `xᵢ = (bᵢ, ζᵢ)` of class `Cᵏ` with
square-integrable derivatives through order `k`
(`TauCeti.SeibergWitten.`
`exists_sqrt_rescaledTargetNormSq_flatDirac_const_sub_flatDirac_const_le`,
`TauCeti.SeibergWitten.exists_sqrt_rescaledTargetNormSq_quadraticTwoForm_sub_le`). In Taubes's
notation the quadratic constant is `L = 2C / h² = 4 C r`.

The factor `h⁻²` is the volume factor `h^(-n/2)` for `n = 4`: the norms `E_(r,k)` and `F_(r,k)`
carry no volume normalization, so an increment of size one concentrated in a ball of radius `h`
has norm of order `h²`, and so does its square, while the product of two such norms is of order
`h⁴`. The proof passes to the
semiclassical Sobolev norms, `hⁿ (h² ‖b‖_{k,h}² + ‖ζ‖_{k,h}² / 4) ≤ (k + 1) ‖(b, ζ)‖_(E_(r,k))²`
(`TauCeti.SeibergWitten.rpow_mul_le_mul_rescaledFieldNormSq`) and
`‖y‖_(F_(r,k))² ≤ hⁿ ‖y‖_{k,h}²` (`TauCeti.SeibergWitten.rescaledTargetNormSq_succ_le_rpow_mul`),
in which bilinear maps are bounded uniformly in `h`
(`TauCeti.exists_semiclassicalSobolevNorm_bilinear_le`). The remainders are bilinear:
`i c(h b₁) ζ₁ - i c(h b₂) ζ₂ = i c(h (b₁ - b₂)) ζ₁ + i c(h b₂) (ζ₁ - ζ₂)`, and
`q(ζ₁) - q(ζ₂) = q'(ζ₁ - ζ₂, ζ₁ + ζ₂) / 2` for the polarization `q'` of `q`
(`TauCeti.SeibergWitten.quadraticTwoFormPolar_sub_add`).

The two bilinear maps are `TauCeti.SeibergWitten.cliffordMulL`, Clifford multiplication
`(β, φ) ↦ i c(β) φ`, and `TauCeti.SeibergWitten.quadraticTwoFormPolarL`, the polarization `q'`
read as a two-vector. On the four-space the passage between the two families of norms is
`‖y‖_(F_(r,k)) ≤ h² ‖y‖_{k,h}` (`TauCeti.SeibergWitten.sqrt_rescaledTargetNormSq_succ_le_sq_mul`)
and `h² (h ‖b‖_{k,h})`, `h² ‖ζ‖_{k,h} ≤ 2 √(k + 1) ‖(b, ζ)‖_(E_(r,k))`
(`TauCeti.SeibergWitten.sq_mul_semiclassicalSobolevNorm_le_sqrt_rescaledFieldNormSq`).

**The physical section.** Taubes's physical section `S` at scale `h` near an approximate solution
(`TauCeti.SeibergWitten.flatPhysicalSection`) is its value at `0`, plus its linear part `S'(0)`,
plus the two remainders in its curvature and Dirac rows, with no remainder in its gauge row
(`TauCeti.SeibergWitten.flatPhysicalSection_eq_add`). Its nonlinear part
`N(x) = S(x) - S(0) - S'(0) x` therefore satisfies the same estimate,

`‖N(x₁) - N(x₂)‖_(F_(r,k)) ≤ (C / h²) (‖x₁‖_(E_(r,k)) + ‖x₂‖_(E_(r,k))) ‖x₁ - x₂‖_(E_(r,k))`,

with `C` independent of `h`, of the approximate solution and of the forcing
(`TauCeti.SeibergWitten.`
`exists_sqrt_rescaledTargetNormSq_flatPhysicalSection_sub_flatDeformation_sub_le`).
The rows are placed in the target `ℝ × ⋀² V × W` by linear isometries, which do not change the
target norm (`TauCeti.SeibergWitten.rescaledTargetNormSq_linearIsometry_comp`), and the triangle
inequality adds their estimates.

**The derivative of the physical section.** The derivative `S'_x` of the section at an increment
`x` (`TauCeti.SeibergWitten.flatPhysicalSectionDeriv`) changes between two increments only through
the quadratic terms `q'(δζ, w) / 2` and `i c(h δb) w + i c(h v) δζ`, where `x₁ - x₂ = (δb, δζ)` and
`(v, w)` is the direction. The same algebra estimate gives the Lipschitz estimate

`‖S'_(x₁) (v, w) - S'_(x₂) (v, w)‖_(F_(r,k)) ≤ (C / h²) ‖x₁ - x₂‖_(E_(r,k)) ‖(v, w)‖_(E_(r,k))`

(`TauCeti.SeibergWitten.`
`exists_sqrt_rescaledTargetNormSq_flatPhysicalSectionDeriv_add_sub_le`), and at `x₂ = 0`, where
the derivative is the linear part `S'(0)`, the bound
`‖S'_x (v, w) - S'(0) (v, w)‖_(F_(r,k)) ≤ (C / h²) ‖x‖_(E_(r,k)) ‖(v, w)‖_(E_(r,k))`
(`TauCeti.SeibergWitten.exists_sqrt_rescaledTargetNormSq_flatPhysicalSectionDeriv_sub_le`), the
form in which a bounded inverse of `S'(0)` is carried to the derivative at small increments.

**Tame estimates.** The algebra estimate behind these bounds needs `k ≥ 3` and costs the factor
`h⁻²`, a constant growing as `h → 0` that a regularity ladder at scale `h` cannot absorb. The tame,
or Moser, product estimate (`TauCeti.exists_semiclassicalSobolevNorm_apply_apply_le_tame`) bounds a
product linearly in the norms of order `k`, each against the sup norm of the other factor, at
every order and uniformly in `h`. An increment `x = (b, ζ)` read in the unit-scale coordinate has
the sup size `|x|_∞ = h ‖b‖_∞ + ‖ζ‖_∞`, and the target norm supplies the factor `h²` that the norm
of order `k` of each factor needs. So for compactly supported increments of class `Cᵏ`, the two
remainders and the nonlinear part of the physical section satisfy

`‖N(x₁) - N(x₂)‖_(F_(r,k)) ≤
  C ((|x₁|_∞ + |x₂|_∞) ‖x₁ - x₂‖_(E_(r,k)) + |x₁ - x₂|_∞ (‖x₁‖_(E_(r,k)) + ‖x₂‖_(E_(r,k))))`

with `C` independent of `h`, and no factor `h⁻²`
(`TauCeti.SeibergWitten.exists_sqrt_rescaledTargetNormSq_quadraticTwoForm_sub_le_tame`, in which
only the spinor sup norms enter, `TauCeti.SeibergWitten.`
`exists_sqrt_rescaledTargetNormSq_flatDirac_const_sub_flatDirac_const_le_tame` and
`TauCeti.SeibergWitten.`
`exists_sqrt_rescaledTargetNormSq_flatPhysicalSection_sub_flatDeformation_sub_le_tame`). Likewise
the derivative of the section changes by

`‖S'_{x₀ + δ}(v, w) - S'_{x₀}(v, w)‖_(F_(r,k)) ≤
  C (|δ|_∞ ‖(v, w)‖_(E_(r,k)) + ‖δ‖_(E_(r,k)) |(v, w)|_∞)`

(`TauCeti.SeibergWitten.exists_sqrt_rescaledTargetNormSq_flatPhysicalSectionDeriv_add_sub_le_tame`).
When the sup sizes are small, these terms are absorbed linearly in the norms of order `k`, at
every order of the ladder.

The statements are for fields on the flat chart; the curvature of the tube, the background
connection and the cutoffs, which enter the section on a four-manifold, are not treated here.

## Main results

* `TauCeti.SeibergWitten.`
  `exists_sqrt_rescaledTargetNormSq_flatDirac_const_sub_flatDirac_const_le`: the quadratic estimate
  for the Dirac remainder `i c(h b) ζ`.
* `TauCeti.SeibergWitten.exists_sqrt_rescaledTargetNormSq_quadraticTwoForm_sub_le`: the quadratic
  estimate for the curvature remainder `q(ζ) / 2`.
* `TauCeti.SeibergWitten.`
  `exists_sqrt_rescaledTargetNormSq_smul_flatDirac_sub_flatDeformationDirac_sub_le`,
  `TauCeti.SeibergWitten.`
  `exists_sqrt_rescaledTargetNormSq_flatCurvature_sub_flatDeformationCurvature_sub_le`: the same
  estimates for the nonlinear parts written through the flat Dirac and curvature operators and
  their linearizations, in which the base-point values cancel.
* `TauCeti.SeibergWitten.`
  `exists_sqrt_rescaledTargetNormSq_flatPhysicalSection_sub_flatDeformation_sub_le`: the
  quadratic estimate for the nonlinear part of the physical section.
* `TauCeti.SeibergWitten.`
  `exists_sqrt_rescaledTargetNormSq_flatPhysicalSectionDeriv_add_sub_le`: the Lipschitz estimate
  for the derivative of the physical section.
* `TauCeti.SeibergWitten.exists_sqrt_rescaledTargetNormSq_flatPhysicalSectionDeriv_sub_le`: the
  derivative at an increment against the linear part at `0`.
* `TauCeti.SeibergWitten.exists_sqrt_rescaledTargetNormSq_quadraticTwoForm_sub_le_tame`,
  `TauCeti.SeibergWitten.`
  `exists_sqrt_rescaledTargetNormSq_flatDirac_const_sub_flatDirac_const_le_tame`: the tame
  estimates for the two remainders.
* `TauCeti.SeibergWitten.`
  `exists_sqrt_rescaledTargetNormSq_flatPhysicalSection_sub_flatDeformation_sub_le_tame`: the
  tame estimate for the nonlinear part of the physical section.
* `TauCeti.SeibergWitten.`
  `exists_sqrt_rescaledTargetNormSq_flatPhysicalSectionDeriv_add_sub_le_tame`,
  `TauCeti.SeibergWitten.exists_sqrt_rescaledTargetNormSq_flatPhysicalSectionDeriv_sub_le_tame`:
  the tame estimates for the derivative of the physical section.

## References

* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
* J. Moser, *A rapidly convergent iteration method and non-linear partial differential equations
  I*, Ann. Scuola Norm. Sup. Pisa (3) 20 (1966), 265–315.
-/

public section

noncomputable section

open exteriorPower MeasureTheory Module

namespace TauCeti.SeibergWitten

open CliffordAlgebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}

-- The dimension `Fact` makes the oriented four-space finite-dimensional.
attribute [local instance] finiteDimensional_of_finrank_four

variable [Fact (finrank ℝ V = 4)]

/-! ### From the rescaled norms to the semiclassical norms -/

section Norms

variable {B S T : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup S]
  [NormedSpace ℝ S] [NormedAddCommGroup T] [NormedSpace ℝ T] {h : ℝ}

variable (V) in
/-- `hⁿ = h⁴` on the oriented four-space. -/
private theorem rpow_finrank_eq (h : ℝ) : h ^ (finrank ℝ V : ℝ) = h ^ 4 := by
  rw [Fact.out (p := finrank ℝ V = 4)]
  norm_num

variable [MeasurableSpace V] [BorelSpace V]

/-- **The target norm against the semiclassical norm on the four-space.** The target norm through
order `k` is at most `h²` times the semiclassical norm of order `k`:
`‖y‖_(F_(r,k)) ≤ h² ‖y‖_{k,h}`, the factor `h² = h^(n/2)` being the volume factor for `n = 4`. -/
theorem sqrt_rescaledTargetNormSq_succ_le_sq_mul (k : ℕ) (hh : 0 < h) (y : V → T) :
    √(rescaledTargetNormSq (k + 1) h y) ≤ h ^ 2 * semiclassicalSobolevNorm k h y := by
  have hy := rescaledTargetNormSq_succ_le_rpow_mul k hh y
  rw [rpow_finrank_eq V] at hy
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (by positivity)
    (semiclassicalSobolevNorm_nonneg k hh.le y), ?_⟩
  nlinarith

/-- **The semiclassical norms of an increment against its rescaled norm on the four-space.** The
semiclassical norms of the two components of an increment are controlled by its rescaled norm:
`h² (h ‖b‖_{k,h}) ≤ √(k + 1) ‖(b, ζ)‖_(E_(r,k))` and
`h² ‖ζ‖_{k,h} ≤ 2 √(k + 1) ‖(b, ζ)‖_(E_(r,k))`. -/
theorem sq_mul_semiclassicalSobolevNorm_le_sqrt_rescaledFieldNormSq (k : ℕ) (hh : 0 < h)
    (b : V → B) (ζ : V → S) :
    h ^ 2 * (h * semiclassicalSobolevNorm k h b) ≤
        √(k + 1) * √(rescaledFieldNormSq k h b ζ) ∧
      h ^ 2 * semiclassicalSobolevNorm k h ζ ≤
        2 * (√(k + 1) * √(rescaledFieldNormSq k h b ζ)) := by
  have hE := rpow_mul_le_mul_rescaledFieldNormSq k hh b ζ
  rw [rpow_finrank_eq V] at hE
  have := semiclassicalSobolevNorm_nonneg k hh.le b
  have := semiclassicalSobolevNorm_nonneg k hh.le ζ
  rw [← Real.sqrt_mul (by positivity)]
  refine ⟨Real.le_sqrt_of_sq_le ?_, ?_⟩
  · nlinarith [sq_nonneg (h ^ 2 * semiclassicalSobolevNorm k h ζ)]
  · rw [← div_le_iff₀' two_pos]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg (h ^ 2 * (h * semiclassicalSobolevNorm k h b))]

/-- **From a semiclassical bound on a nonlinear term to the rescaled norms.** If the semiclassical
norm of `y` is at most `C₀ (h ‖b₁ - b₂‖ ‖ζ₁‖ + h ‖b₂‖ ‖ζ₁ - ζ₂‖ + ‖ζ₁ - ζ₂‖ (‖ζ₁‖ + ‖ζ₂‖))`, the
shape of the bilinear and quadratic terms of the flat equations, then
`‖y‖_(F_(r,k)) ≤ (6 (k + 1) C₀ / h²) (‖x₁‖_(E_(r,k)) + ‖x₂‖_(E_(r,k))) ‖x₁ - x₂‖_(E_(r,k))` for
`xᵢ = (bᵢ, ζᵢ)`. -/
private theorem sqrt_rescaledTargetNormSq_le_of_le {k : ℕ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hh : 0 < h)
    {y : V → T} {b₁ b₂ : V → B} {ζ₁ ζ₂ : V → S}
    (hy : semiclassicalSobolevNorm k h y ≤
      C₀ * (h * semiclassicalSobolevNorm k h (b₁ - b₂) * semiclassicalSobolevNorm k h ζ₁ +
        h * semiclassicalSobolevNorm k h b₂ * semiclassicalSobolevNorm k h (ζ₁ - ζ₂) +
        semiclassicalSobolevNorm k h (ζ₁ - ζ₂) *
          (semiclassicalSobolevNorm k h ζ₁ + semiclassicalSobolevNorm k h ζ₂))) :
    √(rescaledTargetNormSq (k + 1) h y) ≤
      6 * (k + 1) * C₀ / h ^ 2 *
        (√(rescaledFieldNormSq k h b₁ ζ₁) + √(rescaledFieldNormSq k h b₂ ζ₂)) *
          √(rescaledFieldNormSq k h (b₁ - b₂) (ζ₁ - ζ₂)) := by
  obtain ⟨hδb, hδζ⟩ :=
    sq_mul_semiclassicalSobolevNorm_le_sqrt_rescaledFieldNormSq k hh (b₁ - b₂) (ζ₁ - ζ₂)
  obtain ⟨-, hζ₁⟩ := sq_mul_semiclassicalSobolevNorm_le_sqrt_rescaledFieldNormSq k hh b₁ ζ₁
  obtain ⟨hb₂, hζ₂⟩ := sq_mul_semiclassicalSobolevNorm_le_sqrt_rescaledFieldNormSq k hh b₂ ζ₂
  set nδb := semiclassicalSobolevNorm k h (b₁ - b₂)
  set nb₂ := semiclassicalSobolevNorm k h b₂
  set nζ₁ := semiclassicalSobolevNorm k h ζ₁
  set nζ₂ := semiclassicalSobolevNorm k h ζ₂
  set nδζ := semiclassicalSobolevNorm k h (ζ₁ - ζ₂)
  have : 0 ≤ nδb := semiclassicalSobolevNorm_nonneg k hh.le _
  have : 0 ≤ nb₂ := semiclassicalSobolevNorm_nonneg k hh.le _
  have : 0 ≤ nζ₁ := semiclassicalSobolevNorm_nonneg k hh.le _
  have : 0 ≤ nζ₂ := semiclassicalSobolevNorm_nonneg k hh.le _
  have : 0 ≤ nδζ := semiclassicalSobolevNorm_nonneg k hh.le _
  set s := √((k : ℝ) + 1)
  have hs : s ^ 2 = k + 1 := Real.sq_sqrt (by positivity)
  calc √(rescaledTargetNormSq (k + 1) h y) ≤ h ^ 2 * semiclassicalSobolevNorm k h y :=
        sqrt_rescaledTargetNormSq_succ_le_sq_mul k hh y
    _ ≤ h ^ 2 * (C₀ * (h * nδb * nζ₁ + h * nb₂ * nδζ + nδζ * (nζ₁ + nζ₂))) := by gcongr
    -- Each factor carries one `h²`; the leftover `h⁻²` is the volume factor `h^(-n/2)`.
    _ = C₀ / h ^ 2 * (h ^ 2 * (h * nδb) * (h ^ 2 * nζ₁) + h ^ 2 * (h * nb₂) * (h ^ 2 * nδζ) +
          h ^ 2 * nδζ * (h ^ 2 * nζ₁ + h ^ 2 * nζ₂)) := by field_simp
    _ ≤ C₀ / h ^ 2 * ((s * √(rescaledFieldNormSq k h (b₁ - b₂) (ζ₁ - ζ₂))) *
        (2 * (s * √(rescaledFieldNormSq k h b₁ ζ₁))) +
          (s * √(rescaledFieldNormSq k h b₂ ζ₂)) *
            (2 * (s * √(rescaledFieldNormSq k h (b₁ - b₂) (ζ₁ - ζ₂)))) +
          (2 * (s * √(rescaledFieldNormSq k h (b₁ - b₂) (ζ₁ - ζ₂)))) *
            (2 * (s * √(rescaledFieldNormSq k h b₁ ζ₁)) +
              2 * (s * √(rescaledFieldNormSq k h b₂ ζ₂)))) := by
        gcongr
    _ = _ := by rw [← hs]; ring

end Norms

/-! ### The Dirac remainder -/

section Dirac

/-- The difference of the Dirac remainders splits as
`i c(h (b₁ - b₂)) ζ₁ + i c(h b₂) (ζ₁ - ζ₂)`. -/
private theorem flatDirac_const_sub_flatDirac_const_eq (h : ℝ) (b₁ b₂ : V → V [⋀^Fin 1]→L[ℝ] ℝ)
    (ζ₁ ζ₂ : V → positiveHalfSpinors o ρ) :
    (fun x ↦ flatDirac ρ (h • b₁) (fun _ ↦ (ζ₁ x : W)) x -
      flatDirac ρ (h • b₂) (fun _ ↦ (ζ₂ x : W)) x) =
      (fun x ↦ cliffordMulL o ρ ((h • (b₁ - b₂)) x) (ζ₁ x)) +
        fun x ↦ cliffordMulL o ρ ((h • b₂) x) ((ζ₁ - ζ₂) x) := by
  ext x
  simp only [flatDirac_const_eq_cliffordMulL, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    smul_sub, map_sub, _root_.sub_apply]
  abel

/-- The Clifford multiplication `x ↦ i c(β x) (φ x)` is as smooth as `β` and `φ`. -/
private theorem contDiff_cliffordMulL {n : WithTop ℕ∞} {β : V → V [⋀^Fin 1]→L[ℝ] ℝ}
    {φ : V → positiveHalfSpinors o ρ} (hβ : ContDiff ℝ n β) (hφ : ContDiff ℝ n φ) :
    ContDiff ℝ n fun x ↦ cliffordMulL o ρ (β x) (φ x) :=
  (cliffordMulL o ρ).isBoundedBilinearMap.contDiff.comp (hβ.prodMk hφ)

/-- The difference of the Dirac remainders `i c(h b₁) ζ₁ - i c(h b₂) ζ₂` is as smooth as the
increments. -/
private theorem contDiff_flatDirac_const_sub_flatDirac_const {n : WithTop ℕ∞} (h : ℝ)
    {b₁ b₂ : V → V [⋀^Fin 1]→L[ℝ] ℝ} {ζ₁ ζ₂ : V → positiveHalfSpinors o ρ}
    (hb₁ : ContDiff ℝ n b₁) (hb₂ : ContDiff ℝ n b₂) (hζ₁ : ContDiff ℝ n ζ₁)
    (hζ₂ : ContDiff ℝ n ζ₂) :
    ContDiff ℝ n fun x ↦ flatDirac ρ (h • b₁) (fun _ ↦ (ζ₁ x : W)) x -
      flatDirac ρ (h • b₂) (fun _ ↦ (ζ₂ x : W)) x := by
  rw [flatDirac_const_sub_flatDirac_const_eq]
  exact (contDiff_cliffordMulL ((hb₁.sub hb₂).const_smul h) hζ₁).add
    (contDiff_cliffordMulL (hb₂.const_smul h) (hζ₁.sub hζ₂))

variable [MeasurableSpace V] [BorelSpace V]

/-- **The quadratic estimate for the Dirac remainder in the rescaled norms.** Let `k ≥ 3`. There
is a constant `C ≥ 0` such that for every scale `h > 0` and all connection increments `b₁`, `b₂`
and positive spinor increments `ζ₁`, `ζ₂` of class `Cᵏ` with square-integrable derivatives
through order `k`, the Clifford multiplications `i c(h bᵢ) ζᵢ`, the nonlinear remainders of the
flat Dirac row read at scale `h`, satisfy

`‖i c(h b₁) ζ₁ - i c(h b₂) ζ₂‖_(F_(r,k)) ≤
  (C / h²) (‖(b₁, ζ₁)‖_(E_(r,k)) + ‖(b₂, ζ₂)‖_(E_(r,k))) ‖(b₁ - b₂, ζ₁ - ζ₂)‖_(E_(r,k))`. -/
theorem exists_sqrt_rescaledTargetNormSq_flatDirac_const_sub_flatDirac_const_le {k : ℕ}
    (hk : 2 < k) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h →
      ∀ (b₁ b₂ : V → V [⋀^Fin 1]→L[ℝ] ℝ) (ζ₁ ζ₂ : V → positiveHalfSpinors o ρ),
      ContDiff ℝ k b₁ → ContDiff ℝ k b₂ → ContDiff ℝ k ζ₁ → ContDiff ℝ k ζ₂ →
      (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i b₁) 2) → (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i b₂) 2) →
      (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i ζ₁) 2) → (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i ζ₂) 2) →
      √(rescaledTargetNormSq (k + 1) h fun x ↦
          flatDirac ρ (h • b₁) (fun _ ↦ (ζ₁ x : W)) x -
            flatDirac ρ (h • b₂) (fun _ ↦ (ζ₂ x : W)) x) ≤
        C / h ^ 2 * (√(rescaledFieldNormSq k h b₁ ζ₁) + √(rescaledFieldNormSq k h b₂ ζ₂)) *
          √(rescaledFieldNormSq k h (b₁ - b₂) (ζ₁ - ζ₂)) := by
  have hk' : finrank ℝ V < 2 * k := by rw [Fact.out (p := finrank ℝ V = 4)]; omega
  obtain ⟨C₀, hC₀, hB⟩ := exists_semiclassicalSobolevNorm_apply_apply_le hk' (cliffordMulL o ρ)
  refine ⟨6 * (k + 1) * C₀, by positivity, fun h hh b₁ b₂ ζ₁ ζ₂ hb₁ hb₂ hζ₁ hζ₂ hb₁m hb₂m hζ₁m
    hζ₂m ↦ sqrt_rescaledTargetNormSq_le_of_le hC₀ hh ?_⟩
  have hsplit := flatDirac_const_sub_flatDirac_const_eq h b₁ b₂ ζ₁ ζ₂
  have hδb := hb₁.sub hb₂
  have hδζ := hζ₁.sub hζ₂
  obtain ⟨h₁m, h₁⟩ := hB h hh (h • (b₁ - b₂)) ζ₁ (hδb.const_smul h) hζ₁
    (fun i hi ↦ (hb₁.memLp_iteratedFDeriv_sub (by exact_mod_cast hi) hb₂ (hb₁m i hi)
      (hb₂m i hi)).iteratedFDeriv_const_smul h) hζ₁m
  obtain ⟨-, h₂⟩ := hB h hh (h • b₂) (ζ₁ - ζ₂) (hb₂.const_smul h) hδζ
    (fun i hi ↦ (hb₂m i hi).iteratedFDeriv_const_smul h)
    fun i hi ↦ hζ₁.memLp_iteratedFDeriv_sub (by exact_mod_cast hi) hζ₂ (hζ₁m i hi) (hζ₂m i hi)
  rw [semiclassicalSobolevNorm_const_smul, abs_of_pos hh] at h₁ h₂
  have hc₁ : ContDiff ℝ k fun x ↦ cliffordMulL o ρ ((h • (b₁ - b₂)) x) (ζ₁ x) :=
    contDiff_cliffordMulL (hδb.const_smul h) hζ₁
  have hc₂ : ContDiff ℝ k fun x ↦ cliffordMulL o ρ ((h • b₂) x) ((ζ₁ - ζ₂) x) :=
    contDiff_cliffordMulL (hb₂.const_smul h) hδζ
  have := semiclassicalSobolevNorm_nonneg k hh.le (ζ₁ - ζ₂)
  have := semiclassicalSobolevNorm_nonneg k hh.le ζ₁
  have := semiclassicalSobolevNorm_nonneg k hh.le ζ₂
  rw [hsplit]
  refine (semiclassicalSobolevNorm_add_le hc₁ hc₂ h₁m hh.le).trans ?_
  nlinarith [mul_nonneg hC₀ (mul_nonneg ‹0 ≤ semiclassicalSobolevNorm k h (ζ₁ - ζ₂)›
    (add_nonneg ‹0 ≤ semiclassicalSobolevNorm k h ζ₁› ‹0 ≤ semiclassicalSobolevNorm k h ζ₂›))]

variable (e : OrthonormalBasis (Fin 4) ℝ V)

/-- **The quadratic estimate for the nonlinear part of the flat Dirac operator.** Let `k ≥ 3`.
There is a constant `C ≥ 0` such that for every scale `h > 0`, every pair `(b, ψ)` with `ψ`
differentiable, and all increments `(b₁, ζ₁)` and `(b₂, ζ₂)` of class `Cᵏ` with square-integrable
derivatives through order `k`, the expressions
`M(bᵢ, ζᵢ) = D_{b + bᵢ} (ψ + ζᵢ) - D'_{(b, ψ)}(bᵢ, ζᵢ)`, weighted by `h`, satisfy

`‖h (M(b₁, ζ₁) - M(b₂, ζ₂))‖_(F_(r,k)) ≤
  (C / h²) (‖(b₁, ζ₁)‖_(E_(r,k)) + ‖(b₂, ζ₂)‖_(E_(r,k))) ‖(b₁ - b₂, ζ₁ - ζ₂)‖_(E_(r,k))`.

Each `M(bᵢ, ζᵢ)` is the nonlinear part `i c(bᵢ) ζᵢ` of the flat Dirac operator plus the base-point
value `D_b ψ` (`TauCeti.SeibergWitten.flatDirac_add_eq_add_flatDeformationDirac_add`); that common
term cancels, and `h i c(bᵢ) ζᵢ = i c(h bᵢ) ζᵢ` is the Dirac remainder read at scale `h`
(`TauCeti.SeibergWitten.`
`exists_sqrt_rescaledTargetNormSq_flatDirac_const_sub_flatDirac_const_le`). The constant does not
depend on `h` or on `(b, ψ)`. -/
theorem exists_sqrt_rescaledTargetNormSq_smul_flatDirac_sub_flatDeformationDirac_sub_le {k : ℕ}
    (hk : 2 < k) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ (b b₁ b₂ : V → V [⋀^Fin 1]→L[ℝ] ℝ)
      (ψ ζ₁ ζ₂ : V → positiveHalfSpinors o ρ), Differentiable ℝ (fun y ↦ (ψ y : W)) →
      ContDiff ℝ k b₁ → ContDiff ℝ k b₂ → ContDiff ℝ k ζ₁ → ContDiff ℝ k ζ₂ →
      (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i b₁) 2) → (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i b₂) 2) →
      (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i ζ₁) 2) → (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i ζ₂) 2) →
      √(rescaledTargetNormSq (k + 1) h fun y ↦
          h • ((flatDirac ρ (b + b₁) (fun z ↦ ((ψ + ζ₁) z : W)) y -
              flatDeformationDirac e b b₁ ψ ζ₁ y) -
            (flatDirac ρ (b + b₂) (fun z ↦ ((ψ + ζ₂) z : W)) y -
              flatDeformationDirac e b b₂ ψ ζ₂ y))) ≤
        C / h ^ 2 * (√(rescaledFieldNormSq k h b₁ ζ₁) + √(rescaledFieldNormSq k h b₂ ζ₂)) *
          √(rescaledFieldNormSq k h (b₁ - b₂) (ζ₁ - ζ₂)) := by
  obtain ⟨C, hC, hDirac⟩ :=
    exists_sqrt_rescaledTargetNormSq_flatDirac_const_sub_flatDirac_const_le (V := V) (o := o)
      (ρ := ρ) hk
  refine ⟨C, hC, fun h hh b b₁ b₂ ψ ζ₁ ζ₂ hψ hb₁ hb₂ hζ₁ hζ₂ hb₁m hb₂m hζ₁m hζ₂m ↦ ?_⟩
  -- The underlying spinor fields in `W` are differentiable.
  have hcoe {ζ : V → positiveHalfSpinors o ρ} (hζ : ContDiff ℝ k ζ) :
      Differentiable ℝ (fun y ↦ (ζ y : W)) :=
    (((positiveHalfSpinors o ρ).subtypeL.restrictScalars ℝ).contDiff.comp hζ).differentiable
      (by norm_cast; omega)
  -- The weighted nonlinear parts differ by the difference of the Dirac remainders.
  have hN : (fun y ↦ h • ((flatDirac ρ (b + b₁) (fun z ↦ ((ψ + ζ₁) z : W)) y -
        flatDeformationDirac e b b₁ ψ ζ₁ y) -
      (flatDirac ρ (b + b₂) (fun z ↦ ((ψ + ζ₂) z : W)) y -
        flatDeformationDirac e b b₂ ψ ζ₂ y))) =
      fun y ↦ flatDirac ρ (h • b₁) (fun _ ↦ (ζ₁ y : W)) y -
        flatDirac ρ (h • b₂) (fun _ ↦ (ζ₂ y : W)) y := by
    funext y
    rw [flatDirac_add_eq_add_flatDeformationDirac_add e (hψ y) (hcoe hζ₁ y),
      flatDirac_add_eq_add_flatDeformationDirac_add e (hψ y) (hcoe hζ₂ y),
      flatDirac_smul_connection_const, flatDirac_smul_connection_const, ← smul_sub]
    congr 1
    abel
  rw [hN]
  exact hDirac h hh b₁ b₂ ζ₁ ζ₂ hb₁ hb₂ hζ₁ hζ₂ hb₁m hb₂m hζ₁m hζ₂m

end Dirac

/-! ### The curvature remainder -/

section Curvature

variable (hkl : 2 + 2 = finrank ℝ V)

/-- `q(ζ₁) / 2 - q(ζ₂) / 2 = q'(ζ₁ - ζ₂, ζ₁ + ζ₂) / 4`. -/
private theorem two_inv_smul_quadraticTwoForm_sub_eq (ζ₁ ζ₂ : V → positiveHalfSpinors o ρ) :
    (fun x ↦ (2⁻¹ : ℝ) • (quadraticTwoForm o ρ hkl (ζ₁ x) : ⋀[ℝ]^2 V) -
      (2⁻¹ : ℝ) • (quadraticTwoForm o ρ hkl (ζ₂ x) : ⋀[ℝ]^2 V)) =
      (4⁻¹ : ℝ) • fun x ↦ quadraticTwoFormPolarL o ρ hkl ((ζ₁ - ζ₂) x) ((ζ₁ + ζ₂) x) := by
  ext1 x
  simp only [quadraticTwoFormPolarL_apply, Pi.smul_apply, Pi.sub_apply, Pi.add_apply,
    quadraticTwoFormPolar_sub_add, Submodule.coe_smul, Submodule.coe_sub, smul_sub, smul_smul]
  norm_num

/-- The polarization `x ↦ q'(φ x, ψ x)` is as smooth as the spinor fields. -/
private theorem contDiff_quadraticTwoFormPolarL {n : WithTop ℕ∞}
    {φ ψ : V → positiveHalfSpinors o ρ} (hφ : ContDiff ℝ n φ) (hψ : ContDiff ℝ n ψ) :
    ContDiff ℝ n fun x ↦ quadraticTwoFormPolarL o ρ hkl (φ x) (ψ x) :=
  (quadraticTwoFormPolarL o ρ hkl).isBoundedBilinearMap.contDiff.comp (hφ.prodMk hψ)

/-- The difference of the curvature remainders `q(ζ₁) / 2 - q(ζ₂) / 2` is as smooth as the spinor
increments. -/
private theorem contDiff_two_inv_smul_quadraticTwoForm_sub {n : WithTop ℕ∞}
    {ζ₁ ζ₂ : V → positiveHalfSpinors o ρ} (hζ₁ : ContDiff ℝ n ζ₁) (hζ₂ : ContDiff ℝ n ζ₂) :
    ContDiff ℝ n fun x ↦ (2⁻¹ : ℝ) • (quadraticTwoForm o ρ hkl (ζ₁ x) : ⋀[ℝ]^2 V) -
      (2⁻¹ : ℝ) • (quadraticTwoForm o ρ hkl (ζ₂ x) : ⋀[ℝ]^2 V) := by
  rw [two_inv_smul_quadraticTwoForm_sub_eq]
  exact (contDiff_quadraticTwoFormPolarL hkl (hζ₁.sub hζ₂) (hζ₁.add hζ₂)).const_smul (4⁻¹ : ℝ)

variable [MeasurableSpace V] [BorelSpace V]

/-- For `k ≥ 3`, the derivatives through order `k` of the difference of the curvature remainders
`q(ζ₁) / 2 - q(ζ₂) / 2` are square integrable when those of the spinor increments are. -/
private theorem memLp_iteratedFDeriv_two_inv_smul_quadraticTwoForm_sub {k : ℕ} (hk : 2 < k)
    {ζ₁ ζ₂ : V → positiveHalfSpinors o ρ} (hζ₁ : ContDiff ℝ k ζ₁) (hζ₂ : ContDiff ℝ k ζ₂)
    (hζ₁m : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i ζ₁) 2)
    (hζ₂m : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i ζ₂) 2) :
    ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i fun x ↦
      (2⁻¹ : ℝ) • (quadraticTwoForm o ρ hkl (ζ₁ x) : ⋀[ℝ]^2 V) -
        (2⁻¹ : ℝ) • (quadraticTwoForm o ρ hkl (ζ₂ x) : ⋀[ℝ]^2 V)) 2 := by
  have hk' : finrank ℝ V < 2 * k := by rw [Fact.out (p := finrank ℝ V = 4)]; omega
  obtain ⟨C₀, -, hB⟩ :=
    exists_semiclassicalSobolevNorm_apply_apply_le hk' (quadraticTwoFormPolarL o ρ hkl)
  obtain ⟨hm, -⟩ := hB 1 one_pos (ζ₁ - ζ₂) (ζ₁ + ζ₂) (hζ₁.sub hζ₂) (hζ₁.add hζ₂)
    (fun i hi ↦ hζ₁.memLp_iteratedFDeriv_sub (by exact_mod_cast hi) hζ₂ (hζ₁m i hi) (hζ₂m i hi))
    fun i hi ↦ hζ₁.memLp_iteratedFDeriv_add (by exact_mod_cast hi) hζ₂ (hζ₁m i hi) (hζ₂m i hi)
  rw [two_inv_smul_quadraticTwoForm_sub_eq]
  exact fun i hi ↦ (hm i hi).iteratedFDeriv_const_smul _

/-- **The quadratic estimate for the curvature remainder in the rescaled norms.** Let `k ≥ 3`.
There is a constant `C ≥ 0` such that for every scale `h > 0`, all connection increments `b₁`,
`b₂` and all positive spinor increments `ζ₁`, `ζ₂` of class `Cᵏ` with square-integrable derivatives
through order `k`, the halved quadratic two-forms `q(ζᵢ) / 2`, the nonlinear remainders of the
flat curvature row, satisfy

`‖q(ζ₁) / 2 - q(ζ₂) / 2‖_(F_(r,k)) ≤
  (C / h²) (‖(b₁, ζ₁)‖_(E_(r,k)) + ‖(b₂, ζ₂)‖_(E_(r,k))) ‖(b₁ - b₂, ζ₁ - ζ₂)‖_(E_(r,k))`. -/
theorem exists_sqrt_rescaledTargetNormSq_quadraticTwoForm_sub_le {k : ℕ} (hk : 2 < k) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h →
      ∀ (b₁ b₂ : V → V [⋀^Fin 1]→L[ℝ] ℝ) (ζ₁ ζ₂ : V → positiveHalfSpinors o ρ),
      ContDiff ℝ k ζ₁ → ContDiff ℝ k ζ₂ →
      (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i ζ₁) 2) → (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i ζ₂) 2) →
      √(rescaledTargetNormSq (k + 1) h fun x ↦
          (2⁻¹ : ℝ) • (quadraticTwoForm o ρ hkl (ζ₁ x) : ⋀[ℝ]^2 V) -
            (2⁻¹ : ℝ) • (quadraticTwoForm o ρ hkl (ζ₂ x) : ⋀[ℝ]^2 V)) ≤
        C / h ^ 2 * (√(rescaledFieldNormSq k h b₁ ζ₁) + √(rescaledFieldNormSq k h b₂ ζ₂)) *
          √(rescaledFieldNormSq k h (b₁ - b₂) (ζ₁ - ζ₂)) := by
  have hk' : finrank ℝ V < 2 * k := by rw [Fact.out (p := finrank ℝ V = 4)]; omega
  obtain ⟨C₀, hC₀, hB⟩ :=
    exists_semiclassicalSobolevNorm_apply_apply_le hk' (quadraticTwoFormPolarL o ρ hkl)
  refine ⟨6 * (k + 1) * C₀, by positivity, fun h hh b₁ b₂ ζ₁ ζ₂ hζ₁ hζ₂ hζ₁m hζ₂m ↦
    sqrt_rescaledTargetNormSq_le_of_le hC₀ hh ?_⟩
  have hsplit := two_inv_smul_quadraticTwoForm_sub_eq hkl ζ₁ ζ₂
  obtain ⟨-, hN⟩ := hB h hh (ζ₁ - ζ₂) (ζ₁ + ζ₂) (hζ₁.sub hζ₂) (hζ₁.add hζ₂)
    (fun i hi ↦ hζ₁.memLp_iteratedFDeriv_sub (by exact_mod_cast hi) hζ₂ (hζ₁m i hi) (hζ₂m i hi))
    fun i hi ↦ hζ₁.memLp_iteratedFDeriv_add (by exact_mod_cast hi) hζ₂ (hζ₁m i hi) (hζ₂m i hi)
  have hσ := semiclassicalSobolevNorm_add_le hζ₁ hζ₂ hζ₁m hh.le
  have := semiclassicalSobolevNorm_nonneg k hh.le (b₁ - b₂)
  have := semiclassicalSobolevNorm_nonneg k hh.le b₂
  have := semiclassicalSobolevNorm_nonneg k hh.le ζ₁
  have := semiclassicalSobolevNorm_nonneg k hh.le (ζ₁ - ζ₂)
  have := semiclassicalSobolevNorm_nonneg k hh.le (ζ₁ + ζ₂)
  have := semiclassicalSobolevNorm_nonneg k hh.le
    fun x ↦ quadraticTwoFormPolarL o ρ hkl ((ζ₁ - ζ₂) x) ((ζ₁ + ζ₂) x)
  rw [hsplit, semiclassicalSobolevNorm_const_smul, abs_of_pos (by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_left hσ
    (mul_nonneg hC₀ ‹0 ≤ semiclassicalSobolevNorm k h (ζ₁ - ζ₂)›),
    mul_nonneg hC₀ (mul_nonneg (mul_nonneg hh.le ‹0 ≤ semiclassicalSobolevNorm k h (b₁ - b₂)›)
      ‹0 ≤ semiclassicalSobolevNorm k h ζ₁›),
    mul_nonneg hC₀ (mul_nonneg (mul_nonneg hh.le ‹0 ≤ semiclassicalSobolevNorm k h b₂›)
      ‹0 ≤ semiclassicalSobolevNorm k h (ζ₁ - ζ₂)›)]

/-- **The quadratic estimate for the nonlinear part of the flat curvature equation.** Let
`k ≥ 3`. There is a constant `C ≥ 0` such that for every scale `h > 0`, every pair `(b, ψ)` with
`b` differentiable, and all increments `(b₁, ζ₁)` and `(b₂, ζ₂)` with `b₁`, `b₂` differentiable
and `ζ₁`, `ζ₂` of class `Cᵏ` with square-integrable derivatives through order `k`, the expressions
`M(bᵢ, ζᵢ) = flatCurvature (b + bᵢ) (ψ + ζᵢ) - F'_ψ(bᵢ, ζᵢ)` satisfy

`‖M(b₁, ζ₁) - M(b₂, ζ₂)‖_(F_(r,k)) ≤
  (C / h²) (‖(b₁, ζ₁)‖_(E_(r,k)) + ‖(b₂, ζ₂)‖_(E_(r,k))) ‖(b₁ - b₂, ζ₁ - ζ₂)‖_(E_(r,k))`.

Each `M(bᵢ, ζᵢ)` is the nonlinear part `q(ζᵢ) / 2` of the flat curvature equation plus the
base-point value `flatCurvature b ψ` (`TauCeti.SeibergWitten.flatCurvature_add`); that common term
cancels, so `M(b₁, ζ₁) - M(b₂, ζ₂)` is the difference of the curvature remainders
(`TauCeti.SeibergWitten.exists_sqrt_rescaledTargetNormSq_quadraticTwoForm_sub_le`). The constant
does not depend on `h` or on `(b, ψ)`. -/
theorem exists_sqrt_rescaledTargetNormSq_flatCurvature_sub_flatDeformationCurvature_sub_le
    {k : ℕ} (hk : 2 < k) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ (b b₁ b₂ : V → V [⋀^Fin 1]→L[ℝ] ℝ)
      (ψ ζ₁ ζ₂ : V → positiveHalfSpinors o ρ), Differentiable ℝ b → Differentiable ℝ b₁ →
      Differentiable ℝ b₂ → ContDiff ℝ k ζ₁ → ContDiff ℝ k ζ₂ →
      (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i ζ₁) 2) → (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i ζ₂) 2) →
      √(rescaledTargetNormSq (k + 1) h fun y ↦
          (flatCurvature o ρ hkl (b + b₁) (ψ + ζ₁) y -
              flatDeformationCurvature o ρ hkl b₁ ψ ζ₁ y) -
            (flatCurvature o ρ hkl (b + b₂) (ψ + ζ₂) y -
              flatDeformationCurvature o ρ hkl b₂ ψ ζ₂ y)) ≤
        C / h ^ 2 * (√(rescaledFieldNormSq k h b₁ ζ₁) + √(rescaledFieldNormSq k h b₂ ζ₂)) *
          √(rescaledFieldNormSq k h (b₁ - b₂) (ζ₁ - ζ₂)) := by
  obtain ⟨C, hC, hq⟩ :=
    exists_sqrt_rescaledTargetNormSq_quadraticTwoForm_sub_le (o := o) (ρ := ρ) hkl hk
  refine ⟨C, hC, fun h hh b b₁ b₂ ψ ζ₁ ζ₂ hb hb₁ hb₂ hζ₁ hζ₂ hζ₁m hζ₂m ↦ ?_⟩
  -- The nonlinear parts differ by `q(ζ₁) / 2 - q(ζ₂) / 2`.
  have hN : (fun y ↦ (flatCurvature o ρ hkl (b + b₁) (ψ + ζ₁) y -
        flatDeformationCurvature o ρ hkl b₁ ψ ζ₁ y) -
      (flatCurvature o ρ hkl (b + b₂) (ψ + ζ₂) y - flatDeformationCurvature o ρ hkl b₂ ψ ζ₂ y)) =
      fun y ↦ (2⁻¹ : ℝ) • (quadraticTwoForm o ρ hkl (ζ₁ y) : ⋀[ℝ]^2 V) -
        (2⁻¹ : ℝ) • (quadraticTwoForm o ρ hkl (ζ₂ y) : ⋀[ℝ]^2 V) := by
    funext y
    rw [flatCurvature_add hkl (hb y) (hb₁ y), flatCurvature_add hkl (hb y) (hb₂ y)]
    abel
  rw [hN]
  exact hq h hh b₁ b₂ ζ₁ ζ₂ hζ₁ hζ₂ hζ₁m hζ₂m

end Curvature

/-! ### The physical section -/

section PhysicalSection

variable (hkl : 2 + 2 = finrank ℝ V) (e : OrthonormalBasis (Fin 4) ℝ V)

/-- The nonlinear parts `N(x) = S(x) - S(0) - S'(0) x` of the physical section differ by the
difference of the curvature remainders `q(ζ₁) / 2 - q(ζ₂) / 2` in the curvature row plus the
difference of the Dirac remainders `i c(h b₁) ζ₁ - i c(h b₂) ζ₂` in the Dirac row. -/
private theorem flatPhysicalSection_sub_sub_eq {h : ℝ} (hh : h ≠ 0) (ω η : ⋀[ℝ]^2 V)
    {b b₁ b₂ : V → V [⋀^Fin 1]→L[ℝ] ℝ} {χ ζ₁ ζ₂ : V → positiveHalfSpinors o ρ}
    (hb : Differentiable ℝ b) (hb₁ : Differentiable ℝ b₁) (hb₂ : Differentiable ℝ b₂)
    (hχ : Differentiable ℝ fun y ↦ (χ y : W)) (hζ₁ : Differentiable ℝ fun y ↦ (ζ₁ y : W))
    (hζ₂ : Differentiable ℝ fun y ↦ (ζ₂ y : W)) :
    (fun y ↦
      (flatPhysicalSection o ρ e hkl h ω η b χ b₁ ζ₁ y -
          (flatDeformationGauge e (h ^ 2 • b₁) χ ζ₁ y,
            flatDeformationCurvature o ρ hkl (h ^ 2 • b₁) χ ζ₁ y,
            (h : ℂ) • flatDeformationDirac e b b₁ χ ζ₁ y)) -
        (flatPhysicalSection o ρ e hkl h ω η b χ b₂ ζ₂ y -
          (flatDeformationGauge e (h ^ 2 • b₂) χ ζ₂ y,
            flatDeformationCurvature o ρ hkl (h ^ 2 • b₂) χ ζ₂ y,
            (h : ℂ) • flatDeformationDirac e b b₂ χ ζ₂ y))) =
      fun y ↦ ((0 : ℝ), (2⁻¹ : ℝ) • (quadraticTwoForm o ρ hkl (ζ₁ y) : ⋀[ℝ]^2 V) -
          (2⁻¹ : ℝ) • (quadraticTwoForm o ρ hkl (ζ₂ y) : ⋀[ℝ]^2 V),
        flatDirac ρ (h • b₁) (fun _ ↦ (ζ₁ y : W)) y -
          flatDirac ρ (h • b₂) (fun _ ↦ (ζ₂ y : W)) y) := by
  funext y
  rw [flatPhysicalSection_eq_add hkl hh (hb y) (hb₁ y) (hχ y) (hζ₁ y),
    flatPhysicalSection_eq_add hkl hh (hb y) (hb₂ y) (hχ y) (hζ₂ y)]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp
  · simp only [Prod.snd_sub, Prod.snd_add, Prod.fst_sub, Prod.fst_add]
    abel
  · simp only [Prod.snd_sub, Prod.snd_add, flatDirac_smul_connection_const, Complex.coe_smul]
    abel

variable [MeasurableSpace V] [BorelSpace V]

omit [FiniteDimensional ℂ W] in
/-- **The curvature and Dirac rows in the target norm.** For a curvature row `A` of class `Cᵏ`
with square-integrable derivatives through order `k` and a Dirac row `D` of class `Cᵏ`, the field
`(0, A, D)` in the target `ℝ × ⋀² V × W` satisfies
`‖(0, A, D)‖_(F_(r,k)) ≤ ‖A‖_(F_(r,k)) + ‖D‖_(F_(r,k))`: the rows enter the target through linear
isometries, which do not change the target norm, and the triangle inequality adds their norms. -/
private theorem sqrt_rescaledTargetNormSq_curvature_dirac_le {k : ℕ} (hh : 0 < h)
    {A : V → ⋀[ℝ]^2 V} {D : V → W} (hA : ContDiff ℝ k A) (hD : ContDiff ℝ k D)
    (hAm : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i A) 2) :
    √(rescaledTargetNormSq (k + 1) h fun y ↦ ((0 : ℝ), A y, D y)) ≤
      √(rescaledTargetNormSq (k + 1) h A) + √(rescaledTargetNormSq (k + 1) h D) := by
  let g₁ : ⋀[ℝ]^2 V →ₗᵢ[ℝ] ℝ × ⋀[ℝ]^2 V × W :=
    (LinearIsometry.inr ℝ ℝ _).comp (LinearIsometry.inl ℝ _ W)
  let g₂ : W →ₗᵢ[ℝ] ℝ × ⋀[ℝ]^2 V × W :=
    (LinearIsometry.inr ℝ ℝ _).comp (LinearIsometry.inr ℝ _ W)
  have hfun : (fun y ↦ ((0 : ℝ), A y, D y)) = g₁ ∘ A + g₂ ∘ D := by
    funext y
    simp [g₁, g₂]
  have hA' := hA.of_le (m := ((k + 1 - 1 : ℕ) : WithTop ℕ∞)) (by simp)
  have hD' := hD.of_le (m := ((k + 1 - 1 : ℕ) : WithTop ℕ∞)) (by simp)
  rw [hfun]
  refine (sqrt_rescaledTargetNormSq_add_le (g₁.contDiff.comp hA') (g₂.contDiff.comp hD')
    (fun j hj ↦ (semiclassicalSobolevNorm_clm_comp_le g₁.toContinuousLinearMap hA hAm hh.le).1 j
      (Nat.lt_succ_iff.1 hj)) hh.le).trans_eq ?_
  rw [rescaledTargetNormSq_linearIsometry_comp g₁ hA',
    rescaledTargetNormSq_linearIsometry_comp g₂ hD']

/-- **The quadratic estimate for Taubes's physical section in the rescaled norms.** Let `k ≥ 3`.
There is a constant `C ≥ 0` such that for every scale `h > 0`, Kähler form `ω`, forcing `η`,
differentiable approximate solution `(b, χ)` and all increments `(b₁, ζ₁)` and `(b₂, ζ₂)` of class
`Cᵏ` with square-integrable derivatives through order `k`, the nonlinear part
`N(x) = S(x) - S(0) - S'(0) x` of the physical section `S = flatPhysicalSection h ω η b χ`, whose
linear part `S'(0)` is the first variation of `S` at `0` (`hasDerivAt_flatPhysicalSection_smul`),
satisfies

`‖N(b₁, ζ₁) - N(b₂, ζ₂)‖_(F_(r,k)) ≤
  (C / h²) (‖(b₁, ζ₁)‖_(E_(r,k)) + ‖(b₂, ζ₂)‖_(E_(r,k))) ‖(b₁ - b₂, ζ₁ - ζ₂)‖_(E_(r,k))`.

The value `S(0)` cancels in the difference. This is the quadratic estimate of the contraction for
`S`, with quadratic constant `L = 2 C / h²`, which is `4 C r` at the scale `h = (2r)^(-1/2)`;
neither `C` nor `L` depends on `(b, χ)`, `ω` or `η`. -/
theorem exists_sqrt_rescaledTargetNormSq_flatPhysicalSection_sub_flatDeformation_sub_le
    {k : ℕ} (hk : 2 < k) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ (ω η : ⋀[ℝ]^2 V) (b b₁ b₂ : V → V [⋀^Fin 1]→L[ℝ] ℝ)
      (χ ζ₁ ζ₂ : V → positiveHalfSpinors o ρ), Differentiable ℝ b →
      Differentiable ℝ (fun y ↦ (χ y : W)) →
      ContDiff ℝ k b₁ → ContDiff ℝ k b₂ → ContDiff ℝ k ζ₁ → ContDiff ℝ k ζ₂ →
      (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i b₁) 2) → (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i b₂) 2) →
      (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i ζ₁) 2) → (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i ζ₂) 2) →
      √(rescaledTargetNormSq (k + 1) h fun y ↦
          (flatPhysicalSection o ρ e hkl h ω η b χ b₁ ζ₁ y -
              (flatDeformationGauge e (h ^ 2 • b₁) χ ζ₁ y,
                flatDeformationCurvature o ρ hkl (h ^ 2 • b₁) χ ζ₁ y,
                (h : ℂ) • flatDeformationDirac e b b₁ χ ζ₁ y)) -
            (flatPhysicalSection o ρ e hkl h ω η b χ b₂ ζ₂ y -
              (flatDeformationGauge e (h ^ 2 • b₂) χ ζ₂ y,
                flatDeformationCurvature o ρ hkl (h ^ 2 • b₂) χ ζ₂ y,
                (h : ℂ) • flatDeformationDirac e b b₂ χ ζ₂ y))) ≤
        C / h ^ 2 * (√(rescaledFieldNormSq k h b₁ ζ₁) + √(rescaledFieldNormSq k h b₂ ζ₂)) *
          √(rescaledFieldNormSq k h (b₁ - b₂) (ζ₁ - ζ₂)) := by
  obtain ⟨C₁, hC₁, hq⟩ :=
    exists_sqrt_rescaledTargetNormSq_quadraticTwoForm_sub_le (o := o) (ρ := ρ) hkl hk
  obtain ⟨C₂, hC₂, hD⟩ :=
    exists_sqrt_rescaledTargetNormSq_flatDirac_const_sub_flatDirac_const_le (V := V) (o := o)
      (ρ := ρ) hk
  refine ⟨C₁ + C₂, by positivity, fun h hh ω η b b₁ b₂ χ ζ₁ ζ₂ hb hχ hb₁ hb₂ hζ₁ hζ₂ hb₁m hb₂m
    hζ₁m hζ₂m ↦ ?_⟩
  have hk0 : (k : WithTop ℕ∞) ≠ 0 := by norm_cast; omega
  have hcoe := ((positiveHalfSpinors o ρ).subtypeL.restrictScalars ℝ).differentiable
  rw [flatPhysicalSection_sub_sub_eq hkl e hh.ne' ω η hb (hb₁.differentiable hk0)
    (hb₂.differentiable hk0) hχ (hcoe.comp (hζ₁.differentiable hk0))
    (hcoe.comp (hζ₂.differentiable hk0))]
  -- The triangle inequality over the curvature and Dirac rows adds their estimates.
  refine (sqrt_rescaledTargetNormSq_curvature_dirac_le hh
    (contDiff_two_inv_smul_quadraticTwoForm_sub hkl hζ₁ hζ₂)
    (contDiff_flatDirac_const_sub_flatDirac_const h hb₁ hb₂ hζ₁ hζ₂)
    (memLp_iteratedFDeriv_two_inv_smul_quadraticTwoForm_sub hkl hk hζ₁ hζ₂ hζ₁m hζ₂m)).trans ?_
  exact (add_le_add (hq h hh b₁ b₂ ζ₁ ζ₂ hζ₁ hζ₂ hζ₁m hζ₂m)
    (hD h hh b₁ b₂ ζ₁ ζ₂ hb₁ hb₂ hζ₁ hζ₂ hb₁m hb₂m hζ₁m hζ₂m)).trans_eq (by ring)

end PhysicalSection

/-! ### The derivative of the physical section -/

section Derivative

variable (hkl : 2 + 2 = finrank ℝ V) (e : OrthonormalBasis (Fin 4) ℝ V)

variable [MeasurableSpace V] [BorelSpace V]

/-- **From a semiclassical product bound to the rescaled norms.** If the semiclassical norm of `y`
is at most `C₀ a a'`, and `h² a ≤ x` and `h² a' ≤ x'`, then `‖y‖_(F_(r,k)) ≤ (C₀ / h²) x x'`: each
factor carries one `h²`, and the leftover `h⁻²` is the volume factor `h^(-n/2)` for `n = 4`. -/
private theorem sqrt_rescaledTargetNormSq_le_of_le_mul {T : Type*} [NormedAddCommGroup T]
    [NormedSpace ℝ T] {k : ℕ} (hh : 0 < h) {y : V → T} {C₀ a a' x x' : ℝ} (hC₀ : 0 ≤ C₀)
    (ha : 0 ≤ a) (ha' : 0 ≤ a') (hy : semiclassicalSobolevNorm k h y ≤ C₀ * a * a')
    (hax : h ^ 2 * a ≤ x) (hax' : h ^ 2 * a' ≤ x') :
    √(rescaledTargetNormSq (k + 1) h y) ≤ C₀ / h ^ 2 * x * x' :=
  calc √(rescaledTargetNormSq (k + 1) h y) ≤ h ^ 2 * semiclassicalSobolevNorm k h y :=
        sqrt_rescaledTargetNormSq_succ_le_sq_mul k hh y
    _ ≤ h ^ 2 * (C₀ * a * a') := by gcongr
    _ = C₀ / h ^ 2 * (h ^ 2 * a) * (h ^ 2 * a') := by field_simp
    _ ≤ C₀ / h ^ 2 * x * x' := by
        have hc : 0 ≤ C₀ / h ^ 2 := by positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_left hax hc) hax' (by positivity)
          (mul_nonneg hc ((by positivity : 0 ≤ h ^ 2 * a).trans hax))

omit [FiniteDimensional ℂ W] in
/-- **The rows of a change of the derivative.** For a curvature row `A` and Dirac rows `D₁`, `D₂` of
class `Cᵏ` with square-integrable derivatives through order `k`, the field `(0, A / 2, D₁ + D₂)` in
the target `ℝ × ⋀² V × W` satisfies
`‖(0, A / 2, D₁ + D₂)‖_(F_(r,k)) ≤ ‖A‖_(F_(r,k)) / 2 + ‖D₁‖_(F_(r,k)) + ‖D₂‖_(F_(r,k))`. -/
private theorem sqrt_rescaledTargetNormSq_rows_le {k : ℕ} (hh : 0 < h) {A : V → ⋀[ℝ]^2 V}
    {D₁ D₂ : V → W} (hA : ContDiff ℝ k A) (hD₁ : ContDiff ℝ k D₁) (hD₂ : ContDiff ℝ k D₂)
    (hAm : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i A) 2)
    (hD₁m : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i D₁) 2) :
    √(rescaledTargetNormSq (k + 1) h fun y ↦ ((0 : ℝ), (2⁻¹ : ℝ) • A y, D₁ y + D₂ y)) ≤
      2⁻¹ * √(rescaledTargetNormSq (k + 1) h A) +
        (√(rescaledTargetNormSq (k + 1) h D₁) + √(rescaledTargetNormSq (k + 1) h D₂)) := by
  have hA' : ContDiff ℝ k ((2⁻¹ : ℝ) • A) := hA.const_smul (2⁻¹ : ℝ)
  have hD : ContDiff ℝ k (D₁ + D₂) := hD₁.add hD₂
  have hk1 : ((k + 1 - 1 : ℕ) : WithTop ℕ∞) = k := by simp
  refine (sqrt_rescaledTargetNormSq_curvature_dirac_le hh hA' hD
    fun i hi ↦ (hAm i hi).iteratedFDeriv_const_smul _).trans ?_
  rw [rescaledTargetNormSq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
  exact add_le_add le_rfl (sqrt_rescaledTargetNormSq_add_le (hk1 ▸ hD₁) (hk1 ▸ hD₂)
    (fun j hj ↦ hD₁m j (Nat.lt_succ_iff.1 hj)) hh.le)

/-- **The Lipschitz estimate for the derivative of the physical section in the rescaled norms.**
Let `k ≥ 3`. There is a constant `C ≥ 0` such that for every scale `h > 0`, every approximate
solution `(b, χ)`, every increment `(b₀, ζ₀)`, and all increments `(δb, δζ)` and directions `(v, w)`
of class `Cᵏ` with square-integrable derivatives through order `k`, the derivatives `S'` of the
physical section `S = flatPhysicalSection h ω η b χ` at `(b₀ + δb, ζ₀ + δζ)` and at `(b₀, ζ₀)`
(`TauCeti.SeibergWitten.flatPhysicalSectionDeriv`) satisfy

`‖S'_{(b₀ + δb, ζ₀ + δζ)}(v, w) - S'_{(b₀, ζ₀)}(v, w)‖_(F_(r,k)) ≤
  (C / h²) ‖(δb, δζ)‖_(E_(r,k)) ‖(v, w)‖_(E_(r,k))`.

The difference consists of the quadratic terms of the equations: `q'(δζ, w) / 2` in the curvature
row and `i c(h δb) w + i c(h v) δζ` in the Dirac row
(`TauCeti.SeibergWitten.flatPhysicalSectionDeriv_add_sub`), each bounded by the algebra estimate
of the semiclassical norms, with the volume factor `h⁻²` of the four-space. The gauge row does not
change, since the section holds its reference gauge operator fixed. The constant does not depend
on `h`, `(b, χ)` or `(b₀, ζ₀)`, and no regularity of `b`, `χ`, `b₀` or `ζ₀` is needed. -/
theorem exists_sqrt_rescaledTargetNormSq_flatPhysicalSectionDeriv_add_sub_le {k : ℕ}
    (hk : 2 < k) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ (b b₀ δb v : V → V [⋀^Fin 1]→L[ℝ] ℝ)
      (χ ζ₀ δζ w : V → positiveHalfSpinors o ρ),
      ContDiff ℝ k δb → ContDiff ℝ k δζ → ContDiff ℝ k v → ContDiff ℝ k w →
      (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i δb) 2) → (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i δζ) 2) →
      (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i v) 2) → (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i w) 2) →
      √(rescaledTargetNormSq (k + 1) h fun y ↦
          flatPhysicalSectionDeriv o ρ e hkl h b χ (b₀ + δb) (ζ₀ + δζ) v w y -
            flatPhysicalSectionDeriv o ρ e hkl h b χ b₀ ζ₀ v w y) ≤
        C / h ^ 2 * √(rescaledFieldNormSq k h δb δζ) * √(rescaledFieldNormSq k h v w) := by
  have hk' : finrank ℝ V < 2 * k := by rw [Fact.out (p := finrank ℝ V = 4)]; omega
  obtain ⟨C₁, hC₁, hq⟩ := exists_semiclassicalSobolevNorm_apply_apply_le hk'
    (quadraticTwoFormPolarL o ρ hkl)
  obtain ⟨C₂, hC₂, hc⟩ := exists_semiclassicalSobolevNorm_apply_apply_le hk' (cliffordMulL o ρ)
  refine ⟨(2 * C₁ + 4 * C₂) * (k + 1), by positivity,
    fun h hh b b₀ δb v χ ζ₀ δζ w hδb hδζ hv hw hδbm hδζm hvm hwm ↦ ?_⟩
  -- The change of the derivative is `(0, q'(δζ, w) / 2, i c(h δb) w + i c(h v) δζ)`.
  rw [show (fun y ↦ flatPhysicalSectionDeriv o ρ e hkl h b χ (b₀ + δb) (ζ₀ + δζ) v w y -
      flatPhysicalSectionDeriv o ρ e hkl h b χ b₀ ζ₀ v w y) = _ from
    funext fun y ↦ flatPhysicalSectionDeriv_add_sub hkl δb δζ]
  obtain ⟨hAm, hA⟩ := hq h hh δζ w hδζ hw hδζm hwm
  obtain ⟨hD₁m, hD₁⟩ := hc h hh (h • δb) w (hδb.const_smul h) hw
    (fun i hi ↦ (hδbm i hi).iteratedFDeriv_const_smul h) hwm
  obtain ⟨-, hD₂⟩ := hc h hh (h • v) δζ (hv.const_smul h) hδζ
    (fun i hi ↦ (hvm i hi).iteratedFDeriv_const_smul h) hδζm
  rw [semiclassicalSobolevNorm_const_smul, abs_of_pos hh] at hD₁ hD₂
  refine (sqrt_rescaledTargetNormSq_rows_le hh (contDiff_quadraticTwoFormPolarL hkl hδζ hw)
    (contDiff_cliffordMulL (hδb.const_smul h) hw) (contDiff_cliffordMulL (hv.const_smul h) hδζ)
    hAm hD₁m).trans ?_
  -- Each row against the rescaled norms of the increment and of the direction.
  obtain ⟨hδb', hδζ'⟩ := sq_mul_semiclassicalSobolevNorm_le_sqrt_rescaledFieldNormSq k hh δb δζ
  obtain ⟨hv', hw'⟩ := sq_mul_semiclassicalSobolevNorm_le_sqrt_rescaledFieldNormSq k hh v w
  have := semiclassicalSobolevNorm_nonneg k hh.le δb
  have := semiclassicalSobolevNorm_nonneg k hh.le δζ
  have := semiclassicalSobolevNorm_nonneg k hh.le v
  have := semiclassicalSobolevNorm_nonneg k hh.le w
  have hA' := sqrt_rescaledTargetNormSq_le_of_le_mul hh hC₁ (by positivity) (by positivity) hA
    hδζ' hw'
  have hD₁' := sqrt_rescaledTargetNormSq_le_of_le_mul hh hC₂ (by positivity) (by positivity)
    hD₁ hδb' hw'
  have hD₂' := sqrt_rescaledTargetNormSq_le_of_le_mul hh hC₂ (by positivity) (by positivity)
    hD₂ hv' hδζ'
  have hs := Real.mul_self_sqrt (show (0 : ℝ) ≤ k + 1 by positivity)
  calc _ ≤ 2⁻¹ * (C₁ / h ^ 2 * (2 * (√(k + 1) * √(rescaledFieldNormSq k h δb δζ))) *
          (2 * (√(k + 1) * √(rescaledFieldNormSq k h v w)))) +
        (C₂ / h ^ 2 * (√(k + 1) * √(rescaledFieldNormSq k h δb δζ)) *
          (2 * (√(k + 1) * √(rescaledFieldNormSq k h v w))) +
          C₂ / h ^ 2 * (√(k + 1) * √(rescaledFieldNormSq k h v w)) *
            (2 * (√(k + 1) * √(rescaledFieldNormSq k h δb δζ)))) :=
        add_le_add (mul_le_mul_of_nonneg_left hA' (by norm_num)) (add_le_add hD₁' hD₂')
    _ = (2 * C₁ + 4 * C₂) * (k + 1) / h ^ 2 * √(rescaledFieldNormSq k h δb δζ) *
          √(rescaledFieldNormSq k h v w) := by
        linear_combination ((2 * C₁ + 4 * C₂) / h ^ 2 * √(rescaledFieldNormSq k h δb δζ) *
          √(rescaledFieldNormSq k h v w)) * hs

/-- **The derivative of the physical section near the origin.** Let `k ≥ 3`. There is a constant
`C ≥ 0` such that for every scale `h > 0`, every approximate solution `(b, χ)`, and every increment
`(b₀, ζ₀)` and direction `(v, w)` of class `Cᵏ` with square-integrable derivatives through order
`k`, the derivative of the physical section at `(b₀, ζ₀)` differs from its linear part `S'(0)`,
the rows `(d₀*(h² v, w), F'_χ(h² v, w), h D'_{(b, χ)}(v, w))` of the normal model, by

`‖S'_{(b₀, ζ₀)}(v, w) - S'(0)(v, w)‖_(F_(r,k)) ≤ (C / h²) ‖(b₀, ζ₀)‖_(E_(r,k)) ‖(v, w)‖_(E_(r,k))`.

On directions of class `Cᵏ` with square-integrable derivatives through order `k`, the
perturbation `S'_{(b₀, ζ₀)} - S'(0)` is thus bounded by
`(C / h²) ‖(b₀, ζ₀)‖_(E_(r,k)) ‖(v, w)‖_(E_(r,k))`. This is
`exists_sqrt_rescaledTargetNormSq_flatPhysicalSectionDeriv_add_sub_le` at the increment `(0, 0)`
(`TauCeti.SeibergWitten.flatPhysicalSectionDeriv_zero_zero`). -/
theorem exists_sqrt_rescaledTargetNormSq_flatPhysicalSectionDeriv_sub_le {k : ℕ} (hk : 2 < k) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ (b b₀ v : V → V [⋀^Fin 1]→L[ℝ] ℝ)
      (χ ζ₀ w : V → positiveHalfSpinors o ρ),
      ContDiff ℝ k b₀ → ContDiff ℝ k ζ₀ → ContDiff ℝ k v → ContDiff ℝ k w →
      (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i b₀) 2) → (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i ζ₀) 2) →
      (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i v) 2) → (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i w) 2) →
      √(rescaledTargetNormSq (k + 1) h fun y ↦
          flatPhysicalSectionDeriv o ρ e hkl h b χ b₀ ζ₀ v w y -
            (flatDeformationGauge e (h ^ 2 • v) χ w y,
              flatDeformationCurvature o ρ hkl (h ^ 2 • v) χ w y,
              (h : ℂ) • flatDeformationDirac e b v χ w y)) ≤
        C / h ^ 2 * √(rescaledFieldNormSq k h b₀ ζ₀) * √(rescaledFieldNormSq k h v w) := by
  obtain ⟨C, hC, hD⟩ :=
    exists_sqrt_rescaledTargetNormSq_flatPhysicalSectionDeriv_add_sub_le (o := o) (ρ := ρ) hkl e hk
  refine ⟨C, hC, fun h hh b b₀ v χ ζ₀ w hb₀ hζ₀ hv hw hb₀m hζ₀m hvm hwm ↦ ?_⟩
  simpa only [zero_add, flatPhysicalSectionDeriv_zero_zero] using
    hD h hh b 0 b₀ v χ 0 ζ₀ w hb₀ hζ₀ hv hw hb₀m hζ₀m hvm hwm

end Derivative

/-! ### Tame estimates -/

section Tame

open scoped ENNReal

variable (hkl : 2 + 2 = finrank ℝ V) (e : OrthonormalBasis (Fin 4) ℝ V)
  [MeasurableSpace V] [BorelSpace V] {h : ℝ}

section Norms

variable {B S T : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup S]
  [NormedSpace ℝ S] [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- A continuous bilinear map applied pointwise to a compactly supported first factor is
compactly supported. -/
private theorem hasCompactSupport_apply_apply_of_left {X : Type*} [TopologicalSpace X]
    (L : B →L[ℝ] S →L[ℝ] T) {f : X → B} (hf : HasCompactSupport f) (g : X → S) :
    HasCompactSupport fun x ↦ L (f x) (g x) :=
  hf.mono fun x hx hfx ↦ hx (by simp [hfx])

/-- `h² (h ‖b‖_{k,h} + ‖ζ‖_{k,h}) ≤ 3 √(k + 1) ‖(b, ζ)‖_(E_(r,k))` on the four-space. -/
private theorem sq_mul_add_semiclassicalSobolevNorm_le (k : ℕ) (hh : 0 < h) (b : V → B)
    (ζ : V → S) :
    h ^ 2 * (h * semiclassicalSobolevNorm k h b + semiclassicalSobolevNorm k h ζ) ≤
      3 * √(k + 1) * √(rescaledFieldNormSq k h b ζ) := by
  obtain ⟨hb, hζ⟩ := sq_mul_semiclassicalSobolevNorm_le_sqrt_rescaledFieldNormSq k hh b ζ
  linarith

/-- **From a tame semiclassical bound on a remainder to the rescaled norms.** Write
`N(b, ζ) = h ‖b‖_{k,h} + ‖ζ‖_{k,h}`. If
`‖y‖_{k,h} ≤ C₀ (M N(b₁ - b₂, ζ₁ - ζ₂) + δM (N(b₁, ζ₁) + N(b₂, ζ₂)))` with `M` and `δM`
nonnegative, then `‖y‖_(F_(r,k)) ≤ 3 √(k + 1) C₀ (M ‖x₁ - x₂‖_(E_(r,k)) +
δM (‖x₁‖_(E_(r,k)) + ‖x₂‖_(E_(r,k))))` for `xᵢ = (bᵢ, ζᵢ)`: the target norm supplies the factor
`h²` that each norm of order `k` needs, so no power of `h` is left over. -/
private theorem sqrt_rescaledTargetNormSq_le_of_le_tame {k : ℕ} {C₀ M δM : ℝ} (hC₀ : 0 ≤ C₀)
    (hM : 0 ≤ M) (hδM : 0 ≤ δM) (hh : 0 < h) {y : V → T} {b₁ b₂ : V → B} {ζ₁ ζ₂ : V → S}
    (hy : semiclassicalSobolevNorm k h y ≤
      C₀ * (M * (h * semiclassicalSobolevNorm k h (b₁ - b₂) +
          semiclassicalSobolevNorm k h (ζ₁ - ζ₂)) +
        δM * (h * semiclassicalSobolevNorm k h b₁ + semiclassicalSobolevNorm k h ζ₁ +
          (h * semiclassicalSobolevNorm k h b₂ + semiclassicalSobolevNorm k h ζ₂)))) :
    √(rescaledTargetNormSq (k + 1) h y) ≤
      3 * √(k + 1) * C₀ * (M * √(rescaledFieldNormSq k h (b₁ - b₂) (ζ₁ - ζ₂)) +
        δM * (√(rescaledFieldNormSq k h b₁ ζ₁) + √(rescaledFieldNormSq k h b₂ ζ₂))) := by
  have hδ := sq_mul_add_semiclassicalSobolevNorm_le k hh (b₁ - b₂) (ζ₁ - ζ₂)
  have h₁ := sq_mul_add_semiclassicalSobolevNorm_le k hh b₁ ζ₁
  have h₂ := sq_mul_add_semiclassicalSobolevNorm_le k hh b₂ ζ₂
  set Nδ := h * semiclassicalSobolevNorm k h (b₁ - b₂) + semiclassicalSobolevNorm k h (ζ₁ - ζ₂)
  set N₁ := h * semiclassicalSobolevNorm k h b₁ + semiclassicalSobolevNorm k h ζ₁
  set N₂ := h * semiclassicalSobolevNorm k h b₂ + semiclassicalSobolevNorm k h ζ₂
  calc √(rescaledTargetNormSq (k + 1) h y) ≤ h ^ 2 * semiclassicalSobolevNorm k h y :=
        sqrt_rescaledTargetNormSq_succ_le_sq_mul k hh y
    _ ≤ h ^ 2 * (C₀ * (M * Nδ + δM * (N₁ + N₂))) := by gcongr
    _ = C₀ * (M * (h ^ 2 * Nδ) + δM * (h ^ 2 * N₁ + h ^ 2 * N₂)) := by ring
    _ ≤ C₀ * (M * (3 * √(k + 1) * √(rescaledFieldNormSq k h (b₁ - b₂) (ζ₁ - ζ₂))) +
          δM * (3 * √(k + 1) * √(rescaledFieldNormSq k h b₁ ζ₁) +
            3 * √(k + 1) * √(rescaledFieldNormSq k h b₂ ζ₂))) := by gcongr
    _ = _ := by ring

/-- **From a tame semiclassical bound on a change of the derivative to the rescaled norms.** If
`‖y‖_{k,h} ≤ C₀ (a b + c d)` with `b, d ≥ 0`, where `a` and `d` are at most the sup sizes
`h ‖δb‖_∞ + ‖δζ‖_∞` and `h ‖v‖_∞ + ‖w‖_∞`, and `b` and `c` are at most `h ‖v‖_{k,h} + ‖w‖_{k,h}`
and `h ‖δb‖_{k,h} + ‖δζ‖_{k,h}`, then
`‖y‖_(F_(r,k)) ≤ 3 √(k + 1) C₀ ((h ‖δb‖_∞ + ‖δζ‖_∞) ‖(v, w)‖_(E_(r,k)) +
‖(δb, δζ)‖_(E_(r,k)) (h ‖v‖_∞ + ‖w‖_∞))`. -/
private theorem sqrt_rescaledTargetNormSq_le_of_le_tame_mul {k : ℕ} {C₀ a b c d : ℝ}
    (hC₀ : 0 ≤ C₀) (hh : 0 < h) {y : V → T} {δb v : V → B} {δζ w : V → S}
    (hy : semiclassicalSobolevNorm k h y ≤ C₀ * (a * b + c * d)) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (ha : a ≤ h * lpNorm δb ∞ volume + lpNorm δζ ∞ volume)
    (hbN : b ≤ h * semiclassicalSobolevNorm k h v + semiclassicalSobolevNorm k h w)
    (hcN : c ≤ h * semiclassicalSobolevNorm k h δb + semiclassicalSobolevNorm k h δζ)
    (hdn : d ≤ h * lpNorm v ∞ volume + lpNorm w ∞ volume) :
    √(rescaledTargetNormSq (k + 1) h y) ≤
      3 * √(k + 1) * C₀ * ((h * lpNorm δb ∞ volume + lpNorm δζ ∞ volume) *
          √(rescaledFieldNormSq k h v w) +
        √(rescaledFieldNormSq k h δb δζ) * (h * lpNorm v ∞ volume + lpNorm w ∞ volume)) := by
  have hv := sq_mul_add_semiclassicalSobolevNorm_le k hh v w
  have hδ := sq_mul_add_semiclassicalSobolevNorm_le k hh δb δζ
  have hm : 0 ≤ h * lpNorm δb ∞ volume + lpNorm δζ ∞ volume :=
    add_nonneg (mul_nonneg hh.le lpNorm_nonneg) lpNorm_nonneg
  have hn : 0 ≤ h * lpNorm v ∞ volume + lpNorm w ∞ volume :=
    add_nonneg (mul_nonneg hh.le lpNorm_nonneg) lpNorm_nonneg
  set Nv := h * semiclassicalSobolevNorm k h v + semiclassicalSobolevNorm k h w
  set Nδ := h * semiclassicalSobolevNorm k h δb + semiclassicalSobolevNorm k h δζ
  have hNδ : 0 ≤ Nδ := add_nonneg (mul_nonneg hh.le (semiclassicalSobolevNorm_nonneg k hh.le _))
    (semiclassicalSobolevNorm_nonneg k hh.le _)
  calc √(rescaledTargetNormSq (k + 1) h y) ≤ h ^ 2 * semiclassicalSobolevNorm k h y :=
        sqrt_rescaledTargetNormSq_succ_le_sq_mul k hh y
    _ ≤ h ^ 2 * (C₀ * ((h * lpNorm δb ∞ volume + lpNorm δζ ∞ volume) * Nv +
          Nδ * (h * lpNorm v ∞ volume + lpNorm w ∞ volume))) := by
        gcongr
        exact hy.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul ha hbN hb hm)
          (mul_le_mul hcN hdn hd hNδ)) hC₀)
    _ = C₀ * ((h * lpNorm δb ∞ volume + lpNorm δζ ∞ volume) * (h ^ 2 * Nv) +
          h ^ 2 * Nδ * (h * lpNorm v ∞ volume + lpNorm w ∞ volume)) := by ring
    _ ≤ C₀ * ((h * lpNorm δb ∞ volume + lpNorm δζ ∞ volume) *
            (3 * √(k + 1) * √(rescaledFieldNormSq k h v w)) +
          3 * √(k + 1) * √(rescaledFieldNormSq k h δb δζ) *
            (h * lpNorm v ∞ volume + lpNorm w ∞ volume)) := by gcongr
    _ = _ := by ring

end Norms

/-- **The tame estimate for a Clifford term at scale `h`.** If `C₀` is a constant of the tame
product estimate for Clifford multiplication, then
`‖i c(h β) φ‖_{k,h} ≤ C₀ (h ‖β‖_∞ ‖φ‖_{k,h} + h ‖β‖_{k,h} ‖φ‖_∞)` for compactly supported `β` and
`φ` of class `Cᵏ`. -/
private theorem semiclassicalSobolevNorm_cliffordMulL_smul_le {k : ℕ} {C₀ : ℝ}
    (hT : ∀ h : ℝ, 0 ≤ h → ∀ (f : V → V [⋀^Fin 1]→L[ℝ] ℝ) (g : V → positiveHalfSpinors o ρ),
      ContDiff ℝ k f → HasCompactSupport f → ContDiff ℝ k g → HasCompactSupport g →
        semiclassicalSobolevNorm k h (fun x ↦ cliffordMulL o ρ (f x) (g x)) ≤
          C₀ * (lpNorm f ∞ volume * semiclassicalSobolevNorm k h g +
            semiclassicalSobolevNorm k h f * lpNorm g ∞ volume))
    (hh : 0 < h) {β : V → V [⋀^Fin 1]→L[ℝ] ℝ} {φ : V → positiveHalfSpinors o ρ}
    (hβ : ContDiff ℝ k β) (hβc : HasCompactSupport β) (hφ : ContDiff ℝ k φ)
    (hφc : HasCompactSupport φ) :
    semiclassicalSobolevNorm k h (fun x ↦ cliffordMulL o ρ ((h • β) x) (φ x)) ≤
      C₀ * (h * lpNorm β ∞ volume * semiclassicalSobolevNorm k h φ +
        h * semiclassicalSobolevNorm k h β * lpNorm φ ∞ volume) := by
  have h₁ := hT h hh.le (h • β) φ (hβ.const_smul h)
    (hβc.smul_left (f := fun _ ↦ h)) hφ hφc
  rwa [semiclassicalSobolevNorm_const_smul, abs_of_pos hh, lpNorm_const_smul, coe_nnNorm,
    Real.norm_of_nonneg hh.le] at h₁

/-- **The tame estimate for the curvature remainder in the rescaled norms.** For every order `k`
there is a constant `C ≥ 0` such that for every scale `h > 0`, all connection increments `b₁`,
`b₂` and all compactly supported positive spinor increments `ζ₁`, `ζ₂` of class `Cᵏ`, the halved
quadratic two-forms `q(ζᵢ) / 2`, the nonlinear remainders of the flat curvature row, satisfy

`‖q(ζ₁) / 2 - q(ζ₂) / 2‖_(F_(r,k)) ≤ C ((‖ζ₁‖_∞ + ‖ζ₂‖_∞) ‖(b₁ - b₂, ζ₁ - ζ₂)‖_(E_(r,k)) +
  ‖ζ₁ - ζ₂‖_∞ (‖(b₁, ζ₁)‖_(E_(r,k)) + ‖(b₂, ζ₂)‖_(E_(r,k))))`.

Unlike `TauCeti.SeibergWitten.exists_sqrt_rescaledTargetNormSq_quadraticTwoForm_sub_le`, this holds
at every order, and the rescaled norms enter linearly, each against a sup norm, with no factor
`h⁻²`. -/
theorem exists_sqrt_rescaledTargetNormSq_quadraticTwoForm_sub_le_tame (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h →
      ∀ (b₁ b₂ : V → V [⋀^Fin 1]→L[ℝ] ℝ) (ζ₁ ζ₂ : V → positiveHalfSpinors o ρ),
      ContDiff ℝ k ζ₁ → HasCompactSupport ζ₁ → ContDiff ℝ k ζ₂ → HasCompactSupport ζ₂ →
      √(rescaledTargetNormSq (k + 1) h fun x ↦
          (2⁻¹ : ℝ) • (quadraticTwoForm o ρ hkl (ζ₁ x) : ⋀[ℝ]^2 V) -
            (2⁻¹ : ℝ) • (quadraticTwoForm o ρ hkl (ζ₂ x) : ⋀[ℝ]^2 V)) ≤
        C * ((lpNorm ζ₁ ∞ volume + lpNorm ζ₂ ∞ volume) *
            √(rescaledFieldNormSq k h (b₁ - b₂) (ζ₁ - ζ₂)) +
          lpNorm (ζ₁ - ζ₂) ∞ volume *
            (√(rescaledFieldNormSq k h b₁ ζ₁) + √(rescaledFieldNormSq k h b₂ ζ₂))) := by
  set L := quadraticTwoFormPolarL o ρ hkl
  obtain ⟨C₀, hC₀, hT⟩ := exists_semiclassicalSobolevNorm_apply_apply_le_tame (E := V) k L
  refine ⟨3 * √(k + 1) * (4⁻¹ * C₀), by positivity,
    fun h hh b₁ b₂ ζ₁ ζ₂ hζ₁ hζ₁c hζ₂ hζ₂c ↦
      sqrt_rescaledTargetNormSq_le_of_le_tame (by positivity)
        (add_nonneg lpNorm_nonneg lpNorm_nonneg) lpNorm_nonneg hh ?_⟩
  have hσi := lpNorm_add_le (hζ₁.continuous.memLp_of_hasCompactSupport hζ₁c (μ := volume)) le_top
    (g := ζ₂)
  have hσ := semiclassicalSobolevNorm_add_le hζ₁ hζ₂
    (fun i hi ↦ hζ₁.memLp_iteratedFDeriv_of_hasCompactSupport (by exact_mod_cast hi) hζ₁c) hh.le
  have hN := hT h hh.le (ζ₁ - ζ₂) (ζ₁ + ζ₂) (hζ₁.sub hζ₂) (hζ₁c.sub hζ₂c) (hζ₁.add hζ₂)
    (hζ₁c.add hζ₂c)
  rw [two_inv_smul_quadraticTwoForm_sub_eq hkl, semiclassicalSobolevNorm_const_smul,
    abs_of_pos (by norm_num)]
  -- The connection parts `h ‖bᵢ‖_{k,h}` only enlarge the right side.
  have := mul_nonneg hh.le (semiclassicalSobolevNorm_nonneg k hh.le b₁)
  have := mul_nonneg hh.le (semiclassicalSobolevNorm_nonneg k hh.le b₂)
  have := mul_nonneg hh.le (semiclassicalSobolevNorm_nonneg k hh.le (b₁ - b₂))
  have := semiclassicalSobolevNorm_nonneg k hh.le (ζ₁ - ζ₂)
  have := semiclassicalSobolevNorm_nonneg k hh.le (ζ₁ + ζ₂)
  have := lpNorm_nonneg (f := ζ₁ - ζ₂) (p := ∞) (μ := volume)
  have := lpNorm_nonneg (f := ζ₁ + ζ₂) (p := ∞) (μ := volume)
  calc 4⁻¹ * semiclassicalSobolevNorm k h (fun x ↦ L ((ζ₁ - ζ₂) x) ((ζ₁ + ζ₂) x))
      ≤ 4⁻¹ * (C₀ * (lpNorm (ζ₁ - ζ₂) ∞ volume * semiclassicalSobolevNorm k h (ζ₁ + ζ₂) +
          semiclassicalSobolevNorm k h (ζ₁ - ζ₂) * lpNorm (ζ₁ + ζ₂) ∞ volume)) := by gcongr
    _ ≤ 4⁻¹ * (C₀ * (lpNorm (ζ₁ - ζ₂) ∞ volume *
          (h * semiclassicalSobolevNorm k h b₁ + semiclassicalSobolevNorm k h ζ₁ +
            (h * semiclassicalSobolevNorm k h b₂ + semiclassicalSobolevNorm k h ζ₂)) +
          (h * semiclassicalSobolevNorm k h (b₁ - b₂) + semiclassicalSobolevNorm k h (ζ₁ - ζ₂)) *
            (lpNorm ζ₁ ∞ volume + lpNorm ζ₂ ∞ volume))) := by
        gcongr
        · linarith
        · linarith
    _ = _ := by ring

/-- **The tame estimate for the Dirac remainder in the rescaled norms.** For every order `k`
there is a constant `C ≥ 0` such that for every scale `h > 0` and all compactly supported
connection increments `b₁`, `b₂` and positive spinor increments `ζ₁`, `ζ₂` of class `Cᵏ`, the
Clifford multiplications `i c(h bᵢ) ζᵢ`, the nonlinear remainders of the flat Dirac row read at
scale `h`, satisfy

`‖i c(h b₁) ζ₁ - i c(h b₂) ζ₂‖_(F_(r,k)) ≤ C ((|x₁|_∞ + |x₂|_∞) ‖x₁ - x₂‖_(E_(r,k)) +
  |x₁ - x₂|_∞ (‖x₁‖_(E_(r,k)) + ‖x₂‖_(E_(r,k))))`

for `xᵢ = (bᵢ, ζᵢ)`, where `|(b, ζ)|_∞ = h ‖b‖_∞ + ‖ζ‖_∞` is the sup norm of the increment read in
the unit-scale coordinate `w = y / h`. Unlike
`TauCeti.SeibergWitten.exists_sqrt_rescaledTargetNormSq_flatDirac_const_sub_flatDirac_const_le`,
this holds at every order, with no factor `h⁻²`. -/
theorem exists_sqrt_rescaledTargetNormSq_flatDirac_const_sub_flatDirac_const_le_tame (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h →
      ∀ (b₁ b₂ : V → V [⋀^Fin 1]→L[ℝ] ℝ) (ζ₁ ζ₂ : V → positiveHalfSpinors o ρ),
      ContDiff ℝ k b₁ → HasCompactSupport b₁ → ContDiff ℝ k b₂ → HasCompactSupport b₂ →
      ContDiff ℝ k ζ₁ → HasCompactSupport ζ₁ → ContDiff ℝ k ζ₂ → HasCompactSupport ζ₂ →
      √(rescaledTargetNormSq (k + 1) h fun x ↦
          flatDirac ρ (h • b₁) (fun _ ↦ (ζ₁ x : W)) x -
            flatDirac ρ (h • b₂) (fun _ ↦ (ζ₂ x : W)) x) ≤
        C * ((h * lpNorm b₁ ∞ volume + lpNorm ζ₁ ∞ volume +
              (h * lpNorm b₂ ∞ volume + lpNorm ζ₂ ∞ volume)) *
            √(rescaledFieldNormSq k h (b₁ - b₂) (ζ₁ - ζ₂)) +
          (h * lpNorm (b₁ - b₂) ∞ volume + lpNorm (ζ₁ - ζ₂) ∞ volume) *
            (√(rescaledFieldNormSq k h b₁ ζ₁) + √(rescaledFieldNormSq k h b₂ ζ₂))) := by
  obtain ⟨C₀, hC₀, hT⟩ :=
    exists_semiclassicalSobolevNorm_apply_apply_le_tame (E := V) k (cliffordMulL o ρ)
  refine ⟨3 * √(k + 1) * (2 * C₀), by positivity,
    fun h hh b₁ b₂ ζ₁ ζ₂ hb₁ hb₁c hb₂ hb₂c hζ₁ hζ₁c hζ₂ hζ₂c ↦
      sqrt_rescaledTargetNormSq_le_of_le_tame (by positivity)
        (add_nonneg (add_nonneg (mul_nonneg hh.le lpNorm_nonneg) lpNorm_nonneg)
          (add_nonneg (mul_nonneg hh.le lpNorm_nonneg) lpNorm_nonneg))
        (add_nonneg (mul_nonneg hh.le lpNorm_nonneg) lpNorm_nonneg) hh ?_⟩
  -- `i c(h b₁) ζ₁ - i c(h b₂) ζ₂ = i c(h (b₁ - b₂)) ζ₁ + i c(h b₂) (ζ₁ - ζ₂)`, and the tame
  -- estimate bounds each term.
  have hc₁ := contDiff_cliffordMulL ((hb₁.sub hb₂).const_smul h) hζ₁
  have hc₁c : HasCompactSupport fun x ↦ cliffordMulL o ρ ((h • (b₁ - b₂)) x) (ζ₁ x) :=
    hasCompactSupport_apply_apply_of_left _ ((hb₁c.sub hb₂c).smul_left (f := fun _ ↦ h)) ζ₁
  rw [flatDirac_const_sub_flatDirac_const_eq]
  refine (semiclassicalSobolevNorm_add_le hc₁ (contDiff_cliffordMulL (hb₂.const_smul h)
    (hζ₁.sub hζ₂)) (fun i hi ↦ hc₁.memLp_iteratedFDeriv_of_hasCompactSupport
      (by exact_mod_cast hi) hc₁c) hh.le).trans ((add_le_add
        (semiclassicalSobolevNorm_cliffordMulL_smul_le hT hh (β := b₁ - b₂) (hb₁.sub hb₂)
          (hb₁c.sub hb₂c) hζ₁ hζ₁c)
        (semiclassicalSobolevNorm_cliffordMulL_smul_le hT hh (φ := ζ₁ - ζ₂) hb₂ hb₂c
          (hζ₁.sub hζ₂) (hζ₁c.sub hζ₂c))).trans ?_)
  -- Each of the four products is a sup size times a norm `N(b, ζ) = h ‖b‖_{k,h} + ‖ζ‖_{k,h}`.
  have := mul_nonneg hh.le (semiclassicalSobolevNorm_nonneg k hh.le b₁)
  have := mul_nonneg hh.le (semiclassicalSobolevNorm_nonneg k hh.le b₂)
  have := mul_nonneg hh.le (semiclassicalSobolevNorm_nonneg k hh.le (b₁ - b₂))
  have := semiclassicalSobolevNorm_nonneg k hh.le ζ₁
  have := semiclassicalSobolevNorm_nonneg k hh.le ζ₂
  have := semiclassicalSobolevNorm_nonneg k hh.le (ζ₁ - ζ₂)
  have := mul_nonneg hh.le (lpNorm_nonneg (f := b₁) (p := ∞) (μ := volume))
  have := mul_nonneg hh.le (lpNorm_nonneg (f := b₂) (p := ∞) (μ := volume))
  have := mul_nonneg hh.le (lpNorm_nonneg (f := b₁ - b₂) (p := ∞) (μ := volume))
  have := lpNorm_nonneg (f := ζ₁) (p := ∞) (μ := volume)
  have := lpNorm_nonneg (f := ζ₂) (p := ∞) (μ := volume)
  have := lpNorm_nonneg (f := ζ₁ - ζ₂) (p := ∞) (μ := volume)
  calc _ ≤ C₀ * ((h * lpNorm (b₁ - b₂) ∞ volume + lpNorm (ζ₁ - ζ₂) ∞ volume) *
          (h * semiclassicalSobolevNorm k h b₁ + semiclassicalSobolevNorm k h ζ₁ +
            (h * semiclassicalSobolevNorm k h b₂ + semiclassicalSobolevNorm k h ζ₂)) +
        (h * semiclassicalSobolevNorm k h (b₁ - b₂) + semiclassicalSobolevNorm k h (ζ₁ - ζ₂)) *
          (h * lpNorm b₁ ∞ volume + lpNorm ζ₁ ∞ volume +
            (h * lpNorm b₂ ∞ volume + lpNorm ζ₂ ∞ volume))) +
      C₀ * ((h * lpNorm b₁ ∞ volume + lpNorm ζ₁ ∞ volume +
            (h * lpNorm b₂ ∞ volume + lpNorm ζ₂ ∞ volume)) *
          (h * semiclassicalSobolevNorm k h (b₁ - b₂) + semiclassicalSobolevNorm k h (ζ₁ - ζ₂)) +
        (h * semiclassicalSobolevNorm k h b₁ + semiclassicalSobolevNorm k h ζ₁ +
            (h * semiclassicalSobolevNorm k h b₂ + semiclassicalSobolevNorm k h ζ₂)) *
          (h * lpNorm (b₁ - b₂) ∞ volume + lpNorm (ζ₁ - ζ₂) ∞ volume)) := by
        gcongr <;> linarith
    _ = _ := by ring

/-- **The tame estimate for Taubes's physical section in the rescaled norms.** Let `k ≥ 1`. There
is a constant `C ≥ 0` such that for every scale `h > 0`, Kähler form `ω`, forcing `η`,
differentiable approximate solution `(b, χ)` and all compactly supported increments
`x₁ = (b₁, ζ₁)` and `x₂ = (b₂, ζ₂)` of class `Cᵏ`, the nonlinear part `N(x) = S(x) - S(0) - S'(0) x`
of the physical section `S = flatPhysicalSection h ω η b χ` satisfies

`‖N(x₁) - N(x₂)‖_(F_(r,k)) ≤ C ((|x₁|_∞ + |x₂|_∞) ‖x₁ - x₂‖_(E_(r,k)) +
  |x₁ - x₂|_∞ (‖x₁‖_(E_(r,k)) + ‖x₂‖_(E_(r,k))))`,

where `|(b', ζ')|_∞ = h ‖b'‖_∞ + ‖ζ'‖_∞` is the sup norm of an increment read in the unit-scale
coordinate. Neither `C` nor the estimate depends on `(b, χ)`, `ω` or `η`, and no power of `h`
appears: this is the tame form of `TauCeti.SeibergWitten.`
`exists_sqrt_rescaledTargetNormSq_flatPhysicalSection_sub_flatDeformation_sub_le`,
in which the quadratic constant `C / h²` is replaced by sup norms. The order `k ≥ 1` makes the
increments differentiable, as the section needs. -/
theorem exists_sqrt_rescaledTargetNormSq_flatPhysicalSection_sub_flatDeformation_sub_le_tame
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ (ω η : ⋀[ℝ]^2 V) (b b₁ b₂ : V → V [⋀^Fin 1]→L[ℝ] ℝ)
      (χ ζ₁ ζ₂ : V → positiveHalfSpinors o ρ), Differentiable ℝ b →
      Differentiable ℝ (fun y ↦ (χ y : W)) →
      ContDiff ℝ k b₁ → HasCompactSupport b₁ → ContDiff ℝ k b₂ → HasCompactSupport b₂ →
      ContDiff ℝ k ζ₁ → HasCompactSupport ζ₁ → ContDiff ℝ k ζ₂ → HasCompactSupport ζ₂ →
      √(rescaledTargetNormSq (k + 1) h fun y ↦
          (flatPhysicalSection o ρ e hkl h ω η b χ b₁ ζ₁ y -
              (flatDeformationGauge e (h ^ 2 • b₁) χ ζ₁ y,
                flatDeformationCurvature o ρ hkl (h ^ 2 • b₁) χ ζ₁ y,
                (h : ℂ) • flatDeformationDirac e b b₁ χ ζ₁ y)) -
            (flatPhysicalSection o ρ e hkl h ω η b χ b₂ ζ₂ y -
              (flatDeformationGauge e (h ^ 2 • b₂) χ ζ₂ y,
                flatDeformationCurvature o ρ hkl (h ^ 2 • b₂) χ ζ₂ y,
                (h : ℂ) • flatDeformationDirac e b b₂ χ ζ₂ y))) ≤
        C * ((h * lpNorm b₁ ∞ volume + lpNorm ζ₁ ∞ volume +
              (h * lpNorm b₂ ∞ volume + lpNorm ζ₂ ∞ volume)) *
            √(rescaledFieldNormSq k h (b₁ - b₂) (ζ₁ - ζ₂)) +
          (h * lpNorm (b₁ - b₂) ∞ volume + lpNorm (ζ₁ - ζ₂) ∞ volume) *
            (√(rescaledFieldNormSq k h b₁ ζ₁) + √(rescaledFieldNormSq k h b₂ ζ₂))) := by
  obtain ⟨C₁, hC₁, hq⟩ :=
    exists_sqrt_rescaledTargetNormSq_quadraticTwoForm_sub_le_tame (o := o) (ρ := ρ) hkl k
  obtain ⟨C₂, hC₂, hD⟩ :=
    exists_sqrt_rescaledTargetNormSq_flatDirac_const_sub_flatDirac_const_le_tame (V := V)
      (o := o) (ρ := ρ) k
  refine ⟨C₁ + C₂, by positivity, fun h hh ω η b b₁ b₂ χ ζ₁ ζ₂ hb hχ hb₁ hb₁c hb₂ hb₂c hζ₁ hζ₁c
    hζ₂ hζ₂c ↦ ?_⟩
  have hk0 : (k : WithTop ℕ∞) ≠ 0 := by norm_cast; omega
  have hcoe := ((positiveHalfSpinors o ρ).subtypeL.restrictScalars ℝ).differentiable
  rw [flatPhysicalSection_sub_sub_eq hkl e hh.ne' ω η hb (hb₁.differentiable hk0)
    (hb₂.differentiable hk0) hχ (hcoe.comp (hζ₁.differentiable hk0))
    (hcoe.comp (hζ₂.differentiable hk0))]
  -- The curvature row is compactly supported, so its derivatives are square integrable.
  have hAm : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i fun x ↦
      (2⁻¹ : ℝ) • (quadraticTwoForm o ρ hkl (ζ₁ x) : ⋀[ℝ]^2 V) -
        (2⁻¹ : ℝ) • (quadraticTwoForm o ρ hkl (ζ₂ x) : ⋀[ℝ]^2 V)) 2 := by
    have hq' : HasCompactSupport
        fun x ↦ quadraticTwoFormPolarL o ρ hkl ((ζ₁ - ζ₂) x) ((ζ₁ + ζ₂) x) :=
      hasCompactSupport_apply_apply_of_left _ (hζ₁c.sub hζ₂c) (ζ₁ + ζ₂)
    have hq'' : ContDiff ℝ k ((4⁻¹ : ℝ) •
        fun x ↦ quadraticTwoFormPolarL o ρ hkl ((ζ₁ - ζ₂) x) ((ζ₁ + ζ₂) x)) :=
      (contDiff_quadraticTwoFormPolarL hkl (hζ₁.sub hζ₂) (hζ₁.add hζ₂)).const_smul (4⁻¹ : ℝ)
    rw [two_inv_smul_quadraticTwoForm_sub_eq hkl]
    exact fun i hi ↦ hq''.memLp_iteratedFDeriv_of_hasCompactSupport (by exact_mod_cast hi)
      (hq'.smul_left (f := fun _ ↦ (4⁻¹ : ℝ)))
  -- The triangle inequality over the curvature and Dirac rows adds their estimates; in the
  -- curvature estimate the sup norms of the spinors are at most the sup sizes of the increments.
  refine (sqrt_rescaledTargetNormSq_curvature_dirac_le hh
    (contDiff_two_inv_smul_quadraticTwoForm_sub hkl hζ₁ hζ₂)
    (contDiff_flatDirac_const_sub_flatDirac_const h hb₁ hb₂ hζ₁ hζ₂) hAm).trans
    ((add_le_add (hq h hh b₁ b₂ ζ₁ ζ₂ hζ₁ hζ₁c hζ₂ hζ₂c)
      (hD h hh b₁ b₂ ζ₁ ζ₂ hb₁ hb₁c hb₂ hb₂c hζ₁ hζ₁c hζ₂ hζ₂c)).trans ?_)
  have := mul_nonneg hh.le (lpNorm_nonneg (f := b₁) (p := ∞) (μ := volume))
  have := mul_nonneg hh.le (lpNorm_nonneg (f := b₂) (p := ∞) (μ := volume))
  have := mul_nonneg hh.le (lpNorm_nonneg (f := b₁ - b₂) (p := ∞) (μ := volume))
  calc _ ≤ C₁ * ((h * lpNorm b₁ ∞ volume + lpNorm ζ₁ ∞ volume +
              (h * lpNorm b₂ ∞ volume + lpNorm ζ₂ ∞ volume)) *
            √(rescaledFieldNormSq k h (b₁ - b₂) (ζ₁ - ζ₂)) +
          (h * lpNorm (b₁ - b₂) ∞ volume + lpNorm (ζ₁ - ζ₂) ∞ volume) *
            (√(rescaledFieldNormSq k h b₁ ζ₁) + √(rescaledFieldNormSq k h b₂ ζ₂))) +
        C₂ * ((h * lpNorm b₁ ∞ volume + lpNorm ζ₁ ∞ volume +
              (h * lpNorm b₂ ∞ volume + lpNorm ζ₂ ∞ volume)) *
            √(rescaledFieldNormSq k h (b₁ - b₂) (ζ₁ - ζ₂)) +
          (h * lpNorm (b₁ - b₂) ∞ volume + lpNorm (ζ₁ - ζ₂) ∞ volume) *
            (√(rescaledFieldNormSq k h b₁ ζ₁) + √(rescaledFieldNormSq k h b₂ ζ₂))) := by
        gcongr <;> linarith
    _ = _ := by ring

/-- **The tame Lipschitz estimate for the derivative of the physical section.** For every order
`k` there is a constant `C ≥ 0` such that for every scale `h > 0`, every approximate solution
`(b, χ)`, every increment `(b₀, ζ₀)`, and all compactly supported increments `(δb, δζ)` and
directions `(v, w)` of class `Cᵏ`, the derivatives `S'` of the physical section
`S = flatPhysicalSection h ω η b χ` at `(b₀ + δb, ζ₀ + δζ)` and at `(b₀, ζ₀)`
(`TauCeti.SeibergWitten.flatPhysicalSectionDeriv`) satisfy

`‖S'_{(b₀ + δb, ζ₀ + δζ)}(v, w) - S'_{(b₀, ζ₀)}(v, w)‖_(F_(r,k)) ≤
  C (|(δb, δζ)|_∞ ‖(v, w)‖_(E_(r,k)) + ‖(δb, δζ)‖_(E_(r,k)) |(v, w)|_∞)`,

with `|(b', ζ')|_∞ = h ‖b'‖_∞ + ‖ζ'‖_∞`. The difference consists of the quadratic terms
`q'(δζ, w) / 2` and `i c(h δb) w + i c(h v) δζ`
(`TauCeti.SeibergWitten.flatPhysicalSectionDeriv_add_sub`), each bounded by the tame product
estimate. This is the tame form of
`TauCeti.SeibergWitten.exists_sqrt_rescaledTargetNormSq_flatPhysicalSectionDeriv_add_sub_le`,
with no factor `h⁻²`. -/
theorem exists_sqrt_rescaledTargetNormSq_flatPhysicalSectionDeriv_add_sub_le_tame (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ (b b₀ δb v : V → V [⋀^Fin 1]→L[ℝ] ℝ)
      (χ ζ₀ δζ w : V → positiveHalfSpinors o ρ),
      ContDiff ℝ k δb → HasCompactSupport δb → ContDiff ℝ k δζ → HasCompactSupport δζ →
      ContDiff ℝ k v → HasCompactSupport v → ContDiff ℝ k w → HasCompactSupport w →
      √(rescaledTargetNormSq (k + 1) h fun y ↦
          flatPhysicalSectionDeriv o ρ e hkl h b χ (b₀ + δb) (ζ₀ + δζ) v w y -
            flatPhysicalSectionDeriv o ρ e hkl h b χ b₀ ζ₀ v w y) ≤
        C * ((h * lpNorm δb ∞ volume + lpNorm δζ ∞ volume) * √(rescaledFieldNormSq k h v w) +
          √(rescaledFieldNormSq k h δb δζ) * (h * lpNorm v ∞ volume + lpNorm w ∞ volume)) := by
  obtain ⟨C₁, hC₁, hq⟩ :=
    exists_semiclassicalSobolevNorm_apply_apply_le_tame (E := V) k (quadraticTwoFormPolarL o ρ hkl)
  obtain ⟨C₂, hC₂, hc⟩ :=
    exists_semiclassicalSobolevNorm_apply_apply_le_tame (E := V) k (cliffordMulL o ρ)
  refine ⟨3 * √(k + 1) * (2⁻¹ * C₁ + 2 * C₂), by positivity,
    fun h hh b b₀ δb v χ ζ₀ δζ w hδb hδbc hδζ hδζc hv hvc hw hwc ↦ ?_⟩
  -- The change of the derivative is `(0, q'(δζ, w) / 2, i c(h δb) w + i c(h v) δζ)`.
  rw [show (fun y ↦ flatPhysicalSectionDeriv o ρ e hkl h b χ (b₀ + δb) (ζ₀ + δζ) v w y -
      flatPhysicalSectionDeriv o ρ e hkl h b χ b₀ ζ₀ v w y) = _ from
    funext fun y ↦ flatPhysicalSectionDeriv_add_sub hkl δb δζ]
  have hA := contDiff_quadraticTwoFormPolarL hkl hδζ hw
  have hD₁ := contDiff_cliffordMulL (hδb.const_smul h) hw
  refine (sqrt_rescaledTargetNormSq_rows_le hh hA hD₁
    (contDiff_cliffordMulL (hv.const_smul h) hδζ)
    (fun i hi ↦ hA.memLp_iteratedFDeriv_of_hasCompactSupport (by exact_mod_cast hi)
      (hasCompactSupport_apply_apply_of_left _ hδζc w))
    (fun i hi ↦ hD₁.memLp_iteratedFDeriv_of_hasCompactSupport (by exact_mod_cast hi)
      (hasCompactSupport_apply_apply_of_left _ (hδbc.smul_left (f := fun _ ↦ h)) w))).trans ?_
  -- Each row by the tame product estimate: a sup size times a norm of order `k`.
  have hsδb := mul_nonneg hh.le (semiclassicalSobolevNorm_nonneg k hh.le δb)
  have hsv := mul_nonneg hh.le (semiclassicalSobolevNorm_nonneg k hh.le v)
  have hlδb := mul_nonneg hh.le (lpNorm_nonneg (f := δb) (p := ∞) (μ := volume))
  have hlv := mul_nonneg hh.le (lpNorm_nonneg (f := v) (p := ∞) (μ := volume))
  have hA' := sqrt_rescaledTargetNormSq_le_of_le_tame_mul hC₁ hh
    (hq h hh.le δζ w hδζ hδζc hw hwc) (semiclassicalSobolevNorm_nonneg k hh.le w) lpNorm_nonneg
    (le_add_of_nonneg_left hlδb) (le_add_of_nonneg_left hsv) (le_add_of_nonneg_left hsδb)
    (le_add_of_nonneg_left hlv)
  have hD₁' := sqrt_rescaledTargetNormSq_le_of_le_tame_mul hC₂ hh
    (semiclassicalSobolevNorm_cliffordMulL_smul_le hc hh hδb hδbc hw hwc)
    (semiclassicalSobolevNorm_nonneg k hh.le w) lpNorm_nonneg
    (le_add_of_nonneg_right lpNorm_nonneg) (le_add_of_nonneg_left hsv)
    (le_add_of_nonneg_right (semiclassicalSobolevNorm_nonneg k hh.le δζ))
    (le_add_of_nonneg_left hlv)
  have hD₂' := sqrt_rescaledTargetNormSq_le_of_le_tame_mul hC₂ hh
    ((semiclassicalSobolevNorm_cliffordMulL_smul_le hc hh hv hvc hδζ hδζc).trans_eq
      (by ring : C₂ * (h * lpNorm v ∞ volume * semiclassicalSobolevNorm k h δζ +
          h * semiclassicalSobolevNorm k h v * lpNorm δζ ∞ volume) =
        C₂ * (lpNorm δζ ∞ volume * (h * semiclassicalSobolevNorm k h v) +
          semiclassicalSobolevNorm k h δζ * (h * lpNorm v ∞ volume))))
    hsv hlv (le_add_of_nonneg_left hlδb)
    (le_add_of_nonneg_right (semiclassicalSobolevNorm_nonneg k hh.le w))
    (le_add_of_nonneg_left hsδb) (le_add_of_nonneg_right lpNorm_nonneg)
  set E := (h * lpNorm δb ∞ volume + lpNorm δζ ∞ volume) * √(rescaledFieldNormSq k h v w) +
    √(rescaledFieldNormSq k h δb δζ) * (h * lpNorm v ∞ volume + lpNorm w ∞ volume)
  calc _ ≤ 2⁻¹ * (3 * √(k + 1) * C₁ * E) + (3 * √(k + 1) * C₂ * E + 3 * √(k + 1) * C₂ * E) :=
        add_le_add (mul_le_mul_of_nonneg_left hA' (by norm_num)) (add_le_add hD₁' hD₂')
    _ = _ := by ring

/-- **The tame estimate for the derivative of the physical section near the origin.** For every
order `k` there is a constant `C ≥ 0` such that for every scale `h > 0`, every approximate solution
`(b, χ)`, and every compactly supported increment `(b₀, ζ₀)` and direction `(v, w)` of class `Cᵏ`,
the derivative of the physical section at `(b₀, ζ₀)` differs from its linear part `S'(0)` by

`‖S'_{(b₀, ζ₀)}(v, w) - S'(0)(v, w)‖_(F_(r,k)) ≤
  C (|(b₀, ζ₀)|_∞ ‖(v, w)‖_(E_(r,k)) + ‖(b₀, ζ₀)‖_(E_(r,k)) |(v, w)|_∞)`,

with `|(b', ζ')|_∞ = h ‖b'‖_∞ + ‖ζ'‖_∞`. This is
`exists_sqrt_rescaledTargetNormSq_flatPhysicalSectionDeriv_add_sub_le_tame` at the increment
`(0, 0)` (`TauCeti.SeibergWitten.flatPhysicalSectionDeriv_zero_zero`). -/
theorem exists_sqrt_rescaledTargetNormSq_flatPhysicalSectionDeriv_sub_le_tame (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ (b b₀ v : V → V [⋀^Fin 1]→L[ℝ] ℝ)
      (χ ζ₀ w : V → positiveHalfSpinors o ρ),
      ContDiff ℝ k b₀ → HasCompactSupport b₀ → ContDiff ℝ k ζ₀ → HasCompactSupport ζ₀ →
      ContDiff ℝ k v → HasCompactSupport v → ContDiff ℝ k w → HasCompactSupport w →
      √(rescaledTargetNormSq (k + 1) h fun y ↦
          flatPhysicalSectionDeriv o ρ e hkl h b χ b₀ ζ₀ v w y -
            (flatDeformationGauge e (h ^ 2 • v) χ w y,
              flatDeformationCurvature o ρ hkl (h ^ 2 • v) χ w y,
              (h : ℂ) • flatDeformationDirac e b v χ w y)) ≤
        C * ((h * lpNorm b₀ ∞ volume + lpNorm ζ₀ ∞ volume) * √(rescaledFieldNormSq k h v w) +
          √(rescaledFieldNormSq k h b₀ ζ₀) * (h * lpNorm v ∞ volume + lpNorm w ∞ volume)) := by
  obtain ⟨C, hC, hD⟩ :=
    exists_sqrt_rescaledTargetNormSq_flatPhysicalSectionDeriv_add_sub_le_tame (o := o) (ρ := ρ)
      hkl e k
  refine ⟨C, hC, fun h hh b b₀ v χ ζ₀ w hb₀ hb₀c hζ₀ hζ₀c hv hvc hw hwc ↦ ?_⟩
  simpa only [zero_add, flatPhysicalSectionDeriv_zero_zero] using
    hD h hh b 0 b₀ v χ 0 ζ₀ w hb₀ hb₀c hζ₀ hζ₀c hv hvc hw hwc

end Tame

end TauCeti.SeibergWitten
