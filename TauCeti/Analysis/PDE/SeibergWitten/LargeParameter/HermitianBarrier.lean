/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.HodgeLaplacian
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.MinimumPrinciple
public import TauCeti.Analysis.PDE.SeibergWitten.FlatLimit
public import TauCeti.Analysis.PDE.SeibergWitten.FlatWeitzenbock
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Const
import TauCeti.Analysis.Calculus.DifferentialForm.Curl
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Codifferential
import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Curvature
import TauCeti.LinearAlgebra.CliffordAlgebra.Bivector.OrthonormalBasis

/-!
# The Laplacian of the Hermitian part of the curvature, and a barrier for flat limits

Let `V = ℂ_base × ℂ_normal` be flat four-space with a constant orthogonal complex structure `J`
and Kähler form `ω`, and let `(b, α u₀)` solve the flat large-parameter Seiberg–Witten equations
of `TauCeti.Analysis.PDE.SeibergWitten.FlatLimit` with a forcing `η`, with `u₀` a constant unit
spinor on the canonical line and real curvature `F = -db`:

`∑ₖ c(eₖ) ∇_{eₖ}(α u₀) = 0`,  `F + ⋆F = (r / 4) ω - q(√r α u₀) - η`.

The Hermitian part `B(v, v) = F(v, J v)` of `F` (`TauCeti.AlmostComplexStructure.hermitianForm`)
has least eigenvalue `⟪ω, F⟫ / 2 - |F⁻| / √2`, so a lower bound on `B` bounds the anti-self-dual
curvature; for solutions at large `r` this is Taubes's refined curvature estimate. The minimum
principle for the least eigenvalue of `B` (Hamilton's maximum principle for symmetric tensors)
gives such a bound from a differential inequality for `B` at its eigenvectors. This file proves
that inequality, as an identity, in the flat model:

`Δ (B(v, v)) = (r / 2) |α|² B(v, v) - r |∇_v α|² + (d δ η)(v, J v)`

for every vector `v`, where `δ` is the codifferential
(`TauCeti.SeibergWitten.laplacian_hermitianForm_apply_self_eq_add_extDeriv_codifferential`). Without
forcing this is `Δ (B(v, v)) = (r / 2) |α|² B(v, v) - r |∇_v α|²`
(`TauCeti.SeibergWitten.laplacian_hermitianForm_apply_self_eq`).

The identity combines three facts.

* **The curvature equation.** A closed two-form in dimension four has `ΔF = -d δ (F + ⋆F)`
  (`Orientation.laplacian_eq_neg_extDeriv_codifferential_of_add_formHodgeStar_eq`), and the
  constant `(r / 4) ω` has no codifferential, so for every field of spinors `Ψ`
  `Δ (B(v, v)) = (d δ (q(Ψ) + η))(v, J v)`
  (`TauCeti.SeibergWitten.laplacian_hermitianForm_apply_self_eq_extDeriv_codifferential`). On the
  canonical line `q(√r α u₀) = (r |α|² / 4) ω`
  (`TauCeti.SeibergWitten.coe_quadraticTwoForm_sqrt_smul_of_cliffordProjection_apply_eq_self`),
  and the flat Kähler identity `(d δ (g ω))(v, J v) = -(D²g(v, v) + D²g(J v, J v))`
  (`TauCeti.AlmostComplexStructure.extDeriv_codifferential_smul_kahlerForm_apply_self`) turns the
  part along `ω` into second derivatives of `|α|²`.
* **The section is holomorphic.** The Dirac equation on the canonical line is `∂bar_a α = 0`
  (`TauCeti.SeibergWitten.sum_covariantDeriv_smul_ι_apply_eq_zero_iff`), that is
  `∇_{J w} α = i ∇_w α`. With the curvature of `∇`, `∇_v ∇_w - ∇_w ∇_v = i db(v, w)`
  (`TauCeti.SeibergWitten.covariantDeriv_sub_swap`), this gives
  `∇_v ∇_v α + ∇_{J v} ∇_{J v} α = db(v, J v) α` and `|∇_{J v} α| = |∇_v α|`, so
  `D² |α|² (v, v) + D² |α|² (J v, J v) = 4 |∇_v α|² + 2 db(v, J v) |α|²`
  (`TauCeti.SeibergWitten.fderiv_fderiv_norm_sq_add_eq_of_covariantDBar_eq_zero`).
* Since `B(v, v) = -db(v, J v)`, substituting gives the identity.

**Lower bounds.** Since `r |∇_v α|² ≥ 0`, without forcing the function `B(v, v)` is a supersolution
of `Δ - (r / 2) |α|²`, and the minimum principle for the Hermitian part of a field of two-forms (in
`TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.MinimumPrinciple`) gives, over every compact
set `K`, `B ≥ min m 0` on unit vectors if `B ≥ m` on unit vectors over the frontier of `K`
(`TauCeti.SeibergWitten.min_mul_norm_sq_le_hermitianForm_apply_self_of_add_hodgeStar_eq`). At the
zeros of `α` the coefficient `(r / 2) |α|²` vanishes, so the identity gives no strict inequality
there; the weak minimum principle for a nonnegative potential (the theorem
`min_mul_norm_sq_le_hermitianForm_apply_self_of_laplacian_add_fderiv_le_mul` in the namespace
`TauCeti.AlmostComplexStructure`), proved with an exponential barrier, covers them, so the lower
bound holds over every compact set, zeros of `α` included. With forcing, if `r > 0`, `k ≥ 0`,
`(d δ η)(v, J v) ≤ k` for unit vectors and `|α|² ≥ a > 0` on `K`, the potential is at least
`r a / 2` and absorbs the forcing: `B ≥ min m (-(2 k / (r a)))` on unit vectors over `K`
(`TauCeti.SeibergWitten.min_mul_norm_sq_le_hermitianForm_apply_self_of_add_hodgeStar_eq_sub`). The
bound is of order `1 / r` for forcing bounded in `C²`; near the zeros of `α` this argument does not
absorb the forcing.

**Lower bounds through the zeros, with forcing.** Where `α` is small the potential cannot absorb the
forcing, which is instead paid for by a barrier. If `K` lies in a ball of radius `R` about `y₀`,
the function `B(v, v) + (k / 8) (R² - |y - y₀|²) |v|²` is at least `B(v, v)` on `K` and has
Laplacian smaller by `k |v|²`, so it is a supersolution of `Δ - (r / 2) |α|²`, whose potential is
nonnegative, and the weak minimum principle gives `B ≥ min m 0 - k R² / 8` on unit vectors over `K`,
whatever the size of `α` and of `r`
(`TauCeti.SeibergWitten.min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_add_hodgeStar_eq_sub`).
Through the least eigenvalue `⟪ω, F⟫ / 2 - |F⁻| / √2` of `B` and the `ω`-component of the curvature
equation, this is Taubes's refined bound
`|F⁻| ≤ (r / (4 √2)) w₊ + ‖η‖ / 2 + √2 (k R² / 8 - min m 0)` on `K`, with
`w₊ = max (1 - |α|²) 0`
(`TauCeti.SeibergWitten.norm_smul_sub_hodgeStar_le_of_add_hodgeStar_eq_sub`).

The model is the leading order of Taubes's equations near a point at large `r`: in the results
above the spinor has no component `β` off the canonical line, `J` is constant, and there is no
background curvature.

**Off the canonical line.** The results above are the case `β = 0`, `∂bar_a α = 0` of a barrier
identity that keeps both, and are derived from it. Let the curvature satisfy
`F + ⋆F = (r / 4) ω - q(√r (α u₀ + β)) - η` with `β` in the complementary line `P_β W⁺`. Then

`Δ (B(v, v)) = (r / 2) |α|² B(v, v) - r |∇_v α|² + R(v)`

(`TauCeti.SeibergWitten.laplacian_hermitianForm_apply_self_eq_add_hermitianBarrierRemainder`),
where, with `θ = ∂bar_a α (v)` read as a function of the point and `q'` the polarization of `q`,
the remainder `R(v)` (`TauCeti.SeibergWitten.hermitianBarrierRemainder`) is

`-r (Re (conj α (∇_v θ - i ∇_{J v} θ)) - 2 Re (conj (∇_v α) θ) + 2 |θ|²)`
`  + (r / 4) (D² |β|² (v, v) + D² |β|² (J v, J v)) + (d δ (r q'(α u₀, β) + η))(v, J v)`.

No Dirac equation is assumed. The proof splits `q(α u₀ + β) = ((|α|² - |β|²) / 4) ω + q'(α u₀, β)`
(`TauCeti.SeibergWitten.coe_quadraticTwoForm_add_of_cliffordProjection`) and expresses the second
derivatives of `|α|²` along `v` and `J v` through `∇_v α` and `θ`
(`TauCeti.SeibergWitten.fderiv_fderiv_norm_sq_add_eq`). When `β = 0` and `∂bar_a α = 0` near the
point, `R(v)` is the forcing term `(d δ η)(v, J v)`
(`TauCeti.SeibergWitten.hermitianBarrierRemainder_eq_of_covariantDBar_eq_zero`). From `R(v) ≤ k`
on unit vectors over a compact set `K` in a ball of radius `R₀`, the barrier argument above gives
`B(v, v) ≥ (min m 0 - k R₀² / 8) |v|²` on `K`, the zeros of `α` included (the theorem
`min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_hermitianBarrierRemainder_le`), and with it
`|F⁻| ≤ (r / (4 √2)) (w₊ + |β|²) + |η| / 2 + √2 (k R₀² / 8 - min m 0)`
(`TauCeti.SeibergWitten.norm_smul_sub_hodgeStar_le_of_hermitianBarrierRemainder_le`).

**Actual solutions.** In a flat chart with constant `J`, let the real curvature `F = -db` satisfy
the curvature equation `F + ⋆F = (r / 4) ω - q(Ψ) - η` for a field `Ψ` of positive spinors, such
as `√r (α u₀ + β)` with `β` off the canonical line. In an orthonormal basis `(eᵢ)`, with the second
derivative of `q(Ψ)` written through the covariant derivative
(`TauCeti.SeibergWitten.fderiv_fderiv_quadraticTwoForm_comp_apply`), the formula
`Δ (B(v, v)) = (d δ (q(Ψ) + η))(v, J v)` reads

`Δ (B(v, v)) = ∑ᵢ (⟪T(J v, eᵢ), eᵢ ∧ v⟫ - ⟪T(v, eᵢ), eᵢ ∧ J v⟫)`,

`T(u, w) = q'(∇_u Ψ, ∇_w Ψ) + q'(Ψ, ∇_u ∇_w Ψ) + D²η(u, w)`

(`TauCeti.SeibergWitten.laplacian_hermitianForm_apply_self_eq_sum`).

**At solutions of the Dirac equation.** If moreover `Ψ` solves the flat Dirac equation
`∑ₖ c(eₖ) ∇_{eₖ} Ψ = 0` near the point, the second derivatives of `Ψ` drop out, whatever the
component of `Ψ` off the canonical line:

`Δ (B(v, v)) = (|Ψ|² / 2) B(v, v) + Im ⟪∇_{J v} Ψ, ∇_v Ψ⟫ + (d δ η)(v, J v)`

(`TauCeti.SeibergWitten.laplacian_hermitianForm_apply_self_eq_of_flatDirac_eq_zero`). The pairing of
`q'(A, Bᵢ)` with `eᵢ ∧ v` is `Re ⟪A, C(i (eᵢ ∧ v)) Bᵢ⟫ / 2`, and on Clifford modules
`∑ᵢ c₂(eᵢ, v) Bᵢ = -c(v) ∑ᵢ c(eᵢ) Bᵢ - ∑ᵢ ⟪eᵢ, v⟫ Bᵢ`
(`CliffordAlgebra.sum_bivector_apply_eq`). For `Bᵢ = ∇_{eᵢ} Ψ` and for `Bᵢ = ∇_u ∇_{eᵢ} Ψ` the
inner sum is the Dirac operator and its covariant derivative along `u`, which vanish, so the
first-order terms give `Im ⟪∇_{J v} Ψ, ∇_v Ψ⟫` and the second-order terms give the commutator
`∇_v ∇_{J v} Ψ - ∇_{J v} ∇_v Ψ = db(v, J v) i Ψ`, that is `(|Ψ|² / 2) B(v, v)`. For
`Ψ = √r α u₀` with `∂bar_a α = 0`, the relation `∇_{J v} α = i ∇_v α` makes the gradient term
`-r |∇_v α|²`, the gradient term of the barrier identity of flat limits above. The potential
`|Ψ|² / 2` is nonnegative, so the weak minimum principle gives
`B(v, v) ≥ (min m 0 - k R₀² / 8) |v|²` over a compact set in a ball of radius `R₀`, the zeros of
`Ψ` included, as soon as `Im ⟪∇_{J v} Ψ, ∇_v Ψ⟫ + (d δ η)(v, J v) ≤ k` there
(`min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_flatDirac_eq_zero`, in the namespace
`TauCeti.SeibergWitten`). Bounding that gradient term with the coarse bounds, and the terms from a
nonconstant `J` and a background connection on a manifold, are not treated here.

## Main definitions

* `TauCeti.SeibergWitten.hermitianBarrierRemainder`: the remainder `R(v)` of the barrier identity
  off the canonical line.

## Main results

* `TauCeti.SeibergWitten.fderiv_fderiv_norm_sq_add_eq`: the second derivatives of `|α|²` along
  `v` and `J v`, through `∇_v α` and `∂bar_a α`.
* `TauCeti.SeibergWitten.fderiv_fderiv_norm_sq_add_eq_of_covariantDBar_eq_zero`: the same for a
  section with `∂bar_a α = 0`.
* `TauCeti.SeibergWitten.laplacian_hermitianForm_apply_self_eq_extDeriv_codifferential`: the
  Laplacian of the Hermitian part of the curvature from the curvature equation.
* `TauCeti.SeibergWitten.laplacian_hermitianForm_apply_self_eq_add_hermitianBarrierRemainder`: the
  barrier identity with the component `β` and the derivative `∂bar_a α` kept.
* `TauCeti.SeibergWitten.hermitianBarrierRemainder_eq_of_covariantDBar_eq_zero`: the remainder is
  the forcing term when `β = 0` and `∂bar_a α = 0` near the point.
* `min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_hermitianBarrierRemainder_le`, in
  `TauCeti.SeibergWitten`: the lower bound off the canonical line, given `R(v) ≤ k`.
* `TauCeti.SeibergWitten.norm_smul_sub_hodgeStar_le_of_hermitianBarrierRemainder_le`: the resulting
  refined bound on the anti-self-dual curvature.
* `TauCeti.SeibergWitten.laplacian_hermitianForm_apply_self_eq_add_extDeriv_codifferential`,
  `TauCeti.SeibergWitten.laplacian_hermitianForm_apply_self_eq`: the barrier identity for the
  Hermitian part of the curvature of a flat limit, with and without forcing.
* `TauCeti.SeibergWitten.min_mul_norm_sq_le_hermitianForm_apply_self_of_add_hodgeStar_eq`: the
  resulting lower bound without forcing over every compact set, zeros of `α` included.
* `TauCeti.SeibergWitten.min_mul_norm_sq_le_hermitianForm_apply_self_of_add_hodgeStar_eq_sub`: the
  lower bound with forcing over compact sets on which `|α|²` is bounded below.
* `TauCeti.SeibergWitten.min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_add_hodgeStar_eq_sub`:
  the lower bound with forcing over compact sets in a ball, zeros of `α` included.
* `TauCeti.SeibergWitten.norm_smul_sub_hodgeStar_le_of_add_hodgeStar_eq_sub`: the resulting refined
  bound on the anti-self-dual curvature.
* `TauCeti.SeibergWitten.laplacian_hermitianForm_apply_self_eq_sum`: the Laplacian of the
  Hermitian part of the curvature of an actual solution in a flat chart, in covariant form.
* `TauCeti.SeibergWitten.laplacian_hermitianForm_apply_self_eq_of_flatDirac_eq_zero`: the barrier
  identity at solutions of the flat Dirac equation, off the canonical line.
* `min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_flatDirac_eq_zero`, in
  `TauCeti.SeibergWitten`: the resulting lower bound on the Hermitian part of the curvature.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 3 (Proposition 3.4, the refined curvature
  estimate).
* R. S. Hamilton, *Four-manifolds with positive curvature operator*, J. Differential Geom. 24
  (1986), 153–179, §4.
-/

public section

open CliffordAlgebra Module Complex Filter Metric InnerProductSpace Laplacian
open scoped RealInnerProductSpace InnerProductSpace Topology

namespace TauCeti.SeibergWitten

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

section Holomorphic

variable [FiniteDimensional ℝ V] {J : AlmostComplexStructure V}
  {b : V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : V → ℂ} {x : V}

/-- **Second derivatives of `|α|²` along a complex line.** For a section `α` that is `C²` at `x`
and a connection form `b` differentiable at `x`, write `θ = ∂bar_a α (v)` for the value of
`∂bar_a α` on a vector `v`, as a function of the point. Then along `v`,

`D² |α|² (v, v) + D² |α|² (J v, J v) = 4 |∇_v α|² + 2 db(v, J v) |α|²`
`  + 4 Re (conj α (∇_v θ - i ∇_{J v} θ)) - 8 Re (conj (∇_v α) θ) + 8 |θ|²`.

The relation `∇_{J v} α = i ∇_v α - 2 i θ`, together with the curvature of the covariant
derivative, gives `∇_{J v} ∇_{J v} α = -∇_v ∇_v α + db(v, J v) α + 2 (∇_v θ - i ∇_{J v} θ)`. -/
theorem fderiv_fderiv_norm_sq_add_eq (hα : ContDiffAt ℝ 2 α x) (hb : DifferentiableAt ℝ b x)
    (v : V) :
    fderiv ℝ (fderiv ℝ fun y ↦ ‖α y‖ ^ 2) x v v +
        fderiv ℝ (fderiv ℝ fun y ↦ ‖α y‖ ^ 2) x (J v) (J v) =
      4 * ‖covariantDeriv b α x v‖ ^ 2 + 2 * extDeriv b x ![v, J v] * ‖α x‖ ^ 2 +
        4 * (starRingEnd ℂ (α x) * (covariantDeriv b (fun y ↦ covariantDBar J b α y v) x v -
          I * covariantDeriv b (fun y ↦ covariantDBar J b α y v) x (J v))).re -
        8 * (starRingEnd ℂ (covariantDeriv b α x v) * covariantDBar J b α x v).re +
        8 * ‖covariantDBar J b α x v‖ ^ 2 := by
  have hα₁ : DifferentiableAt ℝ α x := hα.differentiableAt (by norm_num)
  have hα₂ : DifferentiableAt ℝ (fderiv ℝ α) x :=
    (hα.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  set δ : V → ℂ := fun y ↦ covariantDBar J b α y v with hδdef
  have hA : DifferentiableAt ℝ (fun y ↦ covariantDeriv b α y v) x :=
    differentiableAt_covariantDeriv_apply hα₁ hα₂ hb v
  have hδ : DifferentiableAt ℝ δ x := by
    have hB := (differentiableAt_covariantDeriv_apply hα₁ hα₂ hb (J v)).const_mul I
    refine ((hA.add hB).mul_const (2⁻¹ : ℂ)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ ?_)
    simp [hδdef, covariantDBar_apply, div_eq_mul_inv]
  -- At every point, `∇_{J v} α = i ∇_v α - 2 i δ`.
  have hJv : (fun y ↦ covariantDeriv b α y (J v)) = fun y ↦
      (I • ContinuousLinearMap.id ℂ ℂ) (covariantDeriv b α y v) -
        ((2 * I) • ContinuousLinearMap.id ℂ ℂ) (δ y) := by
    funext y
    have h := congr($(covariantDeriv_comp_sub_I_smul_eq J b α y) v)
    simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', _root_.smul_apply, smul_eq_mul] at h
    simp only [hδdef, _root_.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    linear_combination h
  have hout (u : V) : covariantDeriv b (fun y ↦ covariantDeriv b α y (J v)) x u =
      I * covariantDeriv b (fun y ↦ covariantDeriv b α y v) x u -
        2 * I * covariantDeriv b δ x u := by
    rw [hJv, covariantDeriv_sub (f := fun y ↦ (I • ContinuousLinearMap.id ℂ ℂ)
      (covariantDeriv b α y v)) (g := fun y ↦ ((2 * I) • ContinuousLinearMap.id ℂ ℂ) (δ y))
      (((I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).differentiableAt.comp x hA)
      ((((2 * I) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).differentiableAt.comp x hδ),
      _root_.sub_apply,
      covariantDeriv_continuousLinearMap_comp _ hA, covariantDeriv_continuousLinearMap_comp _ hδ]
    simp
  have hswap := covariantDeriv_sub_swap hα hb v (J v)
  rw [hout] at hswap
  have hJJ : covariantDeriv b (fun y ↦ covariantDeriv b α y (J v)) x (J v) =
      -covariantDeriv b (fun y ↦ covariantDeriv b α y v) x v + extDeriv b x ![v, J v] * α x +
        2 * (covariantDeriv b δ x v - I * covariantDeriv b δ x (J v)) := by
    rw [hout]
    simp only [real_smul, smul_eq_mul] at hswap
    linear_combination (-I) * hswap +
      (covariantDeriv b (fun y ↦ covariantDeriv b α y v) x v - 2 * covariantDeriv b δ x v -
        extDeriv b x ![v, J v] * α x) * I_sq
  rw [fderiv_fderiv_norm_sq_apply_self hα hb, fderiv_fderiv_norm_sq_apply_self hα hb, hJJ,
    congrFun hJv x]
  simp only [RCLike.inner_apply, _root_.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
    Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- **Second derivatives of `|α|²` for a holomorphic section.** If `∂bar_a α = 0` near `x`, for a
section `α` that is `C²` at `x` and a connection form `b` differentiable at `x`, then along every
vector `v`,

`D² |α|² (v, v) + D² |α|² (J v, J v) = 4 |∇_v α|² + 2 db(v, J v) |α|²`.

This is `TauCeti.SeibergWitten.fderiv_fderiv_norm_sq_add_eq` with `θ = 0` near `x`. -/
theorem fderiv_fderiv_norm_sq_add_eq_of_covariantDBar_eq_zero (hα : ContDiffAt ℝ 2 α x)
    (hb : DifferentiableAt ℝ b x) (hdbar : ∀ᶠ y in 𝓝 x, covariantDBar J b α y = 0) (v : V) :
    fderiv ℝ (fderiv ℝ fun y ↦ ‖α y‖ ^ 2) x v v +
        fderiv ℝ (fderiv ℝ fun y ↦ ‖α y‖ ^ 2) x (J v) (J v) =
      4 * ‖covariantDeriv b α x v‖ ^ 2 + 2 * extDeriv b x ![v, J v] * ‖α x‖ ^ 2 := by
  have h₀ : (fun y ↦ covariantDBar J b α y v) =ᶠ[𝓝 x] 0 :=
    hdbar.mono fun y hy ↦ by simp [hy]
  rw [fderiv_fderiv_norm_sq_add_eq hα hb v, covariantDeriv_eq_zero_of_eventuallyEq h₀,
    hdbar.self_of_nhds]
  simp

end Holomorphic

section FourDimensional

variable [Fact (finrank ℝ V = 4)]

-- The dimension `Fact` makes the oriented four-space finite-dimensional.
attribute [local instance] finiteDimensional_of_finrank_four

variable {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {e : OrthonormalBasis (Fin 4) ℝ V} {J : AlmostComplexStructure V}
  (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hkl : 2 + 2 = finrank ℝ V) (he : e.toBasis.orientation = o)
  (h₀ : J (e 0) = e 1) (h₂₃ : J (e 2) = e 3) (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) {u₀ : positiveHalfSpinors o ρ}
  (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀) (hu₀₁ : ‖u₀‖ = 1)
  {b : V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : V → ℂ} {r : ℝ}

/-! ### The Laplacian of the Hermitian part from the curvature equation -/

/-- **The Laplacian of the Hermitian part of the curvature, from the curvature equation.** Let `b`
be of class `C³` at `x`, and let the real curvature `F = -db` satisfy Taubes's curvature equation
`F + ⋆F = (r / 4) ω - q(Ψ) - η` near `x`, for any field of spinors `Ψ` and forcing `η`. Then the
Hermitian part `B` of `F` satisfies, for every vector `v`,

`Δ (B(v, v)) = (d δ (q(Ψ) + η))(v, J v)`

at `x`, where `δ` is the codifferential of the forms representing `q(Ψ) + η`. -/
theorem laplacian_hermitianForm_apply_self_eq_extDeriv_codifferential
    (hkl' : 1 + 1 + 2 = finrank ℝ V) {x : V} (hb : ContDiffAt ℝ 3 b x)
    {Ψ : V → positiveHalfSpinors o ρ} {η : V → ⋀[ℝ]^2 V}
    (hF : ∀ᶠ y in 𝓝 x, (alternatingFormEquiv V 2).symm (-extDeriv b y) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
      (r / 4) • J.kahlerForm - (quadraticTwoForm o ρ hkl (Ψ y) : ⋀[ℝ]^2 V) - η y)
    (v : V) :
    Δ (fun y ↦ J.hermitianForm ((alternatingFormEquiv V 2).symm (-extDeriv b y)) v v) x =
      extDeriv (o.codifferential hkl' fun y ↦
        alternatingFormEquiv V 2 ((quadraticTwoForm o ρ hkl (Ψ y) : ⋀[ℝ]^2 V) + η y)) x
        ![v, J v] := by
  set G : V → V [⋀^Fin 2]→L[ℝ] ℝ := fun y ↦
    alternatingFormEquiv V 2 ((quadraticTwoForm o ρ hkl (Ψ y) : ⋀[ℝ]^2 V) + η y)
  set c : V [⋀^Fin 2]→L[ℝ] ℝ := alternatingFormEquiv V 2 ((r / 4) • J.kahlerForm)
  have hF₂ : ContDiffAt ℝ 2 (fun y ↦ -extDeriv b y) x :=
    (contDiffAt_extDeriv hb (by norm_num)).neg
  -- The curvature `F = -db` is closed, and the curvature equation prescribes `F + ⋆F`.
  have hdF : ∀ᶠ y in 𝓝 x, extDeriv (fun z ↦ -extDeriv b z) y = 0 :=
    (hb.eventually (by simp)).mono fun y hy ↦ by
      rw [show (fun z ↦ -extDeriv b z) = (-1 : ℝ) • extDeriv b by funext z; simp, extDeriv_smul,
        extDeriv_extDeriv_apply hy (by simp [show (2 : WithTop ℕ∞) ≤ 3 by norm_num]), smul_zero]
  have hΦ : ∀ᶠ y in 𝓝 x, -extDeriv b y + o.formHodgeStar hkl (-extDeriv b y) =
      c + ((-1 : ℝ) • G) y := by
    filter_upwards [hF] with y hy
    apply (alternatingFormEquiv V 2).symm.injective
    rw [map_add, Orientation.alternatingFormEquiv_symm_formHodgeStar, hy]
    simp only [c, G, Pi.smul_apply, map_add, map_smul, LinearEquiv.symm_apply_apply]
    module
  have hB : (fun y ↦ J.hermitianForm ((alternatingFormEquiv V 2).symm (-extDeriv b y)) v v) =
      ContinuousAlternatingMap.apply ℝ V ℝ ![v, J v] ∘ fun y ↦ -extDeriv b y := by
    funext y
    rw [J.hermitianForm_alternatingFormEquiv_symm_apply_self, Function.comp_apply,
      ContinuousAlternatingMap.apply_apply]
  rw [hB, hF₂.laplacian_CLM_comp_left, Function.comp_apply,
    o.laplacian_eq_neg_extDeriv_codifferential_of_add_formHodgeStar_eq (k := 1) hkl (by omega)
      hF₂ hdF hΦ, Orientation.codifferential_const_add, Orientation.codifferential_const_smul,
    extDeriv_smul]
  simp

/-! ### The barrier identity off the canonical line -/

section OffCanonicalLine

variable {β : V → positiveHalfSpinors o ρ} {η : V → ⋀[ℝ]^2 V}

/-- The remainder of the barrier identity for the Hermitian part of the curvature off the
canonical line: with `θ = ∂bar_a α (v)` read as a function of the point,

`R(v) = -r (Re (conj α (∇_v θ - i ∇_{J v} θ)) - 2 Re (conj (∇_v α) θ) + 2 |θ|²)`
`  + (r / 4) (D² |β|² (v, v) + D² |β|² (J v, J v)) + (d δ (r q'(α u₀, β) + η))(v, J v)`

at `x`, where `q'` is the polarization of `q` and `δ` is the codifferential. It is
the difference between `Δ (B(v, v))` and `(r / 2) |α|² B(v, v) - r |∇_v α|²`
(`TauCeti.SeibergWitten.laplacian_hermitianForm_apply_self_eq_add_hermitianBarrierRemainder`). -/
noncomputable def hermitianBarrierRemainder (hkl : 2 + 2 = finrank ℝ V)
    (hkl' : 1 + 1 + 2 = finrank ℝ V) (J : AlmostComplexStructure V) (r : ℝ)
    (b : V → V [⋀^Fin 1]→L[ℝ] ℝ) (α : V → ℂ) (u₀ : positiveHalfSpinors o ρ)
    (β : V → positiveHalfSpinors o ρ) (η : V → ⋀[ℝ]^2 V) (x v : V) : ℝ :=
  -r * ((starRingEnd ℂ (α x) * (covariantDeriv b (fun y ↦ covariantDBar J b α y v) x v -
        I * covariantDeriv b (fun y ↦ covariantDBar J b α y v) x (J v))).re -
      2 * (starRingEnd ℂ (covariantDeriv b α x v) * covariantDBar J b α x v).re +
      2 * ‖covariantDBar J b α x v‖ ^ 2) +
    r / 4 * (fderiv ℝ (fderiv ℝ fun y ↦ ‖β y‖ ^ 2) x v v +
      fderiv ℝ (fderiv ℝ fun y ↦ ‖β y‖ ^ 2) x (J v) (J v)) +
    extDeriv (o.codifferential hkl' fun y ↦ alternatingFormEquiv V 2
      (r • (quadraticTwoFormPolar o ρ hkl (α y • u₀) (β y) : ⋀[ℝ]^2 V) + η y)) x ![v, J v]

/-- Unfolding lemma for `TauCeti.SeibergWitten.hermitianBarrierRemainder`. -/
theorem hermitianBarrierRemainder_def (hkl : 2 + 2 = finrank ℝ V)
    (hkl' : 1 + 1 + 2 = finrank ℝ V) (J : AlmostComplexStructure V) (r : ℝ)
    (b : V → V [⋀^Fin 1]→L[ℝ] ℝ) (α : V → ℂ) (u₀ : positiveHalfSpinors o ρ)
    (β : V → positiveHalfSpinors o ρ) (η : V → ⋀[ℝ]^2 V) (x v : V) :
    hermitianBarrierRemainder hkl hkl' J r b α u₀ β η x v =
      -r * ((starRingEnd ℂ (α x) * (covariantDeriv b (fun y ↦ covariantDBar J b α y v) x v -
            I * covariantDeriv b (fun y ↦ covariantDBar J b α y v) x (J v))).re -
          2 * (starRingEnd ℂ (covariantDeriv b α x v) * covariantDBar J b α x v).re +
          2 * ‖covariantDBar J b α x v‖ ^ 2) +
        r / 4 * (fderiv ℝ (fderiv ℝ fun y ↦ ‖β y‖ ^ 2) x v v +
          fderiv ℝ (fderiv ℝ fun y ↦ ‖β y‖ ^ 2) x (J v) (J v)) +
        extDeriv (o.codifferential hkl' fun y ↦ alternatingFormEquiv V 2
          (r • (quadraticTwoFormPolar o ρ hkl (α y • u₀) (β y) : ⋀[ℝ]^2 V) + η y)) x ![v, J v] :=
  (rfl)


/-- The forms `q(Ψ) + η` of the curvature equation `F + ⋆F = (r / 4) ω - q(Ψ) - η` are as regular
as the curvature: of class `C²` at `x` when `b` is of class `C³` there. -/
private theorem contDiffAt_alternatingFormEquiv_quadraticTwoForm_add {x : V}
    (hb : ContDiffAt ℝ 3 b x) {Ψ : V → positiveHalfSpinors o ρ}
    (hF : ∀ᶠ y in 𝓝 x, (alternatingFormEquiv V 2).symm (-extDeriv b y) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
      (r / 4) • J.kahlerForm - (quadraticTwoForm o ρ hkl (Ψ y) : ⋀[ℝ]^2 V) - η y) :
    ContDiffAt ℝ 2 (fun y ↦ alternatingFormEquiv V 2
      ((quadraticTwoForm o ρ hkl (Ψ y) : ⋀[ℝ]^2 V) + η y)) x := by
  have hX := contDiffAt_alternatingFormEquiv_symm_neg_extDeriv hb (r := 2) (by norm_num)
  have hX' := (o.hodgeStar hkl).toContinuousLinearMap.contDiff.contDiffAt.comp x hX
  refine ((alternatingFormEquiv V 2).toContinuousLinearEquiv.contDiff.contDiffAt.comp x
    ((contDiffAt_const (c := (r / 4) • J.kahlerForm)).sub (hX.add hX'))).congr_of_eventuallyEq ?_
  filter_upwards [hF] with y hy
  simp only [Function.comp_apply, LinearMap.coe_toContinuousLinearMap',
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toContinuousLinearEquiv']
  rw [hy]
  congr 1
  abel

include hQ hkl he h₀ h₂₃ h₂ hρ hu₀ hu₀₁ in
/-- The splitting `q(α u₀ + β) = ((|α|² - |β|²) / 4) ω + q'(α u₀, β)` of the curvature equation,
read in the forms: `q(√r (α u₀ + β)) + η - (r / 4) (|α|² - |β|²) ω = r q'(α u₀, β) + η`. -/
private theorem alternatingFormEquiv_quadraticTwoForm_add_sub_smul (hr : 0 ≤ r) {a : ℂ}
    {c : positiveHalfSpinors o ρ} {η₀ : ⋀[ℝ]^2 V}
    (hc : cliffordProjection o ρ J.kahlerForm c = 0) :
    alternatingFormEquiv V 2
        ((quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (a • u₀ + c)) : ⋀[ℝ]^2 V) + η₀) -
      ((r / 4) * (‖a‖ ^ 2 - ‖c‖ ^ 2)) • alternatingFormEquiv V 2 J.kahlerForm =
    alternatingFormEquiv V 2
      (r • (quadraticTwoFormPolar o ρ hkl (a • u₀) c : ⋀[ℝ]^2 V) + η₀) := by
  have hω := AlmostComplexStructure.hodgeStar_kahlerForm h₀ h₂₃ hkl he
  have hP : cliffordProjection o ρ J.kahlerForm (a • u₀) = a • u₀ := by
    rw [map_smul, hu₀]
  rw [quadraticTwoForm_sqrt_smul o ρ hkl hr, Submodule.coe_smul,
    coe_quadraticTwoForm_add_of_cliffordProjection o hQ hkl hω hρ h₂ hP hc, norm_smul, hu₀₁,
    mul_one]
  simp only [map_add, map_smul]
  module

include hQ hkl he h₀ h₂₃ h₂ hρ hu₀ hu₀₁ in
/-- **The barrier identity for the Hermitian part of the curvature off the canonical line.** Let
`0 ≤ r`, and let the real curvature `F = -db` satisfy, near `x`, the curvature equation

`F + ⋆F = (r / 4) ω - q(√r (α u₀ + β)) - η`,

for a unit spinor `u₀` of the canonical line and a field `β` of spinors in the complementary line,
with `b` of class `C³` and `α`, `β` of class `C²` at `x`. Then the Hermitian part `B` of `F`
satisfies, for every vector `v`,

`Δ (B(v, v)) = (r / 2) |α|² B(v, v) - r |∇_v α|² + R(v)`

at `x`, with the remainder `R(v)` of `TauCeti.SeibergWitten.hermitianBarrierRemainder`, which
collects the terms in `∂bar_a α`, in `β` and in the forcing. -/
theorem laplacian_hermitianForm_apply_self_eq_add_hermitianBarrierRemainder
    (hkl' : 1 + 1 + 2 = finrank ℝ V) (hr : 0 ≤ r) {x : V} (hb : ContDiffAt ℝ 3 b x)
    (hα : ContDiffAt ℝ 2 α x) (hβ : ContDiffAt ℝ 2 β x)
    (hβP : ∀ᶠ y in 𝓝 x, cliffordProjection o ρ J.kahlerForm (β y) = 0)
    (hF : ∀ᶠ y in 𝓝 x, (alternatingFormEquiv V 2).symm (-extDeriv b y) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
      (r / 4) • J.kahlerForm -
        (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (α y • u₀ + β y)) : ⋀[ℝ]^2 V) - η y)
    (v : V) :
    Δ (fun y ↦ J.hermitianForm ((alternatingFormEquiv V 2).symm (-extDeriv b y)) v v) x =
      r / 2 * ‖α x‖ ^ 2 *
          J.hermitianForm ((alternatingFormEquiv V 2).symm (-extDeriv b x)) v v -
        r * ‖covariantDeriv b α x v‖ ^ 2 +
        hermitianBarrierRemainder hkl hkl' J r b α u₀ β η x v := by
  have hJ := AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂₃
  set Ω := alternatingFormEquiv V 2 J.kahlerForm
  set g : V → ℝ := (r / 4) • ((fun y ↦ ‖α y‖ ^ 2) - fun y ↦ ‖β y‖ ^ 2) with hgdef
  set G : V → V [⋀^Fin 2]→L[ℝ] ℝ := fun y ↦ alternatingFormEquiv V 2
    ((quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (α y • u₀ + β y)) : ⋀[ℝ]^2 V) + η y)
  set A : V → V [⋀^Fin 2]→L[ℝ] ℝ := fun y ↦ alternatingFormEquiv V 2
    (r • (quadraticTwoFormPolar o ρ hkl (α y • u₀) (β y) : ⋀[ℝ]^2 V) + η y)
  have hG : ContDiffAt ℝ 2 G x := contDiffAt_alternatingFormEquiv_quadraticTwoForm_add hkl hb hF
  have hg : ContDiffAt ℝ 2 g x := ((hα.norm_sq ℝ).sub (hβ.norm_sq ℂ)).const_smul (r / 4)
  have hgΩ : ContDiffAt ℝ 2 (fun y ↦ g y • Ω) x := hg.smul contDiffAt_const
  have hGg : ContDiffAt ℝ 2 (fun y ↦ G y - g y • Ω) x := hG.sub hgΩ
  have hGA : (fun y ↦ G y - g y • Ω) =ᶠ[𝓝 x] A := hβP.mono fun y hy ↦
    alternatingFormEquiv_quadraticTwoForm_add_sub_smul hQ hkl he h₀ h₂₃ h₂ hρ hu₀ hu₀₁ hr hy
  have hδ (H : V → V [⋀^Fin 2]→L[ℝ] ℝ) (hH : ContDiffAt ℝ 2 H x) :
      DifferentiableAt ℝ (o.codifferential hkl' H) x :=
    (o.contDiffAt_codifferential hkl' hH (r := 1) (by norm_num)).differentiableAt (by simp)
  -- The codifferential of `G` splits into the parts along `ω` and the rest.
  have hsplit : o.codifferential hkl' G =ᶠ[𝓝 x]
      fun y ↦ o.codifferential hkl' (fun y ↦ g y • Ω) y +
        o.codifferential hkl' (fun y ↦ G y - g y • Ω) y := by
    filter_upwards [hgΩ.eventually (by simp), hGg.eventually (by simp)] with y hy hy'
    rw [← o.codifferential_add hkl' (hy.differentiableAt (by simp))
      (hy'.differentiableAt (by simp))]
    congr 1
    funext z
    simp
  -- The rest has the codifferential of `A` near `x`.
  have hrest : o.codifferential hkl' (fun y ↦ G y - g y • Ω) =ᶠ[𝓝 x] o.codifferential hkl' A :=
    hGA.eventuallyEq_nhds.mono fun y hy ↦ hy.codifferential_eq o hkl'
  have hN := fderiv_fderiv_norm_sq_add_eq (J := J) hα (hb.differentiableAt (by norm_num)) v
  have hα₂ : ContDiffAt ℝ 2 (fun y ↦ ‖α y‖ ^ 2) x := hα.norm_sq ℝ
  have hβ₂ : ContDiffAt ℝ 2 (fun y ↦ ‖β y‖ ^ 2) x := hβ.norm_sq ℂ
  rw [laplacian_hermitianForm_apply_self_eq_extDeriv_codifferential hkl hkl' hb hF v,
    hsplit.extDeriv_eq, extDeriv_fun_add (hδ _ hgΩ) (hδ _ hGg), _root_.add_apply,
    J.extDeriv_codifferential_smul_kahlerForm_apply_self o hJ hkl' hg, hrest.extDeriv_eq,
    hgdef, fderiv_fderiv_const_smul, fderiv_fderiv_sub hα₂ hβ₂,
    J.hermitianForm_alternatingFormEquiv_symm_apply_self, _root_.neg_apply,
    hermitianBarrierRemainder_def]
  simp only [_root_.smul_apply, _root_.sub_apply, smul_eq_mul]
  linear_combination (-(r / 4)) * hN

/-- **The remainder on the canonical line.** If `β = 0` and `∂bar_a α = 0` near `x`, the
remainder of the barrier identity is the forcing term: `R(v) = (d δ η)(v, J v)` at `x`. So
`TauCeti.SeibergWitten.laplacian_hermitianForm_apply_self_eq_add_hermitianBarrierRemainder`
reduces there to the barrier identity of forced flat limits,
`TauCeti.SeibergWitten.laplacian_hermitianForm_apply_self_eq_add_extDeriv_codifferential`. -/
theorem hermitianBarrierRemainder_eq_of_covariantDBar_eq_zero (hkl' : 1 + 1 + 2 = finrank ℝ V)
    {x : V} (hβ : β =ᶠ[𝓝 x] 0) (hdbar : ∀ᶠ y in 𝓝 x, covariantDBar J b α y = 0) (v : V) :
    hermitianBarrierRemainder hkl hkl' J r b α u₀ β η x v =
      extDeriv (o.codifferential hkl' fun y ↦ alternatingFormEquiv V 2 (η y)) x ![v, J v] := by
  have h₀ : (fun y ↦ covariantDBar J b α y v) =ᶠ[𝓝 x] 0 :=
    hdbar.mono fun y hy ↦ by simp [hy]
  -- `|β|² = 0` near `x`, so its second derivative vanishes at `x`.
  have hβ₂ : fderiv ℝ (fderiv ℝ fun y ↦ ‖β y‖ ^ 2) x = 0 := by
    have h : (fun y ↦ ‖β y‖ ^ 2) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      hβ.mono fun y hy ↦ by simp [hy]
    rw [h.fderiv.fderiv_eq]
    simp
  -- The cross term `q'(α u₀, β)` vanishes near `x`.
  have hA : (fun y ↦ alternatingFormEquiv V 2
      (r • (quadraticTwoFormPolar o ρ hkl (α y • u₀) (β y) : ⋀[ℝ]^2 V) + η y)) =ᶠ[𝓝 x]
      fun y ↦ alternatingFormEquiv V 2 (η y) :=
    hβ.mono fun y hy ↦ by simp [hy]
  have hδA : (o.codifferential hkl' fun y ↦ alternatingFormEquiv V 2
      (r • (quadraticTwoFormPolar o ρ hkl (α y • u₀) (β y) : ⋀[ℝ]^2 V) + η y)) =ᶠ[𝓝 x]
      o.codifferential hkl' fun y ↦ alternatingFormEquiv V 2 (η y) :=
    hA.eventuallyEq_nhds.mono fun y hy ↦ hy.codifferential_eq o hkl'
  rw [hermitianBarrierRemainder_def, covariantDeriv_eq_zero_of_eventuallyEq h₀, hdbar.self_of_nhds,
    hβ₂, hδA.extDeriv_eq]
  simp

/-! ### The lower bound off the canonical line -/

include hQ hkl he h₀ h₂₃ h₂ hρ hu₀ hu₀₁ in
/-- The barrier identity off the canonical line makes `B(v, v)` a supersolution of
`Δ - (r / 2) |α|²` up to a source `k` bounding the remainder: the gradient term `-r |∇_v α|²` of
`TauCeti.SeibergWitten.laplacian_hermitianForm_apply_self_eq_add_hermitianBarrierRemainder` has a
sign. -/
private theorem laplacian_hermitianForm_apply_self_le_mul_add_of_le
    (hkl' : 1 + 1 + 2 = finrank ℝ V) (hr : 0 ≤ r) {x : V} (hb : ContDiffAt ℝ 3 b x)
    (hα : ContDiffAt ℝ 2 α x) (hβ : ContDiffAt ℝ 2 β x)
    (hβP : ∀ᶠ y in 𝓝 x, cliffordProjection o ρ J.kahlerForm (β y) = 0)
    (hF : ∀ᶠ y in 𝓝 x, (alternatingFormEquiv V 2).symm (-extDeriv b y) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
      (r / 4) • J.kahlerForm -
        (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (α y • u₀ + β y)) : ⋀[ℝ]^2 V) - η y)
    {v : V} {k : ℝ} (hR : hermitianBarrierRemainder hkl hkl' J r b α u₀ β η x v ≤ k) :
    Δ (fun y ↦ J.hermitianForm ((alternatingFormEquiv V 2).symm (-extDeriv b y)) v v) x ≤
      r / 2 * ‖α x‖ ^ 2 *
          J.hermitianForm ((alternatingFormEquiv V 2).symm (-extDeriv b x)) v v + k := by
  rw [laplacian_hermitianForm_apply_self_eq_add_hermitianBarrierRemainder hQ hkl he h₀ h₂₃ h₂ hρ
    hu₀ hu₀₁ hkl' hr hb hα hβ hβP hF v]
  have : 0 ≤ r * ‖covariantDeriv b α x v‖ ^ 2 := by positivity
  linarith

include hQ hkl he h₀ h₂₃ h₂ hρ hu₀ hu₀₁ in
/-- **The lower bound on the Hermitian part of the curvature off the canonical line.** Let
`0 ≤ r`, and let the real curvature `F = -db` satisfy the curvature equation
`F + ⋆F = (r / 4) ω - q(√r (α u₀ + β)) - η` on an open set `U`, for a unit spinor `u₀` of the
canonical line and a field `β` of spinors in the complementary line, with `b` of class `C³` and
`α`, `β` of class `C²` on `U`. Let `K ⊆ U` be compact and contained in the closed ball of radius
`R₀` about `y₀`, and suppose that the remainder of the barrier identity satisfies `R(v) ≤ k` for
unit vectors `v` over `K`, where `k ≥ 0`. If the Hermitian part `B` of `F` satisfies `B(v, v) ≥ m`
for unit vectors `v` over the frontier of `K`, then `B(v, v) ≥ (min m 0 - k R₀² / 8) ‖v‖²` for
every `v` over all of `K`, the zeros of `α` included. -/
theorem min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_hermitianBarrierRemainder_le
    (hkl' : 1 + 1 + 2 = finrank ℝ V) (hr : 0 ≤ r) {U : Set V} (hU : IsOpen U)
    (hb : ContDiffOn ℝ 3 b U) (hα : ContDiffOn ℝ 2 α U) (hβ : ContDiffOn ℝ 2 β U)
    (hβP : ∀ y ∈ U, cliffordProjection o ρ J.kahlerForm (β y) = 0)
    (hF : ∀ y ∈ U, (alternatingFormEquiv V 2).symm (-extDeriv b y) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
      (r / 4) • J.kahlerForm -
        (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (α y • u₀ + β y)) : ⋀[ℝ]^2 V) - η y)
    {K : Set V} (hK : IsCompact K) (hKU : K ⊆ U) {y₀ : V} {R₀ k m : ℝ}
    (hKR : K ⊆ closedBall y₀ R₀) (hk : 0 ≤ k)
    (hRK : ∀ y ∈ K, ∀ v ∈ sphere (0 : V) 1,
      hermitianBarrierRemainder hkl hkl' J r b α u₀ β η y v ≤ k)
    (hbdry : ∀ ⦃y⦄, y ∈ frontier K → ∀ ⦃v⦄, v ∈ sphere (0 : V) 1 →
      m ≤ J.hermitianForm ((alternatingFormEquiv V 2).symm (-extDeriv b y)) v v) :
    ∀ ⦃y⦄, y ∈ K → ∀ v, (min m 0 - k * R₀ ^ 2 / 8) * ‖v‖ ^ 2 ≤
      J.hermitianForm ((alternatingFormEquiv V 2).symm (-extDeriv b y)) v v := by
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ (Fact.out : finrank ℝ V = 4)
  have hF₂ := contDiffOn_alternatingFormEquiv_symm_neg_extDeriv hU hb (r := 2) (by norm_num)
  have h8 : 2 * (finrank ℝ V : ℝ) = 8 := by
    rw [(Fact.out : finrank ℝ V = 4)]
    norm_num
  -- Each `B(v, v)` is a supersolution of `Δ - (r / 2) |α|²` up to the source `k`; the potential
  -- `(r / 2) |α|²` is nonnegative and vanishes at the zeros of `α`.
  have key := J.min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_laplacian_le_mul_add
    (c := fun y ↦ r / 2 * ‖α y‖ ^ 2) hK hKR hk (hF₂.continuousOn.mono hKU)
    (fun y hy _ _ _ _ ↦ hF₂.contDiffAt (hU.mem_nhds (hKU (interior_subset hy))))
    (fun _ _ _ _ _ _ ↦ by positivity) (fun y hy v hv _ _ ↦ by
      have hyU : U ∈ 𝓝 y := hU.mem_nhds (hKU (interior_subset hy))
      exact ⟨fun _ ↦ v, rfl, Eventually.of_forall fun _ ↦ hv, contDiffAt_const,
        laplacian_hermitianForm_apply_self_le_mul_add_of_le hQ hkl he h₀ h₂₃ h₂ hρ hu₀ hu₀₁ hkl'
          hr (hb.contDiffAt hyU) (hα.contDiffAt hyU) (hβ.contDiffAt hyU)
          (eventually_of_mem hyU hβP) (eventually_of_mem hyU hF)
          (hRK y (interior_subset hy) v hv)⟩) hbdry
  intro y hy v
  simpa only [h8] using key hy v

include hQ hkl he h₀ h₂₃ h₂ hρ hu₀ hu₀₁ in
/-- **The refined anti-self-dual curvature bound off the canonical line.** Under the hypotheses of
`min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_hermitianBarrierRemainder_le`, the
anti-self-dual part `F⁻ = (F - ⋆F) / 2` of the real curvature `F = -db` satisfies

`‖F⁻‖ ≤ (r / (4 √2)) (w₊ + |β|²) + ‖η‖ / 2 + √2 (k R₀² / 8 - min m 0)`,  `w₊ = max (1 - |α|²) 0`,

at every point of `K`, the zeros of `α` included. -/
theorem norm_smul_sub_hodgeStar_le_of_hermitianBarrierRemainder_le
    (hkl' : 1 + 1 + 2 = finrank ℝ V) (hr : 0 ≤ r) {U : Set V} (hU : IsOpen U)
    (hb : ContDiffOn ℝ 3 b U) (hα : ContDiffOn ℝ 2 α U) (hβ : ContDiffOn ℝ 2 β U)
    (hβP : ∀ y ∈ U, cliffordProjection o ρ J.kahlerForm (β y) = 0)
    (hF : ∀ y ∈ U, (alternatingFormEquiv V 2).symm (-extDeriv b y) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
      (r / 4) • J.kahlerForm -
        (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (α y • u₀ + β y)) : ⋀[ℝ]^2 V) - η y)
    {K : Set V} (hK : IsCompact K) (hKU : K ⊆ U) {y₀ : V} {R₀ k m : ℝ}
    (hKR : K ⊆ closedBall y₀ R₀) (hk : 0 ≤ k)
    (hRK : ∀ y ∈ K, ∀ v ∈ sphere (0 : V) 1,
      hermitianBarrierRemainder hkl hkl' J r b α u₀ β η y v ≤ k)
    (hbdry : ∀ ⦃y⦄, y ∈ frontier K → ∀ ⦃v⦄, v ∈ sphere (0 : V) 1 →
      m ≤ J.hermitianForm ((alternatingFormEquiv V 2).symm (-extDeriv b y)) v v) :
    ∀ ⦃y⦄, y ∈ K → ‖(2⁻¹ : ℝ) • ((alternatingFormEquiv V 2).symm (-extDeriv b y) -
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)))‖ ≤
      r / (4 * √2) * (max (1 - ‖α y‖ ^ 2) 0 + ‖β y‖ ^ 2) + ‖η y‖ / 2 +
        √2 * (k * R₀ ^ 2 / 8 - min m 0) := by
  intro y hy
  have hB := min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_hermitianBarrierRemainder_le hQ hkl
    he h₀ h₂₃ h₂ hρ hu₀ hu₀₁ hkl' hr hU hb hα hβ hβP hF hK hKU hKR hk hRK hbdry hy
  -- The lower bound `B ≥ -C g` with `C = k R₀² / 8 - min m 0` feeds the pointwise bound.
  have h := norm_smul_sub_hodgeStar_le_mul_max_add h₀ h₂₃ hQ hkl he
    (φ := α y • u₀) (β := β y) (F := (alternatingFormEquiv V 2).symm (-extDeriv b y))
    (η := η y) (by rw [map_smul, hu₀]) (hβP y (hKU hy)) hr (hF y (hKU hy))
    (C := k * R₀ ^ 2 / 8 - min m 0) fun v ↦ by convert hB v using 1; ring
  rwa [norm_smul (α y), hu₀₁, mul_one] at h

end OffCanonicalLine

/-! ### Flat limits -/

include hQ h₀ h₂₃ hu₀ hu₀₁ in
/-- On the canonical line, where the flat Dirac equation `∑ₖ c(eₖ) ∇_{eₖ}(α u₀) = 0` holds near
`x`, the remainder of the barrier identity with `β = 0` is the forcing term `(d δ η)(v, J v)`: the
Dirac equation there is `∂bar_a α = 0`. -/
private theorem hermitianBarrierRemainder_zero_eq_of_sum_covariantDeriv_smul_ι_eq_zero
    (hkl' : 1 + 1 + 2 = finrank ℝ V) {η : V → ⋀[ℝ]^2 V} {x : V}
    (hD : ∀ᶠ y in 𝓝 x, ∑ k, covariantDeriv b α y (e k) • ρ (ι Q (e k)) u₀ = 0) (v : V) :
    hermitianBarrierRemainder hkl hkl' J r b α u₀ 0 η x v =
      extDeriv (o.codifferential hkl' fun y ↦ alternatingFormEquiv V 2 (η y)) x ![v, J v] := by
  have hJ := AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂₃
  have hu₀' : (u₀ : W) ≠ 0 := by
    have hu : u₀ ≠ 0 := by
      rintro rfl
      simp at hu₀₁
    simpa using hu
  exact hermitianBarrierRemainder_eq_of_covariantDBar_eq_zero hkl hkl' EventuallyEq.rfl
    (hD.mono fun y hy ↦ (sum_covariantDeriv_smul_ι_apply_eq_zero_iff hQ hJ hu₀ hu₀' b α y).1 hy) v

include hQ hkl he h₀ h₂₃ h₂ hρ hu₀ hu₀₁ in
/-- **The barrier identity for the curvature of forced flat limits.** Let `0 ≤ r` and let
`(b, α u₀)` solve, near `x`, the flat large-parameter Dirac equation and the curvature equation
with a forcing `η`,

`∑ₖ c(eₖ) ∇_{eₖ}(α u₀) = 0`,  `F + ⋆F = (r / 4) ω - q(√r α u₀) - η`,

for a unit spinor `u₀` of the canonical line, with `b` of class `C³` and `α` of class `C²` at
`x` (the curvature equation then makes `η` of class `C²` at `x`). Then the Hermitian part `B` of
the real curvature `F = -db` satisfies, for every vector `v`,

`Δ (B(v, v)) = (r / 2) |α|² B(v, v) - r |∇_v α|² + (d δ η)(v, J v)`

at `x`, where `δ` is the codifferential of the forms representing `η`. -/
theorem laplacian_hermitianForm_apply_self_eq_add_extDeriv_codifferential
    (hkl' : 1 + 1 + 2 = finrank ℝ V) (hr : 0 ≤ r) {x : V} (hb : ContDiffAt ℝ 3 b x)
    (hα : ContDiffAt ℝ 2 α x) {η : V → ⋀[ℝ]^2 V}
    (hD : ∀ᶠ y in 𝓝 x, ∑ k, covariantDeriv b α y (e k) • ρ (ι Q (e k)) u₀ = 0)
    (hF : ∀ᶠ y in 𝓝 x, (alternatingFormEquiv V 2).symm (-extDeriv b y) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
      (r / 4) • J.kahlerForm -
        (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (α y • u₀)) : ⋀[ℝ]^2 V) - η y)
    (v : V) :
    Δ (fun y ↦ J.hermitianForm ((alternatingFormEquiv V 2).symm (-extDeriv b y)) v v) x =
      r / 2 * ‖α x‖ ^ 2 *
          J.hermitianForm ((alternatingFormEquiv V 2).symm (-extDeriv b x)) v v -
        r * ‖covariantDeriv b α x v‖ ^ 2 +
        extDeriv (o.codifferential hkl' fun y ↦ alternatingFormEquiv V 2 (η y)) x ![v, J v] := by
  rw [laplacian_hermitianForm_apply_self_eq_add_hermitianBarrierRemainder hQ hkl he h₀ h₂₃ h₂ hρ
    hu₀ hu₀₁ hkl' hr hb hα (β := 0) (η := η) contDiffAt_const (.of_forall fun _ ↦ map_zero _)
    (hF.mono fun _ hy ↦ by rwa [Pi.zero_apply, add_zero]) v,
    hermitianBarrierRemainder_zero_eq_of_sum_covariantDeriv_smul_ι_eq_zero hQ hkl h₀ h₂₃ hu₀ hu₀₁
      hkl' hD v]

include hQ hkl he h₀ h₂₃ h₂ hρ hu₀ hu₀₁ in
/-- **The barrier identity for the curvature of flat limits.** Let `0 ≤ r` and let `(b, α u₀)`
solve the flat large-parameter Dirac and curvature equations near `x`, for a unit spinor `u₀` of
the canonical line, with `b` of class `C³` and `α` of class `C²` at `x`. Then the Hermitian part
`B` of the real curvature `F = -db` satisfies, for every vector `v`,

`Δ (B(v, v)) = (r / 2) |α|² B(v, v) - r |∇_v α|²`

at `x`. -/
theorem laplacian_hermitianForm_apply_self_eq (hr : 0 ≤ r) {x : V} (hb : ContDiffAt ℝ 3 b x)
    (hα : ContDiffAt ℝ 2 α x)
    (hD : ∀ᶠ y in 𝓝 x, ∑ k, covariantDeriv b α y (e k) • ρ (ι Q (e k)) u₀ = 0)
    (hF : ∀ᶠ y in 𝓝 x, (alternatingFormEquiv V 2).symm (-extDeriv b y) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
      (r / 4) • J.kahlerForm -
        (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (α y • u₀)) : ⋀[ℝ]^2 V))
    (v : V) :
    Δ (fun y ↦ J.hermitianForm ((alternatingFormEquiv V 2).symm (-extDeriv b y)) v v) x =
      r / 2 * ‖α x‖ ^ 2 *
          J.hermitianForm ((alternatingFormEquiv V 2).symm (-extDeriv b x)) v v -
        r * ‖covariantDeriv b α x v‖ ^ 2 := by
  have h := laplacian_hermitianForm_apply_self_eq_add_extDeriv_codifferential hQ hkl he h₀ h₂₃ h₂
    hρ hu₀ hu₀₁ (by omega) hr hb hα (η := 0) hD (by simpa using hF) v
  have h₀ : extDeriv (o.codifferential (by omega) fun _ ↦ (0 : V [⋀^Fin 2]→L[ℝ] ℝ)) = 0 := by
    rw [← Pi.zero_def, o.codifferential_zero]
    exact ContinuousAlternatingMap.extDeriv_const 0
  simpa [h₀] using h

include hQ hkl he h₀ h₂₃ h₂ hρ hu₀ hu₀₁ in
/-- **The lower bound on the Hermitian part of the curvature of a flat limit.** Let `0 ≤ r` and let
`(b, α u₀)` solve the flat large-parameter Dirac and curvature equations on an open set `U`, for a
unit spinor `u₀` of the canonical line, with `b` of class `C³` and `α` of class `C²` on `U`. Let
`K ⊆ U` be compact, and suppose that the Hermitian part `B` of the real curvature `F = -db`
satisfies `B(v, v) ≥ m` for unit vectors `v` over the frontier of `K`. Then
`B(v, v) ≥ min m 0 ‖v‖²` for every `v` over all of `K`, the zeros of `α` included. -/
theorem min_mul_norm_sq_le_hermitianForm_apply_self_of_add_hodgeStar_eq (hr : 0 ≤ r) {U : Set V}
    (hU : IsOpen U) (hb : ContDiffOn ℝ 3 b U) (hα : ContDiffOn ℝ 2 α U)
    (hD : ∀ y ∈ U, ∑ k, covariantDeriv b α y (e k) • ρ (ι Q (e k)) u₀ = 0)
    (hF : ∀ y ∈ U, (alternatingFormEquiv V 2).symm (-extDeriv b y) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
      (r / 4) • J.kahlerForm -
        (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (α y • u₀)) : ⋀[ℝ]^2 V))
    {K : Set V} (hK : IsCompact K) (hKU : K ⊆ U) {m : ℝ}
    (hbdry : ∀ ⦃y⦄, y ∈ frontier K → ∀ ⦃v⦄, v ∈ sphere (0 : V) 1 →
      m ≤ J.hermitianForm ((alternatingFormEquiv V 2).symm (-extDeriv b y)) v v) :
    ∀ ⦃y⦄, y ∈ K → ∀ v, min m 0 * ‖v‖ ^ 2 ≤
      J.hermitianForm ((alternatingFormEquiv V 2).symm (-extDeriv b y)) v v := by
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ (Fact.out : finrank ℝ V = 4)
  have hF₂ := contDiffOn_alternatingFormEquiv_symm_neg_extDeriv hU hb (r := 2) (by norm_num)
  -- The barrier identity makes each `B(v, v)` a supersolution of `Δ - (r / 2) |α|²`, whose
  -- potential is nonnegative and vanishes at the zeros of `α`.
  refine J.min_mul_norm_sq_le_hermitianForm_apply_self_of_laplacian_add_fderiv_le_mul
    (c := fun y ↦ r / 2 * ‖α y‖ ^ 2) (β := 0) hK (hF₂.continuousOn.mono hKU)
    (fun y hy _ _ _ _ ↦ hF₂.contDiffAt (hU.mem_nhds (hKU (interior_subset hy))))
    (fun _ _ _ _ _ _ ↦ by positivity) (fun y hy v hv _ _ ↦ ?_) hbdry
  have hyU : U ∈ 𝓝 y := hU.mem_nhds (hKU (interior_subset hy))
  refine ⟨fun _ ↦ v, rfl, Eventually.of_forall fun _ ↦ hv, contDiffAt_const, 0, norm_zero.le, ?_⟩
  rw [map_zero, add_zero, laplacian_hermitianForm_apply_self_eq hQ hkl he h₀ h₂₃ h₂ hρ hu₀ hu₀₁
    hr (hb.contDiffAt hyU) (hα.contDiffAt hyU) (eventually_of_mem hyU hD)
    (eventually_of_mem hyU hF) v]
  have : 0 ≤ r * ‖covariantDeriv b α y v‖ ^ 2 := by positivity
  linarith

include hQ hkl he h₀ h₂₃ h₂ hρ hu₀ hu₀₁ in
/-- **The lower bound on the Hermitian part of the curvature of a forced flat limit, away from the
zeros of the section.** Let `0 < r` and let `(b, α u₀)` solve the flat large-parameter Dirac
equation and the curvature equation `F + ⋆F = (r / 4) ω - q(√r α u₀) - η` with forcing `η` on an
open set `U`, for a unit spinor `u₀` of the canonical line, with `b` of class `C³` and `α` of
class `C²` on `U` (the curvature equation then makes `η` of class `C²` on `U`). Let `K ⊆ U` be
compact, with `|α|² ≥ a > 0` on `K` and `(d δ η)(v, J v) ≤ k` for unit vectors `v` over `K`, where
`k ≥ 0`. If the Hermitian part `B` of the real curvature `F = -db` satisfies `B(v, v) ≥ m` for
unit vectors `v` over the frontier of `K`, then `B(v, v) ≥ min m (-(2 k / (r a))) ‖v‖²` for every
`v` over all of `K`. -/
theorem min_mul_norm_sq_le_hermitianForm_apply_self_of_add_hodgeStar_eq_sub
    (hkl' : 1 + 1 + 2 = finrank ℝ V) (hr : 0 < r) {U : Set V} (hU : IsOpen U)
    (hb : ContDiffOn ℝ 3 b U) (hα : ContDiffOn ℝ 2 α U) {η : V → ⋀[ℝ]^2 V}
    (hD : ∀ y ∈ U, ∑ k, covariantDeriv b α y (e k) • ρ (ι Q (e k)) u₀ = 0)
    (hF : ∀ y ∈ U, (alternatingFormEquiv V 2).symm (-extDeriv b y) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
      (r / 4) • J.kahlerForm -
        (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (α y • u₀)) : ⋀[ℝ]^2 V) - η y)
    {K : Set V} (hK : IsCompact K) (hKU : K ⊆ U) {a k m : ℝ} (ha : 0 < a) (hk : 0 ≤ k)
    (hαK : ∀ y ∈ K, a ≤ ‖α y‖ ^ 2)
    (hηK : ∀ y ∈ K, ∀ v ∈ sphere (0 : V) 1,
      extDeriv (o.codifferential hkl' fun z ↦ alternatingFormEquiv V 2 (η z)) y ![v, J v] ≤ k)
    (hbdry : ∀ ⦃y⦄, y ∈ frontier K → ∀ ⦃v⦄, v ∈ sphere (0 : V) 1 →
      m ≤ J.hermitianForm ((alternatingFormEquiv V 2).symm (-extDeriv b y)) v v) :
    ∀ ⦃y⦄, y ∈ K → ∀ v, min m (-(2 * k / (r * a))) * ‖v‖ ^ 2 ≤
      J.hermitianForm ((alternatingFormEquiv V 2).symm (-extDeriv b y)) v v := by
  have hF₂ := contDiffOn_alternatingFormEquiv_symm_neg_extDeriv hU hb (r := 2) (by norm_num)
  have hc₀ : 0 < r / 2 * a := by positivity
  rw [show 2 * k / (r * a) = k / (r / 2 * a) by field_simp]
  -- The forced barrier identity makes each `B(v, v)` a supersolution of `Δ - (r / 2) |α|²` up to
  -- the forcing term `k`, with potential at least `r a / 2` on `K`.
  refine J.min_mul_norm_sq_le_hermitianForm_apply_self_of_laplacian_add_fderiv_le_mul_add
    (c := fun y ↦ r / 2 * ‖α y‖ ^ 2) hK hc₀ hk (hF₂.continuousOn.mono hKU)
    (fun y hy _ _ _ _ ↦ hF₂.contDiffAt (hU.mem_nhds (hKU (interior_subset hy))))
    (fun y hy _ _ _ _ ↦
      mul_le_mul_of_nonneg_left (hαK y (interior_subset hy)) (by positivity))
    (fun y hy v hv _ _ ↦ ?_) hbdry
  have hyU : U ∈ 𝓝 y := hU.mem_nhds (hKU (interior_subset hy))
  refine ⟨fun _ ↦ v, rfl, Eventually.of_forall fun _ ↦ hv, contDiffAt_const, 0, ?_⟩
  rw [map_zero, add_zero]
  exact laplacian_hermitianForm_apply_self_le_mul_add_of_le hQ hkl he h₀ h₂₃ h₂ hρ hu₀ hu₀₁ hkl'
    hr.le (hb.contDiffAt hyU) (hα.contDiffAt hyU) (β := 0) contDiffAt_const
    (.of_forall fun _ ↦ map_zero _)
    ((eventually_of_mem hyU hF).mono fun _ hz ↦ by rwa [Pi.zero_apply, add_zero])
    ((hermitianBarrierRemainder_zero_eq_of_sum_covariantDeriv_smul_ι_eq_zero hQ hkl h₀ h₂₃ hu₀
      hu₀₁ hkl' (eventually_of_mem hyU hD) v).trans_le (hηK y (interior_subset hy) v hv))

include hQ hkl he h₀ h₂₃ h₂ hρ hu₀ hu₀₁ in
/-- **The lower bound on the Hermitian part of the curvature of a forced flat limit, zeros of the
section included.** Let `0 ≤ r` and let `(b, α u₀)` solve the flat large-parameter Dirac equation
and the curvature equation `F + ⋆F = (r / 4) ω - q(√r α u₀) - η` with forcing `η` on an open set
`U`, for a unit spinor `u₀` of the canonical line, with `b` of class `C³` and `α` of class `C²` on
`U`. Let `K ⊆ U` be compact and contained in the closed ball of radius `R` about `y₀`, with
`(d δ η)(v, J v) ≤ k` for unit vectors `v` over `K`, where `k ≥ 0`. If the Hermitian part `B` of the
real curvature `F = -db` satisfies `B(v, v) ≥ m` for unit vectors `v` over the frontier of `K`, then
`B(v, v) ≥ (min m 0 - k R² / 8) ‖v‖²` for every `v` over all of `K`, whatever the size of `α`
and of `r`. -/
theorem min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_add_hodgeStar_eq_sub
    (hkl' : 1 + 1 + 2 = finrank ℝ V) (hr : 0 ≤ r) {U : Set V} (hU : IsOpen U)
    (hb : ContDiffOn ℝ 3 b U) (hα : ContDiffOn ℝ 2 α U) {η : V → ⋀[ℝ]^2 V}
    (hD : ∀ y ∈ U, ∑ k, covariantDeriv b α y (e k) • ρ (ι Q (e k)) u₀ = 0)
    (hF : ∀ y ∈ U, (alternatingFormEquiv V 2).symm (-extDeriv b y) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
      (r / 4) • J.kahlerForm -
        (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (α y • u₀)) : ⋀[ℝ]^2 V) - η y)
    {K : Set V} (hK : IsCompact K) (hKU : K ⊆ U) {y₀ : V} {R k m : ℝ}
    (hKR : K ⊆ closedBall y₀ R) (hk : 0 ≤ k)
    (hηK : ∀ y ∈ K, ∀ v ∈ sphere (0 : V) 1,
      extDeriv (o.codifferential hkl' fun z ↦ alternatingFormEquiv V 2 (η z)) y ![v, J v] ≤ k)
    (hbdry : ∀ ⦃y⦄, y ∈ frontier K → ∀ ⦃v⦄, v ∈ sphere (0 : V) 1 →
      m ≤ J.hermitianForm ((alternatingFormEquiv V 2).symm (-extDeriv b y)) v v) :
    ∀ ⦃y⦄, y ∈ K → ∀ v, (min m 0 - k * R ^ 2 / 8) * ‖v‖ ^ 2 ≤
      J.hermitianForm ((alternatingFormEquiv V 2).symm (-extDeriv b y)) v v :=
  min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_hermitianBarrierRemainder_le hQ hkl he h₀ h₂₃
    h₂ hρ hu₀ hu₀₁ hkl' hr hU hb hα (β := 0) contDiffOn_const (fun _ _ ↦ map_zero _)
    (fun y hy ↦ by rw [Pi.zero_apply, add_zero]; exact hF y hy) hK hKU hKR hk
    (fun y hy v hv ↦ (hermitianBarrierRemainder_zero_eq_of_sum_covariantDeriv_smul_ι_eq_zero hQ hkl
      h₀ h₂₃ hu₀ hu₀₁ hkl' (eventually_of_mem (hU.mem_nhds (hKU hy)) hD) v).trans_le
        (hηK y hy v hv)) hbdry

include hQ hkl he h₀ h₂₃ h₂ hρ hu₀ hu₀₁ in
/-- **The refined anti-self-dual curvature bound for a forced flat limit, zeros of the section
included.** Under the hypotheses of
`TauCeti.SeibergWitten.min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_add_hodgeStar_eq_sub`,
the anti-self-dual part `F⁻ = (F - ⋆F) / 2` of the real curvature `F = -db` satisfies

`‖F⁻‖ ≤ (r / (4 √2)) w₊ + ‖η‖ / 2 + √2 (k R² / 8 - min m 0)`,  `w₊ = max (1 - |α|²) 0`,

at every point of `K`, the zeros of `α` included. -/
theorem norm_smul_sub_hodgeStar_le_of_add_hodgeStar_eq_sub
    (hkl' : 1 + 1 + 2 = finrank ℝ V) (hr : 0 ≤ r) {U : Set V} (hU : IsOpen U)
    (hb : ContDiffOn ℝ 3 b U) (hα : ContDiffOn ℝ 2 α U) {η : V → ⋀[ℝ]^2 V}
    (hD : ∀ y ∈ U, ∑ k, covariantDeriv b α y (e k) • ρ (ι Q (e k)) u₀ = 0)
    (hF : ∀ y ∈ U, (alternatingFormEquiv V 2).symm (-extDeriv b y) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
      (r / 4) • J.kahlerForm -
        (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (α y • u₀)) : ⋀[ℝ]^2 V) - η y)
    {K : Set V} (hK : IsCompact K) (hKU : K ⊆ U) {y₀ : V} {R k m : ℝ}
    (hKR : K ⊆ closedBall y₀ R) (hk : 0 ≤ k)
    (hηK : ∀ y ∈ K, ∀ v ∈ sphere (0 : V) 1,
      extDeriv (o.codifferential hkl' fun z ↦ alternatingFormEquiv V 2 (η z)) y ![v, J v] ≤ k)
    (hbdry : ∀ ⦃y⦄, y ∈ frontier K → ∀ ⦃v⦄, v ∈ sphere (0 : V) 1 →
      m ≤ J.hermitianForm ((alternatingFormEquiv V 2).symm (-extDeriv b y)) v v) :
    ∀ ⦃y⦄, y ∈ K → ‖(2⁻¹ : ℝ) • ((alternatingFormEquiv V 2).symm (-extDeriv b y) -
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)))‖ ≤
      r / (4 * √2) * max (1 - ‖α y‖ ^ 2) 0 + ‖η y‖ / 2 + √2 * (k * R ^ 2 / 8 - min m 0) := by
  intro y hy
  have h := norm_smul_sub_hodgeStar_le_of_hermitianBarrierRemainder_le hQ hkl he h₀ h₂₃ h₂ hρ hu₀
    hu₀₁ hkl' hr hU hb hα (β := 0) contDiffOn_const (fun _ _ ↦ map_zero _)
    (fun y hy ↦ by rw [Pi.zero_apply, add_zero]; exact hF y hy) hK hKU hKR hk
    (fun y hy v hv ↦ (hermitianBarrierRemainder_zero_eq_of_sum_covariantDeriv_smul_ι_eq_zero hQ hkl
      h₀ h₂₃ hu₀ hu₀₁ hkl' (eventually_of_mem (hU.mem_nhds (hKU hy)) hD) v).trans_le
        (hηK y hy v hv)) hbdry hy
  rwa [Pi.zero_apply, norm_zero, zero_pow two_ne_zero, add_zero] at h

/-! ### Actual solutions -/

/-- **The Laplacian of the Hermitian part of the curvature, in covariant form.** Let `b` be of class
`C³` at `x`, let the field of positive spinors `Ψ` and the forcing `η` be of class `C²` at `x`, and
let the real curvature `F = -db` satisfy Taubes's curvature equation `F + ⋆F = (r / 4) ω - q(Ψ) - η`
near `x`. Then the Hermitian part `B` of `F` satisfies, for every orthonormal basis `(eᵢ)` and every
vector `v`,

`Δ (B(v, v)) = ∑ᵢ (⟪T(J v, eᵢ), eᵢ ∧ v⟫ - ⟪T(v, eᵢ), eᵢ ∧ J v⟫)`

at `x`, where `T(u, w) = q'(∇_u Ψ, ∇_w Ψ) + q'(Ψ, ∇_u ∇_w Ψ) + D²η(u, w)` is the second derivative
of `q(Ψ) + η`, written through the covariant derivative `∇ = d + i b`. -/
theorem laplacian_hermitianForm_apply_self_eq_sum (hkl' : 1 + 1 + 2 = finrank ℝ V) {x : V}
    (hb : ContDiffAt ℝ 3 b x) {Ψ : V → positiveHalfSpinors o ρ} (hΨ : ContDiffAt ℝ 2 Ψ x)
    {η : V → ⋀[ℝ]^2 V} (hη : ContDiffAt ℝ 2 η x)
    (hF : ∀ᶠ y in 𝓝 x, (alternatingFormEquiv V 2).symm (-extDeriv b y) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
      (r / 4) • J.kahlerForm - (quadraticTwoForm o ρ hkl (Ψ y) : ⋀[ℝ]^2 V) - η y)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ V) (v : V) :
    Δ (fun y ↦ J.hermitianForm ((alternatingFormEquiv V 2).symm (-extDeriv b y)) v v) x =
      ∑ i, (⟪quadraticTwoFormPolarL o ρ hkl (covariantDeriv b Ψ x (J v))
            (covariantDeriv b Ψ x (e i)) + quadraticTwoFormPolarL o ρ hkl (Ψ x)
            (covariantDeriv b (fun y ↦ covariantDeriv b Ψ y (e i)) x (J v)) +
            fderiv ℝ (fderiv ℝ η) x (J v) (e i), exteriorPower.ιMulti ℝ 2 ![e i, v]⟫ -
        ⟪quadraticTwoFormPolarL o ρ hkl (covariantDeriv b Ψ x v) (covariantDeriv b Ψ x (e i)) +
            quadraticTwoFormPolarL o ρ hkl (Ψ x)
              (covariantDeriv b (fun y ↦ covariantDeriv b Ψ y (e i)) x v) +
            fderiv ℝ (fderiv ℝ η) x v (e i), exteriorPower.ιMulti ℝ 2 ![e i, J v]⟫) := by
  set A : ⋀[ℝ]^2 V →L[ℝ] V [⋀^Fin 2]→L[ℝ] ℝ :=
    (alternatingFormEquiv V 2).toContinuousLinearEquiv.toContinuousLinearMap
  set G : V → V [⋀^Fin 2]→L[ℝ] ℝ := fun y ↦
    alternatingFormEquiv V 2 ((quadraticTwoForm o ρ hkl (Ψ y) : ⋀[ℝ]^2 V) + η y)
  have hq : ContDiffAt ℝ 2 (fun y ↦ (quadraticTwoForm o ρ hkl (Ψ y) : ⋀[ℝ]^2 V)) x :=
    contDiffAt_quadraticTwoForm_comp hkl hΨ
  have hH : ContDiffAt ℝ 2 ((fun y ↦ (quadraticTwoForm o ρ hkl (Ψ y) : ⋀[ℝ]^2 V)) + η) x :=
    hq.add hη
  have hG₂ : DifferentiableAt ℝ (fderiv ℝ G) x :=
    ((A.contDiff.contDiffAt.comp x hH).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by norm_num)
  -- The second derivative of `G`, through the covariant derivative.
  have hT (u w : V) : fderiv ℝ (fderiv ℝ G) x u w = alternatingFormEquiv V 2
      (quadraticTwoFormPolarL o ρ hkl (covariantDeriv b Ψ x u) (covariantDeriv b Ψ x w) +
        quadraticTwoFormPolarL o ρ hkl (Ψ x)
          (covariantDeriv b (fun y ↦ covariantDeriv b Ψ y w) x u) +
        fderiv ℝ (fderiv ℝ η) x u w) := by
    have h := A.fderiv_fderiv_comp_apply hH u w
    rw [fderiv_fderiv_add hq hη, _root_.add_apply, _root_.add_apply,
      fderiv_fderiv_quadraticTwoForm_comp_apply o hkl hΨ (hb.differentiableAt (by norm_num))] at h
    simpa only [A, G, Pi.add_apply, ContinuousLinearEquiv.coe_coe,
      LinearEquiv.coe_toContinuousLinearEquiv'] using h
  rw [laplacian_hermitianForm_apply_self_eq_extDeriv_codifferential hkl hkl' hb hF v,
    o.extDeriv_codifferential_apply_pair e hkl' hG₂]
  simp only [hT, alternatingFormEquiv_apply]

include hQ hρ in
/-- The pairing of the polarization `q'(A, Bₖ)` with the two-vectors `eₖ ∧ v`, summed over an
orthonormal basis `(eₖ)`: if `∑ₖ c(eₖ) Bₖ = 0` and `∑ₖ ⟪eₖ, v⟫ Bₖ = C`, then
`∑ₖ ⟪q'(A, Bₖ), eₖ ∧ v⟫ = Im ⟪A, C⟫ / 2`. For `Bₖ = ∇_{eₖ} Ψ` the first condition is the Dirac
equation and `C = ∇_v Ψ`. -/
private theorem sum_inner_quadraticTwoFormPolarL_ιMulti_eq {κ : Type*} [Fintype κ]
    (e : OrthonormalBasis κ ℝ V) (v : V) (A C : positiveHalfSpinors o ρ)
    {B : κ → positiveHalfSpinors o ρ} (hD : ∑ k, ρ (ι Q (e k)) (B k : W) = 0)
    (hC : ∑ k, ⟪e k, v⟫ • (B k : W) = C) :
    ∑ k, ⟪quadraticTwoFormPolarL o ρ hkl A (B k), exteriorPower.ιMulti ℝ 2 ![e k, v]⟫ =
      (⟪A, C⟫_ℂ).im / 2 := by
  have h1 (k : κ) : ⟪quadraticTwoFormPolarL o ρ hkl A (B k),
      exteriorPower.ιMulti ℝ 2 ![e k, v]⟫ =
      (⟪A, cliffordRestriction o ρ (exteriorPower.ιMulti ℝ 2 ![e k, v]) (B k)⟫_ℂ).re / 2 := by
    rw [quadraticTwoFormPolarL_apply, quadraticTwoFormPolar_comm,
      inner_quadraticTwoFormPolar_eq_re_inner o hQ hkl hρ]
  -- `∑ₖ C(i (eₖ ∧ v)) Bₖ = i (-c(v) ∑ₖ c(eₖ) Bₖ - ∑ₖ ⟪eₖ, v⟫ Bₖ) = -i C`.
  have h2 : ∑ k, cliffordRestriction o ρ (exteriorPower.ιMulti ℝ 2 ![e k, v]) (B k) =
      -(I • C) := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, coe_cliffordRestriction_apply, bivectorExterior_apply_ιMulti,
      ← Finset.smul_sum, CliffordAlgebra.sum_bivector_apply_eq ρ hQ e v, hD, hC, map_zero,
      neg_zero, zero_sub, Submodule.coe_neg, Submodule.coe_smul, smul_neg]
  rw [Finset.sum_congr rfl fun k _ ↦ h1 k, ← Finset.sum_div, ← Complex.re_sum, ← inner_sum, h2,
    inner_neg_right, inner_smul_right]
  simp

/-- The forcing `η` of the curvature equation `F + ⋆F = (r / 4) ω - q(Ψ) - η` is as regular as the
curvature and the spinor: of class `C²` at `x` when `b` is of class `C³` and `Ψ` of class `C²`
there. -/
private theorem contDiffAt_of_add_hodgeStar_eq {x : V} (hb : ContDiffAt ℝ 3 b x)
    {Ψ : V → positiveHalfSpinors o ρ} (hΨ : ContDiffAt ℝ 2 Ψ x) {η : V → ⋀[ℝ]^2 V}
    (hF : ∀ᶠ y in 𝓝 x, (alternatingFormEquiv V 2).symm (-extDeriv b y) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
      (r / 4) • J.kahlerForm - (quadraticTwoForm o ρ hkl (Ψ y) : ⋀[ℝ]^2 V) - η y) :
    ContDiffAt ℝ 2 η x := by
  have hX := contDiffAt_alternatingFormEquiv_symm_neg_extDeriv hb (r := 2) (by norm_num)
  have hX' := (o.hodgeStar hkl).toContinuousLinearMap.contDiff.contDiffAt.comp x hX
  refine (((contDiffAt_const (c := (r / 4) • J.kahlerForm)).sub
    (contDiffAt_quadraticTwoForm_comp hkl hΨ)).sub (hX.add hX')).congr_of_eventuallyEq ?_
  filter_upwards [hF] with y hy
  simp only [Function.comp_apply, LinearMap.coe_toContinuousLinearMap',
    LinearEquiv.coe_toLinearMap, hy]
  abel

/-- The flat Dirac equation `∑ₖ c(eₖ) ∇_{eₖ} Ψ = 0` near `x`, for a field `Ψ` of positive spinors
of class `C²` at `x`, holds at `x` (`h.1`) together with its covariant derivative along every `u`,
`∑ₖ c(eₖ) ∇_u ∇_{eₖ} Ψ = 0` (`h.2`). -/
private theorem sum_ι_covariantDeriv_eq_zero_of_flatDirac_eq_zero {x : V}
    (hb : DifferentiableAt ℝ b x) {Ψ : V → positiveHalfSpinors o ρ} (hΨ : ContDiffAt ℝ 2 Ψ x)
    (hD : flatDirac ρ b (fun y ↦ (Ψ y : W)) =ᶠ[𝓝 x] 0) {κ : Type*} [Fintype κ]
    (e : OrthonormalBasis κ ℝ V) :
    ∑ k, ρ (ι Q (e k)) (covariantDeriv b Ψ x (e k) : W) = 0 ∧
      ∀ u, ∑ k, ρ (ι Q (e k))
        (covariantDeriv b (fun y ↦ covariantDeriv b Ψ y (e k)) x u : W) = 0 := by
  set L : positiveHalfSpinors o ρ →L[ℂ] W := (positiveHalfSpinors o ρ).subtypeL
  have hΨ₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ Ψ y :=
    (hΨ.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hΨ₂ : DifferentiableAt ℝ (fderiv ℝ Ψ) x :=
    (hΨ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hψ : ContDiffAt ℝ 2 (fun y ↦ L (Ψ y)) x :=
    (L.restrictScalars ℝ).contDiff.contDiffAt.comp x hΨ
  have hψ₂ : DifferentiableAt ℝ (fderiv ℝ fun y ↦ L (Ψ y)) x :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  -- The field `Ψ`, read in `W` through the inclusion `L`, solves the Dirac equation near `x`.
  have hD' : flatDirac ρ b (fun y ↦ L (Ψ y)) =ᶠ[𝓝 x] 0 := hD
  have hDf : flatDirac ρ b (fun y ↦ L (Ψ y)) =
      fun y ↦ ∑ k, ρ (ι Q (e k)) (covariantDeriv b (fun z ↦ L (Ψ z)) y (e k)) :=
    funext (flatDirac_eq_sum ρ e b _)
  refine ⟨?_, fun u ↦ ?_⟩
  · have h := congrFun hDf x
    rw [Finset.sum_congr rfl fun k _ ↦ by
      rw [covariantDeriv_continuousLinearMap_comp L hΨ₁.self_of_nhds]] at h
    exact h.symm.trans hD'.self_of_nhds
  · have h := covariantDeriv_sum_apply (b := b) (fun k ↦ ρ (ι Q (e k)))
      (g := fun k y ↦ covariantDeriv b (fun z ↦ L (Ψ z)) y (e k))
      (fun k ↦ differentiableAt_covariantDeriv_apply (hψ.differentiableAt (by norm_num)) hψ₂ hb
        (e k)) u
    rw [← hDf, covariantDeriv_eq_zero_of_eventuallyEq hD', Finset.sum_congr rfl fun k _ ↦ by
      rw [covariantDeriv_covariantDeriv_continuousLinearMap_comp L hΨ₁ hΨ₂ hb]] at h
    exact h.symm.trans rfl

/-- Contracting the covariant derivatives along an orthonormal basis with a vector `w` gives the
covariant derivative along `w`: `∑ₖ ⟪eₖ, w⟫ ∇_{eₖ} Ψ = ∇_w Ψ` (`h.1`) and
`∑ₖ ⟪eₖ, w⟫ ∇_u ∇_{eₖ} Ψ = ∇_u ∇_w Ψ` (`h.2`), read in `W`. -/
private theorem sum_inner_smul_covariantDeriv_eq {x : V} (hb : DifferentiableAt ℝ b x)
    {Ψ : V → positiveHalfSpinors o ρ} (hΨ : ContDiffAt ℝ 2 Ψ x) {κ : Type*} [Fintype κ]
    (e : OrthonormalBasis κ ℝ V) (w : V) :
    ∑ k, ⟪e k, w⟫ • (covariantDeriv b Ψ x (e k) : W) = covariantDeriv b Ψ x w ∧
      ∀ u, ∑ k, ⟪e k, w⟫ • (covariantDeriv b (fun y ↦ covariantDeriv b Ψ y (e k)) x u : W) =
        covariantDeriv b (fun y ↦ covariantDeriv b Ψ y w) x u := by
  refine ⟨?_, fun u ↦ ?_⟩
  · conv_rhs => rw [← e.sum_repr' w]
    simp [map_sum, map_smul]
  · -- `y ↦ ∇_w Ψ (y)` is the combination `∑ₖ ⟪eₖ, w⟫ ∇_{eₖ} Ψ` with constant coefficients.
    have h : (fun y ↦ covariantDeriv b Ψ y w) = fun y ↦ ∑ k,
        ((⟪e k, w⟫ : ℂ) • (1 : Module.End ℂ (positiveHalfSpinors o ρ)))
          (covariantDeriv b Ψ y (e k)) := by
      funext y
      conv_lhs => rw [← e.sum_repr' w]
      simp [map_sum, map_smul, Complex.coe_smul]
    rw [h, covariantDeriv_sum_apply _ (fun k ↦ differentiableAt_covariantDeriv_apply
      (hΨ.differentiableAt (by norm_num))
      ((hΨ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)) hb (e k)) u]
    simp [Complex.coe_smul]

include hQ hρ in
/-- **The barrier identity for solutions of the Dirac equation.** Let the field `Ψ` of positive
spinors solve the flat Dirac equation `∑ₖ c(eₖ) ∇_{eₖ} Ψ = 0` near `x`, and let the real curvature
`F = -db` satisfy Taubes's curvature equation `F + ⋆F = (r / 4) ω - q(Ψ) - η` near `x`, with `b`
of class `C³` and `Ψ` of class `C²` at `x`. Then the Hermitian part `B` of `F` satisfies, for
every vector `v`,

`Δ (B(v, v)) = (|Ψ|² / 2) B(v, v) + Im ⟪∇_{J v} Ψ, ∇_v Ψ⟫ + (d δ η)(v, J v)`

at `x`, where `δ` is the codifferential of the forms representing `η`. The spinor need not lie on
the canonical line, and no second derivative of `Ψ` remains. -/
theorem laplacian_hermitianForm_apply_self_eq_of_flatDirac_eq_zero
    (hkl' : 1 + 1 + 2 = finrank ℝ V) {x : V} (hb : ContDiffAt ℝ 3 b x)
    {Ψ : V → positiveHalfSpinors o ρ} (hΨ : ContDiffAt ℝ 2 Ψ x) {η : V → ⋀[ℝ]^2 V}
    (hD : flatDirac ρ b (fun y ↦ (Ψ y : W)) =ᶠ[𝓝 x] 0)
    (hF : ∀ᶠ y in 𝓝 x, (alternatingFormEquiv V 2).symm (-extDeriv b y) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
      (r / 4) • J.kahlerForm - (quadraticTwoForm o ρ hkl (Ψ y) : ⋀[ℝ]^2 V) - η y)
    (v : V) :
    Δ (fun y ↦ J.hermitianForm ((alternatingFormEquiv V 2).symm (-extDeriv b y)) v v) x =
      ‖Ψ x‖ ^ 2 / 2 * J.hermitianForm ((alternatingFormEquiv V 2).symm (-extDeriv b x)) v v +
        (⟪covariantDeriv b Ψ x (J v), covariantDeriv b Ψ x v⟫_ℂ).im +
        extDeriv (o.codifferential hkl' fun y ↦ alternatingFormEquiv V 2 (η y)) x ![v, J v] := by
  set e := stdOrthonormalBasis ℝ V
  have hb₁ : DifferentiableAt ℝ b x := hb.differentiableAt (by norm_num)
  have hη := contDiffAt_of_add_hodgeStar_eq hkl hb hΨ hF
  obtain ⟨hD₀, hD₁⟩ := sum_ι_covariantDeriv_eq_zero_of_flatDirac_eq_zero hb₁ hΨ hD e
  -- The forcing term in the frame.
  set A : ⋀[ℝ]^2 V →L[ℝ] V [⋀^Fin 2]→L[ℝ] ℝ :=
    (alternatingFormEquiv V 2).toContinuousLinearEquiv.toContinuousLinearMap
  have hAη : DifferentiableAt ℝ (fderiv ℝ fun y ↦ alternatingFormEquiv V 2 (η y)) x :=
    ((A.contDiff.contDiffAt.comp x hη).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by norm_num)
  have hη₂ (u w : V) : fderiv ℝ (fderiv ℝ fun y ↦ alternatingFormEquiv V 2 (η y)) x u w =
      alternatingFormEquiv V 2 (fderiv ℝ (fderiv ℝ η) x u w) := by
    simpa only [A, ContinuousLinearEquiv.coe_coe, LinearEquiv.coe_toContinuousLinearEquiv'] using
      A.fderiv_fderiv_comp_apply hη u w
  have hδη := o.extDeriv_codifferential_apply_pair e hkl' hAη v (J v)
  simp only [hη₂, alternatingFormEquiv_apply] at hδη
  -- The first-order terms pair to `Im ⟪∇_{J v} Ψ, ∇_v Ψ⟫ / 2` and `Im ⟪∇_v Ψ, ∇_{J v} Ψ⟫ / 2`, the
  -- second-order terms to `Im ⟪Ψ, ∇_{J v} ∇_v Ψ⟫ / 2` and `Im ⟪Ψ, ∇_v ∇_{J v} Ψ⟫ / 2`.
  rw [laplacian_hermitianForm_apply_self_eq_sum hkl hkl' hb hΨ hη hF e v,
    J.hermitianForm_alternatingFormEquiv_symm_apply_self]
  simp only [inner_add_left, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sum_inner_quadraticTwoFormPolarL_ιMulti_eq hQ hkl hρ e v _ _ hD₀
      (sum_inner_smul_covariantDeriv_eq hb₁ hΨ e v).1,
    sum_inner_quadraticTwoFormPolarL_ιMulti_eq hQ hkl hρ e (J v) _ _ hD₀
      (sum_inner_smul_covariantDeriv_eq hb₁ hΨ e (J v)).1,
    sum_inner_quadraticTwoFormPolarL_ιMulti_eq hQ hkl hρ e v _ _ (hD₁ (J v))
      ((sum_inner_smul_covariantDeriv_eq hb₁ hΨ e v).2 (J v)),
    sum_inner_quadraticTwoFormPolarL_ιMulti_eq hQ hkl hρ e (J v) _ _ (hD₁ v)
      ((sum_inner_smul_covariantDeriv_eq hb₁ hΨ e (J v)).2 v)]
  -- The commutator of the covariant derivatives is the curvature:
  -- `∇_v ∇_{J v} - ∇_{J v} ∇_v = i db(v, J v)`.
  have hc : covariantDeriv b (fun y ↦ covariantDeriv b Ψ y v) x (J v) =
      covariantDeriv b (fun y ↦ covariantDeriv b Ψ y (J v)) x v -
        extDeriv b x ![v, J v] • I • Ψ x := by
    rw [← covariantDeriv_sub_swap hΨ hb₁ v (J v)]
    abel
  have h1 : (⟪covariantDeriv b Ψ x v, covariantDeriv b Ψ x (J v)⟫_ℂ).im =
      -(⟪covariantDeriv b Ψ x (J v), covariantDeriv b Ψ x v⟫_ℂ).im := by
    rw [← inner_conj_symm, Complex.conj_im]
  have h2 : (⟪Ψ x, extDeriv b x ![v, J v] • I • Ψ x⟫_ℂ).im =
      extDeriv b x ![v, J v] * ‖Ψ x‖ ^ 2 := by
    rw [← Complex.coe_smul, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  rw [hc, inner_sub_right, Complex.sub_im, h1, h2, hδη, Finset.sum_sub_distrib, _root_.neg_apply]
  ring

include hQ hρ in
/-- **The lower bound on the Hermitian part of the curvature at solutions of the Dirac equation.**
Let the field `Ψ` of positive spinors solve the flat Dirac equation `∑ₖ c(eₖ) ∇_{eₖ} Ψ = 0` on an
open set `U`, and let the real curvature `F = -db` satisfy `F + ⋆F = (r / 4) ω - q(Ψ) - η` there,
with `b` of class `C³` and `Ψ` of class `C²` on `U`. Let `K ⊆ U` be compact and contained in
the closed ball of radius `R₀` about `y₀`, and suppose that
`Im ⟪∇_{J v} Ψ, ∇_v Ψ⟫ + (d δ η)(v, J v) ≤ k` for unit vectors `v` over `K`, where `k ≥ 0`. If the
Hermitian part `B` of `F` satisfies `B(v, v) ≥ m` for unit vectors `v` over the frontier of `K`,
then `B(v, v) ≥ (min m 0 - k R₀² / 8) ‖v‖²` for every `v` over all of `K`, the zeros of `Ψ`
included. -/
theorem min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_flatDirac_eq_zero
    (hkl' : 1 + 1 + 2 = finrank ℝ V) {U : Set V} (hU : IsOpen U) (hb : ContDiffOn ℝ 3 b U)
    {Ψ : V → positiveHalfSpinors o ρ} (hΨ : ContDiffOn ℝ 2 Ψ U) {η : V → ⋀[ℝ]^2 V}
    (hD : ∀ y ∈ U, flatDirac ρ b (fun z ↦ (Ψ z : W)) y = 0)
    (hF : ∀ y ∈ U, (alternatingFormEquiv V 2).symm (-extDeriv b y) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
      (r / 4) • J.kahlerForm - (quadraticTwoForm o ρ hkl (Ψ y) : ⋀[ℝ]^2 V) - η y)
    {K : Set V} (hK : IsCompact K) (hKU : K ⊆ U) {y₀ : V} {R₀ k m : ℝ}
    (hKR : K ⊆ closedBall y₀ R₀) (hk : 0 ≤ k)
    (hRK : ∀ y ∈ K, ∀ v ∈ sphere (0 : V) 1,
      (⟪covariantDeriv b Ψ y (J v), covariantDeriv b Ψ y v⟫_ℂ).im +
        extDeriv (o.codifferential hkl' fun z ↦ alternatingFormEquiv V 2 (η z)) y ![v, J v] ≤ k)
    (hbdry : ∀ ⦃y⦄, y ∈ frontier K → ∀ ⦃v⦄, v ∈ sphere (0 : V) 1 →
      m ≤ J.hermitianForm ((alternatingFormEquiv V 2).symm (-extDeriv b y)) v v) :
    ∀ ⦃y⦄, y ∈ K → ∀ v, (min m 0 - k * R₀ ^ 2 / 8) * ‖v‖ ^ 2 ≤
      J.hermitianForm ((alternatingFormEquiv V 2).symm (-extDeriv b y)) v v := by
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ (Fact.out : finrank ℝ V = 4)
  have hF₂ := contDiffOn_alternatingFormEquiv_symm_neg_extDeriv hU hb (r := 2) (by norm_num)
  have h8 : 2 * (finrank ℝ V : ℝ) = 8 := by
    rw [(Fact.out : finrank ℝ V = 4)]
    norm_num
  -- Each `B(v, v)` is a supersolution of `Δ - |Ψ|² / 2` up to the source `k`, by the barrier
  -- identity; the potential `|Ψ|² / 2` is nonnegative and vanishes at the zeros of `Ψ`.
  have key := J.min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_laplacian_le_mul_add
    (c := fun y ↦ ‖Ψ y‖ ^ 2 / 2) hK hKR hk (hF₂.continuousOn.mono hKU)
    (fun y hy _ _ _ _ ↦ hF₂.contDiffAt (hU.mem_nhds (hKU (interior_subset hy))))
    (fun _ _ _ _ _ _ ↦ by positivity) (fun y hy v hv _ _ ↦ by
      have hyU : U ∈ 𝓝 y := hU.mem_nhds (hKU (interior_subset hy))
      refine ⟨fun _ ↦ v, rfl, Eventually.of_forall fun _ ↦ hv, contDiffAt_const, ?_⟩
      rw [laplacian_hermitianForm_apply_self_eq_of_flatDirac_eq_zero hQ hkl hρ hkl'
        (hb.contDiffAt hyU) (hΨ.contDiffAt hyU) (eventually_of_mem hyU hD)
        (eventually_of_mem hyU hF) v]
      linarith [hRK y (interior_subset hy) v hv]) hbdry
  intro y hy v
  simpa only [h8] using key hy v

end FourDimensional

end TauCeti.SeibergWitten
