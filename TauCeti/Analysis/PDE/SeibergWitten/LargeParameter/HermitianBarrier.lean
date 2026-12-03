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
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.ClosedForm

/-!
# The Laplacian of the Hermitian part of the curvature, and a barrier for flat limits

Let `V = ℂ_base × ℂ_normal` be flat four-space with a constant orthogonal complex structure `J`
and Kähler form `ω`, and let `(b, α u₀)` solve the flat large-parameter Seiberg–Witten equations
of `TauCeti.Analysis.PDE.SeibergWitten.FlatLimit`, with `u₀` a constant unit spinor on the
canonical line and real curvature `F = -db`:

`∑ₖ c(eₖ) ∇_{eₖ}(α u₀) = 0`,  `F + ⋆F = (r / 4) ω - q(√r α u₀)`.

The Hermitian part `B(v, v) = F(v, J v)` of `F` (`TauCeti.AlmostComplexStructure.hermitianForm`)
has least eigenvalue `⟪ω, F⟫ / 2 - |F⁻| / √2`, so a lower bound on `B` bounds the anti-self-dual
curvature; for solutions at large `r` this is Taubes's refined curvature estimate. The minimum
principle for the least eigenvalue of `B` (Hamilton's maximum principle for symmetric tensors)
gives such a bound from a differential inequality for `B` at its eigenvectors. This file proves
that inequality, as an identity, in the flat model:

`Δ (B(v, v)) = (r / 2) |α|² B(v, v) - r |∇_v α|²`

for every vector `v` (`TauCeti.SeibergWitten.laplacian_hermitianForm_apply_self_eq`). Since
`r |∇_v α|² ≥ 0`, the function `B(v, v)` is a supersolution of `Δ - (r / 2) |α|²`, and the minimum
principle for the Hermitian part of a field of two-forms (in
`TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.MinimumPrinciple`) gives, over every compact
set `K`, `B ≥ min m 0` on unit vectors if `B ≥ m` on unit vectors over the frontier of `K`
(`TauCeti.SeibergWitten.min_mul_norm_sq_le_hermitianForm_apply_self_of_add_hodgeStar_eq`).

The identity combines three facts.

* **The curvature is a closed `(1,1)`-form.** The curvature equation makes `F` invariant under `J`
  (`TauCeti.SeibergWitten.extDeriv_apply_apply_eq_of_add_hodgeStar_eq_smul`) with trace
  `∑ᵢ F(fᵢ, J fᵢ) = r (1 - |α|²) / 2`
  (`TauCeti.SeibergWitten.sum_extDeriv_apply_eq_of_add_hodgeStar_eq_sub_quadraticTwoForm`), and it
  is closed. For such a form the flat Kähler identity gives
  `Δ (F(v, J v)) = (D² tr F(v, v) + D² tr F(J v, J v)) / 2`
  (`TauCeti.AlmostComplexStructure.laplacian_apply_eq_of_extDeriv_eq_zero`).
* **The section is holomorphic.** The Dirac equation on the canonical line is `∂bar_a α = 0`
  (`TauCeti.SeibergWitten.sum_covariantDeriv_smul_ι_apply_eq_zero_iff`), that is
  `∇_{J w} α = i ∇_w α`. With the curvature of `∇`, `∇_v ∇_w - ∇_w ∇_v = i db(v, w)`
  (`TauCeti.SeibergWitten.covariantDeriv_sub_swap`), this gives
  `∇_v ∇_v α + ∇_{J v} ∇_{J v} α = db(v, J v) α` and `|∇_{J v} α| = |∇_v α|`, so
  `D² |α|² (v, v) + D² |α|² (J v, J v) = 4 |∇_v α|² + 2 db(v, J v) |α|²`
  (`TauCeti.SeibergWitten.fderiv_fderiv_norm_sq_add_eq_of_covariantDBar_eq_zero`).
* Substituting the trace `r (1 - |α|²) / 2` gives the identity.

The model is the leading order of Taubes's equations near a point at large `r`: the spinor has no
component `β` off the canonical line, `J` is constant, and there is no background curvature or
forcing. At the zeros of `α` the coefficient `(r / 2) |α|²`
vanishes, so the identity gives no strict inequality there, and a minimum principle needing a
positive potential gives nothing. The weak minimum principle for a nonnegative potential (the
theorem `min_mul_norm_sq_le_hermitianForm_apply_self_of_laplacian_add_fderiv_le_mul` in the
namespace `TauCeti.AlmostComplexStructure`), proved with an exponential barrier, covers them, so the
lower bound holds over every compact set, zeros of `α` included.

**Actual solutions.** In a flat chart with constant `J`, let the real curvature `F = -db` satisfy
the curvature equation `F + ⋆F = (r / 4) ω - q(Ψ) - η` for a field `Ψ` of positive spinors, such
as `√r (α u₀ + β)` with `β` off the canonical line, and a forcing `η`. Then `F` need not be
`J`-invariant, and the identity above is replaced by the following. A closed two-form in dimension
four has `ΔF = -d δ (F + ⋆F)`
(`Orientation.laplacian_eq_neg_extDeriv_codifferential_of_add_formHodgeStar_eq`), and the constant
`(r / 4) ω` has no codifferential, so

`Δ (B(v, v)) = (d δ (q(Ψ) + η))(v, J v)`

(`TauCeti.SeibergWitten.laplacian_hermitianForm_apply_self_eq_extDeriv_codifferential`). In an
orthonormal basis `(eᵢ)`, with the second derivative of `q(Ψ)` written through the covariant
derivative (`TauCeti.SeibergWitten.fderiv_fderiv_quadraticTwoForm_comp_apply`), this reads

`Δ (B(v, v)) = ∑ᵢ (⟪T(J v, eᵢ), eᵢ ∧ v⟫ - ⟪T(v, eᵢ), eᵢ ∧ J v⟫)`,

`T(u, w) = q'(∇_u Ψ, ∇_w Ψ) + q'(Ψ, ∇_u ∇_w Ψ) + D²η(u, w)`

(`TauCeti.SeibergWitten.laplacian_hermitianForm_apply_self_eq_sum`). Simplifying the right side by
the Dirac and Weitzenböck equations into a differential inequality at the eigenvectors of the least
eigenvalue of `B`, and the terms from a nonconstant `J` and a background connection on a manifold,
are not treated here.

## Main results

* `TauCeti.SeibergWitten.fderiv_fderiv_norm_sq_add_eq_of_covariantDBar_eq_zero`: the second
  derivatives of `|α|²` along `v` and `J v` for a section with `∂bar_a α = 0`.
* `TauCeti.SeibergWitten.laplacian_hermitianForm_apply_self_eq`: the barrier identity for the
  Hermitian part of the curvature of a flat limit.
* `TauCeti.SeibergWitten.min_mul_norm_sq_le_hermitianForm_apply_self_of_add_hodgeStar_eq`: the
  resulting lower bound over every compact set, zeros of `α` included.
* `TauCeti.SeibergWitten.laplacian_hermitianForm_apply_self_eq_extDeriv_codifferential`,
  `TauCeti.SeibergWitten.laplacian_hermitianForm_apply_self_eq_sum`: the Laplacian of the
  Hermitian part of the curvature of an actual solution in a flat chart.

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

/-- **Second derivatives of `|α|²` for a holomorphic section.** If `∂bar_a α = 0` near `x`, for a
section `α` that is `C²` at `x` and a connection form `b` differentiable at `x`, then along every
vector `v`,

`D² |α|² (v, v) + D² |α|² (J v, J v) = 4 |∇_v α|² + 2 db(v, J v) |α|²`.

Holomorphicity gives `∇_{J v} ∇_{J v} α = -∇_v ∇_v α + db(v, J v) α` through the curvature of
the covariant derivative. -/
theorem fderiv_fderiv_norm_sq_add_eq_of_covariantDBar_eq_zero (hα : ContDiffAt ℝ 2 α x)
    (hb : DifferentiableAt ℝ b x) (hdbar : ∀ᶠ y in 𝓝 x, covariantDBar J b α y = 0) (v : V) :
    fderiv ℝ (fderiv ℝ fun y ↦ ‖α y‖ ^ 2) x v v +
        fderiv ℝ (fderiv ℝ fun y ↦ ‖α y‖ ^ 2) x (J v) (J v) =
      4 * ‖covariantDeriv b α x v‖ ^ 2 + 2 * extDeriv b x ![v, J v] * ‖α x‖ ^ 2 := by
  have hα₁ : DifferentiableAt ℝ α x := hα.differentiableAt (by norm_num)
  have hα₂ : DifferentiableAt ℝ (fderiv ℝ α) x :=
    (hα.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  -- Near `x`, `∇_{J v} α = i ∇_v α`, so the outer derivatives of `∇_{J v} α` are `i` times those
  -- of `∇_v α`.
  have hJv : (fun y ↦ covariantDeriv b α y (J v)) =ᶠ[𝓝 x]
      fun y ↦ (I • ContinuousLinearMap.id ℂ ℂ) (covariantDeriv b α y v) :=
    hdbar.mono fun y hy ↦ by simp [(covariantDBar_eq_zero_iff J b α y).1 hy v]
  have hout (u : V) : covariantDeriv b (fun y ↦ covariantDeriv b α y (J v)) x u =
      I * covariantDeriv b (fun y ↦ covariantDeriv b α y v) x u := by
    rw [covariantDeriv_congr_of_eventuallyEq hJv, covariantDeriv_continuousLinearMap_comp _
      (differentiableAt_covariantDeriv_apply hα₁ hα₂ hb v)]
    simp
  have hswap := covariantDeriv_sub_swap hα hb v (J v)
  rw [hout] at hswap
  have hJJ : covariantDeriv b (fun y ↦ covariantDeriv b α y (J v)) x (J v) =
      -covariantDeriv b (fun y ↦ covariantDeriv b α y v) x v + extDeriv b x ![v, J v] * α x := by
    rw [hout]
    simp only [real_smul, smul_eq_mul] at hswap
    linear_combination (-I) * hswap +
      (covariantDeriv b (fun y ↦ covariantDeriv b α y v) x v -
        extDeriv b x ![v, J v] * α x) * I_sq
  have hnorm : ‖covariantDeriv b α x (J v)‖ = ‖covariantDeriv b α x v‖ := by
    rw [(covariantDBar_eq_zero_iff J b α x).1 hdbar.self_of_nhds v, norm_mul, norm_I, one_mul]
  rw [fderiv_fderiv_norm_sq_apply_self hα hb, fderiv_fderiv_norm_sq_apply_self hα hb, hJJ,
    hnorm]
  have hre (c : ℝ) (z : ℂ) : ((c : ℂ) * z * starRingEnd ℂ z).re = c * ‖z‖ ^ 2 := by
    rw [mul_assoc, mul_conj, re_ofReal_mul, normSq_eq_norm_sq, ofReal_re]
  simp only [RCLike.inner_apply, add_mul, neg_mul, add_re, neg_re, hre]
  ring

omit [FiniteDimensional ℝ V] in
/-- A function equal near `x` to `c (|α|² - 1)`, for `α` of class `C²` at `x`, has second
derivative `c D² |α|²` at `x`. -/
private theorem fderiv_fderiv_apply_self_of_eventuallyEq {τ : V → ℝ} (hα : ContDiffAt ℝ 2 α x)
    {c : ℝ} (hτ : τ =ᶠ[𝓝 x] fun y ↦ c * (‖α y‖ ^ 2 - 1)) (u : V) :
    fderiv ℝ (fderiv ℝ τ) x u u = c * fderiv ℝ (fderiv ℝ fun y ↦ ‖α y‖ ^ 2) x u u := by
  have hN : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun y ↦ ‖α y‖ ^ 2) y :=
    (hα.eventually (by simp)).mono fun y hy ↦ (hy.differentiableAt (by norm_num)).norm_sq ℝ
  have hN₂ : DifferentiableAt ℝ (fderiv ℝ fun y ↦ ‖α y‖ ^ 2) x :=
    ((hα.norm_sq ℝ).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h : fderiv ℝ τ =ᶠ[𝓝 x] fun y ↦ c • fderiv ℝ (fun y ↦ ‖α y‖ ^ 2) y := by
    filter_upwards [hτ.eventuallyEq_nhds, hN] with y hy hNy
    rw [hy.fderiv_eq, fderiv_const_mul (hNy.sub_const 1), fderiv_sub_const]
  rw [h.fderiv_eq, fderiv_fun_const_smul hN₂, smul_apply, smul_apply, smul_eq_mul]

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
  have hJ := AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂₃
  have hu₀' : (u₀ : W) ≠ 0 := by
    have hu : u₀ ≠ 0 := by
      rintro rfl
      simp at hu₀₁
    simpa using hu
  have hB (y : V) : J.hermitianForm ((alternatingFormEquiv V 2).symm (-extDeriv b y)) v v =
      -extDeriv b y ![v, J v] := by
    rw [AlmostComplexStructure.hermitianForm_apply_self, inner_alternatingFormEquiv_symm_ιMulti,
      _root_.neg_apply]
  have hneg := congrFun (laplacian_neg (f := fun y ↦ extDeriv b y ![v, J v])) x
  simp only [Pi.neg_def] at hneg
  simp only [hB, hneg]
  -- The curvature `db` is a closed `J`-invariant form whose trace is `r (|α|² - 1) / 2`.
  have hb₁ : DifferentiableAt ℝ b x := hb.differentiableAt (by norm_num)
  have hdb : ContDiffAt ℝ 2 (extDeriv b) x := contDiffAt_extDeriv hb (by norm_num)
  have hddb : ∀ᶠ y in 𝓝 x, extDeriv (extDeriv b) y = 0 :=
    (hb.eventually (by simp)).mono fun y hy ↦
      extDeriv_extDeriv_apply hy (by simp [show (2 : WithTop ℕ∞) ≤ 3 by norm_num])
  have hω := AlmostComplexStructure.hodgeStar_kahlerForm h₀ h₂₃ hkl he
  have hP (y : V) : cliffordProjection o ρ J.kahlerForm (α y • u₀) = α y • u₀ := by
    rw [map_smul, hu₀]
  have hdbJ : ∀ᶠ y in 𝓝 x, ∀ p q, extDeriv b y ![J p, J q] = extDeriv b y ![p, q] :=
    hF.mono fun y hy ↦ extDeriv_apply_apply_eq_of_add_hodgeStar_eq_smul hkl he h₀ h₂₃
      ((add_hodgeStar_eq_sub_quadraticTwoForm_iff hQ hkl hω h₂ hρ hr (hP y) _).1 hy)
  have htr : (fun y ↦ ∑ i, extDeriv b y ![e i, J (e i)]) =ᶠ[𝓝 x]
      fun y ↦ r / 2 * (‖α y‖ ^ 2 - 1) :=
    hF.mono fun y hy ↦ sum_extDeriv_apply_eq_of_add_hodgeStar_eq_sub_quadraticTwoForm hkl he h₀
      h₂₃ hQ h₂ hρ hu₀ hu₀₁ e hr hy
  -- The holomorphicity of `α`.
  have hdbar : ∀ᶠ y in 𝓝 x, covariantDBar J b α y = 0 :=
    hD.mono fun y hy ↦ (sum_covariantDeriv_smul_ι_apply_eq_zero_iff hQ hJ hu₀ hu₀' b α y).1 hy
  rw [AlmostComplexStructure.laplacian_apply_eq_of_extDeriv_eq_zero hJ hdb hddb hdbJ e v,
    fderiv_fderiv_apply_self_of_eventuallyEq hα htr,
    fderiv_fderiv_apply_self_of_eventuallyEq hα htr]
  have h := fderiv_fderiv_norm_sq_add_eq_of_covariantDBar_eq_zero hα hb₁ hdbar v
  linear_combination (-(r / 4)) * h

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
  set L := ((alternatingFormEquiv V 2).symm : (V [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] ⋀[ℝ]^2 V)
    |>.toContinuousLinearMap
  have hF₂ : ContDiffOn ℝ 2 (fun y ↦ (alternatingFormEquiv V 2).symm (-extDeriv b y)) U :=
    L.contDiff.comp_contDiffOn (contDiffOn_extDeriv hb hU (by norm_num)).neg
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

/-! ### Actual solutions -/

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
    rw [AlmostComplexStructure.hermitianForm_apply_self, inner_alternatingFormEquiv_symm_ιMulti,
      Function.comp_apply, ContinuousAlternatingMap.apply_apply]
  rw [hB, hF₂.laplacian_CLM_comp_left, Function.comp_apply,
    o.laplacian_eq_neg_extDeriv_codifferential_of_add_formHodgeStar_eq (k := 1) hkl (by omega)
      hF₂ hdF hΦ, Orientation.codifferential_const_add, Orientation.codifferential_const_smul,
    extDeriv_smul]
  simp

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
    (Submodule.subtypeL (Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1)
      ).contDiff.contDiffAt.comp x ((contDiff_quadraticTwoForm o ρ hkl).contDiffAt.comp x hΨ)
  have hG₂ : DifferentiableAt ℝ (fderiv ℝ G) x :=
    ((A.contDiff.contDiffAt.comp x (hq.add hη)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by norm_num)
  -- The second derivative of `G`, through the covariant derivative.
  have hT (u w : V) : fderiv ℝ (fderiv ℝ G) x u w = alternatingFormEquiv V 2
      (quadraticTwoFormPolarL o ρ hkl (covariantDeriv b Ψ x u) (covariantDeriv b Ψ x w) +
        quadraticTwoFormPolarL o ρ hkl (Ψ x)
          (covariantDeriv b (fun y ↦ covariantDeriv b Ψ y w) x u) +
        fderiv ℝ (fderiv ℝ η) x u w) := by
    have hH : ContDiffAt ℝ 2 ((fun y ↦ (quadraticTwoForm o ρ hkl (Ψ y) : ⋀[ℝ]^2 V)) + η) x :=
      hq.add hη
    have h := A.fderiv_fderiv_comp_apply hH u w
    rw [fderiv_fderiv_add hq hη, _root_.add_apply, _root_.add_apply,
      fderiv_fderiv_quadraticTwoForm_comp_apply o hkl hΨ (hb.differentiableAt (by norm_num))] at h
    simpa only [A, G, Pi.add_apply, ContinuousLinearEquiv.coe_coe,
      LinearEquiv.coe_toContinuousLinearEquiv'] using h
  have hδ : o.codifferential hkl' G =
      fun y ↦ ∑ i,
        (-ContinuousAlternatingMap.curryLeftFlipL (n := 1) (e i)) (fderiv ℝ G y (e i)) := by
    funext y
    rw [o.codifferential_eq_neg_sum_curryLeft e hkl' G y]
    simp [ContinuousAlternatingMap.curryLeftFlipL_apply_apply]
  have hcons (a w : V) : Matrix.vecCons a (fun _ : Fin 1 ↦ w) = ![a, w] := by
    ext i
    fin_cases i <;> rfl
  rw [laplacian_hermitianForm_apply_self_eq_extDeriv_codifferential hkl hkl' hb hF v,
    extDeriv_apply_pair, hδ, fderiv_sum_comp_fderiv_apply _ _ hG₂,
    fderiv_sum_comp_fderiv_apply _ _ hG₂]
  simp only [_root_.sum_apply, _root_.neg_apply,
    ContinuousAlternatingMap.curryLeftFlipL_apply_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply, hT, alternatingFormEquiv_apply]
  simp only [hcons, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

end FourDimensional

end TauCeti.SeibergWitten
