/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.HermitianBarrier
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Curl
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Codifferential
import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Curvature

/-!
# The Hermitian curvature barrier off the canonical line

Let `V` be flat four-space with a constant orthogonal complex structure `J` and Kähler form `ω`,
and let the real curvature `F = -db` of the connection `d + i b` satisfy Taubes's forced curvature
equation

`F + ⋆F = (r / 4) ω - q(√r (α u₀ + β)) - η`,

for a unit spinor `u₀` of the canonical line `P_α W⁺`, a section `α` of the trivial line, a field
`β` of spinors in the complementary line `P_β W⁺`, and a forcing `η`. The Hermitian part
`B(v, v) = F(v, J v)` of `F` (`TauCeti.AlmostComplexStructure.hermitianForm`) has least eigenvalue
`⟪ω, F⟫ / 2 - |F⁻| / √2`, so a lower bound on `B` is Taubes's refined anti-self-dual curvature
bound. When `β = 0` and `∂bar_a α = 0`, the barrier identity

`Δ (B(v, v)) = (r / 2) |α|² B(v, v) - r |∇_v α|² + (d δ η)(v, J v)`

(`TauCeti.SeibergWitten.laplacian_hermitianForm_apply_self_eq_add_extDeriv_codifferential`) makes
`B(v, v)` a supersolution of `Δ - (r / 2) |α|²` up to the forcing. This file keeps the component
`β` and the antiholomorphic derivative `∂bar_a α`, which do not vanish for actual solutions, and
proves the same identity with an explicit remainder
(`TauCeti.SeibergWitten.laplacian_hermitianForm_apply_self_eq_add_hermitianBarrierRemainder`):

`Δ (B(v, v)) = (r / 2) |α|² B(v, v) - r |∇_v α|² + R(v)`,

where, with `δ = ∂bar_a α (v)` read as a function of the point and `q'` the polarization of `q`,
`R(v)` (`TauCeti.SeibergWitten.hermitianBarrierRemainder`) is

`-r (Re (conj α (∇_v δ - i ∇_{J v} δ)) - 2 Re (conj (∇_v α) δ) + 2 |δ|²)`
`  + (r / 4) (D² |β|² (v, v) + D² |β|² (J v, J v)) + (d δ (r q'(α u₀, β) + η))(v, J v)`.

No Dirac equation is assumed: the identity holds for every `α` and `β` solving the curvature
equation. The proof splits `q(α u₀ + β) = ((|α|² - |β|²) / 4) ω + q'(α u₀, β)`
(`TauCeti.SeibergWitten.coe_quadraticTwoForm_add_of_cliffordProjection`). The part along `ω` is
computed by the flat Kähler identity `(d δ (g ω))(v, J v) = -(D²g(v, v) + D²g(J v, J v))`
(`TauCeti.AlmostComplexStructure.extDeriv_codifferential_smul_kahlerForm_apply_self`), and the
second derivatives of `|α|²` along `v` and `J v` are expressed through `∇_v α` and `δ`
(`TauCeti.SeibergWitten.fderiv_fderiv_norm_sq_add_eq`). When `β = 0` and `∂bar_a α = 0` near the
point, the remainder is the forcing term `(d δ η)(v, J v)`
(`TauCeti.SeibergWitten.hermitianBarrierRemainder_eq_of_covariantDBar_eq_zero`).

Since `-r |∇_v α|² ≤ 0`, an upper bound `R(v) ≤ k` on unit vectors makes `B(v, v)` a supersolution
of `Δ - (r / 2) |α|²` up to the source `k`. The weak minimum principle then gives, over a compact
set `K` in a ball of radius `R₀`, the lower bound `B ≥ (min m 0 - k R₀² / 8) g`, the zeros of `α`
included (`TauCeti.SeibergWitten.min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_le_sub`), and
with it the refined bound

`|F⁻| ≤ (r / (4 √2)) (w₊ + |β|²) + |η| / 2 + √2 (k R₀² / 8 - min m 0)`,  `w₊ = max (1 - |α|²) 0`

(`TauCeti.SeibergWitten.norm_smul_sub_hodgeStar_le_of_le_sub`). Bounding the remainder `R(v)` by
the Dirac and Weitzenböck equations, and passing from the flat chart to a manifold with a
nonconstant `J` and a background connection, are not done here.

## Main definitions

* `TauCeti.SeibergWitten.hermitianBarrierRemainder`: the remainder `R(v)` of the barrier
  identity.

## Main results

* `TauCeti.SeibergWitten.laplacian_hermitianForm_apply_self_eq_add_hermitianBarrierRemainder`: the
  barrier identity with the component `β` and the derivative `∂bar_a α` kept.
* `TauCeti.SeibergWitten.hermitianBarrierRemainder_eq_of_covariantDBar_eq_zero`: the remainder is
  the forcing term when `β = 0` and `∂bar_a α = 0` near the point.
* `TauCeti.SeibergWitten.min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_le_sub`: the lower
  bound on the Hermitian part of the curvature over a compact set, given `R(v) ≤ k` there.
* `TauCeti.SeibergWitten.norm_smul_sub_hodgeStar_le_of_le_sub`: the resulting refined bound on
  the anti-self-dual curvature.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 3 (Proposition 3.4, the refined curvature
  estimate).
* R. S. Hamilton, *Four-manifolds with positive curvature operator*, J. Differential Geom. 24
  (1986), 153–179, §4.
-/

public section

open CliffordAlgebra Module Complex Filter Metric Laplacian
open scoped RealInnerProductSpace InnerProductSpace Topology

namespace TauCeti.SeibergWitten

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]

-- The dimension `Fact` makes the oriented four-space finite-dimensional.
attribute [local instance] finiteDimensional_of_finrank_four

variable {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}

/-- The remainder of the barrier identity for the Hermitian part of the curvature off the
canonical line: with `δ = ∂bar_a α (v)` read as a function of the point,

`R(v) = -r (Re (conj α (∇_v δ - i ∇_{J v} δ)) - 2 Re (conj (∇_v α) δ) + 2 |δ|²)`
`  + (r / 4) (D² |β|² (v, v) + D² |β|² (J v, J v)) + (d δ (r q'(α u₀, β) + η))(v, J v)`

at `x`, where `q'` is the polarization of `q` and `δ` in the last term is the codifferential. It is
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

variable {e : OrthonormalBasis (Fin 4) ℝ V} {J : AlmostComplexStructure V}
  (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hkl : 2 + 2 = finrank ℝ V) (he : e.toBasis.orientation = o)
  (h₀ : J (e 0) = e 1) (h₂₃ : J (e 2) = e 3) (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) {u₀ : positiveHalfSpinors o ρ}
  (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀) (hu₀₁ : ‖u₀‖ = 1)
  {b : V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : V → ℂ} {β : V → positiveHalfSpinors o ρ}
  {η : V → ⋀[ℝ]^2 V} {r : ℝ}

/-! ### The barrier identity -/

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

/-! ### The lower bound -/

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
theorem min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_le_sub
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
`TauCeti.SeibergWitten.min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_le_sub`, the
anti-self-dual part `F⁻ = (F - ⋆F) / 2` of the real curvature `F = -db` satisfies

`‖F⁻‖ ≤ (r / (4 √2)) (w₊ + |β|²) + ‖η‖ / 2 + √2 (k R₀² / 8 - min m 0)`,  `w₊ = max (1 - |α|²) 0`,

at every point of `K`, the zeros of `α` included. -/
theorem norm_smul_sub_hodgeStar_le_of_le_sub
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
  have hB := min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_le_sub hQ hkl he h₀ h₂₃ h₂ hρ hu₀
    hu₀₁ hkl' hr hU hb hα hβ hβP hF hK hKU hKR hk hRK hbdry hy
  -- The lower bound `B ≥ -C g` with `C = k R₀² / 8 - min m 0` feeds the pointwise bound.
  have h := norm_smul_sub_hodgeStar_le_mul_max_add h₀ h₂₃ hQ hkl he
    (φ := α y • u₀) (β := β y) (F := (alternatingFormEquiv V 2).symm (-extDeriv b y))
    (η := η y) (by rw [map_smul, hu₀]) (hβP y (hKU hy)) hr (hF y (hKU hy))
    (C := k * R₀ ^ 2 / 8 - min m 0) fun v ↦ by convert hB v using 1; ring
  rwa [norm_smul (α y), hu₀₁, mul_one] at h

end TauCeti.SeibergWitten
