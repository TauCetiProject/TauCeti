/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.MinimumPrinciple
public import TauCeti.Analysis.PDE.SeibergWitten.FlatLimit
public import TauCeti.Analysis.PDE.SeibergWitten.FlatWeitzenbock
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.ClosedForm

/-!
# A barrier for the Hermitian part of the curvature of flat limits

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
`TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.MinimumPrinciple`) gives, over a compact set
`K` where `α` has no zeros, `B ≥ min m 0` on unit vectors if `B ≥ m` on unit vectors over the
frontier of `K`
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
forcing. On a symplectic four-manifold these contribute further terms to the differential
inequality, which this file does not treat. At the zeros of `α` the coefficient `(r / 2) |α|²`
vanishes, which is why the lower bound is stated over zero-free compact sets.

## Main results

* `TauCeti.SeibergWitten.fderiv_fderiv_norm_sq_add_eq_of_covariantDBar_eq_zero`: the second
  derivatives of `|α|²` along `v` and `J v` for a section with `∂bar_a α = 0`.
* `TauCeti.SeibergWitten.laplacian_hermitianForm_apply_self_eq`: the barrier identity for the
  Hermitian part of the curvature of a flat limit.
* `TauCeti.SeibergWitten.min_mul_norm_sq_le_hermitianForm_apply_self_of_add_hodgeStar_eq`: the
  resulting lower bound over zero-free compact sets.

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

/-- A section with `∂bar_a α = 0` satisfies `∇_{J w} α = i ∇_w α`. -/
private theorem covariantDeriv_apply_apply_eq_I_mul (hα : covariantDBar J b α x = 0) (w : V) :
    covariantDeriv b α x (J w) = I * covariantDeriv b α x w := by
  have h := congrArg (· w) hα
  simp only [covariantDBar_apply, _root_.zero_apply, div_eq_zero_iff,
    OfNat.ofNat_ne_zero, or_false] at h
  linear_combination (-I) * h + covariantDeriv b α x (J w) * I_sq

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
    hdbar.mono fun y hy ↦ by simp [covariantDeriv_apply_apply_eq_I_mul hy v]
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
    rw [covariantDeriv_apply_apply_eq_I_mul hdbar.self_of_nhds, norm_mul, norm_I, one_mul]
  rw [fderiv_fderiv_norm_sq_apply_self hα hb, fderiv_fderiv_norm_sq_apply_self hα hb, hJJ,
    hnorm]
  simp only [RCLike.inner_apply]
  rw [add_mul, add_re, neg_mul, neg_re, mul_assoc, mul_conj, normSq_eq_norm_sq, ← ofReal_mul,
    ofReal_re]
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
  rw [h.fderiv_eq, fderiv_fun_const_smul hN₂]
  rfl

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
      ContinuousAlternatingMap.neg_apply]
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
/-- **The lower bound on the Hermitian part of the curvature of a flat limit.** Let `0 < r` and let
`(b, α u₀)` solve the flat large-parameter Dirac and curvature equations on an open set `U`, for a
unit spinor `u₀` of the canonical line, with `b` of class `C³` and `α` of class `C²` on `U`. Let
`K ⊆ U` be compact, with `α` nowhere zero on `K`, and suppose that the Hermitian part `B` of the
real curvature `F = -db` satisfies `B(v, v) ≥ m` for unit vectors `v` over the frontier of `K`.
Then `B(v, v) ≥ min m 0 ‖v‖²` for every `v` over all of `K`. -/
theorem min_mul_norm_sq_le_hermitianForm_apply_self_of_add_hodgeStar_eq (hr : 0 < r) {U : Set V}
    (hU : IsOpen U) (hb : ContDiffOn ℝ 3 b U) (hα : ContDiffOn ℝ 2 α U)
    (hD : ∀ y ∈ U, ∑ k, covariantDeriv b α y (e k) • ρ (ι Q (e k)) u₀ = 0)
    (hF : ∀ y ∈ U, (alternatingFormEquiv V 2).symm (-extDeriv b y) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
      (r / 4) • J.kahlerForm -
        (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (α y • u₀)) : ⋀[ℝ]^2 V))
    {K : Set V} (hK : IsCompact K) (hKU : K ⊆ U) (hα₀ : ∀ y ∈ K, α y ≠ 0) {m : ℝ}
    (hbdry : ∀ ⦃y⦄, y ∈ frontier K → ∀ ⦃v⦄, v ∈ sphere (0 : V) 1 →
      m ≤ J.hermitianForm ((alternatingFormEquiv V 2).symm (-extDeriv b y)) v v) :
    ∀ ⦃y⦄, y ∈ K → ∀ v, min m 0 * ‖v‖ ^ 2 ≤
      J.hermitianForm ((alternatingFormEquiv V 2).symm (-extDeriv b y)) v v := by
  set L := ((alternatingFormEquiv V 2).symm : (V [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] ⋀[ℝ]^2 V)
    |>.toContinuousLinearMap
  have hF₂ : ContDiffOn ℝ 2 (fun y ↦ (alternatingFormEquiv V 2).symm (-extDeriv b y)) U :=
    L.contDiff.comp_contDiffOn (contDiffOn_extDeriv hb hU (by norm_num)).neg
  -- The coefficient `(r / 2) |α|²` is bounded below by a positive constant on `K`.
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_forall_le' (a := 0)
    ((hα.continuousOn.mono hKU).norm.pow 2) fun y hy ↦ pow_pos (norm_pos_iff.2 (hα₀ y hy)) 2
  have hc₀ : 0 < r / 2 * δ := by positivity
  have hmin := J.min_mul_norm_sq_le_hermitianForm_apply_self_of_laplacian_add_fderiv_le_mul_add
    (c := fun y ↦ r / 2 * ‖α y‖ ^ 2) (m := m) (k := 0) hK hc₀ le_rfl
    (hF₂.continuousOn.mono hKU)
    (fun y hy _ _ _ _ ↦ hF₂.contDiffAt (hU.mem_nhds (hKU (interior_subset hy))))
    (fun y hy _ _ _ _ ↦
      mul_le_mul_of_nonneg_left (hδK y (interior_subset hy)) (by positivity))
    (fun y hy v _ _ _ ↦ by
      have hyU : U ∈ 𝓝 y := hU.mem_nhds (hKU (interior_subset hy))
      refine ⟨fun _ ↦ v, rfl, ?_, contDiffAt_const, 0, ?_⟩
      · simp_all
      · rw [map_zero, add_zero, add_zero, laplacian_hermitianForm_apply_self_eq hQ hkl he h₀ h₂₃
          h₂ hρ hu₀ hu₀₁ hr.le (hb.contDiffAt hyU) (hα.contDiffAt hyU)
          (eventually_of_mem hyU hD) (eventually_of_mem hyU hF) v]
        have : 0 ≤ r * ‖covariantDeriv b α y v‖ ^ 2 := by positivity
        linarith)
    hbdry
  simpa using hmin

end FourDimensional

end TauCeti.SeibergWitten
