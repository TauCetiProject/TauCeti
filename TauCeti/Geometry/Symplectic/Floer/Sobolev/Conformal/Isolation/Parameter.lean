/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.W1p
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Parameter
import TauCeti.Analysis.Sobolev.Conformal.JetComparison

/-!
# Isolation of regular rigid solutions in families of Floer data

Let `(J_q, K_{s,q}, K_{t,q})` be Floer data on an open set `U` of the plane with parameter `q` in a
finite-dimensional space `P`. A solution `(p, u)` of the Floer equations of the family is regular
and rigid when the extended operator `(ξ, μ) ↦ D_u ξ + S μ : W^{1,2}_0(U) × P → L²(U)` is bijective;
here `D_u` itself is injective of index `- dim P`. This file shows that such a solution is isolated
among the pairs `(q, w)`, for solutions `w` at parameters `q` whose difference to `(p, u)` solves
the linearized equation up to a small error. For a single datum, `P = 0`, this is the isolation of
regular rigid solutions of
`TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Isolation.Quadratic`.

## Main results

* In the namespace `TauCeti.SymplecticForm`,
  `eventually_eq_and_eqOn_of_injective_floerConformalSobolevOperator_coprod`: isolation in the pair
  of the parameter and the map.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. 120 (1989),
  575–611, on one-parameter families of Floer data.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS Colloquium
  Publications 52 (2012), Section 3.1, on regular homotopies and the parametrized moduli spaces.
-/

public section

open MeasureTheory Set Function Filter Topology TauCeti.ConformalSobolev ContinuousLinearMap
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {J : P → ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : P → ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V} {p : P}

/-- A pointwise bound by the jet and by a constant on a set of finite measure is a bound of the `L²`
norm. -/
private theorem norm_le_mul_add_of_ae_norm_le {E E' : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup E']
    {ν : Measure (ℝ × ℝ)} {L : Set (ℝ × ℝ)} (hL : MeasurableSet L) (hLf : ν L ≠ ∞)
    {f : Lp E' 2 ν} {g : Lp E 2 ν} {ε c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᵐ z ∂ν, ‖f z‖ ≤ ε * (‖g z‖ + L.indicator (fun _ ↦ c) z)) (hε : 0 ≤ ε) :
    ‖f‖ ≤ ε * (‖g‖ + c * ν.real L ^ (1 / (2 : ℝ))) := by
  set N : Lp ℝ 2 ν := (Lp.memLp g).norm.toLp _
  have hN : ‖N‖ = ‖g‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable g), Lp.norm_def]
  have hG := norm_indicatorConstLp (p := 2) (hs := hL) (hμs := hLf) (c := c) two_ne_zero
    ENNReal.ofNat_ne_top
  rw [Real.norm_of_nonneg hc, ENNReal.toReal_ofNat] at hG
  refine (Lp.norm_le_mul_norm_of_ae_le_mul (g := N + indicatorConstLp 2 hL hLf c) ?_).trans
    (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans_eq (by rw [hN, hG])) hε)
  filter_upwards [h, (Lp.memLp g).norm.coeFn_toLp, Lp.coeFn_add N (indicatorConstLp 2 hL hLf c),
    indicatorConstLp_coeFn (p := 2) (hs := hL) (hμs := hLf) (c := c)] with z h₁ h₂ h₃ h₄
  rw [h₃, Pi.add_apply, h₂, h₄]
  exact h₁.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hε)

/-- A number `X` that is at most a small multiple of `a + b m`, for `a, b ≤ X`, is not positive. -/
private theorem le_zero_of_le_mul_one_div {C m a b X : ℝ} (hC : 0 ≤ C) (hm : 0 ≤ m) (ha : a ≤ X)
    (hb : b ≤ X) (h : X ≤ C * (1 / (C * (1 + m) + 1) * (a + b * m))) : X ≤ 0 := by
  have h₁ : a + b * m ≤ (1 + m) * X := by nlinarith
  have h₂ : X ≤ C * (1 / (C * (1 + m) + 1) * ((1 + m) * X)) := h.trans (by gcongr)
  have h₃ : C * (1 / (C * (1 + m) + 1) * ((1 + m) * X)) =
      C * (1 + m) / (C * (1 + m) + 1) * X := by ring
  have h₄ : C * (1 + m) / (C * (1 + m) + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    exact lt_add_one _
  nlinarith

/-- **Solutions with bijective extended operator are isolated among pairs.** Let `ρ` be a conformal
weight on the open set `U` such that every `C²` map on `U` with orthonormal jet in `L²(U, ρ ds dt)`
lies in `W^{1,2}_0(U)`. Let `u` be `C²` on `U`, and let `(J_q, K_{s,q}, K_{t,q})` be a family of
Floer data with parameter `q` in a finite-dimensional space `P`. Suppose that at the parameter `p`
the coefficient field along `u` is essentially bounded, that the parameter derivative along `u` is
square integrable, and that the extended operator
`(ξ, μ) ↦ D_u ξ + S μ : W^{1,2}_0(U) × P → L²(U)` is injective with closed range.

Let `q_k` be parameters and `w_k` be `C²` maps on `U` whose differences `ξ_k = w_k - u` eventually
have orthonormal jet in `L²(U, ρ ds dt)`. Suppose that for a set `L` of finite measure and every
`ε > 0`, eventually `‖D_u ξ_k(z) + S(z)(q_k - p)‖ ≤ ε (‖(√ρ ξ_k, ∂s ξ_k, ∂t ξ_k)(z)‖ + 1_L(z)
‖q_k - p‖)` for `z ∈ U`. Then `q_k = p` and `w_k = u` on `U` for all large `k`. -/
theorem eventually_eq_and_eqOn_of_injective_floerConformalSobolevOperator_coprod
    [FiniteDimensional ℝ P]
    (ω : SymplecticForm V) {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} (hρ : IsWeight U ρ)
    (hmem : ∀ ξ : ℝ × ℝ → V, ContDiffOn ℝ 2 ξ U →
      ∀ hj : MemLp (orthonormalJet ρ ξ) 2 (areaMeasure U ρ),
        hj.toLp (orthonormalJet ρ ξ) ∈ W1p V U ρ 2)
    (hu : ContDiffOn ℝ 2 u U)
    (hM : MemLp (ω.floerConformalJetCoeff ρ (J p) (Ks p) (Kt p) u) ∞ (volume.restrict U))
    (hS : MemLp (ω.floerParameterDeriv J Ks Kt u p) 2 (volume.restrict U))
    (hinj : Injective ((ω.floerConformalSobolevOperator U ρ (J p) (Ks p) (Kt p) u).coprod
      (ω.floerParameterOperator U J Ks Kt u p)))
    (hclosed : IsClosed (range ((ω.floerConformalSobolevOperator U ρ (J p) (Ks p) (Kt p) u).coprod
      (ω.floerParameterOperator U J Ks Kt u p))))
    {ι : Type*} {l : Filter ι} {q : ι → P} {w : ι → ℝ × ℝ → V} (hw : ∀ k, ContDiffOn ℝ 2 (w k) U)
    (hwj : ∀ᶠ k in l, MemLp (orthonormalJet ρ (w k - u)) 2 (areaMeasure U ρ))
    {L : Set (ℝ × ℝ)} (hL : MeasurableSet L) (hLf : volume L ≠ ∞)
    (hest : ∀ ε > 0, ∀ᶠ k in l, ∀ z ∈ U,
      ‖ω.floerLinearization (J p) (Ks p) (Kt p) u (w k - u) z +
        ω.floerParameterDeriv J Ks Kt u p z (q k - p)‖ ≤
          ε * (‖jet ρ (w k - u) z‖ + L.indicator (fun _ ↦ ‖q k - p‖) z)) :
    ∀ᶠ k in l, q k = p ∧ EqOn (w k) u U := by
  have hU := hρ.isOpen.measurableSet
  have : CompleteSpace P := FiniteDimensional.completeSpace ℝ P
  have : CompleteSpace (H1 V U ρ) := inferInstance
  obtain ⟨C, hC⟩ := ContinuousLinearMap.antilipschitz_of_injective_of_isClosed_range _ hinj hclosed
  have hLf' : volume.restrict U L ≠ ∞ := ne_top_of_le_ne_top hLf (Measure.restrict_apply_le _ _)
  set m : ℝ := (volume.restrict U).real L ^ (1 / (2 : ℝ))
  have hm : 0 ≤ m := by positivity
  filter_upwards [hwj, hest (1 / (C * (1 + m) + 1)) (by positivity)] with k hj hk
  have hd : ContDiffOn ℝ 2 (w k - u) U := (hw k).sub hu
  have hj' := memLp_jet_of_memLp_orthonormalJet hρ hj
  set x : H1 V U ρ := ⟨hj'.toLp (jet ρ (w k - u)),
    toLp_jet_mem_H1_of_toLp_orthonormalJet_mem_W1p hρ hj (hmem _ hd hj)⟩
  have hxz : ((x : Lp (V × V × V) 2 (volume.restrict U)) : ℝ × ℝ → V × V × V)
      =ᵐ[volume.restrict U] jet ρ (w k - u) := hj'.coeFn_toLp
  -- The pointwise bound is a bound of the `L²` norm of the image of `(ξ, q - p)`.
  have hT := norm_le_mul_add_of_ae_norm_le hL hLf' (norm_nonneg (q k - p))
    (f := ((ω.floerConformalSobolevOperator U ρ (J p) (Ks p) (Kt p) u).coprod
      (ω.floerParameterOperator U J Ks Kt u p)) (x, q k - p))
    (g := (x : Lp (V × V × V) 2 (volume.restrict U))) (ε := 1 / (C * (1 + m) + 1)) (by
      rw [coprod_apply]
      filter_upwards [Lp.coeFn_add (ω.floerConformalSobolevOperator U ρ (J p) (Ks p) (Kt p) u x)
        (ω.floerParameterOperator U J Ks Kt u p (q k - p)),
        ω.coeFn_floerConformalSobolevOperator hM x, ω.coeFn_floerParameterOperator hS (q k - p),
        hxz, ae_restrict_mem hU] with z h₁ h₂ h₃ h₄ hz
      rw [h₁, Pi.add_apply, h₂, h₃, h₄,
        floerConformalJetCoeff_jet ω (J p) (Ks p) (Kt p) u _ (hρ.pos z hz)]
      exact hk z hz) (by positivity)
  -- So `(ξ, q - p)` vanishes, as the extended operator is bounded below.
  have hx0 : (x, q k - p) = 0 := norm_le_zero_iff.1 <| by
    exact le_zero_of_le_mul_one_div C.coe_nonneg hm (norm_fst_le (x, q k - p))
      (norm_snd_le (x, q k - p)) ((hC.le_mul_norm (map_zero _) (x, q k - p)).trans
        (mul_le_mul_of_nonneg_left hT C.coe_nonneg))
  obtain ⟨hx, hq⟩ := Prod.mk_eq_zero.1 hx0
  refine ⟨sub_eq_zero.1 hq, fun z hz ↦ sub_eq_zero.1 ?_⟩
  refine eqOn_zero_of_ae_orthonormalJet_eq_zero hρ hd.continuousOn
    (areaMeasure_absolutelyContinuous.ae_le ?_) hz
  rw [hx] at hxz
  filter_upwards [hxz.symm.trans (Lp.coeFn_zero (V × V × V) 2 (volume.restrict U)),
    ae_restrict_mem hU] with z hz hzU
  rw [orthonormalJet_eq_inv_sqrt_smul_jet (hρ.pos z hzU), hz, Pi.zero_apply, smul_zero]

end TauCeti.SymplecticForm
