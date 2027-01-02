/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import TauCeti.Topology.ContinuousMap.ExtendZero
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.ContinuousMap.Parameter.Difference
import TauCeti.MeasureTheory.Function.Lp.ClosureToLp

/-!
# The part of a quasilinear operator on jets that depends on a parameter

Let `X` be a space of `Lᵖ(μ)` jets `(ξ, ξ_s, ξ_t)` with values in `V × V × V`, such as a Sobolev
space, and let `e` be a continuous linear map from `X` to the bounded continuous maps, such as the
Sobolev embedding. Let `A_a(z, y) ∈ End(V)` and `G_a(z, y) ∈ V` be the coefficients of a quasilinear
first-order operator, depending on a parameter `a` in an open subset `O` of a normed space, and
suppose that they depend on `a` only over a compact set `K` of points `z`. Then the difference of
the operators at `a` and at a fixed `a₀`,
`(A_a - A_{a₀})(z, w + e ξ) (b + ξ_t) + m (G_a - G_{a₀})(z, w + e ξ)`, is supported in `K`, and it
is as smooth in `(ξ, a) ∈ X × O` as the coefficients
(`TauCeti.exists_contDiffAt_ae_eq_quasilinear_sub`). Here `b` stands for the derivative `∂_t w` of a
reference map `w`, and `m` is a weight. No bound on the coefficients away from a compact set of
points `y` is needed: superposition operators on the continuous maps on `K` lose no derivatives.

On the cylinder, without a weight, this is
`TauCeti.CylinderSobolev.exists_contDiffAt_ae_eq_quasilinear_sub`. For the conformal Floer operator
of an area form `ρ ds dt` the weight is `ρ^(-1/2)`.
-/

public section

open Function MeasureTheory Set
open scoped ENNReal BoundedContinuousFunction

namespace TauCeti

variable {P E₀ V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {μ : Measure E₀} {O : Set P} {p₀ : P} {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- **The part of a quasilinear operator on jets that depends on a parameter.** Let the coefficients
`A_p(z, y)` and `G_p(z, y)` of a quasilinear first-order operator be `C^n` in the parameter
`p ∈ O`, the point `z` of an open set `U` and the point `y` of `V`, and depend on `p` only over a
compact set `K ⊆ U` of points `z`. Let `X` be a space of `L^q(μ)` jets `(ξ, ξ_s, ξ_t)` with a
continuous linear map `e` to the bounded continuous maps, let `w` be continuous on `K` and `b` of
class `L^q` on `K`, and let multiplication of the extension by zero with the weight `m` be a
continuous linear map `E` from `C(K, V)` to `L^q(μ, V)`. Then
`(ξ, p) ↦ (A_p - A_{p₀})(w + e ξ) (b + ξ_t) + m (G_p - G_{p₀})(w + e ξ)` is `C^n` as a map from
`X × O` to `L^q(μ, V)`. -/
theorem exists_contDiffAt_ae_eq_quasilinear_sub (n : ℕ∞) {K U : Set E₀} [CompactSpace K]
    (hO : IsOpen O) (hU : IsOpen U) (hKU : K ⊆ U) (hp₀ : p₀ ∈ O)
    {A : P → E₀ → V → V →L[ℝ] V} {G : P → E₀ → V → V}
    (hA : ContDiffOn ℝ n (uncurry (uncurry A)) ((O ×ˢ U) ×ˢ univ))
    (hG : ContDiffOn ℝ n (uncurry (uncurry G)) ((O ×ˢ U) ×ˢ univ))
    (hAG : ∀ p ∈ O, ∀ᵐ z ∂μ, z ∉ K → A p z = A p₀ z ∧ G p z = G p₀ z)
    {w b : E₀ → V} (hw : ContinuousOn w K) (hb : MemLp (K.indicator b) q μ)
    {X : Submodule ℝ (Lp (V × V × V) q μ)} (e : X →L[ℝ] (E₀ →ᵇ V))
    {m : E₀ → ℝ} (E : C(K, V) →L[ℝ] Lp V q μ)
    (hE : ∀ f : C(K, V), E f =ᵐ[μ] fun z ↦ m z • f.extendZero z) :
    ∃ T : X × P → Lp V q μ,
      (∀ x, x.2 ∈ O → ContDiffAt ℝ n T x) ∧
      ∀ x, x.2 ∈ O → T x =ᵐ[μ] fun z ↦
        (A x.2 z (w z + e x.1 z) - A p₀ z (w z + e x.1 z))
            (b z + ((x.1 : Lp (V × V × V) q μ) z).2.2) +
          m z • (G x.2 z (w z + e x.1 z) - G p₀ z (w z + e x.1 z)) := by
  have hKn : NullMeasurableSet K μ :=
    (isCompact_iff_compactSpace.2 ‹_›).measurableSet.nullMeasurableSet
  -- The coefficients along `w + e ξ` are superposition operators with values in `C(K, ·)`.
  have hNA (x : X × P) (hx : x.2 ∈ O) :=
    ContinuousMap.contDiffAt_mkD_sub_comp_graph n hO hU hKU hA hp₀ hw e hx
  have hNG (x : X × P) (hx : x.2 ∈ O) :=
    ContinuousMap.contDiffAt_mkD_sub_comp_graph n hO hU hKU hG hp₀ hw e hx
  set NA := fun x : X × P ↦ ContinuousMap.mkD (fun t : K ↦
    A x.2 t (w t + e x.1 t) - A p₀ t (w t + e x.1 t)) 0
  set NG := fun x : X × P ↦ ContinuousMap.mkD (fun t : K ↦
    G x.2 t (w t + e x.1 t) - G p₀ t (w t + e x.1 t)) 0
  -- Off `K` the coefficient of `b + ξ_t` vanishes, so there `b` can be replaced by zero. Then the
  -- factor is an affine function of `ξ` with values in `L^q`.
  let L := (ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))
  let β (ξ : X) : Lp V q μ := hb.toLp _ + (L.compLpL q μ).comp X.subtypeL ξ
  have hβ : ContDiff ℝ n β := contDiff_const.add (ContinuousLinearMap.contDiff _)
  let M := (ContinuousLinearMap.id ℝ (V →L[ℝ] V)).extendZeroHolderL hKn q
  refine ⟨fun x ↦ M (NA x) (β x.1) + E (NG x), fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact ((M.contDiff.contDiffAt.comp x (hNA x hx).1).clm_apply
      (hβ.contDiffAt.comp x contDiffAt_fst)).add (E.contDiff.contDiffAt.comp x (hNG x hx).1)
  · filter_upwards [Lp.coeFn_add (M (NA x) (β x.1)) (E (NG x)),
      (ContinuousLinearMap.id ℝ (V →L[ℝ] V)).coeFn_extendZeroHolderL hKn q (NA x) (β x.1),
      Lp.coeFn_add (hb.toLp _) ((L.compLpL q μ).comp X.subtypeL x.1), hb.coeFn_toLp,
      L.coeFn_compLpL (p := q) (μ := μ) (x.1 : Lp (V × V × V) q μ), hE (NG x), hAG x.2 hx]
      with z h₁ h₂ h₃ h₄ h₅ h₆ h₇
    have hβz : β x.1 z = K.indicator b z + ((x.1 : Lp (V × V × V) q μ) z).2.2 :=
      h₃.trans (congrArg₂ (· + ·) h₄ h₅)
    rw [h₁, Pi.add_apply, h₂, h₆, hβz]
    by_cases hz : z ∈ K
    · simp [NA, NG, hz, ContinuousMap.extendZero_of_mem,
        ContinuousMap.mkD_apply_of_continuous (hNA x hx).2,
        ContinuousMap.mkD_apply_of_continuous (hNG x hx).2]
    · simp [hz, ContinuousMap.extendZero_of_notMem, h₇ hz]

end TauCeti
