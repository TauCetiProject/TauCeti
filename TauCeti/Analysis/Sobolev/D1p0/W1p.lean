/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.D1p0.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.Sobolev.W1p.ConnectedComponents
import TauCeti.Analysis.Sobolev.W1p.Density

/-!
# `W^{1,p}_0(Ω)` inside `D^{1,p}_0(Ω)`

An element `u` of `W^{1,p}_0(Ω)` is a limit of test functions `φₖ` in the graph norm, so the
gradients `∇φₖ` converge to `∇u` in `Lᵖ(Ω, E)`. Hence `∇u` lies in `D^{1,p}_0(Ω)`, the closure of
the test-function gradients. For a Haar measure and the Sobolev conjugate `1/p⋆ + 1/n = 1/p` with
`p⋆ ≠ ∞`, the Sobolev embedding of `D^{1,p}_0(Ω)` restricts along this inclusion to the Sobolev
embedding of `W^{1,p}_0(Ω)` (`TauCeti.W1p0.sobolevEmbeddingL`): both are continuous and send a
test-function jet to the class of the test function. So the Sobolev embedding sends the gradient of
`u` back to `u` itself, by `TauCeti.W1p0.coeFn_sobolevEmbeddingL`.

On the whole space `W^{1,p}_0 = W^{1,p}` for `p < ∞` (`TauCeti.w1p0Submodule_top_eq_top`), so every
element of `W^{1,p}(E)` lies in the range of the Sobolev embedding of `D^{1,p}_0(E)`.

## Main definitions

* `TauCeti.W1p0.toD1p0L`: the gradient of an element of `W^{1,p}_0(Ω)`, as a continuous linear
  map into `D^{1,p}_0(Ω)`.

## Main results

* `TauCeti.D1p0.ofTestFunctionₗ_injective`: in positive dimension, a test function is determined
  by its gradient in `D^{1,p}_0(Ω)`.
* `TauCeti.W1p0.sobolevEmbeddingL_comp_toD1p0L`: the Sobolev embedding of `D^{1,p}_0(Ω)` composed
  with `W1p0.toD1p0L` is the Sobolev embedding of `W^{1,p}_0(Ω)`.
* `TauCeti.W1p0.sobolevEmbeddingL_toD1p0L_ae_eq`: the Sobolev embedding sends `W1p0.toD1p0L u`
  to the value of `u`.
* `TauCeti.W1p.exists_sobolevEmbeddingL_ae_eq_top`: on the whole space, every element of
  `W^{1,p}(E)` is the image under the Sobolev embedding of an element of `D^{1,p}_0(E)` with the
  same gradient.
* `TauCeti.starProjection_d1p0Submodule_eq`: the orthogonal projection of `L²(Ω, E)` onto
  `D^{1,2}_0(Ω)` sends `h` to `∇v` for `v ∈ H¹₀(Ω)` as soon as `h - ∇v` is orthogonal to the
  gradients of the test functions.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Module Set Filter TopologicalSpace
open scoped Distributions ENNReal Topology InnerProductSpace

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

/-- The gradient of an element of `W^{1,p}_0(Ω)` lies in `D^{1,p}_0(Ω)`. -/
theorem W1p.gradient_mem_d1p0Submodule {u : W1p mu Omega p}
    (hu : u ∈ w1p0Submodule mu Omega p) :
    W1p.gradient u ∈ d1p0Submodule mu Omega p := by
  have h := w1p0Submodule_subset_of_isClosed
    ((d1p0Submodule mu Omega p).isClosed.preimage W1p.gradient.continuous)
    (fun phi => by
      simp only [Set.mem_preimage, W1p.gradient_ofTestFunctionₗ,
        coe_d1p0Submodule]
      exact subset_closure ⟨phi, rfl⟩) hu
  simpa only [Set.mem_preimage, SetLike.mem_coe] using h

/-- **`W^{1,p}_0(Ω) ⊆ D^{1,p}_0(Ω)`**: the gradient of an element of `W^{1,p}_0(Ω)`, as a
continuous linear map into `D^{1,p}_0(Ω)`. -/
def W1p0.toD1p0L : W1p0 mu Omega p →L[ℝ] D1p0 mu Omega p :=
  (W1p.gradient.comp (w1p0Submodule mu Omega p).toSubmodule.subtypeL).codRestrict _
    fun u => by simpa using W1p.gradient_mem_d1p0Submodule u.property

@[simp]
theorem W1p0.coe_toD1p0L_apply (u : W1p0 mu Omega p) :
    (W1p0.toD1p0L u : Lp E p (mu.restrict Omega)) = W1p.gradient (u : W1p mu Omega p) := by
  simp [W1p0.toD1p0L]

/-- `W1p0.toD1p0L` sends a test-function jet to the gradient of the test function. -/
@[simp]
theorem W1p0.toD1p0L_ofTestFunctionₗ (phi : 𝓓(Omega, ℝ)) :
    W1p0.toD1p0L ⟨W1p.ofTestFunctionₗ mu Omega p phi, W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩ =
      D1p0.ofTestFunctionₗ mu Omega p phi :=
  Subtype.ext (by simp only [W1p0.coe_toD1p0L_apply, W1p.gradient_ofTestFunctionₗ,
    D1p0.coe_ofTestFunctionₗ])

/-- In dimension at least one, the test-function gradient map into `D^{1,p}_0(Ω)` is injective:
a test function whose gradient vanishes almost everywhere on `Ω` is zero. -/
theorem D1p0.ofTestFunctionₗ_injective [Nontrivial E] :
    Function.Injective (D1p0.ofTestFunctionₗ mu Omega p) := by
  refine (injective_iff_map_eq_zero _).2 fun phi h0 => ?_
  -- The gradient vanishes almost everywhere on `Ω`, whatever the exponent `p`.
  have hae : gradient (phi : E → ℝ) =ᵐ[mu.restrict Omega] 0 := by
    have h := congrArg Subtype.val h0
    rw [D1p0.coe_ofTestFunctionₗ, ZeroMemClass.coe_zero] at h
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) p phi,
      Lp.coeFn_zero E p (mu.restrict Omega)] with x hx hx0
    rw [← hx, h, hx0]
  -- So the test gives an element of `W^{1,1}_0(Ω)` with vanishing gradient, hence zero.
  have hw := W1p0.eq_zero_of_gradient_eq_zero ENNReal.one_ne_top
    (u := ⟨W1p.ofTestFunctionₗ mu Omega 1 phi, W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩) (by
      rw [← W1p0.coe_toD1p0L_apply, W1p0.toD1p0L_ofTestFunctionₗ, D1p0.coe_ofTestFunctionₗ]
      refine Lp.ext ?_
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) 1 phi,
        Lp.coeFn_zero E 1 (mu.restrict Omega), hae] with x hx hx0 hx'
      rw [hx, hx', hx0])
  exact W1p.ofTestFunctionₗ_injective (by simpa using congrArg Subtype.val hw)

variable {pstar : ENNReal}

/-- **The two Sobolev embeddings agree on `W^{1,p}_0(Ω)`**: for the Sobolev conjugate `p⋆ ≠ ∞`,
the Sobolev embedding of `D^{1,p}_0(Ω)` composed with `W1p0.toD1p0L` is the Sobolev embedding of
`W^{1,p}_0(Ω)`. -/
theorem W1p0.sobolevEmbeddingL_comp_toD1p0L (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) :
    letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    (D1p0.sobolevEmbeddingL hexp).comp W1p0.toD1p0L =
      W1p0.sobolevEmbeddingL (mu := mu) (Omega := Omega) hpstar hexp := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  refine ContinuousLinearMap.ext fun u => ?_
  obtain ⟨phi, hphi⟩ := mem_w1p0Submodule_iff_exists_seq_tendsto.mp u.property
  -- The test functions converge to `u` in `W^{1,p}_0(Ω)`, and both maps send them to themselves.
  have hlim : Tendsto (fun k => (⟨W1p.ofTestFunctionₗ mu Omega p (phi k),
      W1p.ofTestFunctionₗ_mem_w1p0Submodule (phi k)⟩ : W1p0 mu Omega p)) atTop (𝓝 u) :=
    tendsto_subtype_rng.mpr hphi
  have hf := (((D1p0.sobolevEmbeddingL hexp).comp W1p0.toD1p0L).continuous.tendsto u).comp hlim
  have hg := ((W1p0.sobolevEmbeddingL hpstar hexp).continuous.tendsto u).comp hlim
  refine tendsto_nhds_unique (hf.congr fun k => ?_) hg
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, W1p0.toD1p0L_ofTestFunctionₗ,
    D1p0.sobolevEmbeddingL_ofTestFunctionₗ hpstar, W1p0.sobolevEmbeddingL_ofTestFunctionₗ hpstar]

/-- The Sobolev embedding of `D^{1,p}_0(Ω)` sends `W1p0.toD1p0L u` to the Sobolev embedding of
`u ∈ W^{1,p}_0(Ω)`. -/
@[simp]
theorem W1p0.sobolevEmbeddingL_toD1p0L (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (u : W1p0 mu Omega p) :
    D1p0.sobolevEmbeddingL hexp (W1p0.toD1p0L u) = W1p0.sobolevEmbeddingL hpstar hexp u :=
  DFunLike.congr_fun (W1p0.sobolevEmbeddingL_comp_toD1p0L hpstar hexp) u

/-- **The Sobolev embedding on `W^{1,p}_0(Ω)`**: for the Sobolev conjugate `p⋆ ≠ ∞`, the Sobolev
embedding of `D^{1,p}_0(Ω)` sends the gradient of `u ∈ W^{1,p}_0(Ω)` to the value of `u`. -/
theorem W1p0.sobolevEmbeddingL_toD1p0L_ae_eq (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (u : W1p0 mu Omega p) :
    (D1p0.sobolevEmbeddingL hexp (W1p0.toD1p0L u) : E → ℝ) =ᵐ[mu.restrict Omega]
      W1p.value (u : W1p mu Omega p) := by
  rw [W1p0.sobolevEmbeddingL_toD1p0L hpstar hexp]
  exact W1p0.coeFn_sobolevEmbeddingL hpstar hexp u

/-- **`W^{1,p}(E)` inside the range of the Sobolev embedding.** On the whole space, for `1 ≤ p`
and the Sobolev conjugate `p⋆ ≠ ∞` (which force `p < ∞`), every `u ∈ W^{1,p}(E)` is the image
under the Sobolev embedding of an element of `D^{1,p}_0(E)` whose gradient is the weak gradient
of `u`. -/
theorem W1p.exists_sobolevEmbeddingL_ae_eq_top (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (u : W1p mu ⊤ p) :
    ∃ v : D1p0 mu ⊤ p, (v : Lp E p (mu.restrict ⊤)) = W1p.gradient u ∧
      (D1p0.sobolevEmbeddingL hexp v : E → ℝ) =ᵐ[mu.restrict ⊤] W1p.value u := by
  have hp : p ≠ ∞ := ENNReal.ne_top_of_inv_add_inv_eq_inv (ENNReal.natCast_ne_top _) hexp
  exact ⟨W1p0.toD1p0L ⟨u, W1p.mem_w1p0Submodule_top hp u⟩, W1p0.coe_toD1p0L_apply _,
    W1p0.sobolevEmbeddingL_toD1p0L_ae_eq hpstar hexp ⟨u, W1p.mem_w1p0Submodule_top hp u⟩⟩

/-- **The orthogonal projection onto `D^{1,2}_0(Ω)`.** The orthogonal projection of `L²(Ω, E)`
onto `D^{1,2}_0(Ω)`, the closure of the gradients of test functions, sends `h` to `∇v` for
`v ∈ H¹₀(Ω)` as soon as `h - ∇v` is orthogonal to the gradients of test functions. -/
theorem starProjection_d1p0Submodule_eq {h : Lp E 2 (mu.restrict Omega)} {v : W1p mu Omega 2}
    (hv : v ∈ w1p0Submodule mu Omega 2)
    (heq : ∀ φ : 𝓓(Omega, ℝ), ⟪W1p.gradient v, W1p.gradient (W1p.ofTestFunctionₗ mu Omega 2 φ)⟫_ℝ =
      ⟪h, W1p.gradient (W1p.ofTestFunctionₗ mu Omega 2 φ)⟫_ℝ) :
    (d1p0Submodule mu Omega 2).toSubmodule.starProjection h = W1p.gradient v := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (W1p.gradient_mem_d1p0Submodule hv) fun w hw => ?_
  have hs : IsClosed {w : Lp E 2 (mu.restrict Omega) | ⟪h - W1p.gradient v, w⟫_ℝ = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  rw [← SetLike.mem_coe, ClosedSubmodule.coe_toSubmodule, coe_d1p0Submodule] at hw
  refine closure_minimal ?_ hs hw
  rintro _ ⟨φ, rfl⟩
  rw [Set.mem_ofPred_eq, inner_sub_left, ← W1p.gradient_ofTestFunctionₗ (mu := mu), heq, sub_self]

end TauCeti
