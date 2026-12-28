/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.CompressedInverse
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.IteratedFDeriv.RingInverse

/-!
# The compressed inverse of the frozen normal model at every frequency

Near a pseudoholomorphic curve, Taubes's rescaled large-parameter Seiberg–Witten solutions are
modelled on `ℂ_base × ℂ_normal` by a plane vortex `x` in the normal factor. At a base frequency
`ξ ∈ ℂ` the frozen normal model is the bounded operator
(`TauCeti.SeibergWitten.sobolevFrequencyNormalModel`)

`T_ξ (u, v) = (L_x u - b_N(ξ) v, L_x* v + b_P(ξ) u) : H¹(ℂ)⁴ × H¹(ℂ)⁴ → L² ⊕₂ L²`,

where `L_x` is the gauge-fixed vortex operator. It is invertible for `ξ ≠ 0`, but its inverse blows
up as `ξ → 0`, on the *slow block*: the kernel of `L_x` in the source, and the space `K` of its
values in the second factor of the target
(`TauCeti.Analysis.PDE.SeibergWitten.NormalModel.CompressedInverse`). This file constructs the
inverse of the model between the *fast complements* of the slow block, as one family of operators
`G_ξ` defined at every frequency, and proves its estimates uniformly in `ξ`. So the low band
`|ξ| ≤ c`, the compact annulus `c ≤ |ξ| ≤ C₀` and the high band `|ξ| ≥ C₀` of the semiclassical
frequency `ξ = h ξ_base` are treated at once, and no estimate is interpolated between them.

Let `π` be the projection of `H¹(ℂ)⁴` onto the kernel of `L_x` along its `L²`-orthogonal
complement, and `Π` the orthogonal projection of `L²` onto `K`.

* **The stabilized model.** The operator `y ↦ T_ξ (u - π u, v) + (0, π u)`
  (`stabilizedSobolevNormalModel`) is `T_ξ` on the fast complement and an isomorphism from the
  kernel of `L_x` to `K` on the slow block. At a vortex it is invertible at every frequency,
  `ξ = 0` included (`isInvertible_stabilizedSobolevNormalModel`).
* **The compressed inverse.** `G_ξ` (`sobolevNormalModelCompressedInverse`) is the inverse of the
  stabilized model followed by `(u, v) ↦ (u - π u, v)`. The pair `y = (u, v) = G_ξ f` is the unique
  solution of `T_ξ y = (f₁, f₂ - Π f₂)` with `π u = 0`
  (`sobolevNormalModelCompressedInverse_eq_iff`), and `G_ξ (T_ξ (u, v)) = (u - π u, v)`
  (`sobolevNormalModelCompressedInverse_sobolevFrequencyNormalModel`). It is the complementary
  inverse `(Q f₁, R f₂)` at `ξ = 0`, and the fast part of `T_ξ⁻¹` at `ξ ≠ 0`.
* **Uniform bounds.** `‖G_ξ‖ ≤ max ‖Q‖ ‖R‖` from `L² ⊕₂ L²` to `H¹(ℂ)⁴ × H¹(ℂ)⁴`
  (`norm_sobolevNormalModelCompressedInverse_le`), where `Q` is the right inverse of `L_x` with
  values orthogonal to its kernel and `R` the left inverse of `L_x*` vanishing on `K`. Let `ι` be
  the inclusion of `H¹(ℂ)⁴ × H¹(ℂ)⁴` into `L² ⊕₂ L²`
  (`TauCeti.SeibergWitten.sobolevPairValues`), which takes a pair of fields to its values. With
  `M` a bound for `‖Q‖` and `‖R‖`, `‖ι G_ξ‖ ≤ (1 + ‖ι‖ M) / (1 + |ξ|)` on `L² ⊕₂ L²`
  (`norm_sobolevPairValues_comp_sobolevNormalModelCompressedInverse_le`).
* **Symbol estimates.** The model is affine in `ξ`, and its increments are the zeroth-order
  couplings `(p, q) ↦ (-b_N(η) q, b_P(η) p)`, of norm at most `|η|` on
  `L² ⊕₂ L²` (`TauCeti.SeibergWitten.sobolevFrequencyNormalModel_add`). So the resolvent
  identity `G_ξ - G_ζ = G_ζ (T_ζ - T_ξ) G_ξ`
  (`sobolevNormalModelCompressedInverse_sub_sobolevNormalModelCompressedInverse`) gives
  `G_{ξ + η} = G_ξ (1 + Λ η)⁻¹` for small `η`, with `‖Λ‖ ≤ ‖ι G_ξ‖`, and hence
  `‖D^k G(ξ)‖ ≤ k! ‖G_ξ‖ ‖ι G_ξ‖ ^ k`. With the uniform bounds, `G` is a symbol of order `0` from
  `L² ⊕₂ L²` to `H¹(ℂ)⁴ × H¹(ℂ)⁴`, and `ι G` is one of order `-1` on `L² ⊕₂ L²`
  (`norm_iteratedFDeriv_sobolevNormalModelCompressedInverse_le_div_pow`,
  `norm_iteratedFDeriv_sobolevPairValues_comp_sobolevNormalModelCompressedInverse_le_div_pow`).
* **Smoothness.** `G_ξ` is a smooth function of the `L∞` class of the vortex and of `ξ`, through
  `ξ = 0` (`contDiffAt_sobolevNormalModelCompressedInverse`), and so are the fast projection and
  the stabilized model (`contDiffAt_sobolevNormalModelFastProjection`,
  `contDiffAt_stabilizedSobolevNormalModel`).

The vortex is frozen here. For the vortices of a moving divisor, the joint smoothness and the
uniformity of the symbol estimates over compact windows of divisors are in
`TauCeti.Analysis.PDE.SeibergWitten.NormalModel.Window`.

## Main definitions

* `sobolevNormalModelFastProjection`: the projection `(u, v) ↦ (u - π u, v)`, idempotent, with
  values the pairs with `π u = 0` (`sobolevNormalModelFastProjection_eq_self_iff`).
* `stabilizedSobolevNormalModel`: the stabilized model.
* `sobolevNormalModelCompressedInverse`: the compressed inverse `G_ξ`.

## References

* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

namespace TauCeti.SeibergWitten

open Complex MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology Nat

local notation "μ⊤" => Measure.restrict (volume : Measure ℂ) ((⊤ : Opens ℂ) : Set ℂ)

local notation "H¹" => Fin 4 → W1p (volume : Measure ℂ) ⊤ 2

local notation "L²" => Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤

variable (a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤)

/-! ### The compressed inverse -/

/-- **The projection onto the fast complement**, `(u, v) ↦ (u - π u, v)`, where `π` is the
projection of `H¹(ℂ)⁴` onto the kernel of `L_x` along its `L²`-orthogonal complement. -/
def sobolevNormalModelFastProjection : H¹ × H¹ →L[ℝ] H¹ × H¹ :=
  .id ℝ (H¹ × H¹) - .inl ℝ H¹ H¹ ∘L ContinuousLinearMap.orthogonalKerProjection
    Vortex.sobolevFieldValues (Vortex.sobolevGaugeFixedOperator a) ∘L .fst ℝ H¹ H¹

/-- The projection onto the fast complement is `(u, v) ↦ (u - π u, v)`. -/
theorem sobolevNormalModelFastProjection_apply (y : H¹ × H¹) :
    sobolevNormalModelFastProjection a y =
      (y.1 - ContinuousLinearMap.orthogonalKerProjection Vortex.sobolevFieldValues
        (Vortex.sobolevGaugeFixedOperator a) y.1, y.2) := by
  refine Prod.ext ?_ ?_ <;> simp [sobolevNormalModelFastProjection]

/-- **The fast projection takes values in the fast complement**: `π (u - π u) = 0`. -/
theorem orthogonalKerProjection_fst_sobolevNormalModelFastProjection (y : H¹ × H¹) :
    ContinuousLinearMap.orthogonalKerProjection Vortex.sobolevFieldValues
      (Vortex.sobolevGaugeFixedOperator a) (sobolevNormalModelFastProjection a y).1 = 0 := by
  rw [sobolevNormalModelFastProjection_apply, map_sub,
    ContinuousLinearMap.orthogonalKerProjection_orthogonalKerProjection
      Vortex.sobolevFieldValues_injective, sub_self]

variable {a} in
/-- **The fast projection fixes exactly the fast complement**, the pairs `(u, v)` with
`π u = 0`. -/
theorem sobolevNormalModelFastProjection_eq_self_iff {y : H¹ × H¹} :
    sobolevNormalModelFastProjection a y = y ↔
      ContinuousLinearMap.orthogonalKerProjection Vortex.sobolevFieldValues
        (Vortex.sobolevGaugeFixedOperator a) y.1 = 0 := by
  rw [sobolevNormalModelFastProjection_apply, Prod.ext_iff]
  simp

/-- **The fast projection is idempotent.** -/
theorem isIdempotentElem_sobolevNormalModelFastProjection :
    IsIdempotentElem (sobolevNormalModelFastProjection a) :=
  ContinuousLinearMap.ext fun y ↦ sobolevNormalModelFastProjection_eq_self_iff.2
    (orthogonalKerProjection_fst_sobolevNormalModelFastProjection a y)

/-- **The stabilized normal model**: the frozen normal model `T_ξ` on the fast complement, and the
identification `k ↦ (0, k)` of the kernel of `L_x` with its values on the slow block. At a vortex,
unlike `T_ξ`, it is invertible at every frequency, `ξ = 0` included
(`TauCeti.SeibergWitten.isInvertible_stabilizedSobolevNormalModel`). -/
def stabilizedSobolevNormalModel (ξ : ℂ) : H¹ × H¹ →L[ℝ] WithLp 2 (L² × L²) :=
  sobolevFrequencyNormalModel a ξ ∘L sobolevNormalModelFastProjection a +
    (WithLp.prodContinuousLinearEquiv 2 ℝ L² L²).symm.toContinuousLinearMap ∘L
      .inr ℝ L² L² ∘L Vortex.sobolevFieldValues ∘L
        ContinuousLinearMap.orthogonalKerProjection Vortex.sobolevFieldValues
          (Vortex.sobolevGaugeFixedOperator a) ∘L .fst ℝ H¹ H¹

/-- The stabilized normal model is `y ↦ T_ξ (u - π u, v) + (0, π u)`. -/
theorem stabilizedSobolevNormalModel_apply (ξ : ℂ) (y : H¹ × H¹) :
    stabilizedSobolevNormalModel a ξ y =
      sobolevFrequencyNormalModel a ξ (sobolevNormalModelFastProjection a y) +
        WithLp.toLp 2 (0, Vortex.sobolevFieldValues
          (ContinuousLinearMap.orthogonalKerProjection Vortex.sobolevFieldValues
            (Vortex.sobolevGaugeFixedOperator a) y.1)) := by
  simp [stabilizedSobolevNormalModel]

/-- **The compressed inverse of the frozen normal model** at an arbitrary frequency `ξ`: the
inverse of the stabilized model, followed by the projection onto the fast complement. At a vortex
it inverts `T_ξ` between the fast complement and the pairs `f` with `Π f₂ = 0`, for every `ξ`,
and vanishes on the slow cokernel
(`TauCeti.SeibergWitten.sobolevNormalModelCompressedInverse_eq_iff`). -/
def sobolevNormalModelCompressedInverse (ξ : ℂ) : WithLp 2 (L² × L²) →L[ℝ] H¹ × H¹ :=
  sobolevNormalModelFastProjection a ∘L (stabilizedSobolevNormalModel a ξ).inverse

/-- The compressed inverse is the inverse of the stabilized model followed by the fast
projection, at every coefficient `a` and frequency `ξ`. -/
theorem sobolevNormalModelCompressedInverse_def (ξ : ℂ) :
    sobolevNormalModelCompressedInverse a ξ =
      sobolevNormalModelFastProjection a ∘L (stabilizedSobolevNormalModel a ξ).inverse :=
  (rfl)

variable {a} {x : ℂ → EuclideanSpace ℝ (Fin 4)}

/-- **The model commutes with the slow projections**: `T_ξ (u - π u, v) = (f₁, f₂ - Π f₂)` for
`f = T_ξ (u, v)`, at every frequency, whenever `a` is the class of a continuous field and `L_a` has
a finite-dimensional kernel. -/
theorem sobolevFrequencyNormalModel_sobolevNormalModelFastProjection (hx : Continuous x)
    (hax : a =ᵐ[μ⊤] x) [FiniteDimensional ℝ (Vortex.sobolevGaugeFixedOperator a).ker]
    [((Vortex.sobolevGaugeFixedOperator a).ker.map
      Vortex.sobolevFieldValues.toLinearMap).HasOrthogonalProjection]
    (ξ : ℂ) (y : H¹ × H¹) :
    sobolevFrequencyNormalModel a ξ (sobolevNormalModelFastProjection a y) =
      WithLp.toLp 2 ((sobolevFrequencyNormalModel a ξ y).fst,
        (sobolevFrequencyNormalModel a ξ y).snd - ((Vortex.sobolevGaugeFixedOperator a).ker.map
          Vortex.sobolevFieldValues.toLinearMap).starProjection
            (sobolevFrequencyNormalModel a ξ y).snd) := by
  have hπ := (ContinuousLinearMap.isOrthogonalKerProjection_orthogonalKerProjection
    Vortex.sobolevFieldValues_injective (Vortex.sobolevGaugeFixedOperator a)).mem_ker y.1
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hπ
  have h₁ : (sobolevFrequencyNormalModel a ξ (sobolevNormalModelFastProjection a y)).fst =
      (sobolevFrequencyNormalModel a ξ y).fst := by
    rw [fst_sobolevFrequencyNormalModel, fst_sobolevFrequencyNormalModel,
      sobolevNormalModelFastProjection_apply, map_sub, hπ, sub_zero]
  have h₂ : (sobolevFrequencyNormalModel a ξ (sobolevNormalModelFastProjection a y)).snd =
      (sobolevFrequencyNormalModel a ξ y).snd - ((Vortex.sobolevGaugeFixedOperator a).ker.map
        Vortex.sobolevFieldValues.toLinearMap).starProjection
          (sobolevFrequencyNormalModel a ξ y).snd := by
    rw [starProjection_snd_sobolevFrequencyNormalModel ξ hx hax,
      snd_sobolevFrequencyNormalModel, snd_sobolevFrequencyNormalModel,
      sobolevNormalModelFastProjection_apply, map_sub, map_sub,
      Vortex.sobolevFieldValues_orthogonalKerProjection, add_sub_assoc]
  refine (WithLp.ext_iff _).2 (Prod.ext ?_ ?_)
  · simp only [WithLp.ofLp_fst, h₁]
  · simp only [WithLp.ofLp_snd, h₂]

/-- **The projection onto the fast complement is smooth in the coefficient**: at an `L∞` class `a`
at which `L_a` is onto with a finite-dimensional kernel, such as the class of a vortex,
`b ↦ sobolevNormalModelFastProjection b` is smooth in operator norm. -/
theorem contDiffAt_sobolevNormalModelFastProjection {n : WithTop ℕ∞}
    [FiniteDimensional ℝ (Vortex.sobolevGaugeFixedOperator a).ker]
    (hsurj : Function.Surjective (Vortex.sobolevGaugeFixedOperator a)) :
    ContDiffAt ℝ n (sobolevNormalModelFastProjection :
      Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤ → H¹ × H¹ →L[ℝ] H¹ × H¹) a :=
  contDiffAt_const.sub (contDiffAt_const.clm_comp
    ((Vortex.contDiffAt_orthogonalKerProjection_sobolevGaugeFixedOperator hsurj).clm_comp
      contDiffAt_const))

/-- **The stabilized model is smooth in the coefficient and the frequency.** At an `L∞` class `a`
at which `L_a` is onto with a finite-dimensional kernel, such as the class of a vortex, and at every
frequency `ξ`, zero included, the stabilized model is a smooth function of the class and the
frequency, in operator norm. -/
theorem contDiffAt_stabilizedSobolevNormalModel {n : WithTop ℕ∞}
    [FiniteDimensional ℝ (Vortex.sobolevGaugeFixedOperator a).ker]
    (hsurj : Function.Surjective (Vortex.sobolevGaugeFixedOperator a)) (ξ : ℂ) :
    ContDiffAt ℝ n (fun p : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤ × ℂ ↦
      stabilizedSobolevNormalModel p.1 p.2) (a, ξ) := by
  have hE := (contDiffAt_sobolevNormalModelFastProjection (n := n) hsurj).comp (a, ξ)
    contDiffAt_fst
  have hπ := (Vortex.contDiffAt_orthogonalKerProjection_sobolevGaugeFixedOperator (n := n)
    hsurj).comp (a, ξ) contDiffAt_fst
  exact (contDiff_sobolevFrequencyNormalModel.contDiffAt.clm_comp hE).add
    (contDiffAt_const.clm_comp (contDiffAt_const.clm_comp (contDiffAt_const.clm_comp
      (hπ.clm_comp contDiffAt_const))))

section Vortex

variable (hx : ContDiff ℝ 1 x) (hsol : ∀ z, Vortex.equation x z = 0)
  (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
  (hcov : Tendsto (fun z ↦ Vortex.covariantDerivative x z 1) (cocompact ℂ) (𝓝 0))
  (hax : a =ᵐ[μ⊤] x)
include hx hsol hlim hcov hax

/-- The model is injective on the fast complement, at every frequency. -/
private theorem eq_of_sobolevFrequencyNormalModel_eq {ξ : ℂ} {y y' : H¹ × H¹}
    (hy : ContinuousLinearMap.orthogonalKerProjection Vortex.sobolevFieldValues
      (Vortex.sobolevGaugeFixedOperator a) y.1 = 0)
    (hy' : ContinuousLinearMap.orthogonalKerProjection Vortex.sobolevFieldValues
      (Vortex.sobolevGaugeFixedOperator a) y'.1 = 0)
    (h : sobolevFrequencyNormalModel a ξ y = sobolevFrequencyNormalModel a ξ y') : y = y' := by
  obtain ⟨h₁, h₂⟩ := norm_sub_orthogonalKerProjection_le_and_norm_le hx hsol hlim hcov hax ξ
    (y - y')
  rw [map_sub, h, sub_self, norm_zero, mul_zero] at h₁ h₂
  rw [Prod.fst_sub, map_sub, hy, hy', sub_self, sub_zero, norm_le_zero_iff, sub_eq_zero] at h₁
  rw [Prod.snd_sub, norm_le_zero_iff, sub_eq_zero] at h₂
  exact Prod.ext h₁ h₂

/-- The complementary inverse solves `T₀ y = (f₁, f₂ - Π f₂)` in the fast complement. -/
private theorem sobolevNormalModelComplementaryInverse_spec
    [((Vortex.sobolevGaugeFixedOperator a).ker.map
      Vortex.sobolevFieldValues.toLinearMap).HasOrthogonalProjection]
    (f : WithLp 2 (L² × L²)) :
    ContinuousLinearMap.orthogonalKerProjection Vortex.sobolevFieldValues
        (Vortex.sobolevGaugeFixedOperator a) (sobolevNormalModelComplementaryInverse a f).1 = 0 ∧
      sobolevFrequencyNormalModel a 0 (sobolevNormalModelComplementaryInverse a f) =
        WithLp.toLp 2 (f.fst, f.snd - ((Vortex.sobolevGaugeFixedOperator a).ker.map
          Vortex.sobolevFieldValues.toLinearMap).starProjection f.snd) := by
  have hπ := Vortex.isOrthogonalKerProjection_sobolevGaugeFixedOperator hx hsol hlim hcov hax
  have := Vortex.finiteDimensional_ker_sobolevGaugeFixedOperator hx hsol hlim hcov hax
  have hsurj := Vortex.sobolevGaugeFixedOperator_surjective hx hsol hlim hax
  have hQ := (ContinuousLinearMap.IsFredholm.of_surjective
    hsurj).isOrthogonalRightInverse_orthogonalRightInverse Vortex.sobolevFieldValues_injective hsurj
  obtain ⟨h₁, h₂⟩ := sobolevFrequencyNormalModel_zero_sobolevNormalModelComplementaryInverse hx
    hsol hlim hcov hax f
  refine ⟨?_, (WithLp.ext_iff _).2 (Prod.ext ?_ ?_)⟩
  · rw [sobolevNormalModelComplementaryInverse_apply]
    exact (hπ.apply_eq_zero_iff Vortex.sobolevFieldValues_injective).2 (hQ.inner_eq_zero f.fst)
  · simp only [WithLp.ofLp_fst, h₁]
  · simp only [WithLp.ofLp_snd, h₂]

/-- The equation `T_ξ y = (f₁, f₂ - Π f₂)` has a solution in the fast complement, at every
frequency. -/
private theorem exists_sobolevFrequencyNormalModel_eq
    [((Vortex.sobolevGaugeFixedOperator a).ker.map
      Vortex.sobolevFieldValues.toLinearMap).HasOrthogonalProjection]
    (ξ : ℂ) (f : WithLp 2 (L² × L²)) :
    ∃ y : H¹ × H¹, ContinuousLinearMap.orthogonalKerProjection Vortex.sobolevFieldValues
        (Vortex.sobolevGaugeFixedOperator a) y.1 = 0 ∧
      sobolevFrequencyNormalModel a ξ y = WithLp.toLp 2 (f.fst, f.snd -
        ((Vortex.sobolevGaugeFixedOperator a).ker.map
          Vortex.sobolevFieldValues.toLinearMap).starProjection f.snd) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · -- At frequency zero the solution is the complementary inverse.
    exact ⟨_, sobolevNormalModelComplementaryInverse_spec hx hsol hlim hcov hax f⟩
  · -- At a nonzero frequency it is the inverse, whose slow part is `b_P(ξ⁻¹) Π (f₂ - Π f₂) = 0`.
    have := Vortex.finiteDimensional_ker_sobolevGaugeFixedOperator hx hsol hlim hcov hax
    refine ⟨(sobolevFrequencyNormalModelEquiv ξ hx hsol hlim hcov hax hξ).symm _,
      Vortex.sobolevFieldValues_injective ?_,
      sobolevFrequencyNormalModel_sobolevFrequencyNormalModelEquiv_symm_apply ξ hx hsol hlim hcov
        hax hξ _⟩
    rw [Vortex.sobolevFieldValues_orthogonalKerProjection,
      starProjection_fst_sobolevFrequencyNormalModelEquiv_symm hx hsol hlim hcov hax hξ,
      WithLp.toLp_snd, map_sub, Submodule.starProjection_starProjection_apply, sub_self, map_zero,
      map_zero]

/-- The stabilized model is onto: for `y` in the fast complement with `T_ξ y = (f₁, f₂ - Π f₂)`
and `k` in the kernel of `L_x` with values `Π f₂`, it maps `w = y + (k, 0)` to `f`, and the fast
part of `w` is `y`. -/
private theorem exists_stabilizedSobolevNormalModel_eq
    [((Vortex.sobolevGaugeFixedOperator a).ker.map
      Vortex.sobolevFieldValues.toLinearMap).HasOrthogonalProjection]
    (ξ : ℂ) (f : WithLp 2 (L² × L²)) :
    ∃ w : H¹ × H¹, stabilizedSobolevNormalModel a ξ w = f ∧
      ContinuousLinearMap.orthogonalKerProjection Vortex.sobolevFieldValues
        (Vortex.sobolevGaugeFixedOperator a) (sobolevNormalModelFastProjection a w).1 = 0 ∧
      sobolevFrequencyNormalModel a ξ (sobolevNormalModelFastProjection a w) =
        WithLp.toLp 2 (f.fst, f.snd - ((Vortex.sobolevGaugeFixedOperator a).ker.map
          Vortex.sobolevFieldValues.toLinearMap).starProjection f.snd) := by
  have hπ := Vortex.isOrthogonalKerProjection_sobolevGaugeFixedOperator hx hsol hlim hcov hax
  obtain ⟨y, hy, hyf⟩ := exists_sobolevFrequencyNormalModel_eq hx hsol hlim hcov hax ξ f
  obtain ⟨k, hk, hkf⟩ := Submodule.starProjection_apply_mem
    ((Vortex.sobolevGaugeFixedOperator a).ker.map Vortex.sobolevFieldValues.toLinearMap) f.snd
  rw [ContinuousLinearMap.coe_coe] at hkf
  have hπk := hπ.apply_of_mem_ker Vortex.sobolevFieldValues_injective hk
  have hE : sobolevNormalModelFastProjection a (y + (k, 0)) = y := by
    simp [sobolevNormalModelFastProjection_apply, hy, hπk]
  refine ⟨y + (k, 0), ?_, hE.symm ▸ hy, hE.symm ▸ hyf⟩
  rw [stabilizedSobolevNormalModel_apply, hE, hyf]
  refine (WithLp.ext_iff _).2 (Prod.ext ?_ ?_)
  · simp
  · simp [hy, hπk, hkf]

/-- **The stabilized normal model is invertible at every frequency**, `ξ = 0` included, at a `C¹`
vortex `x` with `|α| → 1` and `∇₁ α → 0` at infinity. -/
theorem isInvertible_stabilizedSobolevNormalModel (ξ : ℂ) :
    (stabilizedSobolevNormalModel a ξ).IsInvertible := by
  have := Vortex.finiteDimensional_ker_sobolevGaugeFixedOperator hx hsol hlim hcov hax
  have hinj : Function.Injective (stabilizedSobolevNormalModel a ξ) := by
    refine (injective_iff_map_eq_zero _).2 fun y hy ↦ ?_
    rw [stabilizedSobolevNormalModel_apply,
      sobolevFrequencyNormalModel_sobolevNormalModelFastProjection hx.continuous hax,
      Vortex.sobolevFieldValues_orthogonalKerProjection] at hy
    -- The slow component of the equation is `Π u = 0`.
    set K := (Vortex.sobolevGaugeFixedOperator a).ker.map Vortex.sobolevFieldValues.toLinearMap
    have hu : K.starProjection (Vortex.sobolevFieldValues y.1) = 0 := by
      simpa [K, Submodule.starProjection_starProjection_apply] using
        congr(K.starProjection (WithLp.snd $hy))
    have hπu : ContinuousLinearMap.orthogonalKerProjection Vortex.sobolevFieldValues
        (Vortex.sobolevGaugeFixedOperator a) y.1 = 0 :=
      Vortex.sobolevFieldValues_injective (by
        rw [Vortex.sobolevFieldValues_orthogonalKerProjection, hu, map_zero])
    rw [← sobolevFrequencyNormalModel_sobolevNormalModelFastProjection hx.continuous hax,
      sobolevNormalModelFastProjection_apply, hπu, sub_zero, hu, Prod.mk_zero_zero,
      WithLp.toLp_zero, add_zero] at hy
    exact eq_of_sobolevFrequencyNormalModel_eq hx hsol hlim hcov hax (ξ := ξ) hπu (by simp)
      (hy.trans (map_zero _).symm)
  have hsurj : Function.Surjective (stabilizedSobolevNormalModel a ξ) := fun f ↦
    (exists_stabilizedSobolevNormalModel_eq hx hsol hlim hcov hax ξ f).imp fun _ h ↦ h.1
  exact ContinuousLinearMap.isInvertible_iff_bijective.2 ⟨hinj, hsurj⟩

/-- **The characterization of the compressed inverse.** At a `C¹` vortex `x` with `|α| → 1` and
`∇₁ α → 0` at infinity, for every frequency `ξ`, the pair `y = (u, v) = G_ξ f` is the unique
solution of `T_ξ y = (f₁, f₂ - Π f₂)` in the fast complement `π u = 0`. -/
theorem sobolevNormalModelCompressedInverse_eq_iff
    [((Vortex.sobolevGaugeFixedOperator a).ker.map
      Vortex.sobolevFieldValues.toLinearMap).HasOrthogonalProjection]
    {ξ : ℂ} {f : WithLp 2 (L² × L²)} {y : H¹ × H¹} :
    sobolevNormalModelCompressedInverse a ξ f = y ↔
      ContinuousLinearMap.orthogonalKerProjection Vortex.sobolevFieldValues
          (Vortex.sobolevGaugeFixedOperator a) y.1 = 0 ∧
        sobolevFrequencyNormalModel a ξ y = WithLp.toLp 2 (f.fst, f.snd -
          ((Vortex.sobolevGaugeFixedOperator a).ker.map
            Vortex.sobolevFieldValues.toLinearMap).starProjection f.snd) := by
  -- It suffices that the compressed inverse solves the equation.
  suffices h : ContinuousLinearMap.orthogonalKerProjection Vortex.sobolevFieldValues
        (Vortex.sobolevGaugeFixedOperator a) (sobolevNormalModelCompressedInverse a ξ f).1 = 0 ∧
      sobolevFrequencyNormalModel a ξ (sobolevNormalModelCompressedInverse a ξ f) =
        WithLp.toLp 2 (f.fst, f.snd - ((Vortex.sobolevGaugeFixedOperator a).ker.map
          Vortex.sobolevFieldValues.toLinearMap).starProjection f.snd) from
    ⟨fun hy ↦ hy ▸ h, fun hy ↦ eq_of_sobolevFrequencyNormalModel_eq hx hsol hlim hcov hax h.1 hy.1
      (h.2.trans hy.2.symm)⟩
  obtain ⟨w, hw, hw₀, hwf⟩ := exists_stabilizedSobolevNormalModel_eq hx hsol hlim hcov hax ξ f
  have h := congr($((isInvertible_stabilizedSobolevNormalModel hx hsol hlim hcov hax
    ξ).inverse_comp_self) w)
  rw [ContinuousLinearMap.comp_apply, hw, ContinuousLinearMap.id_apply] at h
  rw [sobolevNormalModelCompressedInverse_def, ContinuousLinearMap.comp_apply, h]
  exact ⟨hw₀, hwf⟩

/-- **The model undoes the compressed inverse up to the cokernel projection**, at every
frequency: `T_ξ (G_ξ f) = (f₁, f₂ - Π f₂)`. -/
theorem sobolevFrequencyNormalModel_sobolevNormalModelCompressedInverse
    [((Vortex.sobolevGaugeFixedOperator a).ker.map
      Vortex.sobolevFieldValues.toLinearMap).HasOrthogonalProjection]
    (ξ : ℂ) (f : WithLp 2 (L² × L²)) :
    sobolevFrequencyNormalModel a ξ (sobolevNormalModelCompressedInverse a ξ f) =
      WithLp.toLp 2 (f.fst, f.snd - ((Vortex.sobolevGaugeFixedOperator a).ker.map
        Vortex.sobolevFieldValues.toLinearMap).starProjection f.snd) :=
  ((sobolevNormalModelCompressedInverse_eq_iff hx hsol hlim hcov hax).1 rfl).2

/-- **The compressed inverse takes values in the fast complement**: `π u = 0` for
`(u, v) = G_ξ f`. -/
theorem orthogonalKerProjection_fst_sobolevNormalModelCompressedInverse (ξ : ℂ)
    (f : WithLp 2 (L² × L²)) :
    ContinuousLinearMap.orthogonalKerProjection Vortex.sobolevFieldValues
      (Vortex.sobolevGaugeFixedOperator a) (sobolevNormalModelCompressedInverse a ξ f).1 = 0 := by
  have := Vortex.finiteDimensional_ker_sobolevGaugeFixedOperator hx hsol hlim hcov hax
  exact ((sobolevNormalModelCompressedInverse_eq_iff hx hsol hlim hcov hax).1 rfl).1

/-- **The compressed inverse undoes the model up to the kernel projection**, at every frequency:
`G_ξ (T_ξ (u, v)) = (u - π u, v)`. -/
theorem sobolevNormalModelCompressedInverse_sobolevFrequencyNormalModel (ξ : ℂ) (y : H¹ × H¹) :
    sobolevNormalModelCompressedInverse a ξ (sobolevFrequencyNormalModel a ξ y) =
      sobolevNormalModelFastProjection a y := by
  have := Vortex.finiteDimensional_ker_sobolevGaugeFixedOperator hx hsol hlim hcov hax
  exact (sobolevNormalModelCompressedInverse_eq_iff hx hsol hlim hcov hax).2
    ⟨orthogonalKerProjection_fst_sobolevNormalModelFastProjection a y,
      sobolevFrequencyNormalModel_sobolevNormalModelFastProjection hx.continuous hax ξ y⟩

/-- **The compressed inverse vanishes on the slow cokernel**: `G_ξ f` only depends on
`(f₁, f₂ - Π f₂)`. -/
theorem sobolevNormalModelCompressedInverse_toLp_sub_starProjection
    [((Vortex.sobolevGaugeFixedOperator a).ker.map
      Vortex.sobolevFieldValues.toLinearMap).HasOrthogonalProjection]
    (ξ : ℂ) (f : WithLp 2 (L² × L²)) :
    sobolevNormalModelCompressedInverse a ξ (WithLp.toLp 2 (f.fst, f.snd -
      ((Vortex.sobolevGaugeFixedOperator a).ker.map
        Vortex.sobolevFieldValues.toLinearMap).starProjection f.snd)) =
      sobolevNormalModelCompressedInverse a ξ f := by
  rw [← sobolevFrequencyNormalModel_sobolevNormalModelCompressedInverse hx hsol hlim hcov hax ξ f,
    sobolevNormalModelCompressedInverse_sobolevFrequencyNormalModel hx hsol hlim hcov hax,
    sobolevNormalModelFastProjection_eq_self_iff.2
      (orthogonalKerProjection_fst_sobolevNormalModelCompressedInverse hx hsol hlim hcov hax ξ f)]

/-- **At frequency zero the compressed inverse is the complementary inverse** `(Q f₁, R f₂)`. -/
theorem sobolevNormalModelCompressedInverse_zero :
    sobolevNormalModelCompressedInverse a 0 = sobolevNormalModelComplementaryInverse a := by
  have := Vortex.finiteDimensional_ker_sobolevGaugeFixedOperator hx hsol hlim hcov hax
  exact ContinuousLinearMap.ext fun f ↦
    (sobolevNormalModelCompressedInverse_eq_iff hx hsol hlim hcov hax).2
      (sobolevNormalModelComplementaryInverse_spec hx hsol hlim hcov hax f)

/-- **At a nonzero frequency the compressed inverse is the fast part of the inverse** of the
frozen normal model. -/
theorem sobolevNormalModelCompressedInverse_eq_comp_inverse {ξ : ℂ} (hξ : ξ ≠ 0) :
    sobolevNormalModelCompressedInverse a ξ =
      sobolevNormalModelFastProjection a ∘L (sobolevFrequencyNormalModel a ξ).inverse := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have h := congr($((isInvertible_sobolevFrequencyNormalModel ξ hx hsol hlim hcov hax
    hξ).self_comp_inverse) f)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h
  rw [ContinuousLinearMap.comp_apply,
    ← sobolevNormalModelCompressedInverse_sobolevFrequencyNormalModel hx hsol hlim hcov hax ξ, h]

/-! ### Bounds uniform in the frequency -/

/-- The model does not increase norms after the compressed inverse: `‖T_ξ (G_ξ f)‖ ≤ ‖f‖`. -/
theorem norm_sobolevFrequencyNormalModel_sobolevNormalModelCompressedInverse_le (ξ : ℂ)
    (f : WithLp 2 (L² × L²)) :
    ‖sobolevFrequencyNormalModel a ξ (sobolevNormalModelCompressedInverse a ξ f)‖ ≤ ‖f‖ := by
  have := Vortex.finiteDimensional_ker_sobolevGaugeFixedOperator hx hsol hlim hcov hax
  set K := (Vortex.sobolevGaugeFixedOperator a).ker.map Vortex.sobolevFieldValues.toLinearMap
  have h : ‖f.snd - K.starProjection f.snd‖ ≤ ‖f.snd‖ := by
    rw [← Submodule.starProjection_orthogonal_val]
    exact Kᗮ.norm_starProjection_apply_le _
  rw [sobolevFrequencyNormalModel_sobolevNormalModelCompressedInverse hx hsol hlim hcov hax]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2 f]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  exact add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) h 2) _

/-- **The compressed inverse is bounded uniformly in the frequency**, as an operator from
`L² ⊕₂ L²` to `H¹ × H¹`: `‖G_ξ‖ ≤ max ‖Q‖ ‖R‖`, with `Q` the right inverse of `L_x` with values
orthogonal to its kernel and `R` the left inverse of `L_x*` vanishing on the orthogonal complement
of its range. -/
theorem norm_sobolevNormalModelCompressedInverse_le (ξ : ℂ) :
    ‖sobolevNormalModelCompressedInverse a ξ‖ ≤
      max ‖ContinuousLinearMap.orthogonalRightInverse Vortex.sobolevFieldValues
        (Vortex.sobolevGaugeFixedOperator a)‖
        ‖(Vortex.sobolevGaugeFixedAdjoint a).orthogonalLeftInverse‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (le_max_of_le_left (ContinuousLinearMap.opNorm_nonneg _)) fun f ↦ ?_
  obtain ⟨h₁, h₂⟩ := norm_sub_orthogonalKerProjection_le_and_norm_le hx hsol hlim hcov hax ξ
    (sobolevNormalModelCompressedInverse a ξ f)
  have h := norm_sobolevFrequencyNormalModel_sobolevNormalModelCompressedInverse_le hx hsol hlim
    hcov hax ξ f
  rw [orthogonalKerProjection_fst_sobolevNormalModelCompressedInverse hx hsol hlim hcov hax,
    sub_zero] at h₁
  rw [Prod.norm_def]
  exact max_le (h₁.trans (by gcongr; exact le_max_left _ _))
    (h₂.trans (by gcongr; exact le_max_right _ _))

/-- **Clifford decay of the compressed inverse**: `|ξ| ‖ι (G_ξ f)‖ ≤ ‖f‖`, where
`ι = sobolevPairValues` is the inclusion of `H¹ × H¹` into `L² ⊕₂ L²`. -/
theorem norm_mul_norm_sobolevPairValues_sobolevNormalModelCompressedInverse_le (ξ : ℂ)
    (f : WithLp 2 (L² × L²)) :
    ‖ξ‖ * ‖sobolevPairValues (sobolevNormalModelCompressedInverse a ξ f)‖ ≤ ‖f‖ := by
  refine le_trans ?_ (norm_sobolevFrequencyNormalModel_sobolevNormalModelCompressedInverse_le hx
    hsol hlim hcov hax ξ f)
  refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
  rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2, sobolevPairValues_apply]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  exact mul_norm_sq_add_norm_sq_le_norm_sobolevFrequencyNormalModel_sq ξ hx.continuous hax _

/-- **The compressed inverse gains one power of the frequency on `L² ⊕₂ L²`.** If `M` bounds the
right inverse `Q` of `L_x` and the left inverse `R` of `L_x*`, then
`‖ι G_ξ‖ ≤ (1 + ‖ι‖ M) / (1 + |ξ|)` at every frequency `ξ`, where `ι = sobolevPairValues` is the
inclusion of `H¹ × H¹` into `L² ⊕₂ L²`. -/
theorem norm_sobolevPairValues_comp_sobolevNormalModelCompressedInverse_le {M : ℝ}
    (hQ : ‖ContinuousLinearMap.orthogonalRightInverse Vortex.sobolevFieldValues
      (Vortex.sobolevGaugeFixedOperator a)‖ ≤ M)
    (hR : ‖(Vortex.sobolevGaugeFixedAdjoint a).orthogonalLeftInverse‖ ≤ M) (ξ : ℂ) :
    ‖sobolevPairValues ∘L sobolevNormalModelCompressedInverse a ξ‖ ≤
      (1 + ‖sobolevPairValues‖ * M) / (1 + ‖ξ‖) := by
  have hM : 0 ≤ M := (ContinuousLinearMap.opNorm_nonneg _).trans hQ
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  have h₁ : ‖sobolevPairValues (sobolevNormalModelCompressedInverse a ξ f)‖ ≤
      ‖sobolevPairValues‖ * (M * ‖f‖) :=
    ContinuousLinearMap.le_opNorm_of_le _ (ContinuousLinearMap.le_of_opNorm_le _
      ((norm_sobolevNormalModelCompressedInverse_le hx hsol hlim hcov hax ξ).trans
        (max_le hQ hR)) f)
  have h₂ := norm_mul_norm_sobolevPairValues_sobolevNormalModelCompressedInverse_le hx hsol hlim
    hcov hax ξ f
  rw [ContinuousLinearMap.comp_apply, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-! ### The resolvent identity and the derivatives in the frequency -/

/-- **The resolvent identity of the compressed inverses**: for all frequencies `ξ` and `ζ`,
`G_ξ - G_ζ = G_ζ (T_ζ - T_ξ) G_ξ`. -/
theorem sobolevNormalModelCompressedInverse_sub_sobolevNormalModelCompressedInverse (ξ ζ : ℂ) :
    sobolevNormalModelCompressedInverse a ξ - sobolevNormalModelCompressedInverse a ζ =
      sobolevNormalModelCompressedInverse a ζ ∘L
        (sobolevFrequencyNormalModel a ζ - sobolevFrequencyNormalModel a ξ) ∘L
          sobolevNormalModelCompressedInverse a ξ := by
  have := Vortex.finiteDimensional_ker_sobolevGaugeFixedOperator hx hsol hlim hcov hax
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, sub_apply, map_sub,
    sobolevNormalModelCompressedInverse_sobolevFrequencyNormalModel hx hsol hlim hcov hax,
    sobolevFrequencyNormalModel_sobolevNormalModelCompressedInverse hx hsol hlim hcov hax,
    sobolevNormalModelCompressedInverse_toLp_sub_starProjection hx hsol hlim hcov hax,
    sobolevNormalModelFastProjection_eq_self_iff.2
      (orthogonalKerProjection_fst_sobolevNormalModelCompressedInverse hx hsol hlim hcov hax ξ f)]

/-- The resolvent identity in the form `G_{ξ + η} (1 + Λ η) = G_ξ`, with `Λ` linear in `η` and
`‖Λ‖ ≤ ‖ι G_ξ‖`, where `ι = sobolevPairValues`. -/
private theorem exists_sobolevNormalModelCompressedInverse_add_comp (ξ : ℂ) :
    ∃ Λ : ℂ →L[ℝ] WithLp 2 (L² × L²) →L[ℝ] WithLp 2 (L² × L²),
      ‖Λ‖ ≤ ‖sobolevPairValues ∘L sobolevNormalModelCompressedInverse a ξ‖ ∧
      ∀ η, sobolevNormalModelCompressedInverse a (ξ + η) ∘L (1 + Λ η) =
        sobolevNormalModelCompressedInverse a ξ := by
  set g := sobolevPairValues ∘L sobolevNormalModelCompressedInverse a ξ
  refine ⟨(ContinuousLinearMap.compL ℝ _ _ _).flip g ∘L frequencyNormalModelCoupling, ?_,
    fun η ↦ ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _) fun η ↦ ?_
    calc ‖frequencyNormalModelCoupling η ∘L g‖ ≤ ‖frequencyNormalModelCoupling η‖ * ‖g‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖η‖ * ‖g‖ := by gcongr; exact norm_frequencyNormalModelCoupling_apply_le η
      _ = ‖g‖ * ‖η‖ := mul_comm _ _
  · have h := sobolevNormalModelCompressedInverse_sub_sobolevNormalModelCompressedInverse
      hx hsol hlim hcov hax ξ (ξ + η)
    refine ContinuousLinearMap.ext fun f ↦ ?_
    have hf := congr($h f)
    rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, sub_apply,
      sobolevFrequencyNormalModel_add, add_sub_cancel_left, sub_eq_iff_eq_add] at hf
    rw [hf, ContinuousLinearMap.comp_apply, add_apply, map_add, add_comm]
    simp only [g, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply]

/-- **The derivatives of the compressed inverse in the frequency.** At every frequency `ξ`, zero
included, `‖D^k G(ξ)‖ ≤ k! ‖G_ξ‖ ‖ι G_ξ‖ ^ k` for operators from `L² ⊕₂ L²` to `H¹ × H¹`, where
`ι = sobolevPairValues` is the inclusion of `H¹ × H¹` into `L² ⊕₂ L²`: each derivative costs one
factor of the inverse on `L² ⊕₂ L²`. -/
theorem norm_iteratedFDeriv_sobolevNormalModelCompressedInverse_le (k : ℕ) (ξ : ℂ) :
    ‖iteratedFDeriv ℝ k (sobolevNormalModelCompressedInverse a) ξ‖ ≤
      k ! * ‖sobolevNormalModelCompressedInverse a ξ‖ *
        ‖sobolevPairValues ∘L sobolevNormalModelCompressedInverse a ξ‖ ^ k := by
  obtain ⟨Λ, hΛ, h⟩ := exists_sobolevNormalModelCompressedInverse_add_comp hx hsol hlim hcov hax ξ
  exact (norm_iteratedFDeriv_le_of_comp_one_add (.of_forall h) k).trans (by gcongr)

/-- **The derivatives of the compressed inverse on `L² ⊕₂ L²`.** At every frequency `ξ`, zero
included, `‖D^k (ι G)(ξ)‖ ≤ k! ‖ι G_ξ‖ ^ (k + 1)`, where `ι = sobolevPairValues` is the inclusion
of `H¹ × H¹` into `L² ⊕₂ L²`. -/
theorem norm_iteratedFDeriv_sobolevPairValues_comp_sobolevNormalModelCompressedInverse_le (k : ℕ)
    (ξ : ℂ) :
    ‖iteratedFDeriv ℝ k
        (fun ζ ↦ sobolevPairValues ∘L sobolevNormalModelCompressedInverse a ζ) ξ‖ ≤
      k ! * ‖sobolevPairValues ∘L sobolevNormalModelCompressedInverse a ξ‖ ^ (k + 1) := by
  obtain ⟨Λ, hΛ, h⟩ := exists_sobolevNormalModelCompressedInverse_add_comp hx hsol hlim hcov hax ξ
  refine (norm_iteratedFDeriv_le_of_comp_one_add (Λ := Λ) (.of_forall fun η ↦ ?_) k).trans ?_
  · rw [ContinuousLinearMap.comp_assoc, h]
  · rw [pow_succ', ← mul_assoc]
    gcongr

/-- **The symbol estimates of the compressed inverse.** If `M` bounds the right inverse `Q` of
`L_x` and the left inverse `R` of `L_x*`, then with `B = 1 + ‖ι‖ M`, for every order `k` and every
frequency `ξ`, `‖D^k G(ξ)‖ ≤ k! M (B / (1 + |ξ|)) ^ k`, where `ι = sobolevPairValues` is the
inclusion of `H¹ × H¹` into `L² ⊕₂ L²`. So `G` is a symbol of order `0` with values in the
operators from `L² ⊕₂ L²` to `H¹ × H¹`. -/
theorem norm_iteratedFDeriv_sobolevNormalModelCompressedInverse_le_div_pow {M : ℝ}
    (hQ : ‖ContinuousLinearMap.orthogonalRightInverse Vortex.sobolevFieldValues
      (Vortex.sobolevGaugeFixedOperator a)‖ ≤ M)
    (hR : ‖(Vortex.sobolevGaugeFixedAdjoint a).orthogonalLeftInverse‖ ≤ M) (k : ℕ) (ξ : ℂ) :
    ‖iteratedFDeriv ℝ k (sobolevNormalModelCompressedInverse a) ξ‖ ≤
      k ! * M * ((1 + ‖sobolevPairValues‖ * M) / (1 + ‖ξ‖)) ^ k := by
  have h₀ := (norm_sobolevNormalModelCompressedInverse_le hx hsol hlim hcov hax ξ).trans
    (max_le hQ hR)
  have h₁ := norm_sobolevPairValues_comp_sobolevNormalModelCompressedInverse_le hx hsol hlim hcov
    hax hQ hR ξ
  have hM : 0 ≤ M := (ContinuousLinearMap.opNorm_nonneg _).trans hQ
  exact (norm_iteratedFDeriv_sobolevNormalModelCompressedInverse_le hx hsol hlim hcov hax k
    ξ).trans (by gcongr)

/-- **The symbol estimates of the compressed inverse on `L² ⊕₂ L²`.** If `M` bounds the right
inverse `Q` of `L_x` and the left inverse `R` of `L_x*`, then with `B = 1 + ‖ι‖ M`, for every order
`k` and every frequency `ξ`, `‖D^k (ι G)(ξ)‖ ≤ k! (B / (1 + |ξ|)) ^ (k + 1)`, where
`ι = sobolevPairValues` is the inclusion of `H¹ × H¹` into `L² ⊕₂ L²`. So `ι G` is a symbol of
order `-1` with values in the operators on `L² ⊕₂ L²`. -/
theorem norm_iteratedFDeriv_sobolevPairValues_comp_sobolevNormalModelCompressedInverse_le_div_pow
    {M : ℝ}
    (hQ : ‖ContinuousLinearMap.orthogonalRightInverse Vortex.sobolevFieldValues
      (Vortex.sobolevGaugeFixedOperator a)‖ ≤ M)
    (hR : ‖(Vortex.sobolevGaugeFixedAdjoint a).orthogonalLeftInverse‖ ≤ M) (k : ℕ) (ξ : ℂ) :
    ‖iteratedFDeriv ℝ k
        (fun ζ ↦ sobolevPairValues ∘L sobolevNormalModelCompressedInverse a ζ) ξ‖ ≤
      k ! * ((1 + ‖sobolevPairValues‖ * M) / (1 + ‖ξ‖)) ^ (k + 1) := by
  have h₁ := norm_sobolevPairValues_comp_sobolevNormalModelCompressedInverse_le hx hsol hlim hcov
    hax hQ hR ξ
  exact (norm_iteratedFDeriv_sobolevPairValues_comp_sobolevNormalModelCompressedInverse_le hx hsol
    hlim hcov hax k ξ).trans (by gcongr)

/-- **The compressed inverse is smooth in the vortex and the frequency.** At the `L∞` class `a` of
a vortex and at every frequency `ξ`, zero included, `(a, ξ) ↦ G_ξ` is smooth in operator norm. -/
theorem contDiffAt_sobolevNormalModelCompressedInverse {n : WithTop ℕ∞} (ξ : ℂ) :
    ContDiffAt ℝ n (fun p : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤ × ℂ ↦
      sobolevNormalModelCompressedInverse p.1 p.2) (a, ξ) := by
  have := Vortex.finiteDimensional_ker_sobolevGaugeFixedOperator hx hsol hlim hcov hax
  have hsurj := Vortex.sobolevGaugeFixedOperator_surjective hx hsol hlim hax
  simp only [sobolevNormalModelCompressedInverse_def]
  exact ((contDiffAt_sobolevNormalModelFastProjection hsurj).comp (a, ξ) contDiffAt_fst).clm_comp
    ((contDiffAt_stabilizedSobolevNormalModel hsurj ξ).clm_inverse
      (isInvertible_stabilizedSobolevNormalModel hx hsol hlim hcov hax ξ))

end Vortex

end TauCeti.SeibergWitten
