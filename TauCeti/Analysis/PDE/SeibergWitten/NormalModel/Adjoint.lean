/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.UniformInverse
import TauCeti.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.PDE.Vortex.Divisor.Basic
import TauCeti.Analysis.PDE.Vortex.DerivativeDecay
import TauCeti.Analysis.PDE.Vortex.SpectralGap
import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication

/-!
# The adjoint of the compressed inverse of the frozen normal model

In Taubes's normal model near a pseudoholomorphic curve, the linearized vortex operator
`L` and its adjoint occur in opposite slots. Write `T_ξ` for the frozen model at base
frequency `ξ`, `ι` for the inclusion of pairs of Sobolev fields into the real Hilbert space
`L² ⊕₂ L²`, and `S` for interchange of the two slots. The adjoint equation pairs the rows
in reverse order and conjugates the frequency.

At a vortex, let `Π` project onto the values of the kernel of `L`. The compressed inverse
`G_ξ` inverts `T_ξ` from the pairs with `Π u = 0` to the pairs with `Π f₂ = 0`. We prove
`(ι G_ξ)† = S ι G_(conj ξ) S` at *every* frequency. This gives the weak adjoint equation
on the fast complement an explicit Sobolev solution without dividing by the frequency.
The distinction matters near zero, where the full inverse can diverge.

Testing also on the kernel recovers the full adjoint domain. For the compressed adjoint,
even a bound on the pairing against fast tests suffices. We use
`LinearMap.exists_comp_eq_of_norm_le` and the Riesz representation theorem to recover
the datum, then apply the uniform vortex spectral gap of
`TauCeti.Vortex.exists_pos_forall_mul_integral_norm_sq_le_integral_norm_sq_gaugeFixedAdjoint`.
The resulting bound `(c + |ξ|²) ‖g‖² ≤ C²` for fast pairs uses a single `c > 0` at each
degree, including when zeros collide or separate.

## References

* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

namespace TauCeti.SeibergWitten

open Complex MeasureTheory Filter TopologicalSpace ContinuousLinearMap
open scoped ContDiff NNReal ENNReal Topology RealInnerProductSpace ComplexConjugate

local notation "μ⊤" => Measure.restrict (volume : Measure ℂ) ((⊤ : Opens ℂ) : Set ℂ)
local notation "H¹" => Fin 4 → W1p (volume : Measure ℂ) ⊤ 2
local notation "L²" => Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤
local notation "Y" => WithLp 2 (L² × L²)
local notation "S" => LinearIsometryEquiv.withLpProdComm 2 ℝ L² L²

variable {a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {x : ℂ → EuclideanSpace ℝ (Fin 4)}

/-- **Sobolev adjoint identity.** For any continuous field with bounded class `a`, the formal
adjoint of `T_ξ` acts by `T_(conj ξ)` with the two slots interchanged in source and target. -/
theorem inner_sobolevFrequencyNormalModel_sobolevPairValues (hx : Continuous x)
    (hax : a =ᵐ[μ⊤] x) (ξ : ℂ) (y z : H¹ × H¹) :
    ⟪sobolevFrequencyNormalModel a ξ y, S (sobolevPairValues z)⟫ =
      ⟪sobolevPairValues y, S (sobolevFrequencyNormalModel a (conj ξ) z)⟫ := by
  simp only [LinearIsometryEquiv.withLpProdComm_apply, WithLp.prod_inner_apply,
    WithLp.ofLp_fst, WithLp.ofLp_snd,
    WithLp.toLp_fst, WithLp.toLp_snd, sobolevPairValues_apply,
    fst_sobolevFrequencyNormalModel, snd_sobolevFrequencyNormalModel,
    inner_sub_left, inner_add_left, inner_sub_right, inner_add_right]
  rw [Vortex.inner_sobolevGaugeFixedOperator_sobolevFieldValues hx hax,
    real_inner_comm _ (Vortex.sobolevGaugeFixedAdjoint a y.2),
    ← Vortex.inner_sobolevGaugeFixedOperator_sobolevFieldValues hx hax z.1 y.2,
    real_inner_comm _ (Vortex.sobolevGaugeFixedOperator a z.1),
    ← adjoint_inner_right ((normalFrequencyCoupling ξ).compLpL 2 μ⊤),
    ← adjoint_inner_right ((pairedFrequencyCoupling ξ).compLpL 2 μ⊤)]
  simp only [adjoint_compLpL, adjoint_normalFrequencyCoupling, adjoint_pairedFrequencyCoupling]
  abel

variable (hx : ContDiff ℝ 1 x) (hsol : ∀ z, Vortex.equation x z = 0)
  (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
  (hcov : Tendsto (fun z ↦ Vortex.covariantDerivative x z 1) (cocompact ℂ) (𝓝 0))
  (hax : a =ᵐ[μ⊤] x)

include hx hsol hlim hcov hax

/-- In a pairing, the target projection `T_ξ G_ξ` can be transferred to the other slot. -/
private theorem inner_model_compressedInverse_left
    [((Vortex.sobolevGaugeFixedOperator a).ker.map
      Vortex.sobolevFieldValues.toLinearMap).HasOrthogonalProjection]
    (ξ : ℂ) (g h : Y) :
    ⟪sobolevFrequencyNormalModel a ξ (sobolevNormalModelCompressedInverse a ξ h), g⟫ =
      ⟪h, WithLp.toLp 2 (g.fst, g.snd - ((Vortex.sobolevGaugeFixedOperator a).ker.map
        Vortex.sobolevFieldValues.toLinearMap).starProjection g.snd)⟫ := by
  rw [sobolevFrequencyNormalModel_sobolevNormalModelCompressedInverse hx hsol hlim hcov hax]
  simp only [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd,
    inner_sub_left, inner_sub_right, Submodule.inner_starProjection_left_eq_right]

/-- The lost slow component of `T_ξ G_ξ f` pairs trivially with the normal component of
`G_ζ g`, even when the two frequencies differ. -/
private theorem inner_model_compressedInverse (ξ ζ : ℂ) (f g : Y) :
    ⟪sobolevFrequencyNormalModel a ξ (sobolevNormalModelCompressedInverse a ξ f),
      S (sobolevPairValues (sobolevNormalModelCompressedInverse a ζ g))⟫ =
    ⟪f, S (sobolevPairValues (sobolevNormalModelCompressedInverse a ζ g))⟫ := by
  have := Vortex.finiteDimensional_ker_sobolevGaugeFixedOperator hx hsol hlim hcov hax
  rw [inner_model_compressedInverse_left hx hsol hlim hcov hax]
  congr 1
  refine (WithLp.ext_iff _).2 (Prod.ext ?_ ?_)
  · simp
  · simp only [WithLp.toLp_snd, LinearIsometryEquiv.withLpProdComm_apply,
      sobolevPairValues_apply, WithLp.toLp_fst, ← Vortex.sobolevFieldValues_orthogonalKerProjection,
      orthogonalKerProjection_fst_sobolevNormalModelCompressedInverse hx hsol hlim hcov hax,
      map_zero, sub_zero]

/-- **The Hilbert adjoint of the compressed inverse** on `L² ⊕₂ L²` is the compressed inverse
at the conjugate frequency, with source and target slots exchanged. This includes `ξ = 0`. -/
theorem adjoint_sobolevPairValues_comp_sobolevNormalModelCompressedInverse (ξ : ℂ) :
    adjoint (sobolevPairValues ∘L sobolevNormalModelCompressedInverse a ξ) =
      (S).toContinuousLinearEquiv.toContinuousLinearMap ∘L sobolevPairValues ∘L
        sobolevNormalModelCompressedInverse a (conj ξ) ∘L
          (S).toContinuousLinearEquiv.toContinuousLinearMap := by
  refine ((eq_adjoint_iff _ _).2 fun g f ↦ ?_).symm
  simp only [comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  have hflip := (S).inner_map_eq_flip
  rw [LinearIsometryEquiv.withLpProdComm_symm] at hflip
  rw [real_inner_comm, ← inner_model_compressedInverse hx hsol hlim hcov hax ξ (conj ξ),
    inner_sobolevFrequencyNormalModel_sobolevPairValues hx.continuous hax,
    ← hflip, real_inner_comm, inner_model_compressedInverse hx hsol hlim hcov hax,
    LinearIsometryEquiv.inner_map_map]

/-- **Weak adjoint equation on the fast complement.** Testing against only fast pairs
determines exactly the fast part of the unknown `g`. That part is the value of an `H¹` pair,
even though `g` and the datum `f` are given only in `L²`. The missing component `Π g₂` is free. -/
theorem forall_inner_sobolevFrequencyNormalModel_eq_iff_of_fastProjection
    [((Vortex.sobolevGaugeFixedOperator a).ker.map
      Vortex.sobolevFieldValues.toLinearMap).HasOrthogonalProjection]
    (ξ : ℂ) (f g : Y) :
    (∀ y : H¹ × H¹, sobolevNormalModelFastProjection a y = y →
      ⟪sobolevFrequencyNormalModel a ξ y, g⟫ = ⟪sobolevPairValues y, f⟫) ↔
    WithLp.toLp 2 (g.fst, g.snd - ((Vortex.sobolevGaugeFixedOperator a).ker.map
        Vortex.sobolevFieldValues.toLinearMap).starProjection g.snd) =
        S (sobolevPairValues (sobolevNormalModelCompressedInverse a (conj ξ) (S f))) := by
  have htest := inner_model_compressedInverse_left hx hsol hlim hcov hax ξ g
  have hadj := adjoint_sobolevPairValues_comp_sobolevNormalModelCompressedInverse
    hx hsol hlim hcov hax ξ
  have heq := congr($hadj f)
  simp only [comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv] at heq
  rw [← heq]
  constructor
  · intro h
    refine ext_inner_left ℝ fun v ↦ ?_
    rw [← htest, adjoint_inner_right, comp_apply]
    exact h _ (sobolevNormalModelFastProjection_eq_self_iff.2
      (orthogonalKerProjection_fst_sobolevNormalModelCompressedInverse hx hsol hlim hcov hax ξ v))
  · intro h y hy
    have ht := htest (sobolevFrequencyNormalModel a ξ y)
    rw [h, adjoint_inner_right, comp_apply,
      sobolevNormalModelCompressedInverse_sobolevFrequencyNormalModel hx hsol hlim hcov hax,
      hy] at ht
    exact ht

omit hx hsol hlim hcov hax in
/-- **The slow adjoint equation.** For every bounded coefficient with kernel projection `Π`,
a weak solution satisfies `Π f₁ = b_P(conj ξ) (Π g₂)`. At frequency zero this forces
the first slot of the datum to be orthogonal to the kernel values. -/
theorem starProjection_fst_eq_of_forall_inner_sobolevFrequencyNormalModel_eq
    [((Vortex.sobolevGaugeFixedOperator a).ker.map
      Vortex.sobolevFieldValues.toLinearMap).HasOrthogonalProjection]
    {ξ : ℂ} {f g : Y}
    (h : ∀ y : H¹ × H¹, ⟪sobolevFrequencyNormalModel a ξ y, g⟫ = ⟪sobolevPairValues y, f⟫) :
    ((Vortex.sobolevGaugeFixedOperator a).ker.map
      Vortex.sobolevFieldValues.toLinearMap).starProjection f.fst =
      (pairedFrequencyCoupling (conj ξ)).compLpL 2 μ⊤
        (((Vortex.sobolevGaugeFixedOperator a).ker.map
          Vortex.sobolevFieldValues.toLinearMap).starProjection g.snd) := by
  set K := (Vortex.sobolevGaugeFixedOperator a).ker.map Vortex.sobolevFieldValues.toLinearMap
  refine ext_inner_left ℝ fun u ↦ ?_
  obtain ⟨k, hk, hku⟩ := K.starProjection_apply_mem u
  simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hk hku
  have ht := h (k, 0)
  simp only [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd,
    fst_sobolevFrequencyNormalModel, snd_sobolevFrequencyNormalModel,
    sobolevPairValues_apply, hk, map_zero,
    sub_zero, zero_add, inner_zero_left, add_zero, hku] at ht
  rw [← starProjection_pairedFrequencyCoupling_compLpL,
    ← Submodule.inner_starProjection_left_eq_right,
    ← Submodule.inner_starProjection_left_eq_right, ← ht,
    ← adjoint_inner_right, adjoint_compLpL, adjoint_pairedFrequencyCoupling]

/-- **The maximal adjoint domain of the frozen model at a vortex.** If an `L²` pair `g`
satisfies the adjoint equation weakly with an `L²` datum `f`, its components in reverse order
are Sobolev fields solving the model at the conjugate frequency, and conversely. -/
theorem forall_inner_sobolevFrequencyNormalModel_eq_iff (ξ : ℂ) (f g : Y) :
    (∀ y : H¹ × H¹, ⟪sobolevFrequencyNormalModel a ξ y, g⟫ = ⟪sobolevPairValues y, f⟫) ↔
      ∃ z : H¹ × H¹, S (sobolevPairValues z) = g ∧
        S (sobolevFrequencyNormalModel a (conj ξ) z) = f := by
  constructor
  · intro h
    have := Vortex.finiteDimensional_ker_sobolevGaugeFixedOperator hx hsol hlim hcov hax
    set K := (Vortex.sobolevGaugeFixedOperator a).ker.map Vortex.sobolevFieldValues.toLinearMap
    obtain ⟨k, hk, hkg⟩ := K.starProjection_apply_mem g.snd
    simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hk hkg
    have hfast := (forall_inner_sobolevFrequencyNormalModel_eq_iff_of_fastProjection
      hx hsol hlim hcov hax ξ f g).1 (fun y _ ↦ h y)
    have hslow := starProjection_fst_eq_of_forall_inner_sobolevFrequencyNormalModel_eq h
    refine ⟨sobolevNormalModelCompressedInverse a (conj ξ) (S f) + (k, 0), ?_, ?_⟩
    · rw [map_add, map_add, ← hfast, sobolevPairValues_apply]
      refine (WithLp.ext_iff _).2 (Prod.ext ?_ ?_) <;>
        simp [LinearIsometryEquiv.withLpProdComm_apply, hkg, K]
    · rw [map_add, map_add,
        sobolevFrequencyNormalModel_sobolevNormalModelCompressedInverse hx hsol hlim hcov hax]
      refine (WithLp.ext_iff _).2 (Prod.ext ?_ ?_) <;>
        simp only [LinearIsometryEquiv.withLpProdComm_apply, WithLp.ofLp_fst, WithLp.ofLp_snd,
          WithLp.add_fst, WithLp.add_snd, WithLp.toLp_fst, WithLp.toLp_snd,
          fst_sobolevFrequencyNormalModel, snd_sobolevFrequencyNormalModel, hk, hkg, K, hslow,
          map_zero, sub_zero, add_zero, zero_add, sub_add_cancel]
  · rintro ⟨z, rfl, rfl⟩ y
    exact inner_sobolevFrequencyNormalModel_sobolevPairValues hx.continuous hax ξ y z

/-! ### Estimates from a bound on the weak pairing -/

/-- **The norm of the compressed adjoint from fast tests.** A bound by `C` on the pairing
against fast tests of unit `L²` norm is equivalent to the fast part of `g` being represented
in reverse order by a fast Sobolev pair `z` with `‖T_(conj ξ) z‖ ≤ C`. -/
theorem forall_abs_inner_sobolevFrequencyNormalModel_le_iff
    [((Vortex.sobolevGaugeFixedOperator a).ker.map
      Vortex.sobolevFieldValues.toLinearMap).HasOrthogonalProjection]
    (ξ : ℂ) (g : Y) (C : ℝ≥0) :
    (∀ y : H¹ × H¹, sobolevNormalModelFastProjection a y = y →
      |⟪sobolevFrequencyNormalModel a ξ y, g⟫| ≤ C * ‖sobolevPairValues y‖) ↔
      ∃ z : H¹ × H¹, sobolevNormalModelFastProjection a z = z ∧
        S (sobolevPairValues z) = WithLp.toLp 2 (g.fst, g.snd -
          ((Vortex.sobolevGaugeFixedOperator a).ker.map
            Vortex.sobolevFieldValues.toLinearMap).starProjection g.snd) ∧
        ‖sobolevFrequencyNormalModel a (conj ξ) z‖ ≤ C := by
  have hweak := forall_inner_sobolevFrequencyNormalModel_eq_iff_of_fastProjection
    hx hsol hlim hcov hax ξ
  constructor
  · intro h
    -- Extend the functional on the values of fast tests, preserving its norm bound.
    let P := sobolevNormalModelFastProjection a
    let φ := (InnerProductSpace.toDual ℝ Y g) ∘L sobolevFrequencyNormalModel a ξ ∘L P
    obtain ⟨l, hl, hlC⟩ := LinearMap.exists_comp_eq_of_norm_le φ.toLinearMap
      (sobolevPairValues ∘L P).toLinearMap C.coe_nonneg (fun y ↦ by
        simp only [φ, ContinuousLinearMap.coe_coe, comp_apply,
          InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs, real_inner_comm _ g]
        exact h _ (sobolevNormalModelFastProjection_eq_self_iff.2
          (orthogonalKerProjection_fst_sobolevNormalModelFastProjection a y)))
    let f := (InnerProductSpace.toDual ℝ Y).symm l
    have hf := (hweak f g).1 (fun y hy ↦ by
      rw [real_inner_comm, real_inner_comm f]
      dsimp only [f]
      rw [InnerProductSpace.toDual_symm_apply]
      simpa only [φ, P, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, comp_apply,
        InnerProductSpace.toDual_apply_apply, hy] using (LinearMap.congr_fun hl y).symm)
    refine ⟨_, sobolevNormalModelFastProjection_eq_self_iff.2
      (orthogonalKerProjection_fst_sobolevNormalModelCompressedInverse hx hsol hlim hcov hax
        (conj ξ) (S f)), hf.symm, ?_⟩
    refine (norm_sobolevFrequencyNormalModel_sobolevNormalModelCompressedInverse_le
      hx hsol hlim hcov hax _ _).trans ?_
    dsimp only [f]
    rwa [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  · rintro ⟨z, hz, hzg, hC⟩ y hy
    have hswap (v : Y) : S (S v) = v := by
      have hs := (S).symm_apply_apply v
      rwa [LinearIsometryEquiv.withLpProdComm_symm] at hs
    have heq := (hweak (S (sobolevFrequencyNormalModel a (conj ξ) z)) g).2 (by
      rw [hswap,
        sobolevNormalModelCompressedInverse_sobolevFrequencyNormalModel hx hsol hlim hcov hax,
        hz, ← hzg])
    rw [heq y hy, real_inner_comm]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((LinearIsometryEquiv.norm_map _ _).trans_le hC) (norm_nonneg _))

omit hx hsol hlim hcov hax in
/-- **Uniform adjoint estimate on the fast complement.** For each degree a single positive
constant works for all smooth framed vortices with bounded coefficients and all frequencies.
If the weak pairing of a fast `L²` pair `g` against `T_ξ` on fast tests is bounded by `C` times
the `L²` norm of the test, then `(c + |ξ|²) ‖g‖² ≤ C²`. -/
theorem exists_pos_forall_add_mul_norm_sq_le_of_abs_inner_sobolevFrequencyNormalModel_le
    (m : ℕ) :
    ∃ c > (0 : ℝ), ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)), ContDiff ℝ ∞ x →
      (∀ z, Vortex.equation x z = 0) →
      Tendsto (fun z ↦ Vortex.sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹)
        (cocompact ℂ) (𝓝 1) →
      ∀ a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤, a =ᵐ[μ⊤] x →
      ∀ (ξ : ℂ) (g : Y) (C : ℝ≥0),
        g.snd ∈ ((Vortex.sobolevGaugeFixedOperator a).ker.map
          Vortex.sobolevFieldValues.toLinearMap)ᗮ →
        (∀ y : H¹ × H¹, sobolevNormalModelFastProjection a y = y →
          |⟪sobolevFrequencyNormalModel a ξ y, g⟫| ≤ C * ‖sobolevPairValues y‖) →
        (c + ‖ξ‖ ^ 2) * ‖g‖ ^ 2 ≤ (C : ℝ) ^ 2 := by
  obtain ⟨c, hc, hgap⟩ :=
    Vortex.exists_pos_forall_mul_integral_norm_sq_le_integral_norm_sq_gaugeFixedAdjoint
      (μ := volume) m
  refine ⟨c, hc, fun x hx hsol hframe a hax ξ g C hg h ↦ ?_⟩
  have hlim := Vortex.tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe
  have hx₁ : ContDiff ℝ 1 x := hx.of_le (by simp)
  have hi := contDiff_euclidean.1 hx
  have hcov := Vortex.tendsto_covariantDerivative_cocompact (hi 0).continuous
    ((hi 2).of_le (by simp)) ((hi 3).of_le (by simp)) hsol hlim 1
  obtain ⟨D, hD⟩ := Vortex.exists_multiset_isZeroMultiplicity_sectionValue_of_contDiff
    hx₁ (fun z ↦ by simp [hsol]) hlim
  have := Vortex.finiteDimensional_ker_sobolevGaugeFixedOperator hx₁ hsol hlim hcov hax
  obtain ⟨z, hz, hzg, hC⟩ := (forall_abs_inner_sobolevFrequencyNormalModel_le_iff
    hx₁ hsol hlim hcov hax ξ g C).1 h
  rw [(Submodule.starProjection_apply_eq_zero_iff _).2 hg, sub_zero] at hzg
  have hnorm : ‖g‖ = ‖sobolevPairValues z‖ :=
    (congrArg norm hzg.symm).trans ((S).norm_map _)
  have hb := mul_add_add_le_norm_sobolevFrequencyNormalModel_sq hx₁ hsol hlim hax
    (hgap x D hx hsol hframe hD) (conj ξ) z
  rw [← Vortex.sobolevFieldValues_orthogonalKerProjection,
    sobolevNormalModelFastProjection_eq_self_iff.1 hz, map_zero, sub_zero, Complex.norm_conj] at hb
  rw [hnorm, add_mul, WithLp.prod_norm_sq_eq_of_L2, sobolevPairValues_apply,
    WithLp.toLp_fst, WithLp.toLp_snd]
  exact hb.trans (pow_le_pow_left₀ (norm_nonneg _) hC 2)

end TauCeti.SeibergWitten
