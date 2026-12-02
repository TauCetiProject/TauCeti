/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.CompressedInverse
public import TauCeti.Analysis.PDE.Vortex.Divisor.Smooth
import TauCeti.Analysis.PDE.Vortex.DerivativeDecay

/-!
# The frozen normal model over a window of divisors

Near a pseudoholomorphic curve, Taubes's rescaled large-parameter Seiberg–Witten solutions are
modelled on `ℂ_base × ℂ_normal` by a plane vortex in the normal factor, whose divisor moves along
the curve. At a vortex `x` with `L∞` class `a` and a base frequency `ξ ∈ ℂ` the frozen normal
model is the bounded operator (`TauCeti.SeibergWitten.sobolevFrequencyNormalModel`)

`T_ξ (u, v) = (L_x u - b_N(ξ) v, L_x* v + b_P(ξ) u) : H¹(ℂ)⁴ × H¹(ℂ)⁴ → L² ⊕₂ L²`,

where `L_x` is the gauge-fixed vortex operator. This file describes it at frequency zero, where it
is not invertible, and follows it, and its inverse at nonzero frequencies, along the vortices of a
moving divisor. The vortices are those of families of monic polynomials
(`TauCeti.Vortex.polynomialVortexLp`), such as the polynomials `P_c` with lower coefficients
`c ∈ ℂᵐ`, the symmetric coordinates of the divisor space `Sym^m ℂ`, collisions of zeros included.

**Kernel and cokernel at frequency zero.** At `ξ = 0` the model is the block sum of `L_x`, which
is onto, and `L_x*`, which is injective with range the `L²`-orthogonal complement of the values
`K` of the kernel of `L_x`. So its kernel is `ker L_x × 0`
(`TauCeti.SeibergWitten.ker_sobolevFrequencyNormalModel_zero`), and its range consists of the
pairs `f` whose paired component `f₂` is orthogonal to `K`
(`TauCeti.SeibergWitten.mem_range_sobolevFrequencyNormalModel_zero_iff`): its cokernel is `0 × K`.
The complementary inverse `G f = (Q f₁, R f₂)`
(`TauCeti.SeibergWitten.sobolevNormalModelComplementaryInverse`), built from the right inverse `Q`
of `L_x` with values orthogonal to its kernel and the left inverse `R` of `L_x*` vanishing on the
orthogonal complement of its range, inverts the model up to the two slow projections:

* `T₀ (G f) = (f₁, f₂ - Π f₂)`, with `Π` the orthogonal projection onto `K`
  (`TauCeti.SeibergWitten.sobolevFrequencyNormalModel_zero_sobolevNormalModelComplementaryInverse`);
* `G (T₀ y) = (y₁ - π y₁, y₂)`, with `π` the projection of `H¹(ℂ)⁴` onto `ker L_x` along its
  `L²`-orthogonal complement
  (`TauCeti.SeibergWitten.sobolevNormalModelComplementaryInverse_sobolevFrequencyNormalModel_zero`).

**Smoothness along the divisor.** The model is a smooth function of the `L∞` class of the vortex
and of the frequency (`TauCeti.SeibergWitten.contDiff_sobolevFrequencyNormalModel`). Along a family
of monic polynomials of a fixed degree `m ≥ 1` with `C^n` coefficients, the complementary inverse
is `C^n` in the parameter
(`TauCeti.SeibergWitten.contDiff_sobolevNormalModelComplementaryInverse_polynomialVortexLp`), and
the inverse of the model at nonzero frequencies is `C^n` jointly in the parameter and the
frequency
(`TauCeti.SeibergWitten.contDiffOn_inverse_sobolevFrequencyNormalModel_polynomialVortexLp`). For
`P = P_c` the parameter is the divisor coordinate `c`.

**Uniform fast estimates over a window.** At a vortex, `‖u - π u‖_{H¹} ≤ ‖Q‖ ‖T_ξ (u, v)‖` and
`‖v‖_{H¹} ≤ ‖R‖ ‖T_ξ (u, v)‖` for every frequency
(`TauCeti.SeibergWitten.norm_sub_orthogonalKerProjection_le_and_norm_le`). Along a family of monic
polynomials with continuous coefficients, `Q` and `R` depend continuously on the parameter, so one
constant serves every frequency and every parameter of a compact set: for `P = P_c`, every divisor
of a compact window, collisions included
(`TauCeti.SeibergWitten.exists_forall_norm_sub_orthogonalKerProjection_le_of_isCompact`). So the
fast part of the inverse of the model is bounded uniformly over the window and over all nonzero
frequencies
(`TauCeti.SeibergWitten.exists_forall_norm_inverse_sobolevFrequencyNormalModel_le_of_isCompact`),
while its slow part is exactly `ξ⁻¹` on the slow block
(`TauCeti.SeibergWitten.starProjection_fst_sobolevFrequencyNormalModelEquiv_symm`).

## Main definitions

* `TauCeti.SeibergWitten.sobolevNormalModelComplementaryInverse`: the complementary inverse
  `G f = (Q f₁, R f₂)` of the model at frequency zero.

## Main results

* `TauCeti.SeibergWitten.ker_sobolevFrequencyNormalModel_zero`,
  `TauCeti.SeibergWitten.mem_range_sobolevFrequencyNormalModel_zero_iff`: the kernel and the range
  of the model at frequency zero.
* `TauCeti.SeibergWitten.sobolevFrequencyNormalModel_zero_sobolevNormalModelComplementaryInverse`,
  `TauCeti.SeibergWitten.sobolevNormalModelComplementaryInverse_sobolevFrequencyNormalModel_zero`:
  the complementary inverse inverts the model up to the slow projections.
* `TauCeti.SeibergWitten.contDiff_sobolevNormalModelComplementaryInverse_polynomialVortexLp`,
  `TauCeti.SeibergWitten.contDiffOn_inverse_sobolevFrequencyNormalModel_polynomialVortexLp`:
  smoothness along the divisor.
* `TauCeti.SeibergWitten.exists_forall_norm_inverse_sobolevFrequencyNormalModel_le_of_isCompact`:
  the fast part of the inverse is bounded uniformly over a compact window of divisors and over all
  nonzero frequencies.

## References

* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

open MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology ContDiff

namespace TauCeti.SeibergWitten

local notation "μ⊤" => Measure.restrict (volume : Measure ℂ) ((⊤ : Opens ℂ) : Set ℂ)

local notation "H¹" => Fin 4 → W1p (volume : Measure ℂ) ⊤ 2

local notation "L²" => Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤

/-! ### Kernel and range at frequency zero -/

variable {a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {x : ℂ → EuclideanSpace ℝ (Fin 4)}

section Vortex

variable (hx : ContDiff ℝ 1 x) (hsol : ∀ z, Vortex.equation x z = 0)
  (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
  (hax : a =ᵐ[μ⊤] x)
include hx hsol hlim hax

/-- **The kernel of the frozen normal model at frequency zero** is `ker L_x × 0`, at a `C¹` vortex
`x` with `|α| → 1` at infinity: the adjoint block `L_x*` is injective. -/
theorem ker_sobolevFrequencyNormalModel_zero :
    (sobolevFrequencyNormalModel a 0).ker = (Vortex.sobolevGaugeFixedOperator a).ker.prod ⊥ := by
  have hR := Vortex.hasLeftInverse_sobolevGaugeFixedAdjoint hx hsol hlim hax
  ext y
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_prod,
    Submodule.mem_bot]
  constructor
  · intro h
    have h₁ := fst_sobolevFrequencyNormalModel_zero (a := a) y
    have h₂ := snd_sobolevFrequencyNormalModel_zero (a := a) y
    rw [h] at h₁ h₂
    refine ⟨h₁.symm.trans (by simp), ?_⟩
    rw [← ContinuousLinearMap.orthogonalLeftInverse_apply_self hR y.2, ← h₂]
    simp
  · rintro ⟨hy₁, hy₂⟩
    simp [sobolevFrequencyNormalModel_zero, Prod.map_def, hy₁, hy₂]

variable [((Vortex.sobolevGaugeFixedOperator a).ker.map
  Vortex.sobolevFieldValues.toLinearMap).HasOrthogonalProjection]

/-- **The range of the frozen normal model at frequency zero.** At a `C¹` vortex `x` with
`|α| → 1` at infinity, let `Π` be the orthogonal projection onto the values `K` of the kernel of
`L_x`. A pair `f` is a value of the model at frequency zero exactly when its paired component is
orthogonal to `K`: the cokernel of the model is `0 × K`. -/
theorem mem_range_sobolevFrequencyNormalModel_zero_iff (f : WithLp 2 (L² × L²)) :
    f ∈ (sobolevFrequencyNormalModel a 0).range ↔
      ((Vortex.sobolevGaugeFixedOperator a).ker.map
        Vortex.sobolevFieldValues.toLinearMap).starProjection f.snd = 0 := by
  rw [Submodule.starProjection_apply_eq_zero_iff,
    ← Vortex.range_sobolevGaugeFixedAdjoint hx hsol hlim hax]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.2, (snd_sobolevFrequencyNormalModel_zero y).symm⟩
  · rintro ⟨v, hv⟩
    obtain ⟨u, hu⟩ := Vortex.sobolevGaugeFixedOperator_surjective hx hsol hlim hax f.fst
    refine ⟨(u, v), ?_⟩
    -- A pair in `L² ⊕₂ L²` is the pair of its two components.
    change _ = WithLp.toLp 2 (f.fst, f.snd)
    simp [sobolevFrequencyNormalModel_zero, hu, hv]

end Vortex

/-! ### The complementary inverse at frequency zero -/

variable (a) in
/-- **The complementary inverse of the frozen normal model at frequency zero**,
`G f = (Q f₁, R f₂)`, where `Q` is the right inverse of `L_x : H¹(ℂ)⁴ → L²` with values
`L²`-orthogonal to its kernel and `R` is the left inverse of `L_x*` vanishing on the
`L²`-orthogonal complement of its range. -/
def sobolevNormalModelComplementaryInverse : WithLp 2 (L² × L²) →L[ℝ] H¹ × H¹ :=
  ((ContinuousLinearMap.orthogonalRightInverse Vortex.sobolevFieldValues
      (Vortex.sobolevGaugeFixedOperator a)).prodMap
    (Vortex.sobolevGaugeFixedAdjoint a).orthogonalLeftInverse).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ L² L²).toContinuousLinearMap

variable (a) in
/-- The complementary inverse is `f ↦ (Q f₁, R f₂)`. -/
theorem sobolevNormalModelComplementaryInverse_apply (f : WithLp 2 (L² × L²)) :
    sobolevNormalModelComplementaryInverse a f =
      (ContinuousLinearMap.orthogonalRightInverse Vortex.sobolevFieldValues
          (Vortex.sobolevGaugeFixedOperator a) f.fst,
        (Vortex.sobolevGaugeFixedAdjoint a).orthogonalLeftInverse f.snd) := by
  simp [sobolevNormalModelComplementaryInverse, Prod.map_def]

section Vortex

variable (hx : ContDiff ℝ 1 x) (hsol : ∀ z, Vortex.equation x z = 0)
  (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
  (hcov : Tendsto (fun z ↦ Vortex.covariantDerivative x z 1) (cocompact ℂ) (𝓝 0))
  (hax : a =ᵐ[μ⊤] x)
include hx hsol hlim hcov hax

/-- **The model undoes the complementary inverse up to the cokernel projection.** At a `C¹`
vortex `x` with `|α| → 1` and `∇₁ α → 0` at infinity, `T₀ (G f) = (f₁, f₂ - Π f₂)`, where `Π` is
the orthogonal projection onto the values of the kernel of `L_x`, the cokernel of the model. -/
theorem sobolevFrequencyNormalModel_zero_sobolevNormalModelComplementaryInverse
    [((Vortex.sobolevGaugeFixedOperator a).ker.map
      Vortex.sobolevFieldValues.toLinearMap).HasOrthogonalProjection]
    (f : WithLp 2 (L² × L²)) :
    (sobolevFrequencyNormalModel a 0 (sobolevNormalModelComplementaryInverse a f)).fst = f.fst ∧
      (sobolevFrequencyNormalModel a 0 (sobolevNormalModelComplementaryInverse a f)).snd =
        f.snd - ((Vortex.sobolevGaugeFixedOperator a).ker.map
          Vortex.sobolevFieldValues.toLinearMap).starProjection f.snd := by
  have := Vortex.finiteDimensional_ker_sobolevGaugeFixedOperator hx hsol hlim hcov hax
  have hsurj := Vortex.sobolevGaugeFixedOperator_surjective hx hsol hlim hax
  have hQ := (ContinuousLinearMap.IsFredholm.of_surjective
    hsurj).isOrthogonalRightInverse_orthogonalRightInverse Vortex.sobolevFieldValues_injective hsurj
  have hproj := Vortex.id_sub_sobolevGaugeFixedAdjoint_comp_orthogonalLeftInverse hx hsol hlim hax
  rw [fst_sobolevFrequencyNormalModel_zero, snd_sobolevFrequencyNormalModel_zero,
    sobolevNormalModelComplementaryInverse_apply, ← hproj]
  exact ⟨hQ.rightInverse f.fst, by simp⟩

/-- **The complementary inverse undoes the model up to the kernel projection.** At a `C¹` vortex
`x` with `|α| → 1` and `∇₁ α → 0` at infinity, `G (T₀ y) = (y₁ - π y₁, y₂)`, where `π` is the
projection of `H¹(ℂ)⁴` onto the kernel of `L_x` along its `L²`-orthogonal complement, the kernel
of the model. -/
theorem sobolevNormalModelComplementaryInverse_sobolevFrequencyNormalModel_zero (y : H¹ × H¹) :
    sobolevNormalModelComplementaryInverse a (sobolevFrequencyNormalModel a 0 y) =
      (y.1 - ContinuousLinearMap.orthogonalKerProjection Vortex.sobolevFieldValues
        (Vortex.sobolevGaugeFixedOperator a) y.1, y.2) := by
  have := Vortex.finiteDimensional_ker_sobolevGaugeFixedOperator hx hsol hlim hcov hax
  have hsurj := Vortex.sobolevGaugeFixedOperator_surjective hx hsol hlim hax
  have hR := Vortex.hasLeftInverse_sobolevGaugeFixedAdjoint hx hsol hlim hax
  rw [sobolevNormalModelComplementaryInverse_apply, fst_sobolevFrequencyNormalModel_zero,
    snd_sobolevFrequencyNormalModel_zero,
    ContinuousLinearMap.orthogonalLeftInverse_apply_self hR,
    (ContinuousLinearMap.IsFredholm.of_surjective hsurj).sub_orthogonalKerProjection_apply
      Vortex.sobolevFieldValues_injective hsurj]

end Vortex

/-! ### The vortices of a moving divisor -/

section Polynomial

variable {P : Polynomial ℂ}

/-- The hypotheses on the vortex of a monic polynomial of positive degree under which the frozen
normal model is described above. -/
private theorem polynomialVortex_spec (hP : P.Monic) (hm : 0 < P.natDegree) :
    ContDiff ℝ 1 (Vortex.polynomialVortex P) ∧
      (∀ z, Vortex.equation (Vortex.polynomialVortex P) z = 0) ∧
      Tendsto (fun z ↦ 4 * (Vortex.polynomialVortex P z 2 ^ 2 +
        Vortex.polynomialVortex P z 3 ^ 2)) (cocompact ℂ) (𝓝 1) ∧
      Tendsto (fun z ↦ Vortex.covariantDerivative (Vortex.polynomialVortex P) z 1)
        (cocompact ℂ) (𝓝 0) := by
  have hx := Vortex.contDiff_polynomialVortex P
  have hsol := Vortex.equation_polynomialVortex hP hm
  have hlim := Vortex.tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow
    (Vortex.tendsto_sectionValue_polynomialVortex hP hm)
  exact ⟨hx.of_le (by simp), hsol, hlim, Vortex.tendsto_covariantDerivative_cocompact
    (contDiff_euclidean.1 hx 0).continuous ((contDiff_euclidean.1 hx 2).of_le (by simp))
    ((contDiff_euclidean.1 hx 3).of_le (by simp)) hsol hlim 1⟩

/-- At the vortex of a monic polynomial of positive degree, the frozen normal model is invertible
at every nonzero frequency. -/
private theorem isInvertible_sobolevFrequencyNormalModel_polynomialVortexLp (hP : P.Monic)
    (hm : 0 < P.natDegree) {ξ : ℂ} (hξ : ξ ≠ 0) :
    (sobolevFrequencyNormalModel (Vortex.polynomialVortexLp P) ξ).IsInvertible := by
  obtain ⟨hx, hsol, hlim, hcov⟩ := polynomialVortex_spec hP hm
  exact ⟨sobolevFrequencyNormalModelEquiv ξ hx hsol hlim hcov
      (Vortex.polynomialVortexLp_ae_eq P) hξ,
    DFunLike.coe_injective
      (coe_sobolevFrequencyNormalModelEquiv ξ hx hsol hlim hcov
        (Vortex.polynomialVortexLp_ae_eq P) hξ)⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : X → Polynomial ℂ} {m : ℕ}
  {n : ℕ∞}

/-- **The frozen normal model along a moving divisor.** For a family of monic polynomials of a
fixed degree `m` whose coefficients are `C^n` functions of a parameter, the frozen normal model at
their vortices is a `C^n` function of the parameter and the frequency, in operator norm. -/
theorem contDiff_sobolevFrequencyNormalModel_polynomialVortexLp (hmonic : ∀ x, (P x).Monic)
    (hdeg : ∀ x, (P x).natDegree = m) (hcoeff : ∀ k, ContDiff ℝ n fun x ↦ (P x).coeff k) :
    ContDiff ℝ n fun p : X × ℂ ↦
      sobolevFrequencyNormalModel (Vortex.polynomialVortexLp (P p.1)) p.2 :=
  contDiff_sobolevFrequencyNormalModel.comp
    (((Vortex.contDiff_polynomialVortexLp hmonic hdeg hcoeff).comp contDiff_fst).prodMk
      contDiff_snd)

variable (hm : 0 < m) (hmonic : ∀ x, (P x).Monic) (hdeg : ∀ x, (P x).natDegree = m)
  (hcoeff : ∀ k, ContDiff ℝ n fun x ↦ (P x).coeff k)
include hm hmonic hdeg hcoeff

/-- **Smoothness of the complementary inverses along the vortex family.** For a family of monic
polynomials of a fixed degree `m ≥ 1` whose coefficients are `C^n` functions of a parameter, the
complementary inverse `G = (Q, R)` of the frozen normal model at frequency zero is a `C^n` function
of the parameter, in operator norm. For `P = P_c` it is smooth in the symmetric coordinates
`c ∈ ℂᵐ` of the divisor, collisions of zeros included. -/
theorem contDiff_sobolevNormalModelComplementaryInverse_polynomialVortexLp :
    ContDiff ℝ n fun x ↦
      sobolevNormalModelComplementaryInverse (Vortex.polynomialVortexLp (P x)) := by
  have h := ((ContinuousLinearMap.prodMapL ℝ L² H¹ L² H¹).contDiff.comp
    ((Vortex.contDiff_orthogonalRightInverse_sobolevGaugeFixedOperator_polynomialVortexLp hm
      hmonic hdeg hcoeff).prodMk
      (Vortex.contDiff_orthogonalLeftInverse_sobolevGaugeFixedAdjoint_polynomialVortexLp hm
        hmonic hdeg hcoeff))).clm_comp
    (contDiff_const (c := (WithLp.prodContinuousLinearEquiv 2 ℝ L² L²).toContinuousLinearMap))
  convert h using 1
  ext1 x
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [sobolevNormalModelComplementaryInverse_apply]
  simp [Prod.map_def]

/-- **Smoothness of the inverse of the frozen normal model along the vortex family.** For a family
of monic polynomials of a fixed degree `m ≥ 1` whose coefficients are `C^n` functions of a
parameter, the inverse of the frozen normal model at their vortices is a `C^n` function of the
parameter and of the frequency, on the nonzero frequencies, in operator norm. -/
theorem contDiffOn_inverse_sobolevFrequencyNormalModel_polynomialVortexLp :
    ContDiffOn ℝ n (fun p : X × ℂ ↦
        (sobolevFrequencyNormalModel (Vortex.polynomialVortexLp (P p.1)) p.2).inverse)
      {p | p.2 ≠ 0} := by
  intro p hp
  obtain ⟨e, he⟩ := isInvertible_sobolevFrequencyNormalModel_polynomialVortexLp (hmonic p.1)
    ((hdeg p.1).symm ▸ hm) hp
  refine ContDiffAt.contDiffWithinAt ?_
  have h := contDiffAt_map_inverse (n := n) e
  rw [he] at h
  exact h.comp p (contDiff_sobolevFrequencyNormalModel_polynomialVortexLp hmonic hdeg
    hcoeff).contDiffAt

end Polynomial

/-! ### Uniform fast estimates over a compact window of divisors -/

section Window

variable {Y : Type*} [TopologicalSpace Y] {P : Y → Polynomial ℂ} {m : ℕ} (hm : 0 < m)
  (hmonic : ∀ y, (P y).Monic) (hdeg : ∀ y, (P y).natDegree = m)
  (hcoeff : ∀ k, Continuous fun y ↦ (P y).coeff k) {K : Set Y} (hK : IsCompact K)
include hm hmonic hdeg hcoeff hK

/-- **The fast estimates of the frozen normal model, uniformly over a window of divisors.** For a
family of monic polynomials `P y` of a fixed degree `m ≥ 1` whose coefficients depend continuously
on `y`, and a compact set `K` of parameters, there is one constant `C` such that, at the vortex of
`P y` for every `y ∈ K`, every frequency `ξ` and every pair `(u, v)`,
`‖u - π u‖_{H¹} ≤ C ‖T_ξ (u, v)‖` and `‖v‖_{H¹} ≤ C ‖T_ξ (u, v)‖`, where `π` is the projection onto
the kernel of `L_{P y}` along its `L²`-orthogonal complement. For `P = P_c` and a compact set of
coefficient tuples `c ∈ ℂᵐ`, this is a compact window of divisors, collisions of zeros included. -/
theorem exists_forall_norm_sub_orthogonalKerProjection_le_of_isCompact :
    ∃ C, ∀ y ∈ K, ∀ (ξ : ℂ) (w : H¹ × H¹),
      ‖w.1 - ContinuousLinearMap.orthogonalKerProjection Vortex.sobolevFieldValues
          (Vortex.sobolevGaugeFixedOperator (Vortex.polynomialVortexLp (P y))) w.1‖ ≤
        C * ‖sobolevFrequencyNormalModel (Vortex.polynomialVortexLp (P y)) ξ w‖ ∧
      ‖w.2‖ ≤ C * ‖sobolevFrequencyNormalModel (Vortex.polynomialVortexLp (P y)) ξ w‖ := by
  have ha := Vortex.continuous_polynomialVortexLp hm hdeg hcoeff
  -- The right inverses of `L_{P y}` and the left inverses of `L_{P y}*` depend continuously on
  -- `y`, so they are bounded on `K`.
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn (E := L² →L[ℝ] H¹)
    (Vortex.continuous_orthogonalRightInverse_sobolevGaugeFixedOperator_polynomialVortexLp hm
      hmonic hdeg hcoeff).continuousOn
  have hR : Continuous fun y ↦
      (Vortex.sobolevGaugeFixedAdjoint (Vortex.polynomialVortexLp (P y))).orthogonalLeftInverse :=
    continuous_iff_continuousAt.2 fun y ↦
      ((ContinuousLinearMap.contDiffAt_orthogonalLeftInverse (n := 0)
        (Vortex.hasLeftInverse_sobolevGaugeFixedAdjoint_polynomialVortexLp (hmonic y)
          ((hdeg y).symm ▸ hm))).continuousAt).comp
        (f := fun y ↦ Vortex.sobolevGaugeFixedAdjoint (Vortex.polynomialVortexLp (P y)))
        (Vortex.continuous_sobolevGaugeFixedAdjoint.comp ha).continuousAt
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn (E := L² →L[ℝ] H¹) hR.continuousOn
  refine ⟨max C₁ C₂, fun y hy ξ w ↦ ?_⟩
  obtain ⟨hx, hsol, hlim, hcov⟩ := polynomialVortex_spec (hmonic y) ((hdeg y).symm ▸ hm)
  obtain ⟨h₁, h₂⟩ := norm_sub_orthogonalKerProjection_le_and_norm_le hx hsol hlim hcov
    (Vortex.polynomialVortexLp_ae_eq _) ξ w
  exact ⟨h₁.trans (by gcongr; exact (hC₁ y hy).trans (le_max_left _ _)),
    h₂.trans (by gcongr; exact (hC₂ y hy).trans (le_max_right _ _))⟩

/-- **The fast part of the inverse of the frozen normal model is bounded uniformly over a window
of divisors and over all nonzero frequencies.** For a family of monic polynomials `P y` of a fixed
degree `m ≥ 1` whose coefficients depend continuously on `y`, and a compact set `K` of
parameters, there is one constant `C` such that, at the vortex of `P y` for every `y ∈ K`, every
frequency `ξ ≠ 0` and every `f`, the pair `(u, v) = T_ξ⁻¹ f` satisfies `‖u - π u‖_{H¹} ≤ C ‖f‖`
and `‖v‖_{H¹} ≤ C ‖f‖`. The slow part `π u` has values `b_P(ξ⁻¹) (Π f₂)`
(`TauCeti.SeibergWitten.starProjection_fst_sobolevFrequencyNormalModelEquiv_symm`). -/
theorem exists_forall_norm_inverse_sobolevFrequencyNormalModel_le_of_isCompact :
    ∃ C, ∀ y ∈ K, ∀ ξ : ℂ, ξ ≠ 0 → ∀ f : WithLp 2 (L² × L²),
      ‖((sobolevFrequencyNormalModel (Vortex.polynomialVortexLp (P y)) ξ).inverse f).1 -
          ContinuousLinearMap.orthogonalKerProjection Vortex.sobolevFieldValues
            (Vortex.sobolevGaugeFixedOperator (Vortex.polynomialVortexLp (P y)))
            ((sobolevFrequencyNormalModel (Vortex.polynomialVortexLp (P y)) ξ).inverse f).1‖ ≤
          C * ‖f‖ ∧
        ‖((sobolevFrequencyNormalModel (Vortex.polynomialVortexLp (P y)) ξ).inverse f).2‖ ≤
          C * ‖f‖ := by
  obtain ⟨C, hC⟩ := exists_forall_norm_sub_orthogonalKerProjection_le_of_isCompact hm hmonic hdeg
    hcoeff hK
  refine ⟨C, fun y hy ξ hξ f ↦ ?_⟩
  obtain ⟨e, he⟩ := isInvertible_sobolevFrequencyNormalModel_polynomialVortexLp (hmonic y)
    ((hdeg y).symm ▸ hm) hξ
  have h := hC y hy ξ (e.symm f)
  rw [← he] at h
  rw [← he, ContinuousLinearMap.inverse_equiv]
  simpa using h

end Window

end TauCeti.SeibergWitten
