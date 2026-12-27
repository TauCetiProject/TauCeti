/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.UniformInverse
public import TauCeti.Analysis.PDE.Vortex.Divisor.Smooth

/-!
# The frozen normal model over a window of divisors

Near a pseudoholomorphic curve, Taubes's rescaled large-parameter Seiberg–Witten solutions are
modelled on `ℂ_base × ℂ_normal` by a plane vortex in the normal factor, whose divisor moves along
the curve. At a vortex `x` with `L∞` class `a` and a base frequency `ξ ∈ ℂ` the frozen normal
model is the bounded operator (`TauCeti.SeibergWitten.sobolevFrequencyNormalModel`)

`T_ξ (u, v) = (L_x u - b_N(ξ) v, L_x* v + b_P(ξ) u) : H¹(ℂ)⁴ × H¹(ℂ)⁴ → L² ⊕₂ L²`,

where `L_x` is the gauge-fixed vortex operator. This file follows it, its complementary inverse
at frequency zero and its inverse at nonzero frequencies along the vortices of a moving divisor.
The vortices are those of families of monic polynomials (`TauCeti.Vortex.polynomialVortexLp`),
such as the polynomials `P_c` with lower coefficients `c ∈ ℂᵐ`, the symmetric coordinates of the
divisor space `Sym^m ℂ`, collisions of zeros included. At the vortex of a monic polynomial of
positive degree the model is invertible at every nonzero frequency
(`TauCeti.SeibergWitten.isInvertible_sobolevFrequencyNormalModel_polynomialVortexLp`).

At frequency zero the model has kernel `ker L_x × 0` and cokernel `0 × K`, where `K` is the space
of values of the kernel of `L_x`, and the complementary inverse `G f = (Q f₁, R f₂)`
(`TauCeti.SeibergWitten.sobolevNormalModelComplementaryInverse`) inverts it up to the two slow
projections; see `TauCeti.Analysis.PDE.SeibergWitten.NormalModel.CompressedInverse`.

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
`‖v‖_{H¹} ≤ ‖R‖ ‖T_ξ (u, v)‖` for every frequency, where `π` is the projection of `H¹(ℂ)⁴` onto
`ker L_x` along its `L²`-orthogonal complement
(`TauCeti.SeibergWitten.norm_sub_orthogonalKerProjection_le_and_norm_le`). Along a family of monic
polynomials with continuous coefficients, `Q` and `R` depend continuously on the parameter
(`TauCeti.Vortex.continuous_orthogonalRightInverse_sobolevGaugeFixedOperator_polynomialVortexLp`,
`TauCeti.Vortex.continuous_orthogonalLeftInverse_sobolevGaugeFixedAdjoint_polynomialVortexLp`), so
one constant bounds both over a compact set of parameters
(`exists_forall_norm_orthogonalRightInverse_le_and_orthogonalLeftInverse_le_of_isCompact`,
in `TauCeti.Vortex`) and serves every frequency and every parameter of that set: for `P = P_c`,
every divisor of a compact window, collisions included
(`exists_forall_norm_sub_orthogonalKerProjection_le_and_norm_le_of_isCompact`).
So the fast part of the inverse of the model is bounded uniformly over the window and over all
nonzero frequencies
(`exists_forall_norm_inverse_sobolevFrequencyNormalModel_fst_sub_le_and_norm_snd_le_of_isCompact`),
while its slow part is exactly `ξ⁻¹` on the slow block
(`TauCeti.SeibergWitten.starProjection_fst_sobolevFrequencyNormalModelEquiv_symm`).

**The compressed inverse over a window.** The compressed inverse `G_ξ` of the model
(`TauCeti.SeibergWitten.sobolevNormalModelCompressedInverse`), its inverse between the complements
of the slow block, is defined at every frequency. It is `C^n` jointly in the parameter and the
frequency, through `ξ = 0`
(`TauCeti.SeibergWitten.contDiff_sobolevNormalModelCompressedInverse_polynomialVortexLp`), and its
symbol estimates in the frequency hold with one constant over a compact window
(`exists_forall_norm_iteratedFDeriv_sobolevNormalModelCompressedInverse_le_and_le_of_isCompact`).

## Main results

* `TauCeti.SeibergWitten.isInvertible_sobolevFrequencyNormalModel_polynomialVortexLp`: the model
  at the vortex of a monic polynomial of positive degree is invertible at nonzero frequencies.
* `TauCeti.SeibergWitten.contDiff_sobolevNormalModelComplementaryInverse_polynomialVortexLp`,
  `TauCeti.SeibergWitten.contDiffOn_inverse_sobolevFrequencyNormalModel_polynomialVortexLp`:
  smoothness along the divisor.
* `exists_forall_norm_sub_orthogonalKerProjection_le_and_norm_le_of_isCompact`,
  `exists_forall_norm_inverse_sobolevFrequencyNormalModel_fst_sub_le_and_norm_snd_le_of_isCompact`:
  the fast estimates of the model and of its inverse, uniformly over a compact window of divisors
  and over all frequencies.
* `TauCeti.SeibergWitten.contDiff_sobolevNormalModelCompressedInverse_polynomialVortexLp`,
  `exists_forall_norm_iteratedFDeriv_sobolevNormalModelCompressedInverse_le_and_le_of_isCompact`:
  the compressed inverse is smooth along the divisor and in the frequency, with symbol estimates
  uniform over a compact window of divisors.

## References

* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

open MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology ContDiff Nat

namespace TauCeti.SeibergWitten

local notation "μ⊤" => Measure.restrict (volume : Measure ℂ) ((⊤ : Opens ℂ) : Set ℂ)

local notation "H¹" => Fin 4 → W1p (volume : Measure ℂ) ⊤ 2

local notation "L²" => Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤

/-! ### The vortices of a moving divisor -/

section Polynomial

variable {P : Polynomial ℂ}

/-- **The model at a polynomial vortex is invertible.** At the vortex of a monic polynomial of
positive degree, the frozen normal model is invertible at every nonzero frequency. -/
theorem isInvertible_sobolevFrequencyNormalModel_polynomialVortexLp (hP : P.Monic)
    (hm : 0 < P.natDegree) {ξ : ℂ} (hξ : ξ ≠ 0) :
    (sobolevFrequencyNormalModel (Vortex.polynomialVortexLp P) ξ).IsInvertible := by
  obtain ⟨hx, hsol, hlim, hcov⟩ := Vortex.polynomialVortex_spec hP hm
  exact isInvertible_sobolevFrequencyNormalModel ξ hx hsol hlim hcov
    (Vortex.polynomialVortexLp_ae_eq P) hξ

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

/-- **Smoothness of the compressed inverse along the vortex family.** For a family of monic
polynomials of a fixed degree `m ≥ 1` whose coefficients are `C^n` functions of a parameter, the
compressed inverse `G_ξ` of the frozen normal model at their vortices is a `C^n` function of the
parameter and of the frequency, at every frequency, `ξ = 0` included, in operator norm. -/
theorem contDiff_sobolevNormalModelCompressedInverse_polynomialVortexLp :
    ContDiff ℝ n fun p : X × ℂ ↦
      sobolevNormalModelCompressedInverse (Vortex.polynomialVortexLp (P p.1)) p.2 := by
  refine contDiff_iff_contDiffAt.2 fun p ↦ ?_
  obtain ⟨hx, hsol, hlim, hcov⟩ := Vortex.polynomialVortex_spec (hmonic p.1)
    ((hdeg p.1).symm ▸ hm)
  exact (contDiffAt_sobolevNormalModelCompressedInverse hx hsol hlim hcov
    (Vortex.polynomialVortexLp_ae_eq _) p.2).comp p
      (((Vortex.contDiff_polynomialVortexLp hmonic hdeg hcoeff).comp contDiff_fst).prodMk
        contDiff_snd).contDiffAt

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
theorem exists_forall_norm_sub_orthogonalKerProjection_le_and_norm_le_of_isCompact :
    ∃ C, ∀ y ∈ K, ∀ (ξ : ℂ) (w : H¹ × H¹),
      ‖w.1 - ContinuousLinearMap.orthogonalKerProjection Vortex.sobolevFieldValues
          (Vortex.sobolevGaugeFixedOperator (Vortex.polynomialVortexLp (P y))) w.1‖ ≤
        C * ‖sobolevFrequencyNormalModel (Vortex.polynomialVortexLp (P y)) ξ w‖ ∧
      ‖w.2‖ ≤ C * ‖sobolevFrequencyNormalModel (Vortex.polynomialVortexLp (P y)) ξ w‖ := by
  obtain ⟨M, hM⟩ :=
    Vortex.exists_forall_norm_orthogonalRightInverse_le_and_orthogonalLeftInverse_le_of_isCompact
      hm hmonic hdeg hcoeff hK
  refine ⟨M, fun y hy ξ w ↦ ?_⟩
  obtain ⟨hx, hsol, hlim, hcov⟩ := Vortex.polynomialVortex_spec (hmonic y) ((hdeg y).symm ▸ hm)
  obtain ⟨h₁, h₂⟩ := norm_sub_orthogonalKerProjection_le_and_norm_le hx hsol hlim hcov
    (Vortex.polynomialVortexLp_ae_eq _) ξ w
  exact ⟨h₁.trans (by gcongr; exact (hM y hy).1), h₂.trans (by gcongr; exact (hM y hy).2)⟩

/-- **The fast part of the inverse of the frozen normal model is bounded uniformly over a window
of divisors and over all nonzero frequencies.** For a family of monic polynomials `P y` of a fixed
degree `m ≥ 1` whose coefficients depend continuously on `y`, and a compact set `K` of
parameters, there is one constant `C` such that, at the vortex of `P y` for every `y ∈ K`, every
frequency `ξ ≠ 0` and every `f`, the pair `(u, v) = T_ξ⁻¹ f` satisfies `‖u - π u‖_{H¹} ≤ C ‖f‖`
and `‖v‖_{H¹} ≤ C ‖f‖`. The slow part `π u` has values `b_P(ξ⁻¹) (Π f₂)`
(`TauCeti.SeibergWitten.starProjection_fst_sobolevFrequencyNormalModelEquiv_symm`). -/
theorem
    exists_forall_norm_inverse_sobolevFrequencyNormalModel_fst_sub_le_and_norm_snd_le_of_isCompact :
    ∃ C, ∀ y ∈ K, ∀ ξ : ℂ, ξ ≠ 0 → ∀ f : WithLp 2 (L² × L²),
      ‖((sobolevFrequencyNormalModel (Vortex.polynomialVortexLp (P y)) ξ).inverse f).1 -
          ContinuousLinearMap.orthogonalKerProjection Vortex.sobolevFieldValues
            (Vortex.sobolevGaugeFixedOperator (Vortex.polynomialVortexLp (P y)))
            ((sobolevFrequencyNormalModel (Vortex.polynomialVortexLp (P y)) ξ).inverse f).1‖ ≤
          C * ‖f‖ ∧
        ‖((sobolevFrequencyNormalModel (Vortex.polynomialVortexLp (P y)) ξ).inverse f).2‖ ≤
          C * ‖f‖ := by
  obtain ⟨C, hC⟩ := exists_forall_norm_sub_orthogonalKerProjection_le_and_norm_le_of_isCompact
    hm hmonic hdeg hcoeff hK
  refine ⟨C, fun y hy ξ hξ f ↦ ?_⟩
  obtain ⟨hx, hsol, hlim, hcov⟩ := Vortex.polynomialVortex_spec (hmonic y) ((hdeg y).symm ▸ hm)
  have h := hC y hy ξ ((sobolevFrequencyNormalModelEquiv ξ hx hsol hlim hcov
    (Vortex.polynomialVortexLp_ae_eq _) hξ).symm f)
  rw [sobolevFrequencyNormalModel_sobolevFrequencyNormalModelEquiv_symm_apply] at h
  rw [inverse_sobolevFrequencyNormalModel ξ hx hsol hlim hcov (Vortex.polynomialVortexLp_ae_eq _)
    hξ]
  exact h

/-- **The symbol estimates of the compressed inverse, uniformly over a window of divisors.** For a
family of monic polynomials `P y` of a fixed degree `m ≥ 1` whose coefficients depend continuously
on `y`, and a compact set `K` of parameters, there is one constant `C` such that, at the vortex of
`P y` for every `y ∈ K`, every order `k` and every frequency `ξ`, zero included,
`‖D^k G(ξ)‖ ≤ k! C (C / (1 + |ξ|)) ^ k` and
`‖D^k (ι G)(ξ)‖ ≤ k! (C / (1 + |ξ|)) ^ (k + 1)`. Here `G_ξ`, from `L² ⊕₂ L²` to `H¹ × H¹`, is the
compressed inverse of the frozen normal model, the derivatives are in the frequency and
`ι = sobolevPairValues` is the inclusion of `H¹ × H¹` into `L² ⊕₂ L²`.
For `P = P_c` this is a compact window of divisors, collisions of zeros included. -/
theorem
    exists_forall_norm_iteratedFDeriv_sobolevNormalModelCompressedInverse_le_and_le_of_isCompact :
    ∃ C, ∀ y ∈ K, ∀ (k : ℕ) (ξ : ℂ),
      ‖iteratedFDeriv ℝ k
          (sobolevNormalModelCompressedInverse (Vortex.polynomialVortexLp (P y))) ξ‖ ≤
        k ! * C * (C / (1 + ‖ξ‖)) ^ k ∧
      ‖iteratedFDeriv ℝ k (fun ζ ↦ sobolevPairValues ∘L
          sobolevNormalModelCompressedInverse (Vortex.polynomialVortexLp (P y)) ζ) ξ‖ ≤
        k ! * (C / (1 + ‖ξ‖)) ^ (k + 1) := by
  obtain ⟨M, hM⟩ :=
    Vortex.exists_forall_norm_orthogonalRightInverse_le_and_orthogonalLeftInverse_le_of_isCompact
      hm hmonic hdeg hcoeff hK
  refine ⟨max M (1 + ‖sobolevPairValues‖ * M), fun y hy k ξ ↦ ?_⟩
  obtain ⟨hx, hsol, hlim, hcov⟩ := Vortex.polynomialVortex_spec (hmonic y) ((hdeg y).symm ▸ hm)
  have h₁ := norm_iteratedFDeriv_sobolevNormalModelCompressedInverse_le_div_pow hx hsol hlim hcov
    (Vortex.polynomialVortexLp_ae_eq _) (hM y hy).1 (hM y hy).2 k ξ
  have h₂ :=
    norm_iteratedFDeriv_sobolevPairValues_comp_sobolevNormalModelCompressedInverse_le_div_pow hx
      hsol hlim hcov (Vortex.polynomialVortexLp_ae_eq _) (hM y hy).1 (hM y hy).2 k ξ
  have hM₀ : 0 ≤ M := (ContinuousLinearMap.opNorm_nonneg _).trans (hM y hy).1
  exact ⟨h₁.trans (by gcongr <;> simp), h₂.trans (by gcongr; simp)⟩

end Window

end TauCeti.SeibergWitten
