/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.DifferentialOperator
public import TauCeti.Analysis.Distribution.WaveFrontSet.EllipticRegularity
public import TauCeti.Analysis.Distribution.WaveFrontSet.Sobolev.SingularSupport
public import TauCeti.Analysis.Holder.Distribution
public import TauCeti.Analysis.Sobolev.BesselPotential.Local
public import TauCeti.Analysis.Pseudodifferential.Symbol.Differential
public import TauCeti.Analysis.Pseudodifferential.Symbol.Elliptic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.LineDeriv
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.Cutoff
import TauCeti.Analysis.Distribution.TemperedDistribution.Deriv
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Distribution.WaveFrontSet.Sobolev.LineDeriv
import TauCeti.Analysis.Distribution.WaveFrontSet.Sobolev.Tempered
import TauCeti.Analysis.Pseudodifferential.Composition.Parametrix
import TauCeti.Analysis.Pseudodifferential.Microlocal
import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Elliptic
import TauCeti.Analysis.Pseudodifferential.InteriorRegularity
import TauCeti.Analysis.Pseudodifferential.ProperSupport.Differential.System
import TauCeti.Analysis.Pseudodifferential.TemperedDistribution
import TauCeti.Analysis.Sobolev.BesselPotential.Besov
import TauCeti.Analysis.Sobolev.BesselPotential.Distribution
import TauCeti.Geometry.Manifold.Algebra.VanishingIdeal.Pow
import TauCeti.Geometry.Manifold.DifferentialOperator.PrincipalSymbol.Adjugate
import TauCeti.LinearAlgebra.Matrix.OfReal
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Elliptic regularity of differential operators on distributions

Let `P = ∑ i ∈ t, c i g i ∂^(m i)` be a linear differential operator on an open set `Ω ⊆ ℝⁿ`, with
smooth real coefficients `g i`, complex constants `c i` and iterated directional derivatives
`∂^(m i)` of orders `k i ≤ M`, acting on complex distributions `T : 𝓓'(Ω, ℂ)`. It is *elliptic
at `x`* if its principal symbol of order `M` with the coefficients frozen at `x`,
`constCoeffPrincipalSymbol t (fun i ↦ c i * g i x) m M`, vanishes at no `ξ ≠ 0`. This file proves
**interior elliptic regularity** on the `Lᵖ` Bessel-potential scale, for `1 < p < ∞`:

`P T ∈ H^{s,p}` near `x` and `P` elliptic at `x` ⟹ `T ∈ H^{s + M,p}` near `x`

(`Distribution.IsLocallyMemSobolevAt.of_sum_smul_smulLeftCLM_iteratedLineDerivOp`), for an
arbitrary distribution `T` and every real `s`. For `p = 2` this is the statement on the Sobolev
scale `H^s` (`Distribution.IsLocallySobolevAt.of_sum_smul_smulLeftCLM_iteratedLineDerivOp`).
Together with the mapping property of differential operators
(`Distribution.IsLocallySobolevAt.sum_smul_smulLeftCLM_iteratedLineDerivOp`), an operator elliptic
at every point of `Ω` shifts the `H^s` singular support exactly by its order:
`singsupp_s(P T) = singsupp_(s + M)(T)`
(`Distribution.sobolevSingularSupport_sum_smul_smulLeftCLM_iteratedLineDerivOp_of_forall_ne_zero`),
for instance `singsupp_s(Δ T) = singsupp_(s + 2)(T)` for the Laplacian
(`Distribution.sobolevSingularSupport_laplacianCLM`).

Elliptic regularity also holds **microlocally**. Let `ξ` be noncharacteristic for `P` at `x`: the
principal symbol with the coefficients frozen at `x`, `TauCeti.principalSymbol`, does not vanish at
`ξ`. If `P T` is microlocally `H^s` at `(x, ξ)`, then `T` is microlocally `H^(s + M)` there
(`Distribution.IsMicrolocallySobolevAt.of_sum_smul_smulLeftCLM_iteratedLineDerivOp`). In terms of
the `H^s` wave front sets,

`WF_(s + M)(T) ⊆ WF_s(P T) ∪ Char(P)`

(`sobolevWaveFrontSet_subset_sobolevWaveFrontSet_sum_smul_smulLeftCLM_iteratedLineDerivOp_union`
in the namespace `Distribution`), where `Char(P)` is the characteristic set
`TauCeti.characteristicSet`. Together with the mapping property `WF_s(P T) ⊆ WF_(s + M)(T)`, an
operator elliptic at every point of `Ω` shifts the `H^s` wave front set exactly by its order. These
are the variable-coefficient forms of the statements for constant coefficients, such as
`sobolevWaveFrontSet_subset_sobolevWaveFrontSet_sum_smul_iteratedLineDerivOp_union`, and the
`H^s` refinements of the statements for the wave front set, such as
`waveFrontSet_subset_waveFrontSet_sum_smul_smulLeftCLM_iteratedLineDerivOp_union`, all in the
namespace `Distribution`.

## The argument

The statement is reduced to interior elliptic regularity on the Bessel-potential spaces `H^{r,p}`
(`IsEllipticAbove.memSobolev_smulLeftCLM_of_memSobolev_quantizeUniformBesselPotentialSpace` in
the namespace `TauCeti.Symbol`), which rests on the parametrix of the pseudodifferential calculus.

* **Finite order.** For a cutoff `χ` equal to one near `x`, the tempered distribution `χ T` lies in
  some `H^{r,p}` (`Distribution.exists_memSobolev_cutoffTempered_of_one_lt`).
* **Localizing `P`.** For a cutoff `ψ` supported where `χ = 1`, the operator with coefficients
  `c i g i ψ` sends `χ T` to `ψ P T`: where `ψ ≠ 0` the derivatives of `χ T` are those of `T`
  (`Distribution.smulLeftCLM_iteratedLineDerivOp_cutoffTempered`). Its classical symbol has
  compact spatial support, and on `H^{r,p}` its quantization is the differential operator itself
  (`toDistr_quantizeUniformBesselPotentialSpace_ofDifferentialSymbol_smul_id` in the namespace
  `TauCeti.ClassicalSymbol`).
* **Freezing the coefficients.** Ellipticity is an open condition
  (`TauCeti.eventually_forall_constCoeffPrincipalSymbol_ne_zero`), so `P` is elliptic on a ball
  around `x`. Composing the coefficients with a smooth map `ρ` that is the identity near `x`, maps
  into that ball and is constant outside it gives a differential symbol elliptic above a radius
  independent of the position (`TauCeti.ClassicalSymbol.IsElliptic.exists_isEllipticAbove`), whose
  coefficients agree with those of `P` near `x`.

The regularity theorem on `H^{r,p}` then gives `φ (χ T) = φ T ∈ H^{s + M,p}` for every cutoff `φ`
supported where `ψ = 1`.

For the microlocal statement at `(x, ξ)` no freezing is needed. If `ψ = 1` near `x`, the principal
symbol of the cut-off operator at `(x, ξ)` is that of `P`, so it is elliptic in a conic
neighbourhood of `(x, ξ)` at large frequencies
(`TauCeti.ClassicalSymbol.exists_isEllipticOn_of_isInvertible_coefficient_principal`). Microlocal
elliptic regularity on `H^r` for symbols with compact spatial support
(`HasCompactSpatialSupport.isMicrolocallySobolevAt_toDistribution_of_quantizeSobolev` in the
namespace `TauCeti.Symbol`) then passes from `ψ P T` to `χ T`, which agree with `P T` and `T` near
`x`.

The same cutoffs give **interior elliptic regularity on the Besov scale** `B^s_{p,q}`, for
`1 < p ≤ ∞` and `1 ≤ q ≤ ∞`
(`Distribution.IsLocallyMemBesovAt.of_sum_smul_smulLeftCLM_iteratedLineDerivOp`), from interior
regularity on Besov spaces (`TauCeti.Symbol.memBesov_smulLeftCLM_of_memBesov_quantizeTempered`);
here `χ T` lies in some `B^r_{p,q}` (`Distribution.exists_memBesov_cutoffTempered`), and the
cut-off operator acts on it as on an element of some `H^r`. For `p = q = ∞` this is the
Hölder–Zygmund scale, and through `Distribution.isLocallyMemBesovAt_iff_isLocallyCkHolderAt` it
gives the **local Schauder theorem**: for `0 < α < 1`,

`P T ∈ C^{j,α}` near `x` and `P` elliptic at `x` ⟹ `T ∈ C^{j + M,α}` near `x`

(`Distribution.IsLocallyCkHolderAt.of_sum_smul_smulLeftCLM_iteratedLineDerivOp`).

The same holds for a differential operator `D` of order at most `r` on `C^∞(ℝⁿ)` in Grothendieck's
sense (`TauCeti.differentialOperators`), acting on distributions by transposition, `φ ↦ S (D φ)`,
and elliptic at `x`: its principal symbol `σ(D)(x, ⟪ξ, ·⟫)` (`TauCeti.smoothPrincipalSymbol`)
vanishes at no `ξ ≠ 0`. In coordinates this transpose is an operator `∑ i, g i ∂^(v i)` with
smooth coefficients and principal symbol `(-1) ^ r σ(D)`
(`Distribution.exists_eq_sum_smul_smulLeftCLM_iteratedLineDerivOp_of_mem_differentialOperators`),
so the theorems above apply (`Distribution.IsLocallyMemSobolevAt.of_mem_differentialOperators` and
its analogues). This is the form in which differential operators between vector bundles reach this
file through their chart compressions.

For bundles of higher rank these are **square systems**: distributions `S i` and their transposes
`R j : φ ↦ ∑ i, S i (D i j φ)` by differential operators `D i j` of order at most `r`. If the matrix
of principal symbols `σ(D i j)(x, ⟪ξ, ·⟫)` is invertible at every `ξ ≠ 0` and every `R j` is `H^s`
near `x`, then every `S i` is `H^(s + r)` near `x`
(`Distribution.IsLocallySobolevAt.of_forall_mem_differentialOperators`), and likewise on `H^{s,p}`
for `1 < p < ∞` (`Distribution.IsLocallyMemSobolevAt.of_forall_mem_differentialOperators`).
Ellipticity of a system is invertibility of this matrix, not the nonvanishing of its entries, so the
scalar statements do not apply entry by entry. Instead the `S i`, cut off near `x`, are assembled
into one distribution `U` on `ℝⁿ` with values in `EuclideanSpace ℂ ι`, and the coordinate
expressions of the `D i j` into a differential system with matrix coefficients acting on `U`, whose
components agree near `x` with the `R j`. The system is elliptic near `x`. On `H^s`, local elliptic
regularity for differential systems
(`vectorSobolevSingularSupport_inter_subset_sum_mapCLM_smulLeftCLM_iteratedLineDerivOp` in the
namespace `Distribution`) applies to `U`. On `H^{s,p}`, the coefficients of the system are frozen
away from `x` and cut off near `x` as in the scalar case, now with matrix values, and interior
regularity on `H^{r,p}` for matrix symbols elliptic above some radius applies to `U`, through the
action of the cut-off system on `H^{r,p}`
(`toDistr_quantizeUniformBesselPotentialSpace_ofDifferentialSymbol_smul` in the namespace
`TauCeti.ClassicalSymbol`).

The microlocal statement holds for such systems too, writing `m` for the order bound: if the
matrix of the principal symbols `σ(D i j)(x, ⟪ξ, ·⟫)` is invertible and every `R j` is
microlocally `H^s` at `(x, ξ)`, then every `S i` is microlocally `H^(s + m)` there
(`Distribution.IsMicrolocallySobolevAt.of_forall_mem_differentialOperators`). The cofactors `C j k`
of the system, differential operators of order at most `(N - 1) m` whose principal symbols form
the adjugate of the principal symbol matrix (`TauCeti.exists_smoothPrincipalSymbol_eq_adjugate`),
reduce it to the scalar case: `∑ j, D i j ∘ C j k` has principal symbol `det σ(D)` for `i = k` and
lower order otherwise. The transposes of the `S i` by the off-diagonal operators therefore cost
one order less, and each application of the scalar theorem raises the microlocal regularity of
all the `S i` by one, starting from their local Sobolev order, until it reaches `s + m`.

## Main results

* `TauCeti.differentialSymbol_filter_smul_id`,
  `TauCeti.ClassicalSymbol.isElliptic_ofDifferentialSymbol_smul_id_iff`: for scalar coefficients,
  the top-order differential symbol is `i ^ M` times the principal symbol
  `TauCeti.constCoeffPrincipalSymbol` of the operator with frozen coefficients, so the classical
  symbol is elliptic exactly when that principal symbol vanishes at no `ξ ≠ 0` at every position.
* `Distribution.IsLocallyMemSobolevAt.of_sum_smul_smulLeftCLM_iteratedLineDerivOp`,
  `Distribution.IsLocallySobolevAt.of_sum_smul_smulLeftCLM_iteratedLineDerivOp`: interior elliptic
  regularity on `H^{s,p}` and on `H^s`, and
  `Distribution.isLocallySobolevAt_sum_smul_smulLeftCLM_iteratedLineDerivOp_iff`, its combination
  with the mapping property.
* `Distribution.IsMicrolocallySobolevAt.of_sum_smul_smulLeftCLM_iteratedLineDerivOp`,
  `Distribution.isMicrolocallySobolevAt_sum_smul_smulLeftCLM_iteratedLineDerivOp_iff`: microlocal
  elliptic regularity on `H^s`, and its combination with the mapping property.
* `sobolevWaveFrontSet_subset_sobolevWaveFrontSet_sum_smul_smulLeftCLM_iteratedLineDerivOp_union`
  and `sobolevWaveFrontSet_sum_smul_smulLeftCLM_iteratedLineDerivOp_of_forall_ne_zero`, in the
  namespace `Distribution`:
  `WF_(s + M)(T) ⊆ WF_s(P T) ∪ Char(P)`, and `WF_s(P T) = WF_(s + M)(T)` for elliptic `P`.
* `Distribution.IsLocallyMemBesovAt.of_sum_smul_smulLeftCLM_iteratedLineDerivOp`,
  `Distribution.IsLocallyCkHolderAt.of_sum_smul_smulLeftCLM_iteratedLineDerivOp`: interior elliptic
  regularity on `B^s_{p,q}` and the local Schauder theorem on `C^{j,α}`, `0 < α < 1`.
* `Distribution.IsLocallyMemSobolevAt.of_mem_differentialOperators`,
  `Distribution.IsLocallySobolevAt.of_mem_differentialOperators`,
  `Distribution.IsLocallyMemBesovAt.of_mem_differentialOperators`,
  `Distribution.IsLocallyCkHolderAt.of_mem_differentialOperators`: the same for the transposes of
  differential operators on `C^∞(ℝⁿ)` in Grothendieck's sense.
* `Distribution.IsLocallySobolevAt.of_forall_mem_differentialOperators`,
  `Distribution.IsLocallyMemSobolevAt.of_forall_mem_differentialOperators`: interior elliptic
  regularity on `H^s` and on `H^{s,p}` for square systems of such transposes.
* `Distribution.IsMicrolocallySobolevAt.of_mem_differentialOperators` and
  `sobolevWaveFrontSet_subset_sobolevWaveFrontSet_union_of_mem_differentialOperators` in the
  namespace `Distribution`: microlocal elliptic regularity on `H^s` for the transpose of a
  differential operator in Grothendieck's sense, `WF_(s + r)(S) ⊆ WF_s(R) ∪ Char(D)`.
* `Distribution.IsMicrolocallySobolevAt.of_forall_mem_differentialOperators` and
  `sobolevWaveFrontSet_subset_iUnion_sobolevWaveFrontSet_union_of_forall_mem_differentialOperators`
  in the namespace `Distribution`: microlocal elliptic regularity on `H^s` for square systems of
  such transposes, `WF_(s + m)(S i) ⊆ (⋃ j, WF_s(R j)) ∪ Char(D)`.
* `Distribution.sobolevSingularSupport_sum_smul_smulLeftCLM_iteratedLineDerivOp_of_forall_ne_zero`,
  `Distribution.sobolevSingularSupport_laplacianCLM`: elliptic operators shift the `H^s` singular
  support by their order.

## References

* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture I, (3.32)–(3.34) (the Zygmund and Hölder spaces) and (4.6)–(4.11), and Lecture II,
  (3.1)–(3.8) (the `H^{s,p}` version).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
-/

public section

noncomputable section

open Complex Filter LineDeriv MeasureTheory Set TopologicalSpace TestFunction
open scoped BesselPotentialSpace ContDiff Distributions ENNReal LineDeriv NNReal SchwartzMap
  Topology

namespace TauCeti

variable {n : ℕ} {ι : Type*} {t : Finset ι} {k : ι → ℕ} {m : ∀ i, Fin (k i) → CoordinateSpace n}

/-- The top-order part of the differential symbol with scalar coefficients `β i y` is `i ^ M`
times the principal symbol of the operator with coefficients frozen at `y`. -/
theorem differentialSymbol_filter_smul_id (M : ℕ) (β : ι → CoordinateSpace n → ℂ)
    (y ξ : CoordinateSpace n) :
    differentialSymbol {i ∈ t | k i = M} m (fun i z ↦ β i z • ContinuousLinearMap.id ℂ ℂ)
        (y, ξ) =
      (Complex.I ^ M * constCoeffPrincipalSymbol t (fun i ↦ β i y) m M ξ) •
        ContinuousLinearMap.id ℂ ℂ := by
  refine ContinuousLinearMap.ext_ring ?_
  simp only [differentialSymbol_eq_sum_pow_mul, constCoeffPrincipalSymbol_def, sum_apply,
    smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← (Finset.mem_filter.1 hi).2]
  simp only [real_inner_comm]
  ring

/-- **Ellipticity of a scalar differential operator.** The classical symbol of a differential
operator with scalar coefficients `β i` is elliptic exactly when, at every position `y`, the
principal symbol of the operator with coefficients frozen at `y` vanishes at no `ξ ≠ 0`. -/
theorem ClassicalSymbol.isElliptic_ofDifferentialSymbol_smul_id_iff (M : ℕ)
    {β : ι → CoordinateSpace n → ℂ}
    (hβ : ∀ i ∈ t, ContDiff ℝ ∞ fun y ↦ β i y • ContinuousLinearMap.id ℂ ℂ)
    (hk : ∀ i ∈ t, k i ≤ M) :
    (ofDifferentialSymbol M t m (fun i y ↦ β i y • ContinuousLinearMap.id ℂ ℂ) hβ hk).IsElliptic ↔
      ∀ y ξ, ξ ≠ 0 → constCoeffPrincipalSymbol t (fun i ↦ β i y) m M ξ ≠ 0 := by
  rw [isElliptic_ofDifferentialSymbol_iff]
  refine forall_congr' fun y ↦ forall_congr' fun ξ ↦ forall_congr' fun _ ↦ ?_
  rw [differentialSymbol_filter_smul_id]
  refine ⟨fun ⟨e, he⟩ h0 ↦ ?_, fun h ↦ ?_⟩
  · -- A multiple `0 • id` of the identity is not an isomorphism of `ℂ`.
    have he1 := congrArg (fun L : ℂ →L[ℂ] ℂ ↦ L 1) he
    simp [h0] at he1
  · exact ContinuousLinearMap.isInvertible_smul_id_iff.2
      (mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) h)

open Metric in
/-- **Freezing the coefficients away from a point.** If the top-order part of the differential
symbol with smooth coefficients `B i : ℝⁿ → (V →L[ℂ] W)` is invertible at every point `y` of the
ball `B(x, ε)` and every `ξ ≠ 0`, then for `0 < r < ε` some differential symbol with smooth
coefficients, equal to the `B i` on the closed ball `closedBall x r` and constant outside `B(x, ε)`,
is elliptic above some radius. -/
private theorem exists_isEllipticAbove_ofDifferentialSymbol {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {B : ι → CoordinateSpace n → V →L[ℂ] W} (hB : ∀ i, ContDiff ℝ ∞ (B i)) {M : ℕ}
    (hk : ∀ i ∈ t, k i ≤ M) {x : CoordinateSpace n} {r ε : ℝ} (hr : 0 < r) (hrε : r < ε)
    (hσ : ∀ y ∈ ball x ε, ∀ ξ, ξ ≠ 0 →
      (differentialSymbol {i ∈ t | k i = M} m B (y, ξ)).IsInvertible) :
    ∃ (b : ι → CoordinateSpace n → V →L[ℂ] W) (hb : ∀ i ∈ t, ContDiff ℝ ∞ (b i)) (R : ℝ),
      (ClassicalSymbol.ofDifferentialSymbol M t m b hb hk).toSymbol.IsEllipticAbove R ∧
        ∀ y ∈ closedBall x r, ∀ i, b i y = B i y := by
  -- `ρ` is the identity on `closedBall x r`, maps into `B(x, ε)` and is constant outside it.
  obtain ⟨ρ, hρ, hρε, hρid, hρout⟩ := exists_contDiff_cutoff_self x hr hrε
  have hb (i : ι) (_ : i ∈ t) : ContDiff ℝ ∞ fun y ↦ B i (ρ y) := (hB i).comp hρ
  set a := ClassicalSymbol.ofDifferentialSymbol M t m _ hb hk
  have ha : a.IsElliptic := by
    rw [ClassicalSymbol.isElliptic_ofDifferentialSymbol_iff]
    exact fun y ξ hξ ↦ by simpa only [differentialSymbol_def] using hσ _ (hρε y) ξ hξ
  have hρx (y : CoordinateSpace n) (hy : y ∉ closedBall x ε) : ρ y = ρ x := by
    rw [hρout y fun h ↦ hy (ball_subset_closedBall h),
      hρid x (mem_closedBall_self hr.le)]
  obtain ⟨R, hR⟩ := ha.exists_isEllipticAbove (isCompact_closedBall x ε) fun y hy ↦
    ⟨x, mem_closedBall_self (hr.trans hrε).le, fun ξ ↦ by
      simp only [a, ClassicalSymbol.coefficient_toSymbol_ofDifferentialSymbol,
        differentialSymbol_def, hρx y hy]⟩
  exact ⟨_, hb, R, hR, fun y hy i ↦ by rw [hρid y hy]⟩

/-- Ellipticity of `∑ i ∈ t, c i g i ∂^(m i)` at `x` is an open condition, stated with the
differential symbol of its scalar coefficients `(c i g i) • id`. -/
private theorem eventually_isInvertible_differentialSymbol_smul_id {c : ι → ℂ}
    {g : ι → CoordinateSpace n → ℝ} (hg : ∀ i, ContDiff ℝ ∞ (g i)) {M : ℕ}
    {x : CoordinateSpace n}
    (hσ : ∀ ξ, ξ ≠ 0 → constCoeffPrincipalSymbol t (fun i ↦ c i * g i x) m M ξ ≠ 0) :
    ∀ᶠ y in 𝓝 x, ∀ ξ, ξ ≠ 0 → (differentialSymbol {i ∈ t | k i = M} m
      (fun i z ↦ (c i * g i z) • ContinuousLinearMap.id ℂ ℂ) (y, ξ)).IsInvertible := by
  filter_upwards [eventually_forall_constCoeffPrincipalSymbol_ne_zero (c := fun y i ↦ c i * g i y)
    (fun i _ ↦ (continuous_const.mul
      (Complex.continuous_ofReal.comp (hg i).continuous)).continuousAt) hσ] with y hy ξ hξ
  rw [differentialSymbol_filter_smul_id]
  exact ContinuousLinearMap.isInvertible_smul_id_iff.2
    (mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (hy ξ hξ))

end TauCeti

namespace Distribution

open TauCeti Metric

variable {n : ℕ} {Ω : Opens (CoordinateSpace n)} {ι : Type*} {t : Finset ι} {c : ι → ℂ}
  {g : ι → CoordinateSpace n → ℝ} {k : ι → ℕ} {m : ∀ i, Fin (k i) → CoordinateSpace n}

/-- Cutting off a differential operator: if `χ = 1` on the support of `ψ`, the operator
`∑ i ∈ t, c i (g i ψ) ∂^(m i)`, whose coefficients are cut off by `ψ`, applied to `χ T` is `ψ P T`
for `P = ∑ i ∈ t, c i g i ∂^(m i)`. -/
private theorem sum_smulLeftCLM_iteratedLineDerivOp_cutoffTempered
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) (T : 𝓓'(Ω, ℂ)) {χ ψ : 𝓓(Ω, ℂ)}
    (h : ∀ x ∈ tsupport ψ, χ x = 1) :
    ∑ i ∈ t, TemperedDistribution.smulLeftCLM ℂ
        (fun x ↦ c i * TestFunction.smulLeftCLM (hg i) ψ x) (∂^{m i} (T.cutoffTempered χ)) =
      (∑ i ∈ t, c i • smulLeftCLM (hg i) (∂^{m i} T)).cutoffTempered ψ := by
  rw [cutoffTempered_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set ψi := TestFunction.smulLeftCLM (hg i) ψ
  have hψi : tsupport ψi ⊆ tsupport ψ :=
    (TestFunction.tsupport_smulLeftCLM_subset (hg i) ψ).trans inter_subset_right
  rw [show (fun x ↦ c i * ψi x) = c i • (ψi : CoordinateSpace n → ℂ) from
      funext fun x ↦ (smul_eq_mul _ _).symm,
    TemperedDistribution.smulLeftCLM_smul (ψi.hasCompactSupport.hasTemperateGrowth ψi.contDiff),
    smul_apply,
    smulLeftCLM_iteratedLineDerivOp_cutoffTempered T fun x hx ↦ h x (hψi hx)]
  simp [ψi, cutoffTempered_smulLeftCLM]

/-- The differential symbol with coefficients `c i g i A i`, cut off by `ψ`: the scalar factors
`c i (g i ψ)` of its coefficients are smooth and compactly supported, and so it has compact spatial
support. -/
private theorem exists_hasCompactSpatialSupport_cutoff {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] (hg : ∀ i, ContDiff ℝ ∞ (g i))
    {M : ℕ} (hk : ∀ i ∈ t, k i ≤ M) (A : ι → V →L[ℂ] W) (ψ : 𝓓(Ω, ℂ)) :
    ∃ hβ : ∀ i ∈ t, ContDiff ℝ ∞ fun y ↦ c i * TestFunction.smulLeftCLM (hg i) ψ y,
      (∀ i ∈ t, HasCompactSupport fun y ↦ c i * TestFunction.smulLeftCLM (hg i) ψ y) ∧
      (ClassicalSymbol.ofDifferentialSymbol M t m
        (fun i y ↦ (c i * TestFunction.smulLeftCLM (hg i) ψ y) • A i)
        (fun i hi ↦ (hβ i hi).smul contDiff_const) hk).toSymbol.HasCompactSpatialSupport := by
  have hβc (i : ι) (_ : i ∈ t) :
      HasCompactSupport fun y ↦ c i * TestFunction.smulLeftCLM (hg i) ψ y :=
    (TestFunction.smulLeftCLM (hg i) ψ).hasCompactSupport.mul_left
  exact ⟨fun i _ ↦ contDiff_const.mul (TestFunction.smulLeftCLM (hg i) ψ).contDiff, hβc,
    ClassicalSymbol.hasCompactSpatialSupport_toSymbol_ofDifferentialSymbol M t m _ _ hk
      fun i hi ↦ (hβc i hi).smul_right⟩

/-- The differential symbol with coefficients `c i g i A i`, cut off by `ψ`: the scalar factors
`c i (g i ψ)` of its coefficients are smooth and compactly supported, and where `ψ = 1` and the
coefficients of `b` are `c i g i A i` near the support of `φ`, its symbol agrees with that of `b`
there. -/
private theorem exists_cutoff_coefficient_eq {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] (hg : ∀ i, ContDiff ℝ ∞ (g i))
    {M : ℕ} (hk : ∀ i ∈ t, k i ≤ M) (A : ι → V →L[ℂ] W) (ψ : 𝓓(Ω, ℂ)) {φ : 𝓓(Ω, ℂ)}
    {b : ι → CoordinateSpace n → V →L[ℂ] W} (hb : ∀ i ∈ t, ContDiff ℝ ∞ (b i))
    (hbψ : ∀ᶠ y in 𝓝ˢ (tsupport φ), ψ y = 1 ∧ ∀ i, b i y = (c i * g i y) • A i) :
    ∃ hβ : ∀ i ∈ t, ContDiff ℝ ∞ fun y ↦ c i * TestFunction.smulLeftCLM (hg i) ψ y,
      (∀ i ∈ t, HasCompactSupport fun y ↦ c i * TestFunction.smulLeftCLM (hg i) ψ y) ∧
      (ClassicalSymbol.ofDifferentialSymbol M t m
        (fun i y ↦ (c i * TestFunction.smulLeftCLM (hg i) ψ y) • A i)
        (fun i hi ↦ (hβ i hi).smul contDiff_const) hk).toSymbol.HasCompactSpatialSupport ∧
      ∀ᶠ y in 𝓝ˢ (tsupport φ), ∀ ξ,
        (ClassicalSymbol.ofDifferentialSymbol M t m
          (fun i y ↦ (c i * TestFunction.smulLeftCLM (hg i) ψ y) • A i)
          (fun i hi ↦ (hβ i hi).smul contDiff_const) hk).toSymbol.coefficient (y, ξ) =
        (ClassicalSymbol.ofDifferentialSymbol M t m b hb hk).toSymbol.coefficient (y, ξ) := by
  obtain ⟨hβ, hβc, hc⟩ := exists_hasCompactSpatialSupport_cutoff (c := c) (m := m) hg hk A ψ
  refine ⟨hβ, hβc, hc, ?_⟩
  filter_upwards [hbψ] with y ⟨hψy, hby⟩ ξ
  simp only [ClassicalSymbol.coefficient_toSymbol_ofDifferentialSymbol, differentialSymbol_def,
    hby, TestFunction.smulLeftCLM_apply, hψy, Complex.real_smul, mul_one]

/-- The analytic core of elliptic regularity: given cutoffs `χ = 1` on the supports of `ψ` and
`φ`, and a symbol elliptic above some radius whose coefficients are those of `P` where `ψ = 1`
near the support of `φ`, `ψ P T ∈ H^{s,p}` implies `φ T ∈ H^{s + M,p}`, for `1 < p < ∞`. -/
private theorem memSobolev_cutoffTempered_of_isEllipticAbove {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (hg : ∀ i, ContDiff ℝ ∞ (g i)) {M : ℕ}
    (hk : ∀ i ∈ t, k i ≤ M) (T : 𝓓'(Ω, ℂ)) {χ ψ φ : 𝓓(Ω, ℂ)}
    (hχψ : ∀ y ∈ tsupport ψ, χ y = 1) (hχφ : ∀ y ∈ tsupport φ, χ y = 1)
    {b : ι → CoordinateSpace n → ℂ →L[ℂ] ℂ} (hb : ∀ i ∈ t, ContDiff ℝ ∞ (b i)) {R : ℝ}
    (hR : (ClassicalSymbol.ofDifferentialSymbol M t m b hb hk).toSymbol.IsEllipticAbove R)
    (hbψ : ∀ᶠ y in 𝓝ˢ (tsupport φ),
      ψ y = 1 ∧ ∀ i, b i y = (c i * g i y) • ContinuousLinearMap.id ℂ ℂ) {s : ℝ}
    (hPψ : TemperedDistribution.MemSobolev s p
      ((∑ i ∈ t, c i • smulLeftCLM (hg i) (∂^{m i} T)).cutoffTempered ψ)) :
    TemperedDistribution.MemSobolev (s + M) p (T.cutoffTempered φ) := by
  -- `u = χ T` has finite order on the `Lᵖ` scale.
  obtain ⟨r, hr⟩ := T.exists_memSobolev_cutoffTempered_of_one_lt hp hp_top χ
  -- The operator with coefficients cut off by `ψ`, acting on `u`.
  obtain ⟨hβ, hβc, hc, hcoef⟩ := exists_cutoff_coefficient_eq hg hk _ ψ hb hbψ
  have hu :=
    ClassicalSymbol.toDistr_quantizeUniformBesselPotentialSpace_ofDifferentialSymbol_smul_id M t m
      hk hβ hβc _ hp hp_top hr.toBesselPotentialSpace
  rw [hr.toBesselPotentialSpace_toDistr, sum_smulLeftCLM_iteratedLineDerivOp_cutoffTempered hg T
    hχψ] at hu
  set φS : 𝓢(CoordinateSpace n, ℂ) := φ.hasCompactSupport.toSchwartzMap φ.contDiff
  have hφS : (φS : CoordinateSpace n → ℂ) = φ :=
    funext (φ.hasCompactSupport.toSchwartzMap_toFun φ.contDiff)
  have hreg := hR.memSobolev_smulLeftCLM_of_memSobolev_quantizeUniformBesselPotentialSpace
    (hφS ▸ φ.hasCompactSupport) hc (by rwa [hφS]) hp hp_top (s := s) hr.toBesselPotentialSpace
    (by rw [hu]; exact hPψ)
  rwa [hφS, hr.toBesselPotentialSpace_toDistr, smulLeftCLM_cutoffTempered T hχφ] at hreg

/-- The cutoffs of the regularity argument at a point `x` near which the top-order part of the
differential symbol with smooth coefficients `B i : ℝⁿ → (V →L[ℂ] W)` is invertible at every
`ξ ≠ 0`, inside a neighbourhood `U ⊆ Ω` of `x`: test functions `χ` and `ψ` with `ψ` supported in
`U` and `χ = 1` on its support, a differential symbol elliptic above some radius, and a
neighbourhood `O ⊆ Ω` of `x` such that every test function `φ` supported in `O` has `χ = 1` on its
support, while `ψ = 1` and the coefficients of the symbol are the `B i` near its support. -/
private theorem exists_cutoffs_isEllipticAbove {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {B : ι → CoordinateSpace n → V →L[ℂ] W} (hB : ∀ i, ContDiff ℝ ∞ (B i)) {M : ℕ}
    (hk : ∀ i ∈ t, k i ≤ M) {x : CoordinateSpace n}
    (hell : ∀ᶠ y in 𝓝 x, ∀ ξ, ξ ≠ 0 →
      (differentialSymbol {i ∈ t | k i = M} m B (y, ξ)).IsInvertible)
    {U : Set (CoordinateSpace n)} (hU : U ∈ 𝓝 x) (hUΩ : U ⊆ Ω) :
    ∃ O ∈ 𝓝 x, O ⊆ Ω ∧ ∃ (χ ψ : 𝓓(Ω, ℂ)) (b : ι → CoordinateSpace n → V →L[ℂ] W)
      (hb : ∀ i ∈ t, ContDiff ℝ ∞ (b i)) (R : ℝ),
      (ClassicalSymbol.ofDifferentialSymbol M t m b hb hk).toSymbol.IsEllipticAbove R ∧
      tsupport ψ ⊆ U ∧ (∀ y ∈ tsupport ψ, χ y = 1) ∧
      ∀ φ : 𝓓(Ω, ℂ), tsupport φ ⊆ O → (∀ y ∈ tsupport φ, χ y = 1) ∧
        ∀ᶠ y in 𝓝ˢ (tsupport φ), ψ y = 1 ∧ ∀ i, b i y = B i y := by
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 (inter_mem hU hell)
  have hεΩ : ball x ε ⊆ Ω := hεU.trans (inter_subset_left.trans hUΩ)
  -- Nested cutoffs: `ψ = 1` near `closedBall x (ε/4)` with support in `B(x, ε/2)`, and `χ = 1`
  -- near `closedBall x (ε/2)`. The conclusion holds for every `φ` supported in `B(x, ε/4)`.
  obtain ⟨ψ, -, hψ1, hψs⟩ := TestFunction.exists_cutoff_tsupport_subset (n := ⊤)
    (isCompact_closedBall x (ε / 4)) isOpen_ball (closedBall_subset_ball (by linarith))
    ((ball_subset_ball (by linarith : ε / 2 ≤ ε)).trans hεΩ)
  obtain ⟨χ, -, hχ1, -⟩ := TestFunction.exists_cutoff_tsupport_subset (n := ⊤)
    (isCompact_closedBall x (ε / 2)) isOpen_ball (closedBall_subset_ball (by linarith)) hεΩ
  set ψ' : 𝓓(Ω, ℂ) := postcompCLM (𝕜 := ℝ) Complex.ofRealCLM ψ
  have hψ' : tsupport ψ' ⊆ ball x (ε / 2) := by
    rw [postcompCLM_apply]
    exact (tsupport_comp_subset (map_zero _) _).trans hψs
  have hχ (K : Set (CoordinateSpace n)) (hK : K ⊆ closedBall x (ε / 2)) :
      ∀ y ∈ K, (postcompCLM (𝕜 := ℝ) Complex.ofRealCLM χ) y = 1 := fun y hy ↦ by
    simp [(hχ1.self_of_nhdsSet y (hK hy))]
  obtain ⟨b, hb, R, hR, hbx⟩ := exists_isEllipticAbove_ofDifferentialSymbol hB hk
    (by positivity : 0 < ε / 4) (by linarith) fun y hy ↦ (hεU hy).2
  refine ⟨ball x (ε / 4), ball_mem_nhds x (by positivity),
    (ball_subset_ball (by linarith)).trans hεΩ, _, ψ', b, hb, R, hR,
    hψ'.trans ((ball_subset_ball (by linarith)).trans (hεU.trans inter_subset_left)),
    hχ _ (hψ'.trans ball_subset_closedBall), fun φ hφs ↦
      ⟨hχ _ (hφs.trans ((ball_subset_ball (by linarith)).trans ball_subset_closedBall)), ?_⟩⟩
  -- Near the support of `φ`, `ψ = 1` and the frozen coefficients are the `B i`.
  filter_upwards [nhdsSet_mono (hφs.trans ball_subset_closedBall) hψ1,
    (isOpen_ball.mem_nhdsSet.2 hφs)] with y hy hyb
  exact ⟨by simp [ψ', hy], hbx y (ball_subset_closedBall hyb)⟩

/-- **Interior elliptic regularity for differential operators on `H^{s,p}`.** Let `1 < p < ∞`, let
`P = ∑ i ∈ t, c i g i ∂^(m i)` have smooth real coefficients `g i`, complex constants `c i` and
orders `k i ≤ M`, and let `P` be elliptic at `x`: its principal symbol of order `M` with the
coefficients frozen at `x` vanishes at no `ξ ≠ 0`. If `P T` is `H^{s,p}` near `x`, then `T` is
`H^{s + M,p}` near `x`. -/
theorem IsLocallyMemSobolevAt.of_sum_smul_smulLeftCLM_iteratedLineDerivOp {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (hg : ∀ i, ContDiff ℝ ∞ (g i)) {M : ℕ}
    (hk : ∀ i ∈ t, k i ≤ M) {T : 𝓓'(Ω, ℂ)} {x : CoordinateSpace n} {s : ℝ}
    (hσ : ∀ ξ, ξ ≠ 0 → constCoeffPrincipalSymbol t (fun i ↦ c i * g i x) m M ξ ≠ 0)
    (hPT : (∑ i ∈ t, c i • Distribution.smulLeftCLM (hg i) (∂^{m i} T)).IsLocallyMemSobolevAt s
      p x) :
    T.IsLocallyMemSobolevAt (s + M) p x := by
  obtain ⟨U, hU, hUΩ, hPU⟩ := isLocallyMemSobolevAt_iff.1 hPT
  obtain ⟨V, hV, hVΩ, χ, ψ, b, hb, R, hR, hψU, hχψ, hφ⟩ :=
    exists_cutoffs_isEllipticAbove
      (fun i ↦ (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hg i))).smul contDiff_const)
      hk (eventually_isInvertible_differentialSymbol_smul_id hg hσ) hU hUΩ
  exact isLocallyMemSobolevAt_iff.2 ⟨V, hV, hVΩ, fun φ hφs ↦
    memSobolev_cutoffTempered_of_isEllipticAbove hp hp_top hg hk T hχψ (hφ φ hφs).1 hb hR
      (hφ φ hφs).2 (hPU ψ hψU)⟩

/-- **Interior elliptic regularity for differential operators.** Let
`P = ∑ i ∈ t, c i g i ∂^(m i)` have smooth real coefficients `g i`, complex constants `c i` and
orders `k i ≤ M`, and let `P` be elliptic at `x`: its principal symbol of order `M` with the
coefficients frozen at `x` vanishes at no `ξ ≠ 0`. If `P T` is `H^s` near `x`, then `T` is
`H^(s + M)` near `x`. -/
theorem IsLocallySobolevAt.of_sum_smul_smulLeftCLM_iteratedLineDerivOp
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) {M : ℕ} (hk : ∀ i ∈ t, k i ≤ M) {T : 𝓓'(Ω, ℂ)}
    {x : CoordinateSpace n} {s : ℝ}
    (hσ : ∀ ξ, ξ ≠ 0 → constCoeffPrincipalSymbol t (fun i ↦ c i * g i x) m M ξ ≠ 0)
    (hPT : (∑ i ∈ t, c i • Distribution.smulLeftCLM (hg i) (∂^{m i} T)).IsLocallySobolevAt s
      x) :
    T.IsLocallySobolevAt (s + M) x :=
  isLocallyMemSobolevAt_two_iff.1 <|
    IsLocallyMemSobolevAt.of_sum_smul_smulLeftCLM_iteratedLineDerivOp
      ENNReal.one_lt_two ENNReal.ofNat_ne_top hg hk hσ (isLocallyMemSobolevAt_two_iff.2 hPT)

/-- **Elliptic operators shift local Sobolev regularity by exactly their order.** If
`P = ∑ i ∈ t, c i g i ∂^(m i)`, with smooth real coefficients `g i` and orders `k i ≤ M`, is
elliptic at `x`, then `P T` is `H^s` near `x` exactly when `T` is `H^(s + M)` near `x`. -/
theorem isLocallySobolevAt_sum_smul_smulLeftCLM_iteratedLineDerivOp_iff
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) {M : ℕ} (hk : ∀ i ∈ t, k i ≤ M) {T : 𝓓'(Ω, ℂ)}
    {x : CoordinateSpace n} {s : ℝ}
    (hσ : ∀ ξ, ξ ≠ 0 → constCoeffPrincipalSymbol t (fun i ↦ c i * g i x) m M ξ ≠ 0) :
    (∑ i ∈ t, c i • Distribution.smulLeftCLM (hg i) (∂^{m i} T)).IsLocallySobolevAt s x ↔
      T.IsLocallySobolevAt (s + M) x :=
  ⟨.of_sum_smul_smulLeftCLM_iteratedLineDerivOp hg hk hσ, fun h ↦ by
    simpa using h.sum_smul_smulLeftCLM_iteratedLineDerivOp t c hg m hk⟩

/-- **Elliptic differential operators shift the `H^s` singular support by their order.** If
`P = ∑ i ∈ t, c i g i ∂^(m i)`, with smooth real coefficients `g i` and orders `k i ≤ M`, is
elliptic at every point of `Ω`, then `T` is `H^(s + M)` exactly where `P T` is `H^s`. -/
theorem sobolevSingularSupport_sum_smul_smulLeftCLM_iteratedLineDerivOp_of_forall_ne_zero
    (s : ℝ) (t : Finset ι) (c : ι → ℂ) (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (m : ∀ i, Fin (k i) → CoordinateSpace n) {M : ℕ} (hk : ∀ i ∈ t, k i ≤ M)
    (hσ : ∀ x ∈ Ω, ∀ ξ, ξ ≠ 0 → constCoeffPrincipalSymbol t (fun i ↦ c i * g i x) m M ξ ≠ 0)
    (T : 𝓓'(Ω, ℂ)) :
    (∑ i ∈ t, c i • smulLeftCLM (hg i) (∂^{m i} T)).sobolevSingularSupport s =
      T.sobolevSingularSupport (s + M) := by
  ext x
  simp only [mem_sobolevSingularSupport_iff, and_congr_right_iff]
  exact fun hx ↦ not_congr (isLocallySobolevAt_sum_smul_smulLeftCLM_iteratedLineDerivOp_iff hg hk
    (hσ x hx))

/-- **Elliptic regularity for the Laplacian.** `T` is `H^(s + 2)` exactly where `Δ T` is `H^s`. -/
@[simp]
theorem sobolevSingularSupport_laplacianCLM (s : ℝ) (T : 𝓓'(Ω, ℂ)) :
    (laplacianCLM ℝ (CoordinateSpace n) 𝓓'(Ω, ℂ) T).sobolevSingularSupport s =
      T.sobolevSingularSupport (s + 2) := by
  set b := stdOrthonormalBasis ℝ (CoordinateSpace n)
  have h := sobolevSingularSupport_sum_smul_smulLeftCLM_iteratedLineDerivOp_of_forall_ne_zero s
    Finset.univ (fun _ ↦ 1) (g := fun _ _ ↦ 1) (fun _ ↦ contDiff_const) (k := fun _ ↦ 2)
    (fun i ↦ ![b i, b i]) (M := 2) (fun _ _ ↦ le_rfl) (fun _ _ ξ hξ ↦ ?_) T
  · simpa [laplacianCLM_eq_sum_iteratedLineDerivOp b] using h
  simp only [ofReal_one, one_mul]
  rw [constCoeffPrincipalSymbol_laplacian]
  exact_mod_cast (pow_pos (norm_pos_iff.2 hξ) 2).ne'

/-! ### Microlocal Sobolev regularity -/

/-- **Microlocal Sobolev elliptic regularity for differential operators.** Let
`P = ∑ i ∈ t, c i g i ∂^(m i)` have smooth real coefficients `g i`, complex constants `c i` and
orders `k i ≤ M`, and let `ξ` be noncharacteristic for `P` at `x`: the principal symbol with the
coefficients frozen at `x`, `principalSymbol t (fun i y ↦ c i * g i y) m M x`, does not vanish at
`ξ`. If `P T` is microlocally `H^s` at `(x, ξ)`, then `T` is microlocally `H^(s + M)` there. -/
theorem IsMicrolocallySobolevAt.of_sum_smul_smulLeftCLM_iteratedLineDerivOp
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) {M : ℕ} (hk : ∀ i ∈ t, k i ≤ M) {T : 𝓓'(Ω, ℂ)}
    {x ξ : CoordinateSpace n} {s : ℝ}
    (hPT : (∑ i ∈ t, c i • Distribution.smulLeftCLM (hg i) (∂^{m i} T)).IsMicrolocallySobolevAt s
      x ξ)
    (hξ : principalSymbol t (fun i y ↦ c i * g i y) m M x ξ ≠ 0) :
    T.IsMicrolocallySobolevAt (s + M) x ξ := by
  rcases eq_or_ne ξ 0 with rfl | hξ0
  · -- At `ξ = 0` this is local regularity: the principal symbol at `0` is `0 ^ M` times its value
    -- at any `η`, so it vanishes nowhere.
    refine (IsLocallySobolevAt.of_sum_smul_smulLeftCLM_iteratedLineDerivOp hg hk (fun η _ ↦ ?_)
      (isMicrolocallySobolevAt_zero_covector_iff.1 hPT)).isMicrolocallySobolevAt 0
    have h0 := principalSymbol_smul t (fun i y ↦ c i * g i y) m M x 0 η
    rw [zero_smul] at h0
    have hη := right_ne_zero_of_mul (h0 ▸ hξ)
    rwa [principalSymbol_def] at hη
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen x hPT.mem
  -- Nested cutoffs: `ψ = 1` near `closedBall x (ε / 4)` with support in `B(x, ε / 2)`, and
  -- `χ = 1` near `closedBall x (ε / 2)`.
  obtain ⟨ψ, hψ1, hψs⟩ := TestFunction.exists_complex_cutoff_tsupport_subset (n := ⊤)
    (isCompact_closedBall x (ε / 4)) isOpen_ball (closedBall_subset_ball (by linarith))
    ((ball_subset_ball (by linarith : ε / 2 ≤ ε)).trans hεΩ)
  obtain ⟨χ, hχ1, -⟩ := TestFunction.exists_complex_cutoff_tsupport_subset (n := ⊤)
    (isCompact_closedBall x (ε / 2)) isOpen_ball (closedBall_subset_ball (by linarith)) hεΩ
  have hψx (y : CoordinateSpace n) (hy : y ∈ ball x (ε / 4)) : ψ y = 1 :=
    hψ1.self_of_nhdsSet y (ball_subset_closedBall hy)
  have hχx (y : CoordinateSpace n) (hy : y ∈ ball x (ε / 4)) : χ y = 1 :=
    hχ1.self_of_nhdsSet y (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hy))
  have hx4 : x ∈ ball x (ε / 4) := mem_ball_self (by positivity)
  -- `χ T` is some `u ∈ H^r`, and the operator with coefficients cut off by `ψ` sends it to `ψ P T`.
  obtain ⟨r, hr⟩ := T.exists_memSobolev_cutoffTempered χ
  obtain ⟨hβ, hβc, hc⟩ :=
    exists_hasCompactSpatialSupport_cutoff (c := c) (m := m) hg hk (fun _ ↦ .id ℂ ℂ) ψ
  have hu := ClassicalSymbol.toDistr_quantizeSobolev_ofDifferentialSymbol M t m hk
    (fun i hi ↦ (hβc i hi).hasTemperateGrowth (hβ i hi)) hc r hr.toBesselPotentialSpace
  rw [hr.toBesselPotentialSpace_toDistr, sum_smulLeftCLM_iteratedLineDerivOp_cutoffTempered hg T
    fun y hy ↦ hχ1.self_of_nhdsSet y (ball_subset_closedBall (hψs hy))] at hu
  -- Since `ψ x = 1`, the cut-off symbol has the principal symbol of `P` at `(x, ξ)`.
  have hprin : ((ClassicalSymbol.ofDifferentialSymbol M t m
      (fun i y ↦ (c i * TestFunction.smulLeftCLM (hg i) ψ y) • ContinuousLinearMap.id ℂ ℂ)
      (fun i hi ↦ (hβ i hi).smul contDiff_const) hk).principal.coefficient
        (x, ξ)).IsInvertible := by
    rw [ClassicalSymbol.coefficient_principal_ofDifferentialSymbol _ _ _ _ _ _ hξ0,
      differentialSymbol_filter_smul_id]
    exact ContinuousLinearMap.isInvertible_smul_id_iff.2 (mul_ne_zero (pow_ne_zero _ I_ne_zero)
      (by simpa [principalSymbol_def, hψx x hx4] using hξ))
  obtain ⟨U, hU, Γ, hΓ, hξΓ, hcone, R, hell⟩ :=
    ClassicalSymbol.exists_isEllipticOn_of_isInvertible_coefficient_principal hξ0 hprin
  -- `ψ P T` agrees with `P T` near `x`, and `χ T` with `T`.
  have hD := hc.isMicrolocallySobolevAt_toDistribution_of_quantizeSobolev hU hΓ hcone hξΓ hell
    (by rw [hu]; exact (isMicrolocallySobolevAt_iff_of_isVanishingOn_sub isOpen_ball hx4
      (isVanishingOn_sub_toDistribution_cutoffTempered _ hψx)).1 hPT)
  rw [hr.toBesselPotentialSpace_toDistr] at hD
  exact (isMicrolocallySobolevAt_iff_of_isVanishingOn_sub isOpen_ball hx4
    (isVanishingOn_sub_toDistribution_cutoffTempered T hχx)).2 hD

/-- At a noncharacteristic covector `(x, ξ)` of `P = ∑ i ∈ t, c i g i ∂^(m i)`, with smooth real
coefficients `g i` and orders `k i ≤ M`, `P T` is microlocally `H^s` exactly when `T` is
microlocally `H^(s + M)`. -/
theorem isMicrolocallySobolevAt_sum_smul_smulLeftCLM_iteratedLineDerivOp_iff
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) {M : ℕ} (hk : ∀ i ∈ t, k i ≤ M) {T : 𝓓'(Ω, ℂ)}
    {x ξ : CoordinateSpace n} {s : ℝ}
    (hξ : principalSymbol t (fun i y ↦ c i * g i y) m M x ξ ≠ 0) :
    (∑ i ∈ t, c i • smulLeftCLM (hg i) (∂^{m i} T)).IsMicrolocallySobolevAt s x ξ ↔
      T.IsMicrolocallySobolevAt (s + M) x ξ :=
  ⟨fun h ↦ h.of_sum_smul_smulLeftCLM_iteratedLineDerivOp hg hk hξ, fun h ↦ by
    simpa using h.sum_smul_smulLeftCLM_iteratedLineDerivOp t c hg m hk⟩

/-- **Microlocal Sobolev elliptic regularity for differential operators**:
`WF_(s + M)(T) ⊆ WF_s(P T) ∪ Char(P)` for `P = ∑ i ∈ t, c i g i ∂^(m i)` with smooth real
coefficients `g i` and orders `k i ≤ M`, where
`Char(P) = characteristicSet t (fun i y ↦ c i * g i y) m M` is the set of `(x, ξ)` with `ξ ≠ 0` at
which the principal symbol with the coefficients frozen at `x` vanishes. -/
theorem
    sobolevWaveFrontSet_subset_sobolevWaveFrontSet_sum_smul_smulLeftCLM_iteratedLineDerivOp_union
    (s : ℝ) (t : Finset ι) (c : ι → ℂ) (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (m : ∀ i, Fin (k i) → CoordinateSpace n) {M : ℕ} (hk : ∀ i ∈ t, k i ≤ M) (T : 𝓓'(Ω, ℂ)) :
    T.sobolevWaveFrontSet (s + M) ⊆
      (∑ i ∈ t, c i • smulLeftCLM (hg i) (∂^{m i} T)).sobolevWaveFrontSet s ∪
        characteristicSet t (fun i y ↦ c i * g i y) m M := by
  rintro ⟨x, ξ⟩ hp
  obtain ⟨hx, hξ, hT⟩ := mem_sobolevWaveFrontSet_iff.1 hp
  by_contra h
  rw [mem_union, not_or, mem_sobolevWaveFrontSet_iff, mem_characteristicSet_iff] at h
  exact hT (IsMicrolocallySobolevAt.of_sum_smul_smulLeftCLM_iteratedLineDerivOp hg hk
    (by simpa [hx, hξ] using h.1) fun h0 ↦ h.2 ⟨hξ, h0⟩)

/-- **Elliptic differential operators shift the `H^s` wave front set by their order.** If the
principal symbol of `P = ∑ i ∈ t, c i g i ∂^(m i)` of order `M`, with smooth real coefficients
`g i` frozen at any point of `Ω`, vanishes at no `ξ ≠ 0`, then `WF_s(P T) = WF_(s + M)(T)`. -/
theorem sobolevWaveFrontSet_sum_smul_smulLeftCLM_iteratedLineDerivOp_of_forall_ne_zero (s : ℝ)
    (t : Finset ι) (c : ι → ℂ) (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (m : ∀ i, Fin (k i) → CoordinateSpace n) {M : ℕ} (hk : ∀ i ∈ t, k i ≤ M)
    (hσ : ∀ x ∈ Ω, ∀ ξ, ξ ≠ 0 → principalSymbol t (fun i y ↦ c i * g i y) m M x ξ ≠ 0)
    (T : 𝓓'(Ω, ℂ)) :
    (∑ i ∈ t, c i • smulLeftCLM (hg i) (∂^{m i} T)).sobolevWaveFrontSet s =
      T.sobolevWaveFrontSet (s + M) := by
  ext ⟨x, ξ⟩
  simp only [mem_sobolevWaveFrontSet_iff, and_congr_right_iff]
  exact fun hx hξ ↦ not_congr
    (isMicrolocallySobolevAt_sum_smul_smulLeftCLM_iteratedLineDerivOp_iff hg hk (hσ x hx ξ hξ))

/-! ### Besov and Hölder regularity -/

/-- The analytic core of elliptic regularity on Besov spaces: given cutoffs `χ = 1` on the supports
of `ψ` and `φ`, and a symbol elliptic above some radius whose coefficients are those of `P` where
`ψ = 1` near the support of `φ`, `ψ P T ∈ B^s_{p,q}` implies `φ T ∈ B^{s + M}_{p,q}`, for
`1 < p ≤ ∞`. -/
private theorem memBesov_cutoffTempered_of_isEllipticAbove
    {ρ : ContDiffBump (0 : CoordinateSpace n)} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp : 1 < p) (hg : ∀ i, ContDiff ℝ ∞ (g i)) {M : ℕ} (hk : ∀ i ∈ t, k i ≤ M) (T : 𝓓'(Ω, ℂ))
    {χ ψ φ : 𝓓(Ω, ℂ)}
    (hχψ : ∀ y ∈ tsupport ψ, χ y = 1) (hχφ : ∀ y ∈ tsupport φ, χ y = 1)
    {b : ι → CoordinateSpace n → ℂ →L[ℂ] ℂ} (hb : ∀ i ∈ t, ContDiff ℝ ∞ (b i)) {R : ℝ}
    (hR : (ClassicalSymbol.ofDifferentialSymbol M t m b hb hk).toSymbol.IsEllipticAbove R)
    (hbψ : ∀ᶠ y in 𝓝ˢ (tsupport φ),
      ψ y = 1 ∧ ∀ i, b i y = (c i * g i y) • ContinuousLinearMap.id ℂ ℂ) {s : ℝ}
    (hPψ : ((∑ i ∈ t, c i • smulLeftCLM (hg i) (∂^{m i} T)).cutoffTempered ψ).MemBesov ρ s p q) :
    (T.cutoffTempered φ).MemBesov ρ (s + M) p q := by
  -- `u = χ T` has finite order on the Besov scale and on the Sobolev scale `H^r`.
  obtain ⟨r, hr⟩ := exists_memBesov_cutoffTempered ρ hp
    (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ q)).ne' T χ
  obtain ⟨r₂, hr₂⟩ := T.exists_memSobolev_cutoffTempered χ
  -- The operator with coefficients cut off by `ψ`, acting on `u`, is `ψ P T`.
  obtain ⟨hβ, hβc, hc, hcoef⟩ := exists_cutoff_coefficient_eq hg hk _ ψ hb hbψ
  have hu := ClassicalSymbol.toDistr_quantizeSobolev_ofDifferentialSymbol M t m hk
    (fun i hi ↦ (hβc i hi).hasTemperateGrowth (hβ i hi)) hc r₂ hr₂.toBesselPotentialSpace
  rw [Symbol.toDistr_quantizeSobolev, hr₂.toBesselPotentialSpace_toDistr,
    sum_smulLeftCLM_iteratedLineDerivOp_cutoffTempered hg T hχψ] at hu
  set φS : 𝓢(CoordinateSpace n, ℂ) := φ.hasCompactSupport.toSchwartzMap φ.contDiff
  have hφS : (φS : CoordinateSpace n → ℂ) = φ :=
    funext (φ.hasCompactSupport.toSchwartzMap_toFun φ.contDiff)
  obtain ⟨_, hab, -⟩ := hR.exists_isAsymptoticSum_sharpTerm
  have hreg := Symbol.memBesov_smulLeftCLM_of_memBesov_quantizeTempered hab
    (hφS ▸ φ.hasCompactSupport) hc (by rwa [hφS]) hr (by rw [hu]; exact hPψ)
  rwa [hφS, smulLeftCLM_cutoffTempered T hχφ] at hreg

/-- **Interior elliptic regularity for differential operators on Besov spaces.** Let
`1 < p ≤ ∞` and `1 ≤ q ≤ ∞`, let `P = ∑ i ∈ t, c i g i ∂^(m i)` have smooth real coefficients `g i`,
complex constants `c i` and orders `k i ≤ M`, and let `P` be elliptic at `x`: its principal symbol
of order `M` with the coefficients frozen at `x` vanishes at no `ξ ≠ 0`. If `P T` is `B^s_{p,q}`
near `x`, then `T` is `B^{s + M}_{p,q}` near `x`. For `p = q = ∞` this is regularity on the
Hölder–Zygmund scale `𝒞^s`. -/
theorem IsLocallyMemBesovAt.of_sum_smul_smulLeftCLM_iteratedLineDerivOp
    {ρ : ContDiffBump (0 : CoordinateSpace n)} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp : 1 < p) (hg : ∀ i, ContDiff ℝ ∞ (g i)) {M : ℕ} (hk : ∀ i ∈ t, k i ≤ M) {T : 𝓓'(Ω, ℂ)}
    {x : CoordinateSpace n} {s : ℝ}
    (hσ : ∀ ξ, ξ ≠ 0 → constCoeffPrincipalSymbol t (fun i ↦ c i * g i x) m M ξ ≠ 0)
    (hPT : (∑ i ∈ t, c i • Distribution.smulLeftCLM (hg i) (∂^{m i} T)).IsLocallyMemBesovAt ρ s
      p q x) :
    T.IsLocallyMemBesovAt ρ (s + M) p q x := by
  obtain ⟨U, hU, hUΩ, hPU⟩ := isLocallyMemBesovAt_iff.1 hPT
  obtain ⟨V, hV, hVΩ, χ, ψ, b, hb, R, hR, hψU, hχψ, hφ⟩ :=
    exists_cutoffs_isEllipticAbove
      (fun i ↦ (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hg i))).smul contDiff_const)
      hk (eventually_isInvertible_differentialSymbol_smul_id hg hσ) hU hUΩ
  exact isLocallyMemBesovAt_iff.2 ⟨V, hV, hVΩ, fun φ hφs ↦
    memBesov_cutoffTempered_of_isEllipticAbove hp hg hk T hχψ (hφ φ hφs).1 hb hR (hφ φ hφs).2
      (hPU ψ hψU)⟩

/-- **Local Schauder regularity for differential operators.** Let `0 < α < 1`, let
`P = ∑ i ∈ t, c i g i ∂^(m i)` have smooth real coefficients `g i`, complex constants `c i` and
orders `k i ≤ M`, and let `P` be elliptic at `x`: its principal symbol of order `M` with the
coefficients frozen at `x` vanishes at no `ξ ≠ 0`. If `P T` is a `C^{j,α}` function near `x`, then
`T` is a `C^{j + M,α}` function near `x`. -/
theorem IsLocallyCkHolderAt.of_sum_smul_smulLeftCLM_iteratedLineDerivOp
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) {M : ℕ} (hk : ∀ i ∈ t, k i ≤ M) {T : 𝓓'(Ω, ℂ)}
    {x : CoordinateSpace n} {j : ℕ} {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    (hσ : ∀ ξ, ξ ≠ 0 → constCoeffPrincipalSymbol t (fun i ↦ c i * g i x) m M ξ ≠ 0)
    (hPT : (∑ i ∈ t, c i • Distribution.smulLeftCLM (hg i) (∂^{m i} T)).IsLocallyCkHolderAt j α
      x) :
    T.IsLocallyCkHolderAt (j + M) α x := by
  have hreg := (hPT.isLocallyMemBesovAt default).of_sum_smul_smulLeftCLM_iteratedLineDerivOp
    ENNReal.one_lt_top hg hk hσ
  rw [add_right_comm, ← Nat.cast_add] at hreg
  exact hreg.isLocallyCkHolderAt hα0 hα1

/-! ### Differential operators in Grothendieck's sense -/

section DifferentialOperators

open scoped Manifold

variable {D : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ →ₗ[ℝ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯} {r : ℕ} {S R : 𝓓'(Ω, ℂ)}

/-- The transpose `R : φ ↦ S (D φ)` of a distribution `S` by a differential operator `D` of order
at most `r` that is elliptic at `x` is `∑ i ∈ t, g i ∂^(v i) S` for an operator with smooth real
coefficients `g i` and orders at most `r`, which is elliptic at `x`. -/
private theorem exists_eq_sum_smul_smulLeftCLM_iteratedLineDerivOp_and_forall_ne_zero
    (hD : D ∈ TauCeti.differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ r)
    (hR : ∀ (φ ψ : 𝓓(Ω, ℝ)) (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯),
      ⇑f = φ → ⇑ψ = D f → R φ = S ψ)
    {x : CoordinateSpace n} (hσ : ∀ ξ, ξ ≠ 0 → TauCeti.smoothPrincipalSymbol
      𝓘(ℝ, CoordinateSpace n) (x := x) BoundarylessManifold.isInteriorPoint ⟨D, hD⟩
      (innerSL ℝ ξ : CoordinateSpace n →L[ℝ] ℝ) ≠ 0) :
    ∃ (ι : Type) (t : Finset ι) (k : ι → ℕ) (v : ∀ i, Fin (k i) → CoordinateSpace n)
      (g : ι → CoordinateSpace n → ℝ) (hg : ∀ i, ContDiff ℝ ∞ (g i)), (∀ i ∈ t, k i ≤ r) ∧
      (∀ ξ, ξ ≠ 0 → constCoeffPrincipalSymbol t (fun i ↦ 1 * g i x) v r ξ ≠ 0) ∧
      R = ∑ i ∈ t, (1 : ℂ) • Distribution.smulLeftCLM (hg i) (∂^{v i} S) := by
  obtain ⟨ι, t, k, v, g, hg, hk, hσD, hRS⟩ :=
    exists_eq_sum_smul_smulLeftCLM_iteratedLineDerivOp_of_mem_differentialOperators hD
  refine ⟨ι, t, k, v, g, hg, hk, fun ξ hξ ↦ ?_, hRS Ω S R hR⟩
  have h := hσD x ξ
  rw [principalSymbol_def] at h
  rw [h]
  exact Complex.ofReal_ne_zero.2 (mul_ne_zero (pow_ne_zero _ (by norm_num)) (hσ ξ hξ))

/-- **Interior elliptic regularity on `H^{s,p}` for differential operators.** Let `1 < p < ∞` and
let `D` be a differential operator of order at most `r` on `C^∞(ℝⁿ)`, in Grothendieck's sense,
elliptic at `x`: its principal symbol `σ(D)(x, ⟪ξ, ·⟫)` vanishes at no `ξ ≠ 0`. If the transpose
`R : φ ↦ S (D φ)` of a distribution `S` is `H^{s,p}` near `x`, then `S` is `H^{s + r,p}` near
`x`. -/
theorem IsLocallyMemSobolevAt.of_mem_differentialOperators {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (hD : D ∈ TauCeti.differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ r)
    (hR : ∀ (φ ψ : 𝓓(Ω, ℝ)) (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯),
      ⇑f = φ → ⇑ψ = D f → R φ = S ψ)
    {x : CoordinateSpace n} {s : ℝ} (hσ : ∀ ξ, ξ ≠ 0 → TauCeti.smoothPrincipalSymbol
      𝓘(ℝ, CoordinateSpace n) (x := x) BoundarylessManifold.isInteriorPoint ⟨D, hD⟩
      (innerSL ℝ ξ : CoordinateSpace n →L[ℝ] ℝ) ≠ 0)
    (h : R.IsLocallyMemSobolevAt s p x) : S.IsLocallyMemSobolevAt (s + r) p x := by
  obtain ⟨_, _, _, _, _, hg, hk, hσ', rfl⟩ :=
    exists_eq_sum_smul_smulLeftCLM_iteratedLineDerivOp_and_forall_ne_zero hD hR hσ
  exact .of_sum_smul_smulLeftCLM_iteratedLineDerivOp hp hp_top hg hk hσ' h

/-- **Interior elliptic regularity on `H^s` for differential operators.** Let `D` be a differential
operator of order at most `r` on `C^∞(ℝⁿ)`, in Grothendieck's sense, elliptic at `x`. If the
transpose `R : φ ↦ S (D φ)` of a distribution `S` is `H^s` near `x`, then `S` is `H^(s + r)` near
`x`. -/
theorem IsLocallySobolevAt.of_mem_differentialOperators
    (hD : D ∈ TauCeti.differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ r)
    (hR : ∀ (φ ψ : 𝓓(Ω, ℝ)) (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯),
      ⇑f = φ → ⇑ψ = D f → R φ = S ψ)
    {x : CoordinateSpace n} {s : ℝ} (hσ : ∀ ξ, ξ ≠ 0 → TauCeti.smoothPrincipalSymbol
      𝓘(ℝ, CoordinateSpace n) (x := x) BoundarylessManifold.isInteriorPoint ⟨D, hD⟩
      (innerSL ℝ ξ : CoordinateSpace n →L[ℝ] ℝ) ≠ 0)
    (h : R.IsLocallySobolevAt s x) : S.IsLocallySobolevAt (s + r) x := by
  obtain ⟨_, _, _, _, _, hg, hk, hσ', rfl⟩ :=
    exists_eq_sum_smul_smulLeftCLM_iteratedLineDerivOp_and_forall_ne_zero hD hR hσ
  exact .of_sum_smul_smulLeftCLM_iteratedLineDerivOp hg hk hσ' h

/-- **Interior elliptic regularity on Besov spaces for differential operators.** Let `1 < p ≤ ∞`
and `1 ≤ q ≤ ∞`, and let `D` be a differential operator of order at most `r` on `C^∞(ℝⁿ)`, in
Grothendieck's sense, elliptic at `x`. If the transpose `R : φ ↦ S (D φ)` of a distribution `S` is
`B^s_{p,q}` near `x`, then `S` is `B^{s + r}_{p,q}` near `x`. -/
theorem IsLocallyMemBesovAt.of_mem_differentialOperators
    {ρ : ContDiffBump (0 : CoordinateSpace n)} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp : 1 < p)
    (hD : D ∈ TauCeti.differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ r)
    (hR : ∀ (φ ψ : 𝓓(Ω, ℝ)) (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯),
      ⇑f = φ → ⇑ψ = D f → R φ = S ψ)
    {x : CoordinateSpace n} {s : ℝ} (hσ : ∀ ξ, ξ ≠ 0 → TauCeti.smoothPrincipalSymbol
      𝓘(ℝ, CoordinateSpace n) (x := x) BoundarylessManifold.isInteriorPoint ⟨D, hD⟩
      (innerSL ℝ ξ : CoordinateSpace n →L[ℝ] ℝ) ≠ 0)
    (h : R.IsLocallyMemBesovAt ρ s p q x) : S.IsLocallyMemBesovAt ρ (s + r) p q x := by
  obtain ⟨_, _, _, _, _, hg, hk, hσ', rfl⟩ :=
    exists_eq_sum_smul_smulLeftCLM_iteratedLineDerivOp_and_forall_ne_zero hD hR hσ
  exact .of_sum_smul_smulLeftCLM_iteratedLineDerivOp hp hg hk hσ' h

/-- **Local Schauder regularity for differential operators.** Let `0 < α < 1`, and let `D` be a
differential operator of order at most `r` on `C^∞(ℝⁿ)`, in Grothendieck's sense, elliptic at `x`.
If the transpose `R : φ ↦ S (D φ)` of a distribution `S` is a `C^{j,α}` function near `x`, then `S`
is a `C^{j + r,α}` function near `x`. -/
theorem IsLocallyCkHolderAt.of_mem_differentialOperators
    (hD : D ∈ TauCeti.differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ r)
    (hR : ∀ (φ ψ : 𝓓(Ω, ℝ)) (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯),
      ⇑f = φ → ⇑ψ = D f → R φ = S ψ)
    {x : CoordinateSpace n} {j : ℕ} {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    (hσ : ∀ ξ, ξ ≠ 0 → TauCeti.smoothPrincipalSymbol
      𝓘(ℝ, CoordinateSpace n) (x := x) BoundarylessManifold.isInteriorPoint ⟨D, hD⟩
      (innerSL ℝ ξ : CoordinateSpace n →L[ℝ] ℝ) ≠ 0)
    (h : R.IsLocallyCkHolderAt j α x) : S.IsLocallyCkHolderAt (j + r) α x := by
  obtain ⟨_, _, _, _, _, hg, hk, hσ', rfl⟩ :=
    exists_eq_sum_smul_smulLeftCLM_iteratedLineDerivOp_and_forall_ne_zero hD hR hσ
  exact .of_sum_smul_smulLeftCLM_iteratedLineDerivOp hg hk hα0 hα1 hσ' h

/-- **Microlocal Sobolev elliptic regularity for differential operators.** Let `D` be a
differential operator of order at most `r` on `C^∞(ℝⁿ)`, in Grothendieck's sense, and let `ξ` be
noncharacteristic for `D` at `x`: its principal symbol `σ(D)(x, ⟪ξ, ·⟫)` does not vanish. If the
transpose `R : φ ↦ S (D φ)` of a distribution `S` is microlocally `H^s` at `(x, ξ)`, then `S` is
microlocally `H^(s + r)` there. -/
theorem IsMicrolocallySobolevAt.of_mem_differentialOperators
    (hD : D ∈ TauCeti.differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ r)
    (hR : ∀ (φ ψ : 𝓓(Ω, ℝ)) (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯),
      ⇑f = φ → ⇑ψ = D f → R φ = S ψ)
    {x ξ : CoordinateSpace n} {s : ℝ} (hξ : TauCeti.smoothPrincipalSymbol
      𝓘(ℝ, CoordinateSpace n) (x := x) BoundarylessManifold.isInteriorPoint ⟨D, hD⟩
      (innerSL ℝ ξ : CoordinateSpace n →L[ℝ] ℝ) ≠ 0)
    (h : R.IsMicrolocallySobolevAt s x ξ) : S.IsMicrolocallySobolevAt (s + r) x ξ := by
  obtain ⟨_, _, _, _, _, hg, hk, hσD, hRS⟩ :=
    exists_eq_sum_smul_smulLeftCLM_iteratedLineDerivOp_of_mem_differentialOperators hD
  rw [hRS Ω S R hR] at h
  refine h.of_sum_smul_smulLeftCLM_iteratedLineDerivOp hg hk ?_
  rw [hσD]
  exact Complex.ofReal_ne_zero.2 (mul_ne_zero (pow_ne_zero _ (by norm_num)) hξ)

/-- **Microlocal Sobolev elliptic regularity for differential operators**: if `R` is the transpose
`φ ↦ S (D φ)` of a distribution `S` on `Ω` by a differential operator `D` of order at most `r`,
then `WF_(s + r)(S) ⊆ WF_s(R) ∪ Char(D)`, where `Char(D)` is the set of `(x, ξ)` at which the
principal symbol `σ(D)(x, ⟪ξ, ·⟫)` vanishes. -/
theorem sobolevWaveFrontSet_subset_sobolevWaveFrontSet_union_of_mem_differentialOperators
    (hD : D ∈ TauCeti.differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ r)
    (hR : ∀ (φ ψ : 𝓓(Ω, ℝ)) (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯),
      ⇑f = φ → ⇑ψ = D f → R φ = S ψ) (s : ℝ) :
    S.sobolevWaveFrontSet (s + r) ⊆ R.sobolevWaveFrontSet s ∪
      {p | TauCeti.smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) (x := p.1)
        BoundarylessManifold.isInteriorPoint ⟨D, hD⟩
        (innerSL ℝ p.2 : CoordinateSpace n →L[ℝ] ℝ) = 0} := by
  rintro ⟨x, ξ⟩ hp
  obtain ⟨hx, hξ, hS⟩ := mem_sobolevWaveFrontSet_iff.1 hp
  refine or_iff_not_imp_right.2 fun hσ ↦ mem_sobolevWaveFrontSet_iff.2 ⟨hx, hξ, fun h ↦ hS ?_⟩
  exact IsMicrolocallySobolevAt.of_mem_differentialOperators hD hR hσ h

/-- **Operators of vanishing principal symbol gain one order.** If the differential operator `G`
of order at most `M` has vanishing principal symbol of order `M` at every point, then the transpose
`φ ↦ T (G φ)` of a distribution `T` is microlocally `H^(t + 1 - M)` wherever `T` is microlocally
`H^t`. For `M ≥ 1` the operator has order at most `M - 1`; for `M = 0` it is zero. -/
private theorem exists_forall_apply_eq_and_isMicrolocallySobolevAt_add_one_sub
    {G : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ →ₗ[ℝ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯} {M : ℕ}
    (hG : G ∈ TauCeti.differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ M)
    (h0 : ∀ (y : CoordinateSpace n) (η : TangentSpace 𝓘(ℝ, CoordinateSpace n) y →L[ℝ] ℝ),
      TauCeti.smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) (x := y)
        BoundarylessManifold.isInteriorPoint ⟨G, hG⟩ η = 0)
    (T : 𝓓'(Ω, ℂ)) :
    ∃ P : 𝓓'(Ω, ℂ),
      (∀ (φ ψ : 𝓓(Ω, ℝ)) (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯),
        ⇑f = φ → ⇑ψ = G f → P φ = T ψ) ∧
      ∀ t x ξ, T.IsMicrolocallySobolevAt t x ξ →
        P.IsMicrolocallySobolevAt (t + 1 - M) x ξ := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · -- An operator of order `0` is multiplication by `G 1`, which vanishes with the symbol.
    have hG1 : G 1 = 0 := ContMDiffMap.ext fun y ↦ by
      simpa [TauCeti.smoothPrincipalSymbol_eq_apply_one] using h0 y 0
    have hGf (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯) : G f = 0 := by
      simpa [hG1] using (TauCeti.mem_differentialOperators_zero_iff.1 hG) f 1
    refine ⟨0, fun φ ψ f _ hψ ↦ ?_, fun t x ξ hT ↦
      (isMicrolocallySmoothAt_zero hT.mem ξ).isMicrolocallySobolevAt _⟩
    rw [show ψ = 0 from TestFunction.ext fun y ↦ by simp [hψ, hGf]]
    simp
  · -- Otherwise `G` has order at most `M - 1`.
    obtain ⟨M', rfl⟩ := Nat.exists_eq_add_of_lt hM
    have hG' := (TauCeti.forall_smoothPrincipalSymbol_eq_zero_iff ⟨G, hG⟩).1 fun y η ↦ h0 y η
    obtain ⟨P, hP, hPreg, -⟩ :=
      exists_forall_apply_eq_and_isMicrolocallySobolevAt_of_mem_differentialOperators hG' T
    refine ⟨P, hP, fun t x ξ hT ↦ ?_⟩
    convert hPreg t x ξ hT using 1
    push_cast
    ring

/-- Transposition by a matrix product of differential operators: if `R j` is the transpose
`φ ↦ ∑ i, S i (D i j φ)`, `Q j` the transpose `φ ↦ R j (C j φ)` and `P i` the transpose
`φ ↦ S i (∑ j, D i j (C j φ))`, then `∑ j, Q j = ∑ i, P i`. -/
private theorem sum_eq_sum_of_forall_apply_eq_sum {ι : Type*} [Fintype ι]
    {D C : ι → ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ →ₗ[ℝ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯} {r r' : ℕ}
    (hD : ∀ i j, D i j ∈ TauCeti.differentialOperators ℝ
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ r)
    (hC : ∀ j k, C j k ∈ TauCeti.differentialOperators ℝ
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ r')
    {S R Q P : ι → 𝓓'(Ω, ℂ)}
    (hR : ∀ j (φ : 𝓓(Ω, ℝ)) (ψ : ι → 𝓓(Ω, ℝ))
      (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯), ⇑f = φ →
      (∀ i, ⇑(ψ i) = D i j f) → R j φ = ∑ i, S i (ψ i)) (k : ι)
    (hQ : ∀ j (φ ψ : 𝓓(Ω, ℝ)) (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯),
      ⇑f = φ → ⇑ψ = C j k f → Q j φ = R j ψ)
    (hP : ∀ i (φ ψ : 𝓓(Ω, ℝ)) (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯),
      ⇑f = φ → ⇑ψ = (∑ j, D i j ∘ₗ C j k) f → P i φ = S i ψ) :
    ∑ j, Q j = ∑ i, P i := by
  ext φ
  set f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ :=
    ⟨φ, contMDiff_iff_contDiff.2 φ.contDiff⟩
  -- The test functions `C j k φ`, `D i j (C j k φ)` and `∑ j, D i j (C j k φ)`.
  choose χ hχ using fun j ↦ exists_coe_eq_apply_of_mem_differentialOperators (hC j k)
    (φ := φ) (f := f) rfl
  choose w hw using fun i j ↦ exists_coe_eq_apply_of_mem_differentialOperators (hD i j)
    (φ := χ j) (f := C j k f) (hχ j).symm
  choose u hu using fun i ↦ exists_coe_eq_apply_of_mem_differentialOperators
    (D := ∑ j, D i j ∘ₗ C j k)
    (Submodule.sum_mem _ fun j _ ↦ TauCeti.comp_mem_differentialOperators (hD i j) (hC j k))
    (φ := φ) (f := f) rfl
  have hwu (i : ι) : ∑ j, w i j = u i := TestFunction.ext fun y ↦ by
    simp [hw, hu, LinearMap.sum_apply]
  simp only [_root_.sum_apply]
  rw [Finset.sum_congr rfl fun j _ ↦ (hQ j φ (χ j) f rfl (hχ j)).trans
      (hR j (χ j) (fun i ↦ w i j) (C j k f) (hχ j).symm fun i ↦ hw i j),
    Finset.sum_comm, Finset.sum_congr rfl fun i _ ↦ hP i φ (u i) f rfl (hu i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← map_sum, hwu]

/-- **Bootstrapping microlocal Sobolev regularity.** If, whenever finitely many distributions `S i`
are all microlocally `H^t` at `(x, ξ)`, each of them is microlocally `H^(min a (t + 1))` there, then
each of them is microlocally `H^a` there: every distribution is `H^t` near `x` for some `t`. -/
private theorem isMicrolocallySobolevAt_of_forall_isMicrolocallySobolevAt_min_add_one
    {ι : Type*} [Finite ι] {S : ι → 𝓓'(Ω, ℂ)} {x ξ : CoordinateSpace n} (hx : x ∈ Ω) {a : ℝ}
    (hstep : ∀ t : ℝ, (∀ i, (S i).IsMicrolocallySobolevAt t x ξ) →
      ∀ i, (S i).IsMicrolocallySobolevAt (min a (t + 1)) x ξ) (i : ι) :
    (S i).IsMicrolocallySobolevAt a x ξ := by
  -- A common local Sobolev order `b` of the `S i` at `x`.
  choose t₀ ht₀ using fun i ↦ (S i).exists_forall_isLocallySobolevAt isCompact_singleton
    (Set.singleton_subset_iff.2 hx)
  obtain ⟨b, hb⟩ := (Set.finite_range t₀).bddBelow
  have hind (d : ℕ) (i : ι) : (S i).IsMicrolocallySobolevAt (min a (b + d)) x ξ := by
    induction d generalizing i with
    | zero =>
      exact (((ht₀ i x rfl).isMicrolocallySobolevAt ξ).mono (hb ⟨i, rfl⟩)).mono (by simp)
    | succ d ih =>
      refine (hstep _ ih i).mono (le_min (min_le_left _ _) ?_)
      rw [← min_add_add_right]
      exact min_le_min (by linarith) (by push_cast; linarith)
  have hd : a ≤ b + ⌈a - b⌉₊ := by linarith [Nat.le_ceil (a - b)]
  exact (hind _ i).mono (le_min le_rfl hd)

/-- **Microlocal Sobolev elliptic regularity for systems of differential operators** (Hörmander I,
Theorem 8.3.1, on the `H^s` scale). Let `D i j`, for `i j` in a finite type `ι`, be differential
operators of order at most `m` on `C^∞(ℝⁿ)`, in Grothendieck's sense, and let `ξ` be
noncharacteristic for the system at `x`: the matrix of the principal symbols
`σ(D i j)(x, ⟪ξ, ·⟫)` is invertible. If `R j` is the transpose `φ ↦ ∑ i, S i (D i j φ)` of
distributions `S i` on `Ω`, and every `R j` is microlocally `H^s` at `(x, ξ)`, then every `S i` is
microlocally `H^(s + m)` there. -/
theorem IsMicrolocallySobolevAt.of_forall_mem_differentialOperators {ι : Type*} [Fintype ι]
    [DecidableEq ι] {D : ι → ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ →ₗ[ℝ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯} {m : ℕ}
    (hD : ∀ i j, D i j ∈ TauCeti.differentialOperators ℝ
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ m)
    {S R : ι → 𝓓'(Ω, ℂ)}
    (hR : ∀ j (φ : 𝓓(Ω, ℝ)) (ψ : ι → 𝓓(Ω, ℝ))
      (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯), ⇑f = φ →
      (∀ i, ⇑(ψ i) = D i j f) → R j φ = ∑ i, S i (ψ i))
    {x ξ : CoordinateSpace n} (hξ : (Matrix.of fun i j ↦ TauCeti.smoothPrincipalSymbol
      𝓘(ℝ, CoordinateSpace n) (x := x) BoundarylessManifold.isInteriorPoint ⟨D i j, hD i j⟩
      (innerSL ℝ ξ : CoordinateSpace n →L[ℝ] ℝ)).det ≠ 0)
    {s : ℝ} (h : ∀ j, (R j).IsMicrolocallySobolevAt s x ξ) (i : ι) :
    (S i).IsMicrolocallySobolevAt (s + m) x ξ := by
  have hx : x ∈ Ω := (h i).mem
  -- The cofactors `C j k`, of order at most `c = (card ι - 1) m`, and the composites
  -- `G i k = ∑ j, D i j ∘ C j k` of order at most `m + c`, with principal symbols `det σ(D)` on
  -- the diagonal and `0` off it.
  set c := (Fintype.card ι - 1) * m
  obtain ⟨C, hC, hσC⟩ := TauCeti.exists_smoothPrincipalSymbol_eq_adjugate
    (I := 𝓘(ℝ, CoordinateSpace n)) (M := CoordinateSpace n) hD
  set G : ι → ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ →ₗ[ℝ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ := fun i k ↦ ∑ j, D i j ∘ₗ C j k
  have hG (i k : ι) : G i k ∈ TauCeti.differentialOperators ℝ
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ (m + c) :=
    Submodule.sum_mem _ fun j _ ↦ TauCeti.comp_mem_differentialOperators (hD i j) (hC j k)
  have hσG (y : CoordinateSpace n) (η : TangentSpace 𝓘(ℝ, CoordinateSpace n) y →L[ℝ] ℝ)
      (i k : ι) : TauCeti.smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) (x := y)
        BoundarylessManifold.isInteriorPoint ⟨G i k, hG i k⟩ η =
      if i = k then (Matrix.of fun i j ↦ TauCeti.smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
        (x := y) BoundarylessManifold.isInteriorPoint ⟨D i j, hD i j⟩ η).det else 0 :=
    TauCeti.smoothPrincipalSymbol_sum_comp_of_eq_adjugate hD hC _ (hσC y _ η) i k
  -- The transposes `Q j k : φ ↦ R j (C j k φ)` and `P i k : φ ↦ S i (G i k φ)`.
  choose Q hQ hQreg _ using fun j k ↦
    exists_forall_apply_eq_and_isMicrolocallySobolevAt_of_mem_differentialOperators (hC j k) (R j)
  choose P hP _ _ using fun i k ↦
    exists_forall_apply_eq_and_isMicrolocallySobolevAt_of_mem_differentialOperators (hG i k) (S i)
  -- They are related by `∑ j, Q j k = ∑ i, P i k`, since `∑ j, R j ∘ C j k = ∑ i, S i ∘ G i k`.
  have hQP (k : ι) : ∑ j, Q j k = ∑ i, P i k :=
    sum_eq_sum_of_forall_apply_eq_sum hD hC hR k (fun j ↦ hQ j k) fun i ↦ hP i k
  -- Off the diagonal the transposes `P i k` gain an order: `G i k` has vanishing principal symbol.
  have hPoff (i k : ι) (hik : i ≠ k) (t : ℝ) (hS : (S i).IsMicrolocallySobolevAt t x ξ) :
      (P i k).IsMicrolocallySobolevAt (t + 1 - (m + c : ℕ)) x ξ := by
    obtain ⟨P', hP', hP'reg⟩ := exists_forall_apply_eq_and_isMicrolocallySobolevAt_add_one_sub
      (hG i k) (fun y η ↦ (hσG y η i k).trans (by simp [hik])) (S i)
    rw [eq_of_forall_apply_eq_of_mem_differentialOperators (hG i k) (hP i k) hP']
    exact hP'reg t x ξ hS
  -- One step: if every `S i` is microlocally `H^t`, every `S k` is microlocally
  -- `H^(min (s + m) (t + 1))`, by the scalar theorem for `G k k`.
  have hstep (t : ℝ) (hS : ∀ i, (S i).IsMicrolocallySobolevAt t x ξ) (k : ι) :
      (S k).IsMicrolocallySobolevAt (min (s + m) (t + 1)) x ξ := by
    have hPkk : P k k = ∑ j, Q j k - ∑ i ∈ Finset.univ.erase k, P i k := by
      rw [hQP k, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), add_sub_cancel_right]
    set r := min (s - c) (t + 1 - (m + c : ℕ))
    have hQs : (∑ j, Q j k).IsMicrolocallySobolevAt r x ξ :=
      IsMicrolocallySobolevAt.sum _ hx fun j _ ↦ (hQreg j k s x ξ (h j)).mono (min_le_left _ _)
    have hPs : (∑ i ∈ Finset.univ.erase k, P i k).IsMicrolocallySobolevAt r x ξ :=
      IsMicrolocallySobolevAt.sum _ hx fun i hi ↦
        (hPoff i k (Finset.ne_of_mem_erase hi) t (hS i)).mono (min_le_right _ _)
    have hPkk' : (P k k).IsMicrolocallySobolevAt r x ξ := by
      rw [hPkk, sub_eq_add_neg, ← neg_one_smul ℂ]
      exact hQs.add (hPs.smul (-1))
    -- `G k k` has principal symbol `det σ(D) ≠ 0` at `(x, ξ)`.
    have hσ := hσG x (innerSL ℝ ξ) k k
    simp only [↓reduceIte] at hσ
    convert (hPkk'.of_mem_differentialOperators (hG k k) (hP k k) (hσ ▸ hξ)) using 1
    simp only [r]
    push_cast
    rw [← min_add_add_right]
    congr 1 <;> ring
  exact isMicrolocallySobolevAt_of_forall_isMicrolocallySobolevAt_min_add_one hx hstep i

/-- **Microlocal Sobolev elliptic regularity for systems of differential operators**: if `R j` is
the transpose `φ ↦ ∑ i, S i (D i j φ)` of distributions `S i` on `Ω` by differential operators
`D i j` of order at most `m`, then `WF_(s + m)(S i) ⊆ (⋃ j, WF_s(R j)) ∪ Char(D)` for every `i`,
where `Char(D)` is the set of `(x, ξ)` at which the matrix of the principal symbols
`σ(D i j)(x, ⟪ξ, ·⟫)` is not invertible. -/
theorem
    sobolevWaveFrontSet_subset_iUnion_sobolevWaveFrontSet_union_of_forall_mem_differentialOperators
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : ι → ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ →ₗ[ℝ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯} {m : ℕ}
    (hD : ∀ i j, D i j ∈ TauCeti.differentialOperators ℝ
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ m)
    {S R : ι → 𝓓'(Ω, ℂ)}
    (hR : ∀ j (φ : 𝓓(Ω, ℝ)) (ψ : ι → 𝓓(Ω, ℝ))
      (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯), ⇑f = φ →
      (∀ i, ⇑(ψ i) = D i j f) → R j φ = ∑ i, S i (ψ i)) (s : ℝ) (i : ι) :
    (S i).sobolevWaveFrontSet (s + m) ⊆ (⋃ j, (R j).sobolevWaveFrontSet s) ∪
      {p | (Matrix.of fun i j ↦ TauCeti.smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
        (x := p.1) BoundarylessManifold.isInteriorPoint ⟨D i j, hD i j⟩
        (innerSL ℝ p.2 : CoordinateSpace n →L[ℝ] ℝ)).det = 0} := by
  rintro ⟨x, ξ⟩ hp
  obtain ⟨hx, hξ, hS⟩ := mem_sobolevWaveFrontSet_iff.1 hp
  by_contra h
  simp only [mem_union, mem_iUnion, mem_sobolevWaveFrontSet_iff, mem_ofPred_eq, not_or,
    not_exists, not_and, not_not] at h
  exact hS (IsMicrolocallySobolevAt.of_forall_mem_differentialOperators hD hR h.2
    (fun j ↦ h.1 j hx hξ) i)

end DifferentialOperators

/-! ### Square systems of differential operators in Grothendieck's sense -/

section DifferentialSystems

open scoped Manifold

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {τ : ι × ι → Type*} {t : ∀ p, Finset (τ p)}
  {k : ∀ p, τ p → ℕ} {v : ∀ p a, Fin (k p a) → CoordinateSpace n}
  {g : ∀ p, τ p → CoordinateSpace n → ℝ}

omit [DecidableEq ι] in
/-- The `j`-th frame component of the system `∑ i j, bⱼ (∑ a ∈ t (i, j), g a ∂^(v a)) bᵢ*` applied
to `T` is `∑ i, ∑ a ∈ t (i, j), g a ∂^(v a) (bᵢ* ∘ T)`. -/
private theorem mapCLM_coord_sum_sigma (b : Module.Basis ι ℂ V)
    (hg : ∀ p a, ContDiff ℝ ∞ (g p a)) (T : 𝓓'(Ω, V)) (j : ι) :
    mapCLM ((b.coord j).toContinuousLinearMap.restrictScalars ℝ)
      (∑ a ∈ Finset.univ.sigma t, mapCLM
        (((b.coord a.1.1).toContinuousLinearMap.smulRight (b a.1.2)).restrictScalars ℝ)
        (smulLeftCLM (hg a.1 a.2) (∂^{v a.1 a.2} T))) =
      ∑ i, ∑ a ∈ t (i, j), (1 : ℂ) • smulLeftCLM (hg (i, j) a)
        (∂^{v (i, j) a} (mapCLM ((b.coord i).toContinuousLinearMap.restrictScalars ℝ) T)) := by
  classical
  ext φ
  simp [Finset.sum_sigma, Fintype.sum_prod_type, iteratedLineDerivOp_apply_apply,
    Finsupp.single_apply]

omit [DecidableEq ι] in
/-- The frame components of the differential symbol of order `m` of the system
`∑ i j, bⱼ (∑ a ∈ t (i, j), g a ∂^(v a)) bᵢ*` are `i ^ m` times the principal symbols of its scalar
entries. -/
private theorem coord_differentialSymbol_sigma_apply (b : Module.Basis ι ℂ V) (m : ℕ)
    (x ξ : CoordinateSpace n) (w : V) (j : ι) :
    b.coord j (differentialSymbol {a ∈ Finset.univ.sigma t | k a.1 a.2 = m} (fun a ↦ v a.1 a.2)
      (fun a y ↦ g a.1 a.2 y • (b.coord a.1.1).toContinuousLinearMap.smulRight (b a.1.2))
        (x, ξ) w) =
      Complex.I ^ m * ∑ i, principalSymbol (t (i, j)) (fun a y ↦ 1 * (g (i, j) a y : ℂ))
        (v (i, j)) m x ξ * b.coord i w := by
  classical
  rw [differentialSymbol_eq_sum_pow_mul]
  simp only [Finset.sum_filter, Finset.sum_sigma, Fintype.sum_prod_type, sum_apply, map_sum,
    Module.Basis.coord_apply, one_mul, principalSymbol_def, constCoeffPrincipalSymbol_def,
    Finset.sum_mul, ite_mul, zero_mul, Finset.mul_sum, mul_ite, mul_zero]
  -- Only the summands with `bⱼ` in the image contribute to the `j`-th component.
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_eq_single j fun j' hj' ↦ Finset.sum_eq_zero fun a _ ↦ by
    split_ifs <;> simp [← Complex.coe_smul, hj']]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs with h
  · simp [h, ← Complex.coe_smul, real_inner_comm]
    ring
  · simp

/-- If the matrix of the principal symbols of the scalar entries is invertible at `(x, ξ)`, then so
is the differential symbol of the top-order part of the system
`∑ i j, bⱼ (∑ a ∈ t (i, j), g a ∂^(v a)) bᵢ*`. -/
private theorem isInvertible_differentialSymbol_sigma (b : Module.Basis ι ℂ V) {m : ℕ}
    {x ξ : CoordinateSpace n}
    (h : (Matrix.of fun i j ↦ principalSymbol (t (i, j)) (fun a y ↦ 1 * (g (i, j) a y : ℂ))
      (v (i, j)) m x ξ).det ≠ 0) :
    (differentialSymbol {a ∈ Finset.univ.sigma t | k a.1 a.2 = m} (fun a ↦ v a.1 a.2)
      (fun a y ↦ g a.1 a.2 y • (b.coord a.1.1).toContinuousLinearMap.smulRight (b a.1.2))
        (x, ξ)).IsInvertible := by
  refine (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq rfl).2
    ((injective_iff_map_eq_zero _).2 fun w hw ↦ ?_)
  -- The frame coordinates of `w` are killed by the matrix of principal symbols.
  have hc : Matrix.vecMul (fun i ↦ b.coord i w) (Matrix.of fun i j ↦ principalSymbol (t (i, j))
      (fun a y ↦ 1 * (g (i, j) a y : ℂ)) (v (i, j)) m x ξ) = 0 := by
    funext j
    have hj := congrArg (b.coord j) hw
    rw [coord_differentialSymbol_sigma_apply, map_zero] at hj
    simpa [Matrix.vecMul, dotProduct, mul_comm, Complex.I_ne_zero] using hj
  exact b.ext_elem fun i ↦ by simpa using congrFun (Matrix.eq_zero_of_vecMul_eq_zero h hc) i

variable {D : ι → ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ →ₗ[ℝ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯} {r : ℕ} {x : CoordinateSpace n}

/-- **Ellipticity of a system in coordinates is an open condition.** Let the scalar entries
`∑ a ∈ t (i, j), g a ∂^(v a)` of orders at most `r` have the principal symbols `(-1) ^ r` times
those of differential operators `D i j` on `C^∞(ℝⁿ)` whose matrix of principal symbols is invertible
at `x` at every `ξ ≠ 0`. Then the top-order differential symbol of the system
`∑ i j, bⱼ (∑ a ∈ t (i, j), g a ∂^(v a)) bᵢ*` is invertible at every point of an open neighbourhood
of `x` and every `ξ ≠ 0`. -/
private theorem exists_isOpen_forall_isInvertible_differentialSymbol_sigma
    (b : Module.Basis ι ℂ V) (hg : ∀ p a, ContDiff ℝ ∞ (g p a)) (hk : ∀ p, ∀ a ∈ t p, k p a ≤ r)
    (hD : ∀ i j, D i j ∈ TauCeti.differentialOperators ℝ
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ r)
    (hσD : ∀ p ξ, principalSymbol (t p) (fun a y ↦ 1 * (g p a y : ℂ)) (v p) r x ξ =
      (((-1) ^ r * TauCeti.smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) (x := x)
        BoundarylessManifold.isInteriorPoint ⟨D p.1 p.2, hD p.1 p.2⟩
        (innerSL ℝ ξ : CoordinateSpace n →L[ℝ] ℝ) : ℝ) : ℂ))
    (hσ : ∀ ξ, ξ ≠ 0 → (Matrix.of fun i j ↦ TauCeti.smoothPrincipalSymbol
      𝓘(ℝ, CoordinateSpace n) (x := x) BoundarylessManifold.isInteriorPoint ⟨D i j, hD i j⟩
      (innerSL ℝ ξ : CoordinateSpace n →L[ℝ] ℝ)).det ≠ 0) :
    ∃ O, IsOpen O ∧ x ∈ O ∧ ∀ y ∈ O, ∀ ξ, ξ ≠ 0 →
      (differentialSymbol {a ∈ Finset.univ.sigma t | k a.1 a.2 = r} (fun a ↦ v a.1 a.2)
        (fun a y ↦ g a.1 a.2 y • (b.coord a.1.1).toContinuousLinearMap.smulRight (b a.1.2))
          (y, ξ)).IsInvertible := by
  classical
  have hb : ∀ a ∈ Finset.univ.sigma t, ContDiff ℝ ∞ fun y ↦
      g a.1 a.2 y • (b.coord a.1.1).toContinuousLinearMap.smulRight (b a.1.2) :=
    fun a _ ↦ (hg a.1 a.2).smul contDiff_const
  have hk' : ∀ a ∈ Finset.univ.sigma t, k a.1 a.2 ≤ r := fun a ha ↦
    hk a.1 a.2 (Finset.mem_sigma.1 ha).2
  -- The system is elliptic at `x`: its principal symbol matrix is `(-1) ^ r σ(D)`.
  have hx (ξ : CoordinateSpace n) (hξ : ξ ≠ 0) :=
    isInvertible_differentialSymbol_sigma (t := t) (k := k) (v := v) (g := g) b (m := r) (x := x)
      (ξ := ξ)
      (Matrix.det_ne_zero_of_forall_eq_mul_ofReal (c := (-1) ^ r) (pow_ne_zero _ (by norm_num))
        (fun i j ↦ by simpa using hσD (i, j) ξ) (hσ ξ hξ))
  -- Invertibility of the principal symbol is an open condition in the position.
  obtain ⟨O, hO, hOo, hxO⟩ := _root_.eventually_nhds_iff.1
    (HomogeneousSymbol.eventually_forall_isInvertible_coefficient
      (ClassicalSymbol.ofDifferentialSymbol r _ _ _ hb hk').principal (x := x) fun ξ hξ ↦ by
        rw [ClassicalSymbol.coefficient_principal_ofDifferentialSymbol _ _ _ _ _ _ hξ]
        exact hx ξ hξ)
  exact ⟨O, hOo, hxO, fun y hy ξ hξ ↦ by
    rw [← ClassicalSymbol.coefficient_principal_ofDifferentialSymbol _ _ _ _ hb hk' hξ]
    exact hO y hy ξ hξ⟩

omit [DecidableEq ι] in
/-- **Locality of a square system of transposes.** Let `R j : φ ↦ ∑ i, S i (D i j φ)` on `Ω`, and
let `R' (i, j) : φ ↦ u i (D i j φ)` on `ℝⁿ` for distributions `u i` that agree with `S i` on an open
set `B ≤ Ω`. Then `∑ i, R' (i, j)` agrees with `R j` on `B`. -/
private theorem restrictCLM_sum_eq_restrictCLM_of_forall_mem_differentialOperators
    (hD : ∀ i j, D i j ∈ TauCeti.differentialOperators ℝ
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ r)
    {S R : ι → 𝓓'(Ω, ℂ)}
    (hR : ∀ j (φ : 𝓓(Ω, ℝ)) (ψ : ι → 𝓓(Ω, ℝ))
      (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯), ⇑f = φ →
      (∀ i, ⇑(ψ i) = D i j f) → R j φ = ∑ i, S i (ψ i))
    {B : Opens (CoordinateSpace n)} (hBΩ : B ≤ Ω)
    {u : ι → 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)}
    (hu : ∀ i, (restrictCLM (u i) : 𝓓'(B, ℂ)) = restrictCLM (S i))
    {R' : ι × ι → 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)}
    (hR' : ∀ p (φ ψ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ))
      (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯), ⇑f = φ →
      ⇑ψ = D p.1 p.2 f → R' p φ = u p.1 ψ) (j : ι) :
    (restrictCLM (∑ i, R' (i, j)) : 𝓓'(B, ℂ)) = restrictCLM (R j) := by
  ext φ
  let f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ :=
    ⟨φ, contMDiff_iff_contDiff.2 φ.contDiff⟩
  -- The test functions `D i j φ` on `B`.
  choose ψ hψ using fun i ↦ TestFunction.exists_coe_eq_of_tsupport_subset
    (φ := φ) (contMDiff_iff_contDiff.1 (D i j f).contMDiff).contDiffOn
    (TauCeti.tsupport_differentialOperators_apply_subset (hD i j) f)
  rw [restrictCLM_apply, restrictCLM_apply, sum_apply,
    hR j _ (fun i ↦ TestFunction.monoCLM ℝ (ψ i)) f (by simp [f, hBΩ]) fun i ↦ by
      simp [hBΩ, hψ]]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hR' (i, j) _ (TestFunction.monoCLM ℝ (ψ i)) f (by simp [f]) (by simp [hψ]),
    ← restrictCLM_apply, hu i, restrictCLM_apply]

/-- **Interior elliptic regularity on `H^s` for square systems of differential operators.** Let
`D i j`, for `i j` in a finite type `ι`, be differential operators of order at most `r` on
`C^∞(ℝⁿ)`, in Grothendieck's sense, whose matrix of principal symbols `σ(D i j)(x, ⟪ξ, ·⟫)` is
invertible at every `ξ ≠ 0`. If `R j` is the transpose `φ ↦ ∑ i, S i (D i j φ)` of distributions
`S i` on `Ω`, and every `R j` is `H^s` near `x`, then every `S i` is `H^(s + r)` near `x`. In local
frames, a differential operator between vector bundles is such a system. -/
theorem IsLocallySobolevAt.of_forall_mem_differentialOperators
    (hD : ∀ i j, D i j ∈ TauCeti.differentialOperators ℝ
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ r)
    {S R : ι → 𝓓'(Ω, ℂ)}
    (hR : ∀ j (φ : 𝓓(Ω, ℝ)) (ψ : ι → 𝓓(Ω, ℝ))
      (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯), ⇑f = φ →
      (∀ i, ⇑(ψ i) = D i j f) → R j φ = ∑ i, S i (ψ i))
    {s : ℝ} (hσ : ∀ ξ, ξ ≠ 0 → (Matrix.of fun i j ↦ TauCeti.smoothPrincipalSymbol
      𝓘(ℝ, CoordinateSpace n) (x := x) BoundarylessManifold.isInteriorPoint ⟨D i j, hD i j⟩
      (innerSL ℝ ξ : CoordinateSpace n →L[ℝ] ℝ)).det ≠ 0)
    (h : ∀ j, (R j).IsLocallySobolevAt s x) (i : ι) : (S i).IsLocallySobolevAt (s + r) x := by
  have hx : x ∈ Ω := (h i).mem
  have hx' : x ∈ (⊤ : Opens (CoordinateSpace n)) := trivial
  obtain ⟨χ, B, hBΩ, hxB, hχB⟩ := TestFunction.exists_opens_le_forall_eq_one (n := ⊤) hx
  -- The cut-off components `u i = χ S i`, distributions on `ℝⁿ` which agree with `S i` on `B`.
  set u : ι → 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ) := fun i ↦
    TemperedDistribution.toDistribution ⊤
      ((S i).cutoffTempered (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM χ))
  have hu (i : ι) : (restrictCLM (u i) : 𝓓'(B, ℂ)) = restrictCLM (S i) :=
    restrictCLM_toDistribution_cutoffTempered (S i) hBΩ le_top fun y hy ↦ by simp [hχB y hy]
  -- The transposes `R' (i, j)` of the `u i` by the `D i j`, and their coordinate expressions.
  choose τ t k v g hg hk hσD hT using fun p : ι × ι ↦
    exists_eq_sum_smul_smulLeftCLM_iteratedLineDerivOp_of_mem_differentialOperators (hD p.1 p.2)
  choose R' hR' _ using fun p : ι × ι ↦
    exists_forall_apply_eq_and_isMicrolocallySmoothAt_of_mem_differentialOperators (hD p.1 p.2)
      (u p.1)
  -- The distribution `U` with frame components `u i`, and the system `P` acting on it, whose
  -- `j`-th frame component is `∑ i, R' (i, j)`; it agrees with `R j` on `B`.
  set b := (EuclideanSpace.basisFun ι ℂ).toBasis
  set U : 𝓓'((⊤ : Opens (CoordinateSpace n)), EuclideanSpace ℂ ι) :=
    ∑ i, mapCLM ((ContinuousLinearMap.toSpanSingleton ℂ (b i)).restrictScalars ℝ) (u i)
  have hUu (i : ι) : mapCLM ((b.coord i).toContinuousLinearMap.restrictScalars ℝ) U = u i :=
    mapCLM_coord_sum_mapCLM_toSpanSingleton b u i
  have hPU (j : ι) := mapCLM_coord_sum_sigma (t := t) (v := v) b hg U j
  simp only [hUu, ← hT _ ⊤ _ _ (hR' _)] at hPU
  have hloc := restrictCLM_sum_eq_restrictCLM_of_forall_mem_differentialOperators hD hR hBΩ hu hR'
  -- So `P U` is `H^s` near `x`, and `P` is elliptic near `x`.
  have hPx : x ∉ (∑ a ∈ Finset.univ.sigma t, mapCLM
      (((b.coord a.1.1).toContinuousLinearMap.smulRight (b a.1.2)).restrictScalars ℝ)
      (Distribution.smulLeftCLM (hg a.1 a.2) (∂^{v a.1 a.2} U))).vectorSobolevSingularSupport s :=
    (notMem_vectorSobolevSingularSupport_iff_forall_basis b hx').2 fun j ↦ by
      rw [hPU j, ← isLocallySobolevAt_restrictCLM_iff le_top hxB, hloc j,
        isLocallySobolevAt_restrictCLM_iff hBΩ hxB]
      exact h j
  obtain ⟨O, hO, hxO, hell⟩ :=
    exists_isOpen_forall_isInvertible_differentialSymbol_sigma b hg hk hD (hσD · x) hσ
  -- Elliptic regularity for the system on `ℝⁿ` gives `U`, hence `u i`, in `H^(s + r)` near `x`.
  have hU : x ∉ U.vectorSobolevSingularSupport (s + r) := fun hxU ↦ hPx <|
    vectorSobolevSingularSupport_inter_subset_sum_mapCLM_smulLeftCLM_iteratedLineDerivOp
      (t := Finset.univ.sigma t) (k := fun a ↦ k a.1 a.2) (m := fun a ↦ v a.1 a.2)
      (A := fun a ↦ (b.coord a.1.1).toContinuousLinearMap.smulRight (b a.1.2))
      (fun a ↦ hg a.1 a.2) (fun a ha ↦ hk a.1 a.2 (Finset.mem_sigma.1 ha).2) hO hell s U
      ⟨hxU, hxO⟩
  have hUi := (notMem_vectorSobolevSingularSupport_iff_forall_basis b hx').1 hU i
  rwa [hUu, ← isLocallySobolevAt_restrictCLM_iff le_top hxB, hu i,
    isLocallySobolevAt_restrictCLM_iff hBΩ hxB] at hUi

omit [DecidableEq ι] in
/-- The `j`-th frame component of the system `∑ i j, bⱼ (∑ a ∈ t (i, j), β a ∂^(v a)) bᵢ*` applied
to a tempered distribution `U` is `∑ i, ∑ a ∈ t (i, j), β a ∂^(v a) (bᵢ* ∘ U)`. -/
private theorem postcomp_coord_sum_sigma (b : Module.Basis ι ℂ V)
    (β : ∀ q, τ q → CoordinateSpace n → ℂ) (U : 𝓢'(CoordinateSpace n, V)) (j : ι) :
    PointwiseConvergenceCLM.postcomp _ (b.coord j).toContinuousLinearMap
      (∑ a ∈ Finset.univ.sigma t, PointwiseConvergenceCLM.postcomp _
        ((b.coord a.1.1).toContinuousLinearMap.smulRight (b a.1.2))
        (TemperedDistribution.smulLeftCLM V (β a.1 a.2) (∂^{v a.1 a.2} U))) =
      ∑ i, ∑ a ∈ t (i, j), TemperedDistribution.smulLeftCLM ℂ (β (i, j) a)
        (∂^{v (i, j) a}
          (PointwiseConvergenceCLM.postcomp _ (b.coord i).toContinuousLinearMap U)) := by
  classical
  ext φ
  simp only [PointwiseConvergenceCLM.postcomp_apply_apply, sum_apply, map_sum,
    TemperedDistribution.smulLeftCLM_apply_apply,
    TemperedDistribution.iteratedLineDerivOp_apply_apply, map_smul]
  simp [Finset.sum_sigma, Fintype.sum_prod_type, Finsupp.single_apply]

omit [DecidableEq ι] in
/-- **A square system of transposes is the sum of its entries.** If `R j : φ ↦ ∑ i, S i (D i j φ)`
on `Ω` and `R' (i, j)` is the transpose `φ ↦ S i (D i j φ)`, then `R j = ∑ i, R' (i, j)`. -/
private theorem eq_sum_of_forall_mem_differentialOperators
    (hD : ∀ i j, D i j ∈ TauCeti.differentialOperators ℝ
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ r)
    {S R : ι → 𝓓'(Ω, ℂ)}
    (hR : ∀ j (φ : 𝓓(Ω, ℝ)) (ψ : ι → 𝓓(Ω, ℝ))
      (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯), ⇑f = φ →
      (∀ i, ⇑(ψ i) = D i j f) → R j φ = ∑ i, S i (ψ i))
    {R' : ι × ι → 𝓓'(Ω, ℂ)}
    (hR' : ∀ q (φ ψ : 𝓓(Ω, ℝ)) (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯),
      ⇑f = φ → ⇑ψ = D q.1 q.2 f → R' q φ = S q.1 ψ) (j : ι) :
    R j = ∑ i, R' (i, j) := by
  ext φ
  let f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ :=
    ⟨φ, contMDiff_iff_contDiff.2 φ.contDiff⟩
  -- The test functions `D i j φ` on `Ω`.
  choose ψ hψ using fun i ↦ TestFunction.exists_coe_eq_of_tsupport_subset
    (φ := φ) (contMDiff_iff_contDiff.1 (D i j f).contMDiff).contDiffOn
    (TauCeti.tsupport_differentialOperators_apply_subset (hD i j) f)
  rw [hR j φ ψ f rfl hψ, sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ (hR' (i, j) φ (ψ i) f rfl (hψ i)).symm

omit [DecidableEq ι] in
/-- **Finite order of a cut-off family.** For `1 < p < ∞`, the tempered distribution
`∑ i, bᵢ (χ Sᵢ)` lies in some `H^{r,p}`. -/
private theorem exists_memSobolev_sum_postcomp_cutoffTempered {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (b : Module.Basis ι ℂ V) (S : ι → 𝓓'(Ω, ℂ))
    (χ : 𝓓(Ω, ℂ)) :
    ∃ r : ℝ, TemperedDistribution.MemSobolev r p (∑ i, PointwiseConvergenceCLM.postcomp _
      (ContinuousLinearMap.toSpanSingleton ℂ (b i)) ((S i).cutoffTempered χ)) := by
  choose r₀ hr₀ using fun i ↦ (S i).exists_memSobolev_cutoffTempered_of_one_lt hp hp_top χ
  obtain ⟨r, hr⟩ := (Set.finite_range r₀).bddBelow
  exact ⟨r, TemperedDistribution.MemSobolev.sum fun i _ ↦
    ((hr₀ i).of_le (hr (Set.mem_range_self i))).postcomp _⟩

omit [DecidableEq ι] in
/-- The analytic core of elliptic regularity for square systems on `H^{s,p}`. Let
`R j = ∑ i, ∑ a ∈ t (i, j), g a ∂^(v a) S i`, let `χ = 1` on the supports of `ψ` and `φ`, and let
`β` be the coefficients of a system elliptic above some radius which agree with `g a • bⱼ bᵢ*` where
`ψ = 1` near the support of `φ`. If every `ψ R j` is `H^{s,p}`, then every `φ S i` is
`H^{s + r,p}`, for `1 < p < ∞`. -/
private theorem memSobolev_cutoffTempered_of_isEllipticAbove_sigma {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (hg : ∀ q a, ContDiff ℝ ∞ (g q a)) {r : ℕ}
    (hk : ∀ a ∈ Finset.univ.sigma t, k a.1 a.2 ≤ r) {S R : ι → 𝓓'(Ω, ℂ)}
    (hRS : ∀ j, R j = ∑ i, ∑ a ∈ t (i, j),
      (1 : ℂ) • smulLeftCLM (hg (i, j) a) (∂^{v (i, j) a} (S i)))
    {χ ψ φ : 𝓓(Ω, ℂ)} (hχψ : ∀ y ∈ tsupport ψ, χ y = 1) (hχφ : ∀ y ∈ tsupport φ, χ y = 1)
    {β : (Σ q : ι × ι, τ q) → CoordinateSpace n → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι}
    (hβ : ∀ a ∈ Finset.univ.sigma t, ContDiff ℝ ∞ (β a)) {R₀ : ℝ}
    (hR₀ : (ClassicalSymbol.ofDifferentialSymbol r _ (fun a ↦ v a.1 a.2) β hβ
      hk).toSymbol.IsEllipticAbove R₀)
    (hβψ : ∀ᶠ y in 𝓝ˢ (tsupport φ), ψ y = 1 ∧ ∀ a, β a y = g a.1 a.2 y •
      ((EuclideanSpace.basisFun ι ℂ).toBasis.coord a.1.1).toContinuousLinearMap.smulRight
        ((EuclideanSpace.basisFun ι ℂ).toBasis a.1.2))
    {s : ℝ} (hRψ : ∀ j, TemperedDistribution.MemSobolev s p ((R j).cutoffTempered ψ)) (i : ι) :
    TemperedDistribution.MemSobolev (s + r) p ((S i).cutoffTempered φ) := by
  set b := (EuclideanSpace.basisFun ι ℂ).toBasis
  set A : (Σ q : ι × ι, τ q) → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
    fun a ↦ (b.coord a.1.1).toContinuousLinearMap.smulRight (b a.1.2)
  -- The cut-off components `χ S i`, assembled into one tempered distribution `U` with values in
  -- `EuclideanSpace ℂ ι`, of finite order on the `Lᵖ` scale.
  obtain ⟨r₁, hU⟩ := exists_memSobolev_sum_postcomp_cutoffTempered hp hp_top b S χ
  set U := ∑ i, PointwiseConvergenceCLM.postcomp _
    (ContinuousLinearMap.toSpanSingleton ℂ (b i)) ((S i).cutoffTempered χ)
  classical
  have hUc (i : ι) : PointwiseConvergenceCLM.postcomp _ (b.coord i).toContinuousLinearMap U =
      (S i).cutoffTempered χ :=
    TemperedDistribution.postcomp_coord_sum_postcomp_toSpanSingleton b _ i
  -- The system with coefficients `(g a ψ) • A a` cut off by `ψ`, acting on `U`, has frame
  -- components `ψ R j`; where `ψ = 1` near the support of `φ`, its symbol is that of `β`.
  obtain ⟨hc, hcc, hcs, hcoef⟩ := exists_cutoff_coefficient_eq
    (t := Finset.univ.sigma t) (c := fun _ ↦ 1) (m := fun a ↦ v a.1 a.2) (φ := φ)
    (fun a ↦ hg a.1 a.2) hk A ψ hβ <|
      hβψ.mono fun y ⟨hψy, hβy⟩ ↦ ⟨hψy, fun a ↦ by rw [hβy, one_mul, Complex.coe_smul]⟩
  have hu := ClassicalSymbol.toDistr_quantizeUniformBesselPotentialSpace_ofDifferentialSymbol_smul
    r (Finset.univ.sigma t) (fun a ↦ v a.1 a.2) hk A hc hcc r₁ hp hp_top hU.toBesselPotentialSpace
  rw [hU.toBesselPotentialSpace_toDistr] at hu
  have hPψ : TemperedDistribution.MemSobolev s p (∑ a ∈ Finset.univ.sigma t,
      PointwiseConvergenceCLM.postcomp _ (A a) (TemperedDistribution.smulLeftCLM _
        (fun y ↦ 1 * TestFunction.smulLeftCLM (hg a.1 a.2) ψ y) (∂^{v a.1 a.2} U))) := by
    refine (TemperedDistribution.memSobolev_iff_forall_postcomp_coord b).2 fun j ↦ ?_
    rw [postcomp_coord_sum_sigma b (fun q a y ↦ 1 * TestFunction.smulLeftCLM (hg q a) ψ y) U j]
    simp only [hUc]
    rw [Finset.sum_congr rfl fun i _ ↦ sum_smulLeftCLM_iteratedLineDerivOp_cutoffTempered
      (hg (i, j)) (S i) hχψ, ← cutoffTempered_sum, ← hRS j]
    exact hRψ j
  -- Elliptic regularity on `H^{s,p}` for the system gives `φ U ∈ H^{s + r,p}`.
  set φS : 𝓢(CoordinateSpace n, ℂ) := φ.hasCompactSupport.toSchwartzMap φ.contDiff
  have hφS : (φS : CoordinateSpace n → ℂ) = φ :=
    funext (φ.hasCompactSupport.toSchwartzMap_toFun φ.contDiff)
  have hreg := hR₀.memSobolev_smulLeftCLM_of_memSobolev_quantizeUniformBesselPotentialSpace
    (hφS ▸ φ.hasCompactSupport) hcs (by rwa [hφS]) hp hp_top (s := s) hU.toBesselPotentialSpace
    (by rw [hu]; exact hPψ)
  -- Its `i`-th frame component is `φ (χ S i) = φ S i`.
  rw [hφS, hU.toBesselPotentialSpace_toDistr] at hreg
  have hi := hreg.postcomp (b.coord i).toContinuousLinearMap
  rwa [TemperedDistribution.postcomp_smulLeftCLM, hUc, smulLeftCLM_cutoffTempered (S i) hχφ] at hi

/-- **Interior elliptic regularity on `H^{s,p}` for square systems of differential operators.** Let
`1 < p < ∞`, and let `D i j`, for `i j` in a finite type `ι`, be differential operators of order at
most `r` on `C^∞(ℝⁿ)`, in Grothendieck's sense, whose matrix of principal symbols
`σ(D i j)(x, ⟪ξ, ·⟫)` is invertible at every `ξ ≠ 0`. If `R j` is the transpose
`φ ↦ ∑ i, S i (D i j φ)` of distributions `S i` on `Ω`, and every `R j` is `H^{s,p}` near `x`, then
every `S i` is `H^{s + r,p}` near `x`. In local frames, a differential operator between vector
bundles is such a system. -/
theorem IsLocallyMemSobolevAt.of_forall_mem_differentialOperators {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (hD : ∀ i j, D i j ∈ TauCeti.differentialOperators ℝ
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ r)
    {S R : ι → 𝓓'(Ω, ℂ)}
    (hR : ∀ j (φ : 𝓓(Ω, ℝ)) (ψ : ι → 𝓓(Ω, ℝ))
      (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯), ⇑f = φ →
      (∀ i, ⇑(ψ i) = D i j f) → R j φ = ∑ i, S i (ψ i))
    {s : ℝ} (hσ : ∀ ξ, ξ ≠ 0 → (Matrix.of fun i j ↦ TauCeti.smoothPrincipalSymbol
      𝓘(ℝ, CoordinateSpace n) (x := x) BoundarylessManifold.isInteriorPoint ⟨D i j, hD i j⟩
      (innerSL ℝ ξ : CoordinateSpace n →L[ℝ] ℝ)).det ≠ 0)
    (h : ∀ j, (R j).IsLocallyMemSobolevAt s p x) (i : ι) :
    (S i).IsLocallyMemSobolevAt (s + r) p x := by
  -- A neighbourhood `U ⊆ Ω` of `x` on which every cut-off `R j` is `H^{s,p}`.
  choose U hU hUΩ hRU using fun j ↦ isLocallyMemSobolevAt_iff.1 (h j)
  have hUΩ' : (⋂ j, U j) ⊆ Ω := (iInter_subset _ i).trans (hUΩ i)
  -- The coordinate expressions `R j = ∑ i, ∑ a ∈ t (i, j), g a ∂^(v a) S i`.
  choose τ t k v g hg hk hσD hT using fun q : ι × ι ↦
    exists_eq_sum_smul_smulLeftCLM_iteratedLineDerivOp_of_mem_differentialOperators (hD q.1 q.2)
  choose R' hR' _ using fun q : ι × ι ↦
    exists_forall_apply_eq_and_isMicrolocallySmoothAt_of_mem_differentialOperators (hD q.1 q.2)
      (S q.1)
  have hRS (j : ι) : R j = ∑ i, ∑ a ∈ t (i, j),
      (1 : ℂ) • Distribution.smulLeftCLM (hg (i, j) a) (∂^{v (i, j) a} (S i)) := by
    rw [eq_sum_of_forall_mem_differentialOperators hD hR hR' j]
    exact Finset.sum_congr rfl fun i _ ↦ hT (i, j) Ω (S i) (R' (i, j)) (hR' (i, j))
  -- The system with coefficients `g a • bⱼ bᵢ*` is elliptic near `x`; freeze it and cut it off.
  set b := (EuclideanSpace.basisFun ι ℂ).toBasis
  have hk' : ∀ a ∈ Finset.univ.sigma t, k a.1 a.2 ≤ r := fun a ha ↦
    hk a.1 a.2 (Finset.mem_sigma.1 ha).2
  obtain ⟨O, hOo, hxO, hO⟩ :=
    exists_isOpen_forall_isInvertible_differentialSymbol_sigma b hg hk hD (hσD · x) hσ
  obtain ⟨O', hO', hO'Ω, χ, ψ, β, hβ, R₀, hR₀, hψU, hχψ, hφ⟩ :=
    exists_cutoffs_isEllipticAbove (t := Finset.univ.sigma t) (m := fun a ↦ v a.1 a.2)
      (B := fun a y ↦ g a.1 a.2 y • (b.coord a.1.1).toContinuousLinearMap.smulRight (b a.1.2))
      (fun a ↦ (hg a.1 a.2).smul contDiff_const) hk'
      (Filter.mem_of_superset (hOo.mem_nhds hxO) fun y hy ξ hξ ↦ hO y hy ξ hξ)
      (Filter.iInter_mem.2 hU) hUΩ'
  exact isLocallyMemSobolevAt_iff.2 ⟨O', hO', hO'Ω, fun φ hφs ↦
    memSobolev_cutoffTempered_of_isEllipticAbove_sigma hp hp_top hg hk' hRS hχψ (hφ φ hφs).1 hβ hR₀
      (hφ φ hφs).2 (fun j ↦ hRU j ψ (hψU.trans (iInter_subset _ j))) i⟩

end DifferentialSystems

end Distribution
