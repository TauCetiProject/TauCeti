/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Analysis.Distribution.WaveFrontSet.DifferentialOperator
public import TauCeti.Analysis.Holder.Distribution
import TauCeti.Analysis.Distribution.DifferentialSystem
import TauCeti.Analysis.Distribution.LineDeriv
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.Cutoff
import TauCeti.Analysis.Distribution.TemperedDistribution.Deriv
import TauCeti.Analysis.Pseudodifferential.DistributionalRegularity
import TauCeti.Analysis.Pseudodifferential.ProperSupport.Differential.System
import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Elliptic
import TauCeti.Analysis.Sobolev.BesselPotential.Distribution
import TauCeti.Geometry.Manifold.Algebra.VanishingIdeal.Pow
import TauCeti.LinearAlgebra.Matrix.OfReal

/-!
# Elliptic regularity of Grothendieck differential operators and square systems on distributions

Let `D` be a differential operator of order at most `r` on `C^∞(ℝⁿ)` in Grothendieck's sense
(`TauCeti.differentialOperators`), acting on distributions `S : 𝓓'(Ω, ℂ)` by transposition,
`R : φ ↦ S (D φ)`. This file transfers the interior and microlocal elliptic regularity theorems of
`TauCeti.Analysis.Pseudodifferential.DistributionalRegularity` to such transposes and extends them
to square systems, which is the form in which differential operators between vector bundles enter
through their chart compressions.

## Scalar operators

In coordinates the transpose `R` of `S` by `D` is an operator `∑ i, g i ∂^(v i) S` with smooth real
coefficients and principal symbol `(-1) ^ r σ(D)`
(`Distribution.exists_eq_sum_smul_smulLeftCLM_iteratedLineDerivOp_of_mem_differentialOperators`),
where `σ(D)(x, ⟪ξ, ·⟫)` is `TauCeti.smoothPrincipalSymbol`. If `D` is elliptic at `x`, meaning
`σ(D)(x, ⟪ξ, ·⟫) ≠ 0` for all `ξ ≠ 0`, then interior elliptic regularity holds on the `Lᵖ`
Bessel-potential scale `H^{s,p}` for `1 < p < ∞`, on `H^s`, on the Besov scale `B^s_{p,q}` for
`1 < p ≤ ∞` and `1 ≤ q ≤ ∞`, and on the Hölder spaces `C^{j,α}` for `0 < α < 1`
(`Distribution.IsLocallyMemSobolevAt.of_mem_differentialOperators` and its analogues). Microlocally,
if `σ(D)(x, ⟪ξ, ·⟫) ≠ 0` and `R` is microlocally `H^s` at `(x, ξ)`, then `S` is microlocally
`H^(s + r)` there (`Distribution.IsMicrolocallySobolevAt.of_mem_differentialOperators`), giving
`WF_(s + r)(S) ⊆ WF_s(R) ∪ Char(D)`
(`sobolevWaveFrontSet_subset_sobolevWaveFrontSet_union_of_mem_differentialOperators` in
`Distribution`).

## Square systems

For bundles of higher rank, chart compressions give **square systems**: distributions `S i` and
their transposes `R j : φ ↦ ∑ i, S i (D i j φ)` by differential operators `D i j` of order at most
`r`. Ellipticity of a system is invertibility of the matrix of principal symbols
`σ(D i j)(x, ⟪ξ, ·⟫)`, not nonvanishing of its entries, so the scalar statements do not apply entry
by entry:

* On `H^s` and `H^{s,p}` (`1 < p < ∞`), the cut-off `S i` are assembled into one distribution `U`
  with values in `EuclideanSpace ℂ ι`, and the coordinate expressions of the `D i j` into a
  differential system with matrix coefficients acting on `U`, whose components agree near `x` with
  the `R j`. On `H^s`, local elliptic regularity for differential systems
  (`vectorSobolevSingularSupport_inter_subset_sum_mapCLM_smulLeftCLM_iteratedLineDerivOp` in the
  namespace `Distribution`) applies to `U`. On `H^{s,p}`, the coefficients of the system are frozen
  away from `x` and cut off near `x` with matrix values, and interior regularity on `H^{r,p}` for
  matrix symbols elliptic above some radius applies to `U`, through the action of the cut-off system
  on `H^{r,p}` (`toDistr_quantizeUniformBesselPotentialSpace_ofDifferentialSymbol_smul` in the
  namespace `TauCeti.ClassicalSymbol`).
* Microlocally on `H^s`, and locally on the Besov scale `B^s_{p,q}` (`1 < p ≤ ∞`) and Hölder spaces
  `C^{j,α}` (`0 < α < 1`), the cofactor reduction
  (`Distribution.of_forall_mem_differentialOperators_of_scalar`) uses differential operators `C j k`
  of order at most `(N - 1) m` whose principal symbols form the adjugate matrix
  (`TauCeti.exists_smoothPrincipalSymbol_eq_adjugate`): `∑ j, D i j ∘ C j k` has principal symbol
  `det σ(D)` for `i = k` and lower order otherwise, so repeated applications of the scalar theorem
  raise the regularity of all the `S i` to `s + m` (using the Besov mapping property
  `Distribution.exists_forall_apply_eq_and_isLocallyMemBesovAt_of_mem_differentialOperators` on
  `B^s_{p,q}`).

## Main results

* `Distribution.exists_forall_apply_eq_and_isLocallyMemBesovAt_of_mem_differentialOperators`:
  transposes of differential operators of order at most `m` cost `m` orders of local Besov
  regularity.
* `Distribution.IsLocallyMemSobolevAt.of_mem_differentialOperators`,
  `Distribution.IsLocallySobolevAt.of_mem_differentialOperators`,
  `Distribution.IsLocallyMemBesovAt.of_mem_differentialOperators`,
  `Distribution.IsLocallyCkHolderAt.of_mem_differentialOperators`: interior elliptic regularity on
  `H^{s,p}`, `H^s`, `B^s_{p,q}`, and `C^{j,α}` for transposes of differential operators in
  Grothendieck's sense.
* `Distribution.IsMicrolocallySobolevAt.of_mem_differentialOperators` and
  `sobolevWaveFrontSet_subset_sobolevWaveFrontSet_union_of_mem_differentialOperators` in the
  namespace `Distribution`: microlocal elliptic regularity on `H^s`,
  `WF_(s + r)(S) ⊆ WF_s(R) ∪ Char(D)`.
* `Distribution.IsMicrolocallySobolevAt.of_forall_mem_differentialOperators` and
  `sobolevWaveFrontSet_subset_iUnion_sobolevWaveFrontSet_union_of_forall_mem_differentialOperators`
  in the namespace `Distribution`: microlocal elliptic regularity on `H^s` for square systems,
  `WF_(s + m)(S i) ⊆ (⋃ j, WF_s(R j)) ∪ Char(D)`.
* `Distribution.IsLocallySobolevAt.of_forall_mem_differentialOperators`,
  `Distribution.IsLocallyMemSobolevAt.of_forall_mem_differentialOperators`,
  `Distribution.IsLocallyMemBesovAt.of_forall_mem_differentialOperators`,
  `Distribution.IsLocallyCkHolderAt.of_forall_mem_differentialOperators`: interior elliptic
  regularity on `H^s`, `H^{s,p}`, and `B^s_{p,q}`, and the local Schauder theorem on `C^{j,α}`, for
  square systems of such transposes.

## References

* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture I, (3.32)–(3.34) and (4.6)–(4.11), and Lecture II, (3.1)–(3.8).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Theorem 8.3.1, and
  *III*, §18.1.
-/

public section

noncomputable section

open Complex Filter LineDeriv MeasureTheory Set TopologicalSpace TestFunction
open scoped BesselPotentialSpace ContDiff Distributions ENNReal LineDeriv Manifold NNReal
  SchwartzMap Topology

namespace Distribution

open TauCeti Metric

/-! ### Besov mapping property of transposes -/

section Transpose

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}

/-- **Differential operators shift Besov regularity by their order.** Let `D` be a differential
operator of order at most `m` on `C^∞(E)`, in Grothendieck's sense. For every distribution `S` on
an open set `Ω`, the functional `φ ↦ S (D φ)` on test functions on `Ω` is a distribution `R`, which
is `B^{s - m}_{p,q}` near every point near which `S` is `B^s_{p,q}`. -/
theorem exists_forall_apply_eq_and_isLocallyMemBesovAt_of_mem_differentialOperators
    (ρ : ContDiffBump (0 : E)) (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    {D : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), E; ℝ⟯} {m : ℕ}
    (hD : D ∈ TauCeti.differentialOperators ℝ C^∞⟮𝓘(ℝ, E), E; ℝ⟯ C^∞⟮𝓘(ℝ, E), E; ℝ⟯
      C^∞⟮𝓘(ℝ, E), E; ℝ⟯ m)
    (S : 𝓓'(Ω, ℂ)) :
    ∃ R : 𝓓'(Ω, ℂ), (∀ (φ ψ : 𝓓(Ω, ℝ)) (f : C^∞⟮𝓘(ℝ, E), E; ℝ⟯), ⇑f = φ → ⇑ψ = D f →
      R φ = S ψ) ∧
      ∀ s x, S.IsLocallyMemBesovAt ρ s p q x → R.IsLocallyMemBesovAt ρ (s - m) p q x := by
  obtain ⟨R, hR, -⟩ :=
    exists_forall_apply_eq_and_isMicrolocallySmoothAt_of_mem_differentialOperators hD S
  -- In coordinates, `R = ∑ i ∈ t, g i ∂^(v i) S` with orders at most `m`.
  obtain ⟨_, t, _, _, _, hg, hk, -, hRS⟩ :=
    exists_eq_sum_smul_smulLeftCLM_iteratedLineDerivOp_of_mem_differentialOperators hD
  exact ⟨R, hR, fun s x h ↦
    hRS Ω S R hR ▸ h.sum_smul_smulLeftCLM_iteratedLineDerivOp t _ hg _ hk⟩

end Transpose

/-! ### Scalar differential operators and microlocal regularity for systems -/

section DifferentialOperators

variable {n : ℕ} {Ω : Opens (CoordinateSpace n)}
  {D : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ →ₗ[ℝ]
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
      R = ∑ i ∈ t, (1 : ℂ) • Distribution.smulLeftCLM Ω ℂ ⊤ (g i) (∂^{v i} S) := by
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
  refine of_forall_mem_differentialOperators_of_scalar
    (A := fun t T ↦ T.IsMicrolocallySobolevAt t x ξ)
    (N := {ξ}) (fun hT ht ↦ hT.mono ht)
    (fun _ ↦ (isMicrolocallySmoothAt_zero hx ξ).isMicrolocallySobolevAt _) (fun hT hT' ↦ hT.add hT')
    (fun {_ T} hT ↦ neg_one_smul ℂ T ▸ hT.smul (-1)) (fun {_ _} hG {T _} hP {_} hT ↦ ?_)
    (fun {_ _} hG hσ {_ _} hP {_} hT ↦
      IsMicrolocallySobolevAt.of_mem_differentialOperators hG hP (hσ ξ rfl) hT) hD hR
    (fun _ h ↦ h ▸ hξ) (fun i ↦ ?_) h i
  · -- Differential operators of order at most `M` cost `M` orders of microlocal regularity.
    obtain ⟨P', hP', hP'reg, -⟩ :=
      exists_forall_apply_eq_and_isMicrolocallySobolevAt_of_mem_differentialOperators hG T
    exact eq_of_forall_apply_eq_of_mem_differentialOperators hG hP' hP ▸ hP'reg _ x ξ hT
  · -- Every distribution is `H^t` near `x` for some `t`.
    obtain ⟨t, ht⟩ := (S i).exists_forall_isLocallySobolevAt isCompact_singleton
      (Set.singleton_subset_iff.2 hx)
    exact ⟨t, (ht x rfl).isMicrolocallySobolevAt ξ⟩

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

variable {n : ℕ} {Ω : Opens (CoordinateSpace n)} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {τ : ι × ι → Type*} {t : ∀ p, Finset (τ p)} {k : ∀ p, τ p → ℕ}
  {v : ∀ p a, Fin (k p a) → CoordinateSpace n} {g : ∀ p, τ p → CoordinateSpace n → ℝ}

omit [DecidableEq ι] in
/-- The `j`-th frame component of the system `∑ i j, bⱼ (∑ a ∈ t (i, j), g a ∂^(v a)) bᵢ*` applied
to `T` is `∑ i, ∑ a ∈ t (i, j), g a ∂^(v a) (bᵢ* ∘ T)`. -/
private theorem mapCLM_coord_sum_sigma (b : Module.Basis ι ℂ V) (T : 𝓓'(Ω, V)) (j : ι) :
    mapCLM ((b.coord j).toContinuousLinearMap.restrictScalars ℝ)
      (∑ a ∈ Finset.univ.sigma t, mapCLM
        (((b.coord a.1.1).toContinuousLinearMap.smulRight (b a.1.2)).restrictScalars ℝ)
        (smulLeftCLM Ω V ⊤ (g a.1 a.2) (∂^{v a.1 a.2} T))) =
      ∑ i, ∑ a ∈ t (i, j), (1 : ℂ) • smulLeftCLM Ω ℂ ⊤ (g (i, j) a)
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
  have hPU (j : ι) := mapCLM_coord_sum_sigma (t := t) (v := v) (g := g) b U j
  simp only [hUu, ← hT _ ⊤ _ _ (hR' _)] at hPU
  have hloc := restrictCLM_sum_eq_restrictCLM_of_forall_mem_differentialOperators hD hR hBΩ hu hR'
  -- So `P U` is `H^s` near `x`, and `P` is elliptic near `x`.
  have hPx : x ∉ (∑ a ∈ Finset.univ.sigma t, mapCLM
      (((b.coord a.1.1).toContinuousLinearMap.smulRight (b a.1.2)).restrictScalars ℝ)
      (Distribution.smulLeftCLM ⊤ _ ⊤ (g a.1 a.2) (∂^{v a.1 a.2} U))).vectorSobolevSingularSupport
        s :=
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
      (1 : ℂ) • smulLeftCLM Ω ℂ ⊤ (g (i, j) a) (∂^{v (i, j) a} (S i)))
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
  obtain ⟨hc, hcc, hcs, hcoef⟩ := exists_cutoff_ofDifferentialSymbol_coefficient_eq
    (t := Finset.univ.sigma t) (c := fun _ ↦ 1) (m := fun a ↦ v a.1 a.2)
    (fun a ↦ hg a.1 a.2) hk A ψ hβ <|
      hβψ.mono fun y ⟨hψy, hβy⟩ ↦ ⟨hψy, fun a _ ↦ by rw [hβy, one_mul, Complex.coe_smul]⟩
  have hu := ClassicalSymbol.toDistr_quantizeUniformBesselPotentialSpace_ofDifferentialSymbol_smul
    r (Finset.univ.sigma t) (fun a ↦ v a.1 a.2) hk A hc hcc r₁ hp hp_top hU.toBesselPotentialSpace
  rw [hU.toBesselPotentialSpace_toDistr] at hu
  have hPψ : TemperedDistribution.MemSobolev s p (∑ a ∈ Finset.univ.sigma t,
      PointwiseConvergenceCLM.postcomp _ (A a) (TemperedDistribution.smulLeftCLM _
        (fun y ↦ 1 * TestFunction.smulLeftCLM _ _ _ (g a.1 a.2) ψ y) (∂^{v a.1 a.2} U))) := by
    refine (TemperedDistribution.memSobolev_iff_forall_postcomp_coord b).2 fun j ↦ ?_
    rw [postcomp_coord_sum_sigma b (fun q a y ↦ 1 * TestFunction.smulLeftCLM _ _ _ (g q a) ψ y) U j]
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
  have hx : x ∈ Ω := hUΩ i (mem_of_mem_nhds (hU i))
  -- The coordinate expressions `R j = ∑ i, ∑ a ∈ t (i, j), g a ∂^(v a) S i`.
  choose τ t k v g hg hk hσD hT using fun q : ι × ι ↦
    exists_eq_sum_smul_smulLeftCLM_iteratedLineDerivOp_of_mem_differentialOperators (hD q.1 q.2)
  choose R' hR' _ using fun q : ι × ι ↦
    exists_forall_apply_eq_and_isMicrolocallySmoothAt_of_mem_differentialOperators (hD q.1 q.2)
      (S q.1)
  have hRS (j : ι) : R j = ∑ i, ∑ a ∈ t (i, j),
      (1 : ℂ) • Distribution.smulLeftCLM Ω ℂ ⊤ (g (i, j) a) (∂^{v (i, j) a} (S i)) := by
    rw [eq_sum_of_forall_mem_differentialOperators hD hR hR' j]
    exact Finset.sum_congr rfl fun i _ ↦ hT (i, j) Ω (S i) (R' (i, j)) (hR' (i, j))
  -- The system with coefficients `g a • bⱼ bᵢ*` is elliptic near `x`; freeze it and cut it off.
  set b := (EuclideanSpace.basisFun ι ℂ).toBasis
  have hk' : ∀ a ∈ Finset.univ.sigma t, k a.1 a.2 ≤ r := fun a ha ↦
    hk a.1 a.2 (Finset.mem_sigma.1 ha).2
  obtain ⟨O, hOo, hxO, hO⟩ :=
    exists_isOpen_forall_isInvertible_differentialSymbol_sigma b hg hk hD (hσD · x) hσ
  obtain ⟨O', hO', hO'Ω, χ, ψ, β, hβ, R₀, hR₀, hψU, hχψ, hφ⟩ :=
    exists_cutoffs_isEllipticAbove_ofDifferentialSymbol (t := Finset.univ.sigma t)
      (m := fun a ↦ v a.1 a.2)
      (B := fun a y ↦ g a.1 a.2 y • (b.coord a.1.1).toContinuousLinearMap.smulRight (b a.1.2))
      (fun a _ ↦ (hg a.1 a.2).smul contDiff_const) hk' hx
      (Filter.mem_of_superset (hOo.mem_nhds hxO) fun y hy ξ hξ ↦ hO y hy ξ hξ)
      (Filter.iInter_mem.2 hU)
  exact isLocallyMemSobolevAt_iff.2 ⟨O', hO', hO'Ω, fun φ hφs ↦
    memSobolev_cutoffTempered_of_isEllipticAbove_sigma hp hp_top hg hk' hRS hχψ (hφ φ hφs).1 hβ hR₀
      (hφ φ hφs).2 (fun j ↦ hRU j ψ (hψU.trans (iInter_subset _ j))) i⟩

/-- **Interior elliptic regularity on Besov spaces for square systems of differential
operators.** Let `1 < p ≤ ∞` and `1 ≤ q ≤ ∞`, and let `D i j`, for `i j` in a finite type `ι`, be
differential operators of order at most `r` on `C^∞(ℝⁿ)`, in Grothendieck's sense, whose matrix of
principal symbols `σ(D i j)(x, ⟪ξ, ·⟫)` is invertible at every `ξ ≠ 0`. If `R j` is the transpose
`φ ↦ ∑ i, S i (D i j φ)` of distributions `S i` on `Ω`, and every `R j` is `B^s_{p,q}` near `x`,
then every `S i` is `B^{s + r}_{p,q}` near `x`. For `p = q = ∞` this is regularity on the
Hölder–Zygmund scale `𝒞^s`. In local frames, a differential operator between vector bundles is
such a system. -/
theorem IsLocallyMemBesovAt.of_forall_mem_differentialOperators
    {ρ : ContDiffBump (0 : CoordinateSpace n)} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp : 1 < p)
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
    (h : ∀ j, (R j).IsLocallyMemBesovAt ρ s p q x) (i : ι) :
    (S i).IsLocallyMemBesovAt ρ (s + r) p q x := by
  have hx : x ∈ Ω := (h i).mem
  refine of_forall_mem_differentialOperators_of_scalar
    (A := fun t T ↦ T.IsLocallyMemBesovAt ρ t p q x) (N := {ξ | ξ ≠ 0})
    (fun hT ht ↦ hT.mono ht le_rfl) (fun _ ↦ isLocallyMemBesovAt_zero_iff.2 hx)
    (fun hT hT' ↦ hT.add hT') (fun hT ↦ isLocallyMemBesovAt_neg_iff.2 hT)
    (fun {_ _} hG {T _} hP {_} hT ↦ ?_)
    (fun {_ _} hG hσ {_ _} hP {_} hT ↦
      IsLocallyMemBesovAt.of_mem_differentialOperators hp hG hP hσ hT) hD hR hσ (fun i ↦ ?_) h i
  · -- Differential operators of order at most `M` cost `M` orders of Besov regularity.
    obtain ⟨P', hP', hP'reg⟩ :=
      exists_forall_apply_eq_and_isLocallyMemBesovAt_of_mem_differentialOperators ρ p q hG T
    exact eq_of_forall_apply_eq_of_mem_differentialOperators hG hP' hP ▸ hP'reg _ x hT
  · -- Every distribution is `B^t_{p,q}` near `x` for some `t`.
    obtain ⟨t, ht⟩ := exists_forall_isLocallyMemBesovAt ρ (q := q) hp (S i) isCompact_singleton
      (singleton_subset_iff.2 hx)
    exact ⟨t, ht x rfl⟩

/-- **Local Schauder regularity for square systems of differential operators.** Let `0 < α < 1`,
and let `D i j`, for `i j` in a finite type `ι`, be differential operators of order at most `r` on
`C^∞(ℝⁿ)`, in Grothendieck's sense, whose matrix of principal symbols `σ(D i j)(x, ⟪ξ, ·⟫)` is
invertible at every `ξ ≠ 0`. If `R l` is the transpose `φ ↦ ∑ i, S i (D i l φ)` of distributions
`S i` on `Ω`, and every `R l` is a `C^{j,α}` function near `x`, then every `S i` is a
`C^{j + r,α}` function near `x`. -/
theorem IsLocallyCkHolderAt.of_forall_mem_differentialOperators
    (hD : ∀ i j, D i j ∈ TauCeti.differentialOperators ℝ
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ r)
    {S R : ι → 𝓓'(Ω, ℂ)}
    (hR : ∀ l (φ : 𝓓(Ω, ℝ)) (ψ : ι → 𝓓(Ω, ℝ))
      (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯), ⇑f = φ →
      (∀ i, ⇑(ψ i) = D i l f) → R l φ = ∑ i, S i (ψ i))
    {j : ℕ} {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    (hσ : ∀ ξ, ξ ≠ 0 → (Matrix.of fun i j ↦ TauCeti.smoothPrincipalSymbol
      𝓘(ℝ, CoordinateSpace n) (x := x) BoundarylessManifold.isInteriorPoint ⟨D i j, hD i j⟩
      (innerSL ℝ ξ : CoordinateSpace n →L[ℝ] ℝ)).det ≠ 0)
    (h : ∀ l, (R l).IsLocallyCkHolderAt j α x) (i : ι) :
    (S i).IsLocallyCkHolderAt (j + r) α x := by
  have hreg := IsLocallyMemBesovAt.of_forall_mem_differentialOperators (ρ := default)
    ENNReal.one_lt_top hD hR hσ (fun l ↦ (h l).isLocallyMemBesovAt default) i
  rw [add_right_comm, ← Nat.cast_add] at hreg
  exact hreg.isLocallyCkHolderAt hα0 hα1

end DifferentialSystems

end Distribution
