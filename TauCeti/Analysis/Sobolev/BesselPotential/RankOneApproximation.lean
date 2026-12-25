/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Normed.Operator.RangeClosure
public import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
import TauCeti.Analysis.Normed.Operator.Compact.Approximation
import TauCeti.Analysis.Sobolev.BesselPotential.Duality

/-!
# Approximating compact operators on spaces completed in Bessel-potential norms

Let `D` be a vector space of smooth objects measured through finitely many readings in the
Bessel-potential spaces `H^s(E; F)`, by a linear map `R : D → ⨁ᵢ H^s(E; F)`, and let `X` be the
completion of `D` in this norm, the closure of the range of `R` (`LinearMap.rangeClosure`). The
Sobolev spaces of functions and of sections on a compact manifold are of this form, with `R` the
readings in charts.

An element `x` of `X` is determined by its components `xᵢ`, and each of these by its `L²` pairings
`⟪c, xᵢ⟫` with the Schwartz functions `c`. So the bounded functionals `x ↦ ⟪c, xᵢ⟫` separate the
points of `X`. Consequently, if a subspace `𝒬` of the linear maps from `D` to a space `D'` completed
in a Hilbert norm contains the rank-one maps `u ↦ ⟪c, (R u)ᵢ⟫ • w`, then every compact operator
between the completions is an operator-norm limit of extensions of maps in `𝒬`
(`IsCompactOperator.mem_closure_rangeClosureExtension_of_inner_toLp_smul`).
-/

public section

open scoped SchwartzMap BesselPotentialSpace InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {ι : Type*} [Fintype ι] {s : ℝ}

/-- **Compact operators on a space completed in Bessel-potential norms.** Let
`R : D → ⨁ᵢ H^s(E; F)` and `R' : D' → Y` be linear maps, with `Y` a Hilbert space, and let `𝒬` be a
subspace of the linear maps `D → D'`. Suppose that for every index `i`, every Schwartz function `c`
and every `w ∈ D'` the rank-one map `u ↦ ⟪c, (R u)ᵢ⟫_{L²} • w` lies in `𝒬`. Then every compact
operator between the closures of the ranges of `R` and `R'` is an operator-norm limit of extensions
of maps in `𝒬`. Here `⟪c, x⟫_{L²}` for `x ∈ H^s` is the inner product of the `L²` part of `c` in
`H^{-s}` with that of `x`. -/
theorem IsCompactOperator.mem_closure_rangeClosureExtension_of_inner_toLp_smul {Y D D' : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y] [AddCommGroup D] [Module ℂ D]
    [AddCommGroup D'] [Module ℂ D'] {R : D →ₗ[ℂ] PiLp 2 fun _ : ι ↦ H^{s}(E, F)}
    {R' : D' →ₗ[ℂ] Y} {K : R.rangeClosure →L[ℂ] R'.rangeClosure} (hK : IsCompactOperator K)
    {𝒬 : Submodule ℂ (D →ₗ[ℂ] D')}
    (h𝒬 : ∀ (i : ι) (c : 𝓢(E, F)) (w : D'), ∃ Q ∈ 𝒬, ∀ u, Q u =
      ⟪(SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 c).toLp, (R u i).toLp⟫_ℂ • w) :
    K ∈ closure ((fun Q ↦ R.rangeClosureExtension R' Q) '' (𝒬 : Set (D →ₗ[ℂ] D'))) := by
  -- The functional `x ↦ ⟪c, xᵢ⟫_{L²}` on the closure of the range of `R`.
  let L (p : ι × 𝓢(E, F)) : StrongDual ℂ R.rangeClosure :=
    innerSL ℂ (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 p.2).toLp ∘L
      (BesselPotentialSpace.toLpₗᵢ E F s 2).toLinearIsometry.toContinuousLinearMap ∘L
        PiLp.proj 2 _ p.1 ∘L R.rangeClosure.subtypeL
  have hL (p : ι × 𝓢(E, F)) (x : R.rangeClosure) : L p x =
      ⟪(SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 p.2).toLp,
        ((x : PiLp 2 fun _ : ι ↦ H^{s}(E, F)) p.1).toLp⟫_ℂ := by simp [L]
  refine hK.mem_closure_rangeClosureExtension (A := Set.range L) (fun x hx ↦ ?_) ?_
  · -- An element whose components pair to `0` with the Schwartz functions is `0`.
    refine Subtype.ext (PiLp.ext fun i ↦ ?_)
    exact BesselPotentialSpace.eq_zero_of_forall_inner_toLp_eq_zero _ fun c ↦ by
      rw [← hL (i, c), hx _ ⟨(i, c), rfl⟩]
  · rintro _ ⟨⟨i, c⟩, rfl⟩ w
    obtain ⟨Q, hQ, h⟩ := h𝒬 i c w
    exact ⟨Q, hQ, fun u ↦ by rw [h, hL, LinearMap.coe_toRangeClosure]⟩
