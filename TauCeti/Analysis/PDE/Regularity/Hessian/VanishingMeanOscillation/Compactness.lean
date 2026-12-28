/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation.Compactness

/-!
# Compactness of uniformly elliptic coefficient fields with a common VMO modulus

Let `E` be a finite-dimensional real inner product space with an additive Haar measure `μ`. The
`W^{2,p}` estimates for non-divergence-form operators `tr (A ∘ D²u)` with coefficients of vanishing
mean oscillation are first proved for a coefficient field `A : E → (E →L[ℝ] E)` that is bounded,
`‖A y‖ ≤ Λ`, and uniformly elliptic on a set `W`, `λ ‖ξ‖² ≤ ⟪A y ξ, ξ⟫` for `y ∈ W`, at every point.
A field with these properties only almost everywhere on an open set agrees there with one that has
them everywhere (`TauCeti.PDE.exists_forall_elliptic_ae_eq_and_vmoModulus_le`).

This file proves that this class of fields is sequentially compact once the VMO moduli share a
bound `η` with `η(r) → 0` as `r → 0⁺`
(`TauCeti.PDE.exists_memVMO_and_subseq_tendsto_ae_of_vmoModulus_le`): every sequence `Aₙ` in it
has a subsequence converging almost everywhere to a field `A₀` of vanishing mean oscillation,
with VMO modulus bounded by `η`, which is again bounded by `Λ` and uniformly elliptic with
constant `λ` on `W` at every point. This is the compactness over the coefficients in proofs by
contradiction of estimates that depend on the coefficients only through `λ`, `Λ` and `η`: along
the subsequence, bounded coefficients converging almost everywhere let strong solutions pass to
weak limits, and the limit equation has a coefficient field of the same class.

The bound and the ellipticity at a point `y` say that `A y` lies in a closed subset of
`E →L[ℝ] E`, so they pass from the subsequence to the limit at every point of convergence, and
the limit is changed on the null set where the subsequence does not converge
(`TauCeti.exists_memVMO_and_forall_mem_and_subseq_tendsto_ae`).

## References

* F. Chiarenza, M. Frasca, P. Longo, *`W^{2,p}`-solvability of the Dirichlet problem for
  nondivergence elliptic equations with VMO coefficients*, Trans. Amer. Math. Soc. **336** (1993),
  841–853.
* D. Sarason, *Functions of vanishing mean oscillation*, Trans. Amer. Math. Soc. **207** (1975),
  391–405.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open Filter MeasureTheory Set
open scoped ENNReal Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Compactness of elliptic coefficient fields with a common VMO modulus.** Let `Aₙ` be
coefficient fields `E → (E →L[ℝ] E)` with `‖Aₙ y‖ ≤ Λ` at every point, uniformly elliptic with
constant `λ` at every point of `W`, and with VMO moduli bounded by a function `η` with
`η(r) → 0` as `r → 0⁺`. Then a subsequence converges almost everywhere to a field `A₀` of
vanishing mean oscillation, with VMO modulus bounded by `η`, such that `‖A₀ y‖ ≤ Λ` at every
point and `A₀` is uniformly elliptic with constant `λ` at every point of `W`. -/
theorem exists_memVMO_and_subseq_tendsto_ae_of_vmoModulus_le {A : ℕ → E → E →L[ℝ] E}
    (hAm : ∀ n, AEStronglyMeasurable (A n) μ) {Λ : ℝ} (hAΛ : ∀ n y, ‖A n y‖ ≤ Λ) {W : Set E}
    {lam : ℝ} (hell : ∀ n, ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A n y ξ, ξ⟫_ℝ)
    {η : ℝ → ℝ≥0∞} (hη : Tendsto η (𝓝[>] 0) (𝓝 0)) (hAη : ∀ n r, vmoModulus (A n) μ r ≤ η r) :
    ∃ A₀ : E → E →L[ℝ] E, (∀ y, ‖A₀ y‖ ≤ Λ) ∧
      (∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A₀ y ξ, ξ⟫_ℝ) ∧ MemVMO A₀ μ ∧
      (∀ r, vmoModulus A₀ μ r ≤ η r) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂μ, Tendsto (fun j => A (φ j) x) atTop (𝓝 (A₀ x)) := by
  -- At each point, the bound and the ellipticity cut out a closed set of operators.
  set S : E → Set (E →L[ℝ] E) := fun y =>
    {M | ‖M‖ ≤ Λ} ∩ ⋂ (_ : y ∈ W), ⋂ ξ, {M | lam * ‖ξ‖ ^ 2 ≤ ⟪M ξ, ξ⟫_ℝ}
  have hS (y : E) : IsClosed (S y) :=
    (isClosed_le continuous_norm continuous_const).inter <| isClosed_iInter fun _ =>
      isClosed_iInter fun ξ => isClosed_le continuous_const
        ((continuous_id.clm_apply continuous_const).inner continuous_const)
  obtain ⟨A₀, hA₀, hA₀S, hA₀η, φ, hφ, hae, -⟩ :=
    TauCeti.exists_memVMO_and_forall_mem_and_subseq_tendsto_ae hAm
      (fun n => ae_of_all _ (hAΛ n)) hη hAη hS
      fun n y => ⟨hAΛ n y, mem_iInter₂.2 fun hy ξ => hell n y hy ξ⟩
  exact ⟨A₀, fun y => (hA₀S y).1, fun y hy ξ => mem_iInter₂.1 (hA₀S y).2 hy ξ, hA₀, hA₀η, φ, hφ,
    hae⟩

end PDE

end TauCeti
