/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.Topology.Algebra.Module.BicartesianSquare
public import TauCeti.Topology.Algebra.Module.Quotient
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Diagonal

/-!
# Quotients of two-term presentations: checks

Checks for the quotient topology on the algebraic quotient `E₀ ⧸ range i` of a two-term
presentation `i : E₁ → E₀`, whose bounded subsets do not depend on the presentation
(`Function.Exact.isVonNBounded_image_mkQ_image_iff`).

* For the presentation `[0 → E]` the quotient is `E` itself, so its bounded subsets are the usual
  bounded subsets of `E`.
* For a surjective presentation, for instance `[E → E]` given by the identity, the quotient is
  zero, and so is every bounded subset of it.
* On `c₀ = C₀(I, 𝕜)`, for an infinite discrete `I`, the diagonal operator `T` of a null family
  `d` with nonzero entries has dense range not containing `d`. So the class of `d` in the
  algebraic quotient `c₀ ⧸ T(c₀)` is nonzero, while the separation quotient of `c₀ ⧸ T(c₀)` is
  trivial: replacing the quotient by its Hausdorff quotient would lose the class of `d`. Over
  `ℚ_p`, take `T(x)_n = p ^ n x_n`.

## References

* P. Colmez and W. Nizioł, *On the cohomology of `p`-adic analytic spaces, II: The
  `C_st`-conjecture* (2025), Definition 4.1 and Remarks 4.2–4.3.
-/

public section

open Set ZeroAtInftyContinuousMap
open scoped ZeroAtInfty

namespace TauCeti.BicartesianSquareChecks

section Presentations

variable {𝕜 E₁ E : Type*} [NormedDivisionRing 𝕜] [AddCommGroup E₁] [Module 𝕜 E₁]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- For the presentation `[0 → E]`, a subset of `E` is von Neumann bounded exactly when its image
in the quotient `E ⧸ range 0` is. -/
theorem isVonNBounded_image_mkQ_range_zero_iff {s : Set E} :
    Bornology.IsVonNBounded 𝕜 ((LinearMap.range (0 : E₁ →ₗ[𝕜] E)).mkQ '' s) ↔
      Bornology.IsVonNBounded 𝕜 s := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image (LinearMap.range (0 : E₁ →ₗ[𝕜] E)).mkQL⟩
  -- Lifting the identity of `E` through the quotient by `range 0 = ⊥` recovers `s`.
  let g := (LinearMap.range (0 : E₁ →ₗ[𝕜] E)).liftQL (ContinuousLinearMap.id 𝕜 E) (by simp)
  -- `simp` does not fire `Submodule.coe_liftQL` on `g`, so the equation `g (mkQ x) = x` is
  -- chained through the Mathlib lemmas for `mkQ`, `liftQL`, `liftQ` and the identity.
  have hs : s ⊆ g '' ((LinearMap.range (0 : E₁ →ₗ[𝕜] E)).mkQ '' s) := fun x hx ↦
    ⟨_, mem_image_of_mem _ hx, (congrArg g (Submodule.mkQ_apply _ x)).trans <|
      (Submodule.liftQL_apply ..).trans <| (Submodule.liftQ_apply ..).trans <|
        (congrFun (ContinuousLinearMap.coe_coe _) x).trans (ContinuousLinearMap.id_apply x)⟩
  exact (h.image g).subset hs

end Presentations

section Surjective

variable {R E₁ E : Type*} [SeminormedRing R] [AddCommGroup E₁] [Module R E₁]
  [AddCommGroup E] [Module R E] [TopologicalSpace E]

/-- For a surjective presentation, such as the identity `[E → E]`, the quotient is zero, so every
subset of it is von Neumann bounded and contained in `{0}`. -/
theorem isVonNBounded_and_subset_zero_of_surjective {i : E₁ →ₗ[R] E}
    (hi : Function.Surjective i) (s : Set (E ⧸ LinearMap.range i)) :
    Bornology.IsVonNBounded R s ∧ s ⊆ {0} :=
  have : Subsingleton (E ⧸ LinearMap.range i) :=
    Submodule.Quotient.subsingleton_iff.2 (LinearMap.range_eq_top.2 hi)
  ⟨.of_subsingleton, fun x _ ↦ Subsingleton.elim x 0⟩

end Surjective

section ZeroAtInfty

variable {𝕜 : Type*} [NormedDivisionRing 𝕜] {I : Type*} [TopologicalSpace I]
  [DiscreteTopology I] [Infinite I]

/-- On `c₀ = C₀(I, 𝕜)` with `I` infinite and discrete, let `T` be the diagonal operator of a null
family `d` with nonzero entries. The class of `d` in the algebraic quotient `c₀ ⧸ T(c₀)` is
nonzero, but the separation quotient of `c₀ ⧸ T(c₀)` is trivial, because `T(c₀)` is dense. -/
theorem mkQ_ne_zero_and_subsingleton_separationQuotient {d : C₀(I, 𝕜)} (hd : ∀ i, d i ≠ 0) :
    (LinearMap.range (diagonalCLM d.toBCF : C₀(I, 𝕜) →ₗ[𝕜] C₀(I, 𝕜))).mkQ d ≠ 0 ∧
      Subsingleton
        (SeparationQuotient (C₀(I, 𝕜) ⧸ LinearMap.range
          (diagonalCLM d.toBCF : C₀(I, 𝕜) →ₗ[𝕜] C₀(I, 𝕜)))) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · simp only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
    rw [← SetLike.mem_coe, LinearMap.coe_range] at h
    exact notMem_range_diagonalCLM_toBCF (fun i ↦ (IsRegular.of_ne_zero (hd i)).right) h
  · have := Submodule.Quotient.indiscreteTopology_of_dense
      (LinearMap.range (diagonalCLM d.toBCF : C₀(I, 𝕜) →ₗ[𝕜] C₀(I, 𝕜))) <| by
      rw [LinearMap.coe_range]
      exact denseRange_diagonalCLM (d := d.toBCF) fun i ↦ (hd i).isUnit
    infer_instance

/-- Over `ℚ_p`, for the operator `T(x)_n = p ^ n x_n` on `c₀ = C₀(ℕ, ℚ_p)`, the class of `(p ^ n)`
in `c₀ ⧸ T(c₀)` is nonzero, while the separation quotient of `c₀ ⧸ T(c₀)` is trivial. -/
example (p : ℕ) [Fact p.Prime] {d : C₀(ℕ, ℚ_[p])} (hd : ∀ n, d n = (p : ℚ_[p]) ^ n) :
    (LinearMap.range (diagonalCLM d.toBCF : C₀(ℕ, ℚ_[p]) →ₗ[ℚ_[p]] C₀(ℕ, ℚ_[p]))).mkQ d ≠ 0 ∧
      Subsingleton
        (SeparationQuotient (C₀(ℕ, ℚ_[p]) ⧸ LinearMap.range
          (diagonalCLM d.toBCF : C₀(ℕ, ℚ_[p]) →ₗ[ℚ_[p]] C₀(ℕ, ℚ_[p])))) :=
  mkQ_ne_zero_and_subsingleton_separationQuotient fun n ↦ by
    rw [hd]
    exact pow_ne_zero n (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

end ZeroAtInfty

end TauCeti.BicartesianSquareChecks
