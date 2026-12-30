/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Topology.Algebra.Module.Equiv.Prod

/-!
# Invertible pairs with a sign change or a scalar functional

This file complements `TauCeti.Analysis.Normed.Operator.Splitting.Basic` with two facts about
invertible pairs `A.prod q : M →L[R] F × G`, of the kind used to build coordinates adapted to the
levels of a function.

* Changing the sign of the first component does not affect invertibility
  (`ContinuousLinearMap.isInvertible_neg_prod_iff`), so a pair can be built from `-A`, as for
  levels measured downwards, while the hypothesis is stated for `A`.
* A nonzero continuous linear functional `ℓ` has a continuous projection `q` onto its kernel, fixing
  the kernel pointwise, for which `ℓ.prod q` is invertible
  (`ContinuousLinearMap.exists_isInvertible_prod_ker_of_ne_zero`). No completeness is needed: the
  functional has a continuous right inverse, so this is Mathlib's
  `ContinuousLinearEquiv.equivOfRightInverse` with the projection
  `ContinuousLinearMap.projKerOfRightInverse`.
-/

public section

namespace ContinuousLinearMap

section Neg

variable {R M F G : Type*} [Ring R] [AddCommGroup M] [TopologicalSpace M] [Module R M]
  [AddCommGroup F] [TopologicalSpace F] [Module R F] [IsTopologicalAddGroup F]
  [AddCommMonoid G] [TopologicalSpace G] [Module R G] {A : M →L[R] F} {q : M →L[R] G}

/-- The pair `(-A, q)` is invertible exactly when `(A, q)` is: the two differ by the reflection of
the first factor. -/
theorem isInvertible_neg_prod_iff : ((-A).prod q).IsInvertible ↔ (A.prod q).IsInvertible := by
  -- The reflection `(u, w) ↦ (-u, w)` of `F × G`.
  set N : (F × G) ≃L[R] F × G :=
    (ContinuousLinearEquiv.neg R).prodCongr (ContinuousLinearEquiv.refl R G)
  have hN (L : M →L[R] F) : (N : F × G →L[R] F × G).comp (L.prod q) = (-L).prod q := by
    ext v <;> simp [N]
  rw [← hN, isInvertible_equiv_comp]

end Neg

/-- **A kernel coordinate for a nonzero functional.** A nonzero continuous linear functional `ℓ` on
a normed space has a continuous projection `q` onto its kernel, fixing the kernel pointwise, for
which `(ℓ, q) : E → 𝕜 × ker ℓ` is invertible. -/
theorem exists_isInvertible_prod_ker_of_ne_zero {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {ℓ : E →L[𝕜] 𝕜} (hℓ : ℓ ≠ 0) :
    ∃ q : E →L[𝕜] ℓ.ker, (∀ k : ℓ.ker, q k = k) ∧ (ℓ.prod q).IsInvertible := by
  obtain ⟨v, hv⟩ : ∃ v, ℓ v ≠ 0 := by
    by_contra! h
    exact hℓ (ContinuousLinearMap.ext h)
  -- The right inverse `t ↦ t • (ℓ v)⁻¹ • v` of `ℓ`, and the projection `w ↦ w - ℓ w • e` along
  -- its range, for `e = (ℓ v)⁻¹ • v`.
  have h : Function.RightInverse (toSpanSingleton 𝕜 ((ℓ v)⁻¹ • v)) ℓ := fun t ↦ by simp [hv]
  exact ⟨ℓ.projKerOfRightInverse _ h, ℓ.projKerOfRightInverse_apply_idem _ h,
    .equivOfRightInverse ℓ _ h, by ext x <;> simp⟩

end ContinuousLinearMap
