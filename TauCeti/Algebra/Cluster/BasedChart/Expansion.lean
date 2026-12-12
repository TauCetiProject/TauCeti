/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.BasedChart.Basic

/-!
# Laurent expansions in a faithful based chart

Chart evaluation identifies the quantum torus with its embedded range. The inverse gives
finite Laurent representatives. An injective ambient algebra map preserves the expansion.
Reindexing the lattice transports the coefficients along the lattice equivalence.

The normalized monomial convention is that of Berenstein and Zelevinsky,
*Quantum cluster algebras*, Definitions 4.1 and 4.3.
-/

public section

namespace TauCeti.BasedChart

variable {R L L' B C : Type*} [CommSemiring R] [AddCommGroup L] [AddCommGroup L']
  [Semiring B] [Algebra R B] [Semiring C] [Algebra R C]
  {u : Rˣ} {Λ : LinearMap.BilinForm ℤ L} {Λ' : LinearMap.BilinForm ℤ L'}

/-- Recover the finite quantum Laurent representative of an element of the chart range. -/
noncomputable def laurentExpansion (M : BasedChart u Λ B) :
    M.eval.range ≃ₐ[R] QuantumTorus R L u Λ :=
  (AlgEquiv.ofInjective M.eval M.eval_injective).symm

/-- On the inverse equivalence, the underlying ambient element is chart evaluation. -/
@[simp]
theorem coe_laurentExpansion_symm (M : BasedChart u Λ B) (p : QuantumTorus R L u Λ) :
    (M.laurentExpansion.symm p : B) = M.eval p := by
  rw [laurentExpansion, AlgEquiv.symm_symm, AlgEquiv.ofInjective_apply]

/-- Evaluation recovers the element represented by its Laurent expansion. -/
@[simp]
theorem eval_laurentExpansion (M : BasedChart u Λ B) (x : M.eval.range) :
    M.eval (M.laurentExpansion x) = (x : B) := by
  rw [← M.coe_laurentExpansion_symm, AlgEquiv.symm_apply_apply]

/-- A finite Laurent polynomial is the expansion of a chart element exactly when it evaluates
to that element. -/
theorem laurentExpansion_eq_iff (M : BasedChart u Λ B) {x : M.eval.range}
    {p : QuantumTorus R L u Λ} :
    M.laurentExpansion x = p ↔ M.eval p = (x : B) := by
  rw [← M.eval_inj, M.eval_laurentExpansion, eq_comm]

/-- Expanding the range-restricted evaluation recovers the original polynomial. -/
@[simp]
theorem laurentExpansion_rangeRestrict (M : BasedChart u Λ B) (p : QuantumTorus R L u Λ) :
    M.laurentExpansion (M.eval.rangeRestrict p) = p :=
  M.laurentExpansion_eq_iff.mpr (M.eval.coe_codRestrict _ _ p).symm

/-- Under ambient transport the representative in the abstract quantum torus is unchanged. -/
@[simp]
theorem laurentExpansion_map (M : BasedChart u Λ B) (f : B →ₐ[R] C) (hf : Function.Injective f)
    (x : M.eval.range) :
    (M.map f hf).laurentExpansion ⟨f x, by
      rw [M.eval_map, AlgHom.range_comp]
      exact ⟨x, x.property, rfl⟩⟩ = M.laurentExpansion x := by
  simp only [laurentExpansion_eq_iff, M.eval_map, AlgHom.comp_apply, M.eval_laurentExpansion]

/-- Laurent coefficients in the reindexed chart are the original coefficients with
the exponents transported by the lattice equivalence. -/
@[simp]
theorem repr_laurentExpansion_reindex (M : BasedChart u Λ B) (e : L ≃ₗ[ℤ] L')
    (he : ∀ a b, Λ' (e a) (e b) = Λ a b)
    (x : M.eval.range) :
    (QuantumTorus.basis u Λ').repr ((M.reindex e he).laurentExpansion ⟨x, by simp⟩) =
      ((QuantumTorus.basis u Λ).repr (M.laurentExpansion x)).equivMapDomain e.toEquiv := by
  apply (QuantumTorus.basis u Λ').repr.symm.injective
  rw [LinearEquiv.symm_apply_apply, laurentExpansion_eq_iff, ← Finsupp.domCongr_apply,
    ← Finsupp.domLCongr_apply (R := R), M.eval_reindex_repr_symm,
    LinearEquiv.symm_apply_apply, M.eval_laurentExpansion]

end TauCeti.BasedChart
