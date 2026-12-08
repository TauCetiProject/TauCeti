/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.BasedChart.Subalgebra

import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Laurent expansions in a faithful based chart

Chart evaluation identifies the quantum torus with its embedded range. The inverse gives
finite Laurent representatives, and restricting the exponents corresponds exactly to restricting
the support of their coefficient families. A change of ambient algebra preserves the expansion.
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

/-- Evaluation recovers the element represented by its Laurent expansion. -/
@[simp]
theorem eval_laurentExpansion (M : BasedChart u Λ B) (x : M.eval.range) :
    M.eval (M.laurentExpansion x) = (x : B) :=
  congrArg Subtype.val (M.laurentExpansion.symm_apply_apply x)

/-- A finite Laurent polynomial is the expansion of a chart element exactly when it evaluates
to that element. -/
theorem laurentExpansion_eq_iff (M : BasedChart u Λ B) {x : M.eval.range}
    {p : QuantumTorus R L u Λ} :
    M.laurentExpansion x = p ↔ M.eval p = (x : B) := by
  rw [← M.eval_inj, M.eval_laurentExpansion, eq_comm]

/-- On the inverse equivalence, the underlying ambient element is chart evaluation. -/
@[simp]
theorem coe_laurentExpansion_symm (M : BasedChart u Λ B) (p : QuantumTorus R L u Λ) :
    (M.laurentExpansion.symm p : B) = M.eval p :=
  (rfl)

/-- The chart subalgebra on an additive submonoid consists precisely of the evaluations
of Laurent polynomials supported on that submonoid. -/
theorem eval_mem_subalgebra_iff {S : Type*} [SetLike S L] [AddSubmonoidClass S L]
    (M : BasedChart u Λ B) (N : S)
    (p : QuantumTorus R L u Λ) :
    M.eval p ∈ M.subalgebra N ↔ ↑((QuantumTorus.basis u Λ).repr p).support ⊆ (N : Set L) := by
  rw [M.mem_subalgebra_iff, Finsupp.mem_span_image_iff_linearCombination]
  simp only [Finsupp.mem_supported]
  let b := QuantumTorus.basis u Λ
  have heval (q : L →₀ R) :
      Finsupp.linearCombination R (fun a ↦ (M.monomial a : B)) q = M.eval (b.repr.symm q) := by
    rw [M.eval_repr_symm, Finsupp.linearCombination_apply]
  constructor
  · rintro ⟨q, hq, heq⟩
    rw [heval] at heq
    have h := congrArg b.repr (M.eval_injective heq)
    rw [LinearEquiv.apply_symm_apply] at h
    exact h ▸ hq
  · intro hp
    exact ⟨b.repr p, hp, by rw [heval, LinearEquiv.symm_apply_apply]⟩

/-- Under ambient transport the representative in the abstract quantum torus is unchanged. -/
@[simp]
theorem laurentExpansion_map (M : BasedChart u Λ B) (f : B →ₐ[R] C) (hf : Function.Injective f)
    (x : M.eval.range) :
    (M.map f hf).laurentExpansion ⟨f x, by
      rw [M.eval_map, AlgHom.range_comp]
      exact ⟨x, x.property, rfl⟩⟩ = M.laurentExpansion x := by
  simp only [laurentExpansion_eq_iff, M.eval_map, AlgHom.comp_apply, M.eval_laurentExpansion]

/-- If two charts agree on all monomials appearing in a finite coefficient family, its
evaluations in the two charts are equal, even when their forms differ. -/
theorem eval_repr_symm_eq_of_eqOn {u₂ : Rˣ} {Λ₂ : LinearMap.BilinForm ℤ L}
    (M : BasedChart u Λ B) (N : BasedChart u₂ Λ₂ B)
    (p : L →₀ R) (h : ∀ a ∈ p.support, M.monomial a = N.monomial a) :
    M.eval ((QuantumTorus.basis u Λ).repr.symm p) =
      N.eval ((QuantumTorus.basis u₂ Λ₂).repr.symm p) := by
  rw [M.eval_repr_symm, N.eval_repr_symm]
  exact Finset.sum_congr rfl fun a ha ↦ by simp only [h a ha]

/-- Reindexing a coefficient family and its chart together preserves its evaluation. -/
theorem eval_reindex_repr_symm (M : BasedChart u Λ B) (e : L ≃ₗ[ℤ] L')
    (he : ∀ a b, Λ' (e a) (e b) = Λ a b) (p : L →₀ R) :
    (M.reindex e he).eval ((QuantumTorus.basis u Λ').repr.symm (p.equivMapDomain e.toEquiv)) =
      M.eval ((QuantumTorus.basis u Λ).repr.symm p) := by
  simp only [BasedChart.eval_repr_symm, ← Finsupp.linearCombination_apply,
    Finsupp.linearCombination_equivMapDomain, Function.comp_def, BasedChart.reindex_monomial,
    LinearEquiv.coe_toEquiv, LinearEquiv.symm_apply_apply]

/-- Reindexing the lattice leaves the embedded chart range unchanged. -/
@[simp]
theorem eval_range_reindex (M : BasedChart u Λ B) (e : L ≃ₗ[ℤ] L')
    (he : ∀ a b, Λ' (e a) (e b) = Λ a b) :
    (M.reindex e he).eval.range = M.eval.range := by
  ext x
  simp only [AlgHom.mem_range]
  let e' := (QuantumTorus.basis u Λ).repr.trans
    ((Finsupp.domLCongr e.toEquiv).trans (QuantumTorus.basis u Λ').repr.symm)
  refine (e'.surjective.exists (p := fun p ↦ (M.reindex e he).eval p = x)).trans ?_
  refine exists_congr fun p ↦ ?_
  have h := M.eval_reindex_repr_symm e he ((QuantumTorus.basis u Λ).repr p)
  have heval : (M.reindex e he).eval (e' p) = M.eval p := by
    simpa only [e', LinearEquiv.trans_apply, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
      LinearEquiv.symm_apply_apply] using h
  rw [heval]

/-- Laurent coefficients in the reindexed chart are the original coefficients with
the exponents transported by the lattice equivalence. -/
@[simp]
theorem repr_laurentExpansion_reindex (M : BasedChart u Λ B) (e : L ≃ₗ[ℤ] L')
    (he : ∀ a b, Λ' (e a) (e b) = Λ a b)
    (x : M.eval.range) :
    (QuantumTorus.basis u Λ').repr ((M.reindex e he).laurentExpansion ⟨x, by simp⟩) =
      ((QuantumTorus.basis u Λ).repr (M.laurentExpansion x)).equivMapDomain e.toEquiv := by
  apply (QuantumTorus.basis u Λ').repr.symm.injective
  rw [LinearEquiv.symm_apply_apply, laurentExpansion_eq_iff,
    M.eval_reindex_repr_symm, LinearEquiv.symm_apply_apply, M.eval_laurentExpansion]

end TauCeti.BasedChart
