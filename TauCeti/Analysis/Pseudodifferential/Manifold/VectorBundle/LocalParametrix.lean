/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Parametrix
import TauCeti.Algebra.GroupWithZero.Indicator
import TauCeti.Topology.Algebra.Support

/-!
# Patching local parametrices of pseudodifferential operators between bundles

Let `M` be a manifold modelled on `ℝⁿ` and `E`, `F` smooth complex vector bundles over `M` with
finite-dimensional model fibres `V` and `W`, and let `P : Γ(E) → Γ(F)` be a classical
pseudodifferential operator of order `m`. A parametrix of `P` is usually built from local pieces:
operators `Qⱼ : Γ(F) → Γ(E)` that invert `P` modulo operators of order `-∞` near a piece of `M`,
typically quantizations in a chart of the local inverse-symbol expansion. This file glues such
local parametrices into a global one, following Hörmander (III, §18.1) and Taylor (Lecture I, §4):
for smooth functions `φⱼ` with `∑ⱼ φⱼ = 1` and cutoffs `ψⱼ` equal to `1` near the supports of the
`φⱼ`, the **patched operator**

`Q = ∑ⱼ ψⱼ Qⱼ φⱼ`, that is `s ↦ ∑ⱼ ψⱼ · Qⱼ (φⱼ · s)`,

is a right parametrix of `P` as soon as each `Qⱼ` is one near the support of `ψⱼ`, in the sense
that `ψⱼ (P Qⱼ - 1) φⱼ` has order `-∞`. No compactness is needed: the family is finite, but the
`φⱼ` need not have compact supports.

**The remainders.** With `[P, ψ] = s ↦ P (ψ s) - ψ P s` (`TauCeti.smulCommutator`), the identities
`P ψⱼ = ψⱼ P + [P, ψⱼ]`, `ψⱼ φⱼ = φⱼ` and `∑ⱼ φⱼ = 1` give, exactly,

`P Q - 1 = ∑ⱼ ψⱼ (P Qⱼ - 1) φⱼ + ∑ⱼ [P, ψⱼ] Qⱼ φⱼ`

(`TauCeti.comp_sum_smul_comp_smul_sub_id_eq`). The commutator terms `[P, ψⱼ] Qⱼ φⱼ` have order `-∞`
(`TauCeti.smulCommutator_comp_comp_smul_mem_sectionSmoothingPseudodifferentialOperators`): the
function `1 - ψⱼ` vanishes near the support of `φⱼ`, and

`[P, ψ] Q φ = (1 - ψ) (P Q) φ - P ((1 - ψ) Q φ)`,

where both `(1 - ψ) (P Q) φ` and `(1 - ψ) Q φ` have order `-∞` by pseudolocality
(`TauCeti.smul_comp_smul_mem_sectionSmoothingPseudodifferentialOperators`), the operators of order
`-∞` forming an ideal. So `P Q - 1` agrees with `∑ⱼ ψⱼ (P Qⱼ - 1) φⱼ` modulo order `-∞`.

**Left parametrices** are patched the other way round, as `Q' = ∑ⱼ φⱼ Qⱼ ψⱼ`, with

`Q' P - 1 = ∑ⱼ φⱼ (Qⱼ P - 1) ψⱼ - ∑ⱼ φⱼ Qⱼ [P, ψⱼ]`

(`TauCeti.sum_smul_comp_smul_comp_sub_id_eq`), whose commutator terms again have order `-∞`
(`TauCeti.smul_comp_comp_smulCommutator_mem_sectionSmoothingPseudodifferentialOperators`). If every
`Qⱼ` is a two-sided parametrix of `P` near the support of `ψⱼ`, then `Q'` is a left and `Q` a right
parametrix, so by the uniqueness of parametrices both are two-sided parametrices of `P`
(`comp_sum_smul_comp_smul_sub_id_mem_and_sum_smul_comp_smul_comp_sub_id_mem`), and they differ by
an operator of order `-∞`. In particular `P` is then elliptic
(`TauCeti.isSectionClassicalElliptic_of_forall_smul_comp_smul_mem`): ellipticity can be read off
from local parametrices.

## Main results

* `TauCeti.smulCommutator_comp_comp_smul_mem_sectionSmoothingPseudodifferentialOperators`,
  `TauCeti.smul_comp_comp_smulCommutator_mem_sectionSmoothingPseudodifferentialOperators`: the
  commutator remainders `[P, ψ] Q φ` and `φ Q [P, ψ]` have order `-∞` when `ψ = 1` near the
  support of `φ`.
* `TauCeti.comp_sum_smul_comp_smul_sub_id_eq`, `TauCeti.sum_smul_comp_smul_comp_sub_id_eq`: the
  exact remainders of the patched operators `∑ⱼ ψⱼ Qⱼ φⱼ` and `∑ⱼ φⱼ Qⱼ ψⱼ`.
* `comp_sum_smul_comp_smul_sub_id_mem_sectionSmoothingPseudodifferentialOperators`,
  `sum_smul_comp_smul_comp_sub_id_mem_sectionSmoothingPseudodifferentialOperators`: local right
  (left) parametrices patch to a global right (left) parametrix.
* `comp_sum_smul_comp_smul_sub_id_mem_and_sum_smul_comp_smul_comp_sub_id_mem`: local two-sided
  parametrices patch to a global two-sided parametrix.
* `TauCeti.isSectionClassicalElliptic_of_forall_smul_comp_smul_mem`: an operator with local
  two-sided parametrices of the opposite order is elliptic.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1 (parametrices of
  elliptic operators, and operators between vector bundles).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §4,
  (4.1)–(4.6).
-/

public section

noncomputable section

open Bundle Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {m m' : ℝ}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

/-! ### The commutator remainders -/

section Commutator

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
  {G : M → Type*} [TopologicalSpace (TotalSpace U G)] [∀ x, AddCommGroup (G x)]
  [∀ x, Module ℝ (G x)] [∀ x, Module ℂ (G x)] [∀ x, TopologicalSpace (G x)] [FiberBundle U G]
  [VectorBundle ℝ U G] [VectorBundle ℂ U G] [ContMDiffVectorBundle ∞ U G 𝓘(ℝ, CoordinateSpace n)]
  {φ ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}

omit [FiniteDimensional ℂ W] in
/-- **The commutator remainder of a right patching has order `-∞`.** Let `P : Γ(E) → Γ(F)` and
`Q : Γ(G) → Γ(E)` be classical pseudodifferential operators between bundles, and let `ψ` equal `1`
near the support of `φ`. Then `[P, ψ] Q φ`, that is `s ↦ P (ψ Q (φ s)) - ψ P (Q (φ s))`, has
order `-∞`. -/
theorem smulCommutator_comp_comp_smul_mem_sectionSmoothingPseudodifferentialOperators
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m')
    (hψ : ∀ᶠ x in 𝓝ˢ (tsupport φ), ψ x = 1) :
    smulCommutator ℂ ψ P ∘ₗ Q ∘ₗ (φ • LinearMap.id) ∈
      sectionSmoothingPseudodifferentialOperators := by
  -- Writing `ψ = 1 - (1 - ψ)`, `[P, ψ] Q φ = (1 - ψ) (P Q) φ - P ((1 - ψ) Q φ)`, and `1 - ψ`
  -- vanishes near the support of `φ`.
  have h : smulCommutator ℂ ψ P ∘ₗ Q ∘ₗ (φ • LinearMap.id) =
      (1 - ψ) • ((P ∘ₗ Q) ∘ₗ (φ • LinearMap.id)) -
        P ∘ₗ ((1 - ψ) • (Q ∘ₗ (φ • LinearMap.id))) := by
    refine LinearMap.ext fun s ↦ ?_
    simp only [LinearMap.comp_apply, smulCommutator_apply_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply, sub_smul, one_smul, map_sub]
    abel
  have hdisj : Disjoint (tsupport ⇑(1 - ψ)) (tsupport φ) :=
    (disjoint_tsupport_iff_eventuallyEq.2 (hψ.mono fun x hx ↦ by simp [hx])).symm
  rw [h]
  exact sub_mem
    (smul_comp_smul_mem_sectionSmoothingPseudodifferentialOperators
      (comp_mem_sectionClassicalPseudodifferentialOperators hP hQ) hdisj)
    (comp_mem_sectionSmoothingPseudodifferentialOperators_of_right hP
      (smul_comp_smul_mem_sectionSmoothingPseudodifferentialOperators hQ hdisj))

omit [FiniteDimensional ℂ V] in
/-- **The commutator remainder of a left patching has order `-∞`.** Let `P : Γ(E) → Γ(F)` and
`Q : Γ(F) → Γ(G)` be classical pseudodifferential operators between bundles, and let `ψ` equal `1`
near the support of `φ`. Then `φ Q [P, ψ]`, that is `s ↦ φ Q (P (ψ s)) - φ Q (ψ P s)`, has
order `-∞`. -/
theorem smul_comp_comp_smulCommutator_mem_sectionSmoothingPseudodifferentialOperators
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m')
    (hψ : ∀ᶠ x in 𝓝ˢ (tsupport φ), ψ x = 1) :
    (φ • Q) ∘ₗ smulCommutator ℂ ψ P ∈ sectionSmoothingPseudodifferentialOperators := by
  -- Writing `ψ = 1 - (1 - ψ)`, `φ Q [P, ψ] = (φ Q (1 - ψ)) P - φ (Q P) (1 - ψ)`, and `1 - ψ`
  -- vanishes near the support of `φ`.
  have h : (φ • Q) ∘ₗ smulCommutator ℂ ψ P =
      (φ • (Q ∘ₗ ((1 - ψ) • LinearMap.id))) ∘ₗ P -
        φ • ((Q ∘ₗ P) ∘ₗ ((1 - ψ) • LinearMap.id)) := by
    refine LinearMap.ext fun s ↦ ?_
    simp only [LinearMap.comp_apply, smulCommutator_apply_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply, sub_smul, one_smul, map_sub, smul_sub]
    abel
  have hdisj : Disjoint (tsupport φ) (tsupport ⇑(1 - ψ)) :=
    disjoint_tsupport_iff_eventuallyEq.2 (hψ.mono fun x hx ↦ by simp [hx])
  rw [h]
  exact sub_mem
    (comp_mem_sectionSmoothingPseudodifferentialOperators_of_left
      (smul_comp_smul_mem_sectionSmoothingPseudodifferentialOperators hQ hdisj) hP)
    (smul_comp_smul_mem_sectionSmoothingPseudodifferentialOperators
      (comp_mem_sectionClassicalPseudodifferentialOperators hQ hP) hdisj)

end Commutator

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- If the cutoff `ψ` equals `1` near the support of `φ`, then `ψ φ = φ`. -/
private theorem mul_eq_of_eventually_eq_one {φ ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hψ : ∀ᶠ x in 𝓝ˢ (tsupport φ), ψ x = 1) : ψ * φ = φ :=
  ContMDiffMap.ext fun x ↦ by
    rw [ContMDiffMap.coe_mul, Pi.mul_apply]
    exact mul_eq_right_of_ne_zero_imp_eq_one fun hx ↦ hψ.self_of_nhdsSet x (subset_tsupport _ hx)

/-! ### Patching local parametrices -/

section Patching

variable {ι : Type*} {s : Finset ι} {φ ψ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
  {Q : ι → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [T2Space M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
/-- **The remainder of a right patching.** If the smooth functions `φⱼ` add up to `1` and
`ψⱼ φⱼ = φⱼ`, then the patched operator `Q = ∑ⱼ ψⱼ Qⱼ φⱼ` satisfies

`P Q - 1 = ∑ⱼ ψⱼ (P Qⱼ - 1) φⱼ + ∑ⱼ [P, ψⱼ] Qⱼ φⱼ`. -/
theorem comp_sum_smul_comp_smul_sub_id_eq (hφ : ∑ j ∈ s, φ j = 1)
    (hψφ : ∀ j ∈ s, ψ j * φ j = φ j) :
    P ∘ₗ (∑ j ∈ s, ψ j • (Q j ∘ₗ (φ j • LinearMap.id))) - LinearMap.id =
      ∑ j ∈ s, ψ j • ((P ∘ₗ Q j - LinearMap.id) ∘ₗ (φ j • LinearMap.id)) +
        ∑ j ∈ s, smulCommutator ℂ (ψ j) P ∘ₗ Q j ∘ₗ (φ j • LinearMap.id) := by
  refine LinearMap.ext fun u ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.add_apply,
    map_sum, LinearMap.id_apply, LinearMap.smul_apply, smulCommutator_apply_apply]
  -- Split `u = ∑ⱼ φⱼ u` and compare the sums term by term.
  conv_lhs => arg 2; rw [← one_smul (C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) u, ← hφ,
    Finset.sum_smul]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [smul_sub, smul_smul, hψφ j hj]
  abel

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [T2Space M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
/-- **The remainder of a left patching.** If the smooth functions `φⱼ` add up to `1` and
`ψⱼ φⱼ = φⱼ`, then the patched operator `Q' = ∑ⱼ φⱼ Qⱼ ψⱼ` satisfies

`Q' P - 1 = ∑ⱼ φⱼ (Qⱼ P - 1) ψⱼ - ∑ⱼ φⱼ Qⱼ [P, ψⱼ]`. -/
theorem sum_smul_comp_smul_comp_sub_id_eq (hφ : ∑ j ∈ s, φ j = 1)
    (hψφ : ∀ j ∈ s, ψ j * φ j = φ j) :
    (∑ j ∈ s, φ j • (Q j ∘ₗ (ψ j • LinearMap.id))) ∘ₗ P - LinearMap.id =
      ∑ j ∈ s, φ j • ((Q j ∘ₗ P - LinearMap.id) ∘ₗ (ψ j • LinearMap.id)) -
        ∑ j ∈ s, (φ j • Q j) ∘ₗ smulCommutator ℂ (ψ j) P := by
  refine LinearMap.ext fun u ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.id_apply,
    LinearMap.smul_apply, smulCommutator_apply_apply]
  -- Split `u = ∑ⱼ φⱼ u` and compare the sums term by term.
  conv_lhs => arg 2; rw [← one_smul (C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) u, ← hφ,
    Finset.sum_smul]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [map_sub, smul_sub, smul_smul, mul_comm (φ j) (ψ j), hψφ j hj]
  abel

omit [FiniteDimensional ℂ W] in
/-- **Patching local right parametrices.** Let `P : Γ(E) → Γ(F)` be a classical pseudodifferential
operator between bundles, `φⱼ` smooth functions adding up to `1`, `ψⱼ` smooth functions equal to
`1` near the supports of the `φⱼ`, and `Qⱼ : Γ(F) → Γ(E)` classical pseudodifferential operators
that are right parametrices of `P` near the supports of the `ψⱼ`: `ψⱼ (P Qⱼ - 1) φⱼ` has order
`-∞`. Then the patched operator `Q = ∑ⱼ ψⱼ Qⱼ φⱼ` is a right parametrix of `P`: `P Q - 1` has order
`-∞`. -/
theorem comp_sum_smul_comp_smul_sub_id_mem_sectionSmoothingPseudodifferentialOperators
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : ∀ j ∈ s, Q j ∈ sectionClassicalPseudodifferentialOperators m')
    (hφ : ∑ j ∈ s, φ j = 1) (hψ : ∀ j ∈ s, ∀ᶠ x in 𝓝ˢ (tsupport (φ j)), ψ j x = 1)
    (hPQ : ∀ j ∈ s, ψ j • ((P ∘ₗ Q j - LinearMap.id) ∘ₗ (φ j • LinearMap.id)) ∈
      sectionSmoothingPseudodifferentialOperators) :
    P ∘ₗ (∑ j ∈ s, ψ j • (Q j ∘ₗ (φ j • LinearMap.id))) - LinearMap.id ∈
      sectionSmoothingPseudodifferentialOperators := by
  rw [comp_sum_smul_comp_smul_sub_id_eq hφ fun j hj ↦
    mul_eq_of_eventually_eq_one (hψ j hj)]
  exact add_mem (Submodule.sum_mem _ hPQ) (Submodule.sum_mem _ fun j hj ↦
    smulCommutator_comp_comp_smul_mem_sectionSmoothingPseudodifferentialOperators hP (hQ j hj)
      (hψ j hj))

omit [FiniteDimensional ℂ V] in
/-- **Patching local left parametrices.** Let `P : Γ(E) → Γ(F)` be a classical pseudodifferential
operator between bundles, `φⱼ` smooth functions adding up to `1`, `ψⱼ` smooth functions equal to
`1` near the supports of the `φⱼ`, and `Qⱼ : Γ(F) → Γ(E)` classical pseudodifferential operators
that are left parametrices of `P` near the supports of the `ψⱼ`: `φⱼ (Qⱼ P - 1) ψⱼ` has order
`-∞`. Then the patched operator `Q' = ∑ⱼ φⱼ Qⱼ ψⱼ` is a left parametrix of `P`: `Q' P - 1` has order
`-∞`. -/
theorem sum_smul_comp_smul_comp_sub_id_mem_sectionSmoothingPseudodifferentialOperators
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : ∀ j ∈ s, Q j ∈ sectionClassicalPseudodifferentialOperators m')
    (hφ : ∑ j ∈ s, φ j = 1) (hψ : ∀ j ∈ s, ∀ᶠ x in 𝓝ˢ (tsupport (φ j)), ψ j x = 1)
    (hQP : ∀ j ∈ s, φ j • ((Q j ∘ₗ P - LinearMap.id) ∘ₗ (ψ j • LinearMap.id)) ∈
      sectionSmoothingPseudodifferentialOperators) :
    (∑ j ∈ s, φ j • (Q j ∘ₗ (ψ j • LinearMap.id))) ∘ₗ P - LinearMap.id ∈
      sectionSmoothingPseudodifferentialOperators := by
  rw [sum_smul_comp_smul_comp_sub_id_eq hφ fun j hj ↦
    mul_eq_of_eventually_eq_one (hψ j hj)]
  exact sub_mem (Submodule.sum_mem _ hQP) (Submodule.sum_mem _ fun j hj ↦
    smul_comp_comp_smulCommutator_mem_sectionSmoothingPseudodifferentialOperators hP (hQ j hj)
      (hψ j hj))

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- **Patched operators are classical.** A patched operator `∑ⱼ ψⱼ Qⱼ φⱼ` of classical
pseudodifferential operators `Qⱼ : Γ(F) → Γ(E)` of order `m'` is a classical pseudodifferential
operator of order `m'`. -/
theorem sum_smul_comp_smul_mem_sectionClassicalPseudodifferentialOperators
    (hQ : ∀ j ∈ s, Q j ∈ sectionClassicalPseudodifferentialOperators m') :
    ∑ j ∈ s, ψ j • (Q j ∘ₗ (φ j • LinearMap.id)) ∈ sectionClassicalPseudodifferentialOperators m' :=
  Submodule.sum_mem _ fun j hj ↦ smul_mem_sectionClassicalPseudodifferentialOperators
    (comp_smul_mem_sectionClassicalPseudodifferentialOperators (hQ j hj) (φ j)) (ψ j)

/-- **Patching local parametrices.** Let `P : Γ(E) → Γ(F)` be a classical pseudodifferential
operator between bundles, `φⱼ` smooth functions adding up to `1`, `ψⱼ` smooth functions equal to
`1` near the supports of the `φⱼ`, and `Qⱼ : Γ(F) → Γ(E)` classical pseudodifferential operators
that are two-sided parametrices of `P` near the supports of the `ψⱼ`: `ψⱼ (P Qⱼ - 1) φⱼ` and
`φⱼ (Qⱼ P - 1) ψⱼ` have order `-∞`. Then the patched operator `Q = ∑ⱼ ψⱼ Qⱼ φⱼ` is a two-sided
parametrix of `P`: `P Q - 1` and `Q P - 1` have order `-∞`. -/
theorem comp_sum_smul_comp_smul_sub_id_mem_and_sum_smul_comp_smul_comp_sub_id_mem
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : ∀ j ∈ s, Q j ∈ sectionClassicalPseudodifferentialOperators m')
    (hφ : ∑ j ∈ s, φ j = 1) (hψ : ∀ j ∈ s, ∀ᶠ x in 𝓝ˢ (tsupport (φ j)), ψ j x = 1)
    (hPQ : ∀ j ∈ s, ψ j • ((P ∘ₗ Q j - LinearMap.id) ∘ₗ (φ j • LinearMap.id)) ∈
      sectionSmoothingPseudodifferentialOperators)
    (hQP : ∀ j ∈ s, φ j • ((Q j ∘ₗ P - LinearMap.id) ∘ₗ (ψ j • LinearMap.id)) ∈
      sectionSmoothingPseudodifferentialOperators) :
    P ∘ₗ (∑ j ∈ s, ψ j • (Q j ∘ₗ (φ j • LinearMap.id))) - LinearMap.id ∈
        sectionSmoothingPseudodifferentialOperators ∧
      (∑ j ∈ s, ψ j • (Q j ∘ₗ (φ j • LinearMap.id))) ∘ₗ P - LinearMap.id ∈
        sectionSmoothingPseudodifferentialOperators := by
  -- `∑ⱼ φⱼ Qⱼ ψⱼ` is a left parametrix, so the right parametrix `∑ⱼ ψⱼ Qⱼ φⱼ` is two-sided.
  have hR := comp_sum_smul_comp_smul_sub_id_mem_sectionSmoothingPseudodifferentialOperators hP hQ
    hφ hψ hPQ
  exact ⟨hR, right_comp_sub_id_mem_sectionSmoothingPseudodifferentialOperators
    (sum_smul_comp_smul_mem_sectionClassicalPseudodifferentialOperators hQ)
    (sum_smul_comp_smul_mem_sectionClassicalPseudodifferentialOperators hQ)
    (sum_smul_comp_smul_comp_sub_id_mem_sectionSmoothingPseudodifferentialOperators hP hQ hφ hψ
      hQP) hR hP⟩

/-- **Local parametrices detect ellipticity.** Let `P : Γ(E) → Γ(F)` be a classical
pseudodifferential operator of order `m` between bundles, `φⱼ` smooth functions adding up to `1`
and `ψⱼ` smooth functions equal to `1` near the supports of the `φⱼ`. If there are classical
pseudodifferential operators `Qⱼ : Γ(F) → Γ(E)` of order `-m` with `ψⱼ (P Qⱼ - 1) φⱼ` and
`φⱼ (Qⱼ P - 1) ψⱼ` of order `-∞`, then `P` is elliptic. -/
theorem isSectionClassicalElliptic_of_forall_smul_comp_smul_mem
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : ∀ j ∈ s, Q j ∈ sectionClassicalPseudodifferentialOperators (-m))
    (hφ : ∑ j ∈ s, φ j = 1) (hψ : ∀ j ∈ s, ∀ᶠ x in 𝓝ˢ (tsupport (φ j)), ψ j x = 1)
    (hPQ : ∀ j ∈ s, ψ j • ((P ∘ₗ Q j - LinearMap.id) ∘ₗ (φ j • LinearMap.id)) ∈
      sectionSmoothingPseudodifferentialOperators)
    (hQP : ∀ j ∈ s, φ j • ((Q j ∘ₗ P - LinearMap.id) ∘ₗ (ψ j • LinearMap.id)) ∈
      sectionSmoothingPseudodifferentialOperators) :
    IsSectionClassicalElliptic m P := by
  obtain ⟨hR, hL⟩ :=
    comp_sum_smul_comp_smul_sub_id_mem_and_sum_smul_comp_smul_comp_sub_id_mem hP hQ hφ hψ hPQ hQP
  exact isSectionClassicalElliptic_iff.2 fun x ↦ IsSectionClassicalEllipticAt.of_comp_sub_id_mem
    (sum_smul_comp_smul_mem_sectionClassicalPseudodifferentialOperators hQ) hP (neg_add_cancel m)
    (mem_sectionSmoothingPseudodifferentialOperators_iff.1 hL (-1))
    (mem_sectionSmoothingPseudodifferentialOperators_iff.1 hR (-1)) x

end Patching

end TauCeti
