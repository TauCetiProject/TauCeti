/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.FilteredAlgebra
import TauCeti.RingTheory.GradedAlgebra.Basic

/-!
# The principal symbol sequence of the full symbol algebra

Let `M` be a manifold modelled on `ℝⁿ` and `E` a smooth complex vector bundle over `M` with
finite-dimensional fibres. The full symbols `S^m(E) = Ψ^m(E) / Ψ^{-∞}(E)` of the classical
pseudodifferential operators of real order `m` are submodules of the full symbol algebra
`Ψ^ℝ(E) / Ψ^{-∞}(E)` (`TauCeti.SectionClassicalFullSymbolAlgebra`). This file studies them and their
principal symbols.

* **The full symbols of order `m`.** The submodules `S^m(E)`
  (`TauCeti.sectionClassicalFullSymbolsOfOrder`) multiply by adding the orders, and
  `S^(m - k)(E) ⊆ S^m(E)` for `k ∈ ℕ` (`TauCeti.sectionClassicalFullSymbolsOfOrder_le`). The full
  symbol map `Ψ^m(E) → S^m(E)` (`TauCeti.sectionClassicalFullSymbolLinearMap`) is surjective with
  kernel `Ψ^{-∞}(E)`.
* **The principal symbol sequence.** The principal symbol descends to `S^m(E)`
  (`TauCeti.sectionClassicalFullSymbolPrincipalSymbol`) and is multiplicative
  (`TauCeti.sectionClassicalFullSymbolPrincipalSymbol_mul`). On a σ-compact manifold
  `0 → S^(m - 1)(E) → S^m(E) → S^m_hom(T*M \ 0; End E) → 0` is exact
  (`TauCeti.mem_ker_sectionClassicalFullSymbolPrincipalSymbol_iff`,
  `TauCeti.sectionClassicalFullSymbolPrincipalSymbol_surjective`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
* R. Melrose, *Introduction to Microlocal Analysis*, §5.3, Propositions 5.1 and 5.2 (the
  filtered algebra of pseudodifferential operators on a manifold and its principal symbol
  sequence).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {m : ℝ}

/-! ### The full symbols of order `m` -/

variable (n M V E) in
/-- The **full symbols of order `m`**, `S^m(E) = Ψ^m(E) / Ψ^{-∞}(E)`: the classes modulo order
`-∞` of the classical operators of real order `m` on `E`. -/
def sectionClassicalFullSymbolsOfOrder (m : ℝ) :
    Submodule ℂ (SectionClassicalFullSymbolAlgebra n M V E) :=
  ((sectionClassicalPseudodifferentialOperators m).comap
    (sectionClassicalPseudodifferentialRealOrderAlgebra n M V E).val.toLinearMap).map
      (sectionClassicalFullSymbol n M V E).toLinearMap

theorem mem_sectionClassicalFullSymbolsOfOrder_iff
    {a : SectionClassicalFullSymbolAlgebra n M V E} :
    a ∈ sectionClassicalFullSymbolsOfOrder n M V E m ↔
      ∃ P : sectionClassicalPseudodifferentialRealOrderAlgebra n M V E,
        P.val ∈ sectionClassicalPseudodifferentialOperators m ∧
          sectionClassicalFullSymbol n M V E P = a :=
  Iff.rfl

/-- **The full symbol detects the order.** -/
@[simp]
theorem sectionClassicalFullSymbol_mem_fullSymbolsOfOrder_iff
    {P : sectionClassicalPseudodifferentialRealOrderAlgebra n M V E} :
    sectionClassicalFullSymbol n M V E P ∈ sectionClassicalFullSymbolsOfOrder n M V E m ↔
      P.val ∈ sectionClassicalPseudodifferentialOperators m :=
  sectionClassicalFullSymbol_mem_map_comap_iff
    (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators m)

/-- Full symbols of order `m - k`, `k ∈ ℕ`, have order `m`. -/
theorem sectionClassicalFullSymbolsOfOrder_le {m' : ℝ} (k : ℕ) (hk : m' = m - k) :
    sectionClassicalFullSymbolsOfOrder n M V E m' ≤
      sectionClassicalFullSymbolsOfOrder n M V E m :=
  Submodule.map_mono (Submodule.comap_mono (sectionClassicalPseudodifferentialOperators_le k hk))

/-- Full symbols of orders `m` and `m'` multiply to a full symbol of order `m + m'`. -/
instance instGradedMonoidSectionClassicalFullSymbolsOfOrder :
    SetLike.GradedMonoid (sectionClassicalFullSymbolsOfOrder n M V E) :=
  haveI := GradedAlgebra.gradedMonoid_comap (sectionClassicalPseudodifferentialOperators (n := n)
    (M := M) (V := V) (E := E) (W := V) (F := E))
      (sectionClassicalPseudodifferentialRealOrderAlgebra n M V E).val
  GradedAlgebra.gradedMonoid_map _ (sectionClassicalFullSymbol n M V E)

variable (n M V E m) in
/-- The full symbol map `Ψ^m(E) → S^m(E)` on the operators of order `m`. -/
def sectionClassicalFullSymbolLinearMap :
    sectionClassicalPseudodifferentialOperators (n := n) (M := M) (V := V) (E := E) (W := V)
      (F := E) m →ₗ[ℂ] sectionClassicalFullSymbolsOfOrder n M V E m :=
  ((sectionClassicalFullSymbol n M V E).toLinearMap ∘ₗ
    Submodule.inclusion
      (p' := Subalgebra.toSubmodule (sectionClassicalPseudodifferentialRealOrderAlgebra n M V E))
      fun _ hP ↦ mem_sectionClassicalPseudodifferentialRealOrderAlgebra_of_mem hP).codRestrict
    _ fun P ↦ sectionClassicalFullSymbol_mem_fullSymbolsOfOrder_iff.2 P.property

@[simp]
theorem coe_sectionClassicalFullSymbolLinearMap_apply
    (P : sectionClassicalPseudodifferentialOperators (n := n) (M := M) (V := V) (E := E) (W := V)
      (F := E) m) :
    (sectionClassicalFullSymbolLinearMap n M V E m P : SectionClassicalFullSymbolAlgebra n M V E) =
      sectionClassicalFullSymbol n M V E
        ⟨P.val, mem_sectionClassicalPseudodifferentialRealOrderAlgebra_of_mem P.property⟩ :=
  (rfl)

theorem sectionClassicalFullSymbolLinearMap_surjective :
    Function.Surjective (sectionClassicalFullSymbolLinearMap n M V E m) := by
  rintro ⟨_, P, hP, rfl⟩
  exact ⟨⟨P.val, hP⟩, Subtype.ext (coe_sectionClassicalFullSymbolLinearMap_apply _)⟩

/-- **The full symbol of order `m` vanishes exactly on the operators of order `-∞`.** -/
theorem sectionClassicalFullSymbolLinearMap_eq_zero_iff
    {P : sectionClassicalPseudodifferentialOperators (n := n) (M := M) (V := V) (E := E) (W := V)
      (F := E) m} :
    sectionClassicalFullSymbolLinearMap n M V E m P = 0 ↔
      P.val ∈ sectionSmoothingPseudodifferentialOperators := by
  rw [← Submodule.coe_eq_zero, coe_sectionClassicalFullSymbolLinearMap_apply,
    sectionClassicalFullSymbol_eq_zero_iff]

/-- The principal symbol map vanishes on the operators whose full symbol vanishes. -/
private theorem ker_sectionClassicalFullSymbolLinearMap_le :
    LinearMap.ker (sectionClassicalFullSymbolLinearMap n M V E m) ≤
      LinearMap.ker (sectionClassicalPrincipalSymbolLinearMap n V E V E m) := by
  intro P hP
  rw [LinearMap.mem_ker, sectionClassicalFullSymbolLinearMap_eq_zero_iff] at hP
  rw [ker_sectionClassicalPrincipalSymbolLinearMap]
  exact sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators
    _ hP

/-! ### The principal symbol sequence -/

variable (n M V E m) in
/-- The **principal symbol of a full symbol of order `m`**: the map `S^m(E) → S^m_hom(T*M \ 0;
End E)` induced by the principal symbol of the operators of order `m`. -/
def sectionClassicalFullSymbolPrincipalSymbol :
    sectionClassicalFullSymbolsOfOrder n M V E m →ₗ[ℂ]
      sectionHomogeneousCotangentSymbols n V E V E m :=
  (sectionClassicalFullSymbolLinearMap n M V E m).liftOfSurjective
    sectionClassicalFullSymbolLinearMap_surjective
    ⟨sectionClassicalPrincipalSymbolLinearMap n V E V E m,
      ker_sectionClassicalFullSymbolLinearMap_le⟩

/-- The principal symbol of the full symbol of `P` is the principal symbol of `P`. -/
@[simp]
theorem sectionClassicalFullSymbolPrincipalSymbol_sectionClassicalFullSymbolLinearMap
    (P : sectionClassicalPseudodifferentialOperators (n := n) (M := M) (V := V) (E := E) (W := V)
      (F := E) m) :
    sectionClassicalFullSymbolPrincipalSymbol n M V E m
      (sectionClassicalFullSymbolLinearMap n M V E m P) =
        sectionClassicalPrincipalSymbolLinearMap n V E V E m P :=
  LinearMap.equivOfSurjective_apply _ _

/-- **Exactness in the middle.** The full symbols of order `m` with vanishing principal symbol are
the full symbols of order `m - 1`. -/
theorem mem_ker_sectionClassicalFullSymbolPrincipalSymbol_iff
    {a : sectionClassicalFullSymbolsOfOrder n M V E m} :
    a ∈ LinearMap.ker (sectionClassicalFullSymbolPrincipalSymbol n M V E m) ↔
      a.val ∈ sectionClassicalFullSymbolsOfOrder n M V E (m - 1) := by
  obtain ⟨P, rfl⟩ := sectionClassicalFullSymbolLinearMap_surjective a
  rw [LinearMap.mem_ker,
    sectionClassicalFullSymbolPrincipalSymbol_sectionClassicalFullSymbolLinearMap,
    ← LinearMap.mem_ker, ker_sectionClassicalPrincipalSymbolLinearMap, Submodule.mem_comap,
    Submodule.subtype_apply, coe_sectionClassicalFullSymbolLinearMap_apply,
    sectionClassicalFullSymbol_mem_fullSymbolsOfOrder_iff]

/-- **Exactness on the right.** On a σ-compact manifold every smooth homogeneous symbol of degree
`m` with values in `End E` is the principal symbol of a full symbol of order `m`. -/
theorem sectionClassicalFullSymbolPrincipalSymbol_surjective [SigmaCompactSpace M] :
    Function.Surjective (sectionClassicalFullSymbolPrincipalSymbol n M V E m) := by
  intro σ
  obtain ⟨P, rfl⟩ := sectionClassicalPrincipalSymbolLinearMap_surjective σ
  exact ⟨_, sectionClassicalFullSymbolPrincipalSymbol_sectionClassicalFullSymbolLinearMap P⟩

/-- **The principal symbol is multiplicative**: for full symbols `a` of order `m` and `b` of order
`m'`, `σ_{m + m'}(a b)(x, ξ) = σ_m(a)(x, ξ) ∘ σ_{m'}(b)(x, ξ)`. -/
theorem sectionClassicalFullSymbolPrincipalSymbol_mul {m' : ℝ}
    (a : sectionClassicalFullSymbolsOfOrder n M V E m)
    (b : sectionClassicalFullSymbolsOfOrder n M V E m') (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    (sectionClassicalFullSymbolPrincipalSymbol n M V E (m + m')
      ⟨a.val * b.val, SetLike.mul_mem_graded a.property b.property⟩).val x ξ =
        (sectionClassicalFullSymbolPrincipalSymbol n M V E m a).val x ξ ∘ₗ
          (sectionClassicalFullSymbolPrincipalSymbol n M V E m' b).val x ξ := by
  obtain ⟨P, rfl⟩ := sectionClassicalFullSymbolLinearMap_surjective a
  obtain ⟨Q, rfl⟩ := sectionClassicalFullSymbolLinearMap_surjective b
  have h : (⟨_, SetLike.mul_mem_graded (sectionClassicalFullSymbolLinearMap n M V E m P).property
      (sectionClassicalFullSymbolLinearMap n M V E m' Q).property⟩ :
        sectionClassicalFullSymbolsOfOrder n M V E (m + m')) =
      sectionClassicalFullSymbolLinearMap n M V E (m + m')
        ⟨P.val ∘ₗ Q.val,
          comp_mem_sectionClassicalPseudodifferentialOperators P.property Q.property⟩ := by
    refine Subtype.ext ?_
    simp only [coe_sectionClassicalFullSymbolLinearMap_apply, ← map_mul, MulMemClass.mk_mul_mk,
      Module.End.mul_eq_comp]
  rw [h]
  simp only [sectionClassicalFullSymbolPrincipalSymbol_sectionClassicalFullSymbolLinearMap,
    coe_sectionClassicalPrincipalSymbolLinearMap_apply]
  exact sectionClassicalPrincipalSymbol_comp P.property Q.property x ξ

end TauCeti
