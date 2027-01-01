/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.FilteredAlgebra
import TauCeti.Analysis.Pseudodifferential.Manifold.Composition
import TauCeti.Analysis.Pseudodifferential.Manifold.SymbolQuantization
import TauCeti.RingTheory.GradedAlgebra.Basic

/-!
# Full symbols of a given order and their principal symbols

Let `M` be a manifold modelled on `ℝⁿ`. The full symbols `S^m = Ψ^m / Ψ^{-∞}` of the classical
pseudodifferential operators of real order `m` on the complex-valued smooth functions on `M` are
submodules of the full symbol algebra `Ψ^ℝ / Ψ^{-∞}` (`TauCeti.ClassicalFullSymbolAlgebra`). This
file studies them and their principal symbols.

* **The full symbols of order `m`.** The submodules `S^m` (`TauCeti.classicalFullSymbolsOfOrder`)
  multiply by adding the orders, and `S^(m - k) ⊆ S^m` for `k ∈ ℕ`
  (`TauCeti.classicalFullSymbolsOfOrder_le`). The full symbol map `Ψ^m → S^m`
  (`TauCeti.classicalFullSymbolLinearMap`) is surjective with kernel `Ψ^{-∞}`.
* **The principal symbol sequence.** The principal symbol descends to `S^m`
  (`TauCeti.classicalFullSymbolPrincipalSymbol`) and is multiplicative
  (`TauCeti.classicalFullSymbolPrincipalSymbol_mul`). On a σ-compact manifold
  `0 → S^(m - 1) → S^m → S^m_hom(T*M \ 0) → 0` is exact
  (`TauCeti.mem_ker_classicalFullSymbolPrincipalSymbol_iff`,
  `TauCeti.classicalFullSymbolPrincipalSymbol_surjective`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
* R. Melrose, *Introduction to Microlocal Analysis*, §5.3, Propositions 5.1 and 5.2 (the
  filtered algebra of pseudodifferential operators on a manifold and its principal symbol
  sequence).
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {m : ℝ}

/-! ### The full symbols of order `m` -/

variable (n M) in
/-- The **full symbols of order `m`**, `S^m = Ψ^m / Ψ^{-∞}`: the classes modulo order `-∞` of the
classical operators of real order `m` on `M`. -/
def classicalFullSymbolsOfOrder (m : ℝ) : Submodule ℂ (ClassicalFullSymbolAlgebra n M) :=
  ((classicalPseudodifferentialOperators m).comap
    (classicalPseudodifferentialRealOrderAlgebra n M).val.toLinearMap).map
      (classicalFullSymbol n M).toLinearMap

theorem mem_classicalFullSymbolsOfOrder_iff {a : ClassicalFullSymbolAlgebra n M} :
    a ∈ classicalFullSymbolsOfOrder n M m ↔
      ∃ P : classicalPseudodifferentialRealOrderAlgebra n M,
        P.val ∈ classicalPseudodifferentialOperators m ∧ classicalFullSymbol n M P = a :=
  Iff.rfl

/-- **The full symbol detects the order.** -/
@[simp]
theorem classicalFullSymbol_mem_fullSymbolsOfOrder_iff
    {P : classicalPseudodifferentialRealOrderAlgebra n M} :
    classicalFullSymbol n M P ∈ classicalFullSymbolsOfOrder n M m ↔
      P.val ∈ classicalPseudodifferentialOperators m :=
  classicalFullSymbol_mem_map_comap_iff
    (smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators m)

/-- Full symbols of order `m - k`, `k ∈ ℕ`, have order `m`. -/
theorem classicalFullSymbolsOfOrder_le {m' : ℝ} (k : ℕ) (hk : m' = m - k) :
    classicalFullSymbolsOfOrder n M m' ≤ classicalFullSymbolsOfOrder n M m :=
  Submodule.map_mono (Submodule.comap_mono (classicalPseudodifferentialOperators_le k hk))

/-- Full symbols of orders `m` and `m'` multiply to a full symbol of order `m + m'`. -/
instance instGradedMonoidClassicalFullSymbolsOfOrder :
    SetLike.GradedMonoid (classicalFullSymbolsOfOrder n M) :=
  haveI := GradedAlgebra.gradedMonoid_comap
    (classicalPseudodifferentialOperators (n := n) (M := M))
      (classicalPseudodifferentialRealOrderAlgebra n M).val
  GradedAlgebra.gradedMonoid_map _ (classicalFullSymbol n M)

variable (n M m) in
/-- The full symbol map `Ψ^m → S^m` on the operators of order `m`. -/
def classicalFullSymbolLinearMap :
    classicalPseudodifferentialOperators (n := n) (M := M) m →ₗ[ℂ]
      classicalFullSymbolsOfOrder n M m :=
  ((classicalFullSymbol n M).toLinearMap ∘ₗ
    Submodule.inclusion
      (p' := Subalgebra.toSubmodule (classicalPseudodifferentialRealOrderAlgebra n M))
      fun _ hP ↦ mem_classicalPseudodifferentialRealOrderAlgebra_of_mem hP).codRestrict
    _ fun P ↦ classicalFullSymbol_mem_fullSymbolsOfOrder_iff.2 P.property

@[simp]
theorem coe_classicalFullSymbolLinearMap_apply
    (P : classicalPseudodifferentialOperators (n := n) (M := M) m) :
    (classicalFullSymbolLinearMap n M m P : ClassicalFullSymbolAlgebra n M) =
      classicalFullSymbol n M
        ⟨P.val, mem_classicalPseudodifferentialRealOrderAlgebra_of_mem P.property⟩ :=
  (rfl)

theorem classicalFullSymbolLinearMap_surjective :
    Function.Surjective (classicalFullSymbolLinearMap n M m) := by
  rintro ⟨_, P, hP, rfl⟩
  exact ⟨⟨P.val, hP⟩, Subtype.ext (coe_classicalFullSymbolLinearMap_apply _)⟩

/-- **The full symbol of order `m` vanishes exactly on the operators of order `-∞`.** -/
theorem classicalFullSymbolLinearMap_eq_zero_iff
    {P : classicalPseudodifferentialOperators (n := n) (M := M) m} :
    classicalFullSymbolLinearMap n M m P = 0 ↔ P.val ∈ smoothingPseudodifferentialOperators := by
  rw [← Submodule.coe_eq_zero, coe_classicalFullSymbolLinearMap_apply,
    classicalFullSymbol_eq_zero_iff]

/-- The principal symbol map vanishes on the operators whose full symbol vanishes. -/
private theorem ker_classicalFullSymbolLinearMap_le :
    LinearMap.ker (classicalFullSymbolLinearMap n M m) ≤
      LinearMap.ker (classicalPrincipalSymbolLinearMap n M m) := by
  intro P hP
  rw [LinearMap.mem_ker, classicalFullSymbolLinearMap_eq_zero_iff] at hP
  rw [ker_classicalPrincipalSymbolLinearMap]
  exact smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators _ hP

/-! ### The principal symbol sequence -/

variable (n M m) in
/-- The **principal symbol of a full symbol of order `m`**: the map `S^m → S^m_hom(T*M \ 0)` induced
by the principal symbol of the operators of order `m`. -/
def classicalFullSymbolPrincipalSymbol :
    classicalFullSymbolsOfOrder n M m →ₗ[ℂ] homogeneousCotangentSymbols n M m :=
  -- The modules are given explicitly: inferring them from the arguments is very slow.
  LinearMap.liftOfSurjective (M := classicalPseudodifferentialOperators (n := n) (M := M) m)
    (M₂ := classicalFullSymbolsOfOrder n M m) (f := classicalFullSymbolLinearMap n M m)
    classicalFullSymbolLinearMap_surjective
    ⟨classicalPrincipalSymbolLinearMap n M m, ker_classicalFullSymbolLinearMap_le⟩

/-- The principal symbol of the full symbol of `P` is the principal symbol of `P`. -/
@[simp]
theorem classicalFullSymbolPrincipalSymbol_classicalFullSymbolLinearMap
    (P : classicalPseudodifferentialOperators (n := n) (M := M) m) :
    classicalFullSymbolPrincipalSymbol n M m (classicalFullSymbolLinearMap n M m P) =
      classicalPrincipalSymbolLinearMap n M m P :=
  LinearMap.equivOfSurjective_apply _ _

/-- **Exactness in the middle.** The full symbols of order `m` with vanishing principal symbol are
the full symbols of order `m - 1`. -/
theorem mem_ker_classicalFullSymbolPrincipalSymbol_iff {a : classicalFullSymbolsOfOrder n M m} :
    a ∈ LinearMap.ker (classicalFullSymbolPrincipalSymbol n M m) ↔
      a.val ∈ classicalFullSymbolsOfOrder n M (m - 1) := by
  obtain ⟨P, rfl⟩ := classicalFullSymbolLinearMap_surjective a
  rw [LinearMap.mem_ker, classicalFullSymbolPrincipalSymbol_classicalFullSymbolLinearMap,
    ← LinearMap.mem_ker, ker_classicalPrincipalSymbolLinearMap, Submodule.mem_comap,
    Submodule.subtype_apply, coe_classicalFullSymbolLinearMap_apply,
    classicalFullSymbol_mem_fullSymbolsOfOrder_iff]

/-- **Exactness on the right.** On a σ-compact manifold every smooth homogeneous function of degree
`m` on the cotangent bundle is the principal symbol of a full symbol of order `m`. -/
theorem classicalFullSymbolPrincipalSymbol_surjective [SigmaCompactSpace M] :
    Function.Surjective (classicalFullSymbolPrincipalSymbol n M m) := by
  intro σ
  obtain ⟨P, rfl⟩ := classicalPrincipalSymbolLinearMap_surjective σ
  exact ⟨_, classicalFullSymbolPrincipalSymbol_classicalFullSymbolLinearMap P⟩

/-- **The principal symbol is multiplicative**: for full symbols `a` of order `m` and `b` of order
`m'`, `σ_{m + m'}(a b)(x, ξ) = σ_m(a)(x, ξ) σ_{m'}(b)(x, ξ)`. -/
theorem classicalFullSymbolPrincipalSymbol_mul {m' : ℝ} (a : classicalFullSymbolsOfOrder n M m)
    (b : classicalFullSymbolsOfOrder n M m') (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    (classicalFullSymbolPrincipalSymbol n M (m + m')
      ⟨a.val * b.val, SetLike.mul_mem_graded a.property b.property⟩).val x ξ =
        (classicalFullSymbolPrincipalSymbol n M m a).val x ξ *
          (classicalFullSymbolPrincipalSymbol n M m' b).val x ξ := by
  obtain ⟨P, rfl⟩ := classicalFullSymbolLinearMap_surjective a
  obtain ⟨Q, rfl⟩ := classicalFullSymbolLinearMap_surjective b
  have h : (⟨_, SetLike.mul_mem_graded (classicalFullSymbolLinearMap n M m P).property
      (classicalFullSymbolLinearMap n M m' Q).property⟩ :
        classicalFullSymbolsOfOrder n M (m + m')) =
      classicalFullSymbolLinearMap n M (m + m') ⟨P.val ∘ₗ Q.val,
        comp_mem_classicalPseudodifferentialOperators P.property Q.property⟩ := by
    refine Subtype.ext ?_
    simp only [coe_classicalFullSymbolLinearMap_apply, ← map_mul, MulMemClass.mk_mul_mk,
      Module.End.mul_eq_comp]
  rw [h]
  simp only [classicalFullSymbolPrincipalSymbol_classicalFullSymbolLinearMap,
    coe_classicalPrincipalSymbolLinearMap_apply]
  exact classicalPrincipalSymbol_comp P.property Q.property x ξ

end TauCeti
