/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Dual.Lemmas

import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# A finite positive-index coefficient cutoff

If a linear map `P` has finite-dimensional kernel and a family of coefficient functionals
`C j n`, `n > 0`, separates that kernel, then finitely many of them, namely those with
`n ≤ L` for a single cutoff `L`, already separate all vectors together with `P`. This gives a
finite injective key consisting of the principal data `P F` and finitely many coefficients.

The map `positiveCoefficientKey` bundles these data as a linear map.  The existence theorem
`exists_positiveCoefficientKey_injective` makes the key directly usable by consumers, while
`finrank_le_of_positive_coefficients_separate_ker` records the resulting dimension bound when
the principal target and the component set are finite.

This is pure linear algebra: the general finite-subfamily statement is
`Module.Dual.exists_finset_forall_eq_of_separating_ker`, and the theorem here is its cutoff
specialization for a family indexed by a component and a positive natural number. No
modular-form carrier, coefficient dictionary or finite-kernel instance is constructed.
-/

@[expose] public section

namespace TauCeti.PrincipalPartsOfVectorValuedModularForms

/-- The principal data together with all positive coefficient coordinates up to `L`.

The coordinate indexed by `n : Fin L` is coefficient `n + 1`, so `L = 0` gives no additional
coordinates and every retained coefficient has strictly positive index. -/
def positiveCoefficientKey
    {𝕜 V U ι : Type*} [Semiring 𝕜]
    [AddCommMonoid V] [Module 𝕜 V]
    [AddCommMonoid U] [Module 𝕜 U]
    (P : V →ₗ[𝕜] U) (C : ι → ℕ → V →ₗ[𝕜] 𝕜) (L : ℕ) :
    V →ₗ[𝕜] U × (ι → Fin L → 𝕜) :=
  P.prod (LinearMap.pi fun j ↦ LinearMap.pi fun n ↦ C j ((n : ℕ) + 1))

@[simp]
theorem positiveCoefficientKey_apply
    {𝕜 V U ι : Type*} [Semiring 𝕜]
    [AddCommMonoid V] [Module 𝕜 V]
    [AddCommMonoid U] [Module 𝕜 U]
    (P : V →ₗ[𝕜] U) (C : ι → ℕ → V →ₗ[𝕜] 𝕜) (L : ℕ) (F : V) :
    positiveCoefficientKey P C L F =
      (P F, fun j (n : Fin L) ↦ C j ((n : ℕ) + 1) F) :=
  rfl

/-- A finite cutoff of positive-index coefficients separates. If the kernel of `P` is
finite-dimensional and the coefficients `C j n` at positive indices `n` jointly vanish only at
`0` on that kernel, then there is a single `L : ℕ` such that two vectors with the same image
under `P` and the same coefficients `C j n` for all `0 < n ≤ L` are equal.

Here "positive" refers to the index `n > 0`, not to the sign of a coefficient value, and the
finiteness assumption is finite-dimensionality of `LinearMap.ker P`. The ambient space need not
be finite-dimensional, and the component index type is arbitrary. The statement asserts that
some cutoff exists; it computes none, and it supplies no coefficient dictionary. -/
theorem exists_positive_coefficient_cutoff
    {𝕜 V U ι : Type*} [Field 𝕜]
    [AddCommGroup V] [Module 𝕜 V]
    [AddCommGroup U] [Module 𝕜 U]
    (P : V →ₗ[𝕜] U)
    [FiniteDimensional 𝕜 (LinearMap.ker P)]
    (C : ι → ℕ → V →ₗ[𝕜] 𝕜)
    (hsep : ∀ F : V, P F = 0 →
      (∀ (j : ι) (n : ℕ), 0 < n → C j n F = 0) → F = 0) :
    ∃ L : ℕ, ∀ F G : V, P F = P G →
      (∀ (j : ι) (n : ℕ), 0 < n → n ≤ L → C j n F = C j n G) →
      F = G := by
  classical
  obtain ⟨s, hs⟩ := Module.Dual.exists_finset_forall_eq_of_separating_ker P
    (fun i : ι × {n : ℕ // 0 < n} ↦ C i.fst i.snd.val)
    (fun F hP hC ↦ hsep F hP fun j n hn ↦ hC (j, ⟨n, hn⟩))
  refine ⟨s.sup fun i ↦ i.snd.val, fun F G hP hC ↦ hs F G hP fun i hi ↦ ?_⟩
  exact hC i.fst i.snd.val i.snd.property (Finset.le_sup (f := fun j ↦ j.snd.val) hi)

/-- Finitely many initial positive coefficients, together with the principal data, give an
injective linear key whenever all positive coefficients separate the kernel of the principal
map. -/
theorem exists_positiveCoefficientKey_injective
    {𝕜 V U ι : Type*} [Field 𝕜]
    [AddCommGroup V] [Module 𝕜 V]
    [AddCommGroup U] [Module 𝕜 U]
    (P : V →ₗ[𝕜] U)
    [FiniteDimensional 𝕜 (LinearMap.ker P)]
    (C : ι → ℕ → V →ₗ[𝕜] 𝕜)
    (hsep : ∀ F : V, P F = 0 →
      (∀ (j : ι) (n : ℕ), 0 < n → C j n F = 0) → F = 0) :
    ∃ L : ℕ, Function.Injective (positiveCoefficientKey P C L) := by
  obtain ⟨L, hL⟩ := exists_positive_coefficient_cutoff P C hsep
  refine ⟨L, fun F G hFG ↦ hL F G (congrArg Prod.fst hFG) fun j n hn hnL ↦ ?_⟩
  have hn' : n - 1 < L := by omega
  have hcoord := congrFun (congrFun (congrArg Prod.snd hFG) j) ⟨n - 1, hn'⟩
  simpa [positiveCoefficientKey, Nat.sub_add_cancel hn] using hcoord

/-- If the principal target and the component family are finite, separation by all positive
coefficients makes the source finite-dimensional.  Its dimension is bounded by the principal
target dimension plus the number of retained positive coefficient coordinates. -/
theorem finrank_le_of_positive_coefficients_separate_ker
    {𝕜 V U ι : Type*} [Field 𝕜]
    [AddCommGroup V] [Module 𝕜 V]
    [AddCommGroup U] [Module 𝕜 U] [FiniteDimensional 𝕜 U]
    [Fintype ι]
    (P : V →ₗ[𝕜] U)
    [FiniteDimensional 𝕜 (LinearMap.ker P)]
    (C : ι → ℕ → V →ₗ[𝕜] 𝕜)
    (hsep : ∀ F : V, P F = 0 →
      (∀ (j : ι) (n : ℕ), 0 < n → C j n F = 0) → F = 0) :
    ∃ L : ℕ, FiniteDimensional 𝕜 V ∧
      Module.finrank 𝕜 V ≤ Module.finrank 𝕜 U + Fintype.card ι * L := by
  obtain ⟨L, hL⟩ := exists_positiveCoefficientKey_injective P C hsep
  let _ : FiniteDimensional 𝕜 V := FiniteDimensional.of_injective _ hL
  refine ⟨L, inferInstance, (LinearMap.finrank_le_finrank_of_injective hL).trans_eq ?_⟩
  simp [Module.finrank_prod, Module.finrank_pi_fintype]

end TauCeti.PrincipalPartsOfVectorValuedModularForms
