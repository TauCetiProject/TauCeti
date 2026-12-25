/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Dual.Lemmas

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Artinian.Module

/-!
# A finite positive-index coefficient cutoff

If a linear map `P` has finite-dimensional kernel and the coefficients `C j n` at positive
indices separate that kernel, `exists_positive_coefficient_cutoff` finds one cutoff `L`
such that the coefficients with `0 < n ≤ L`, together with `P`, separate all vectors.

The map `positiveCoefficientKey` bundles these data as a linear map.
`exists_positiveCoefficientKey_injective` gives an injective key at some cutoff. The key has
finitely many coefficient coordinates when the component type is finite.
`finiteDimensional_and_finrank_le_of_positiveCoefficientKey_injective` gives the dimension bound
at a specified injective cutoff when the principal target is finite-dimensional and the component
type is finite.

The cutoff uses stabilization of the descending submodules of the kernel obtained by
requiring successively more coefficients to vanish.
-/

public section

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
  (rfl)

/-- Two keys at the same cutoff agree exactly when the principal data and every coefficient
at a positive index at most the cutoff agree. -/
theorem positiveCoefficientKey_eq_iff
    {𝕜 V U ι : Type*} [Semiring 𝕜]
    [AddCommMonoid V] [Module 𝕜 V]
    [AddCommMonoid U] [Module 𝕜 U]
    (P : V →ₗ[𝕜] U) (C : ι → ℕ → V →ₗ[𝕜] 𝕜) (L : ℕ) {F G : V} :
    positiveCoefficientKey P C L F = positiveCoefficientKey P C L G ↔
      P F = P G ∧ ∀ j n, 0 < n → n ≤ L → C j n F = C j n G := by
  simp only [positiveCoefficientKey_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨hP, hC⟩
    refine ⟨hP, fun j n hn hnL ↦ ?_⟩
    have hi : n - 1 < L := by omega
    simpa only [Nat.sub_add_cancel hn] using congrFun (congrFun hC j) ⟨n - 1, hi⟩
  · rintro ⟨hP, hC⟩
    exact ⟨hP, funext fun j ↦ funext fun n ↦ hC j (n.val + 1) (Nat.succ_pos _) n.isLt⟩

/-- A finite cutoff of positive-index coefficients separates. If the kernel of `P` is
finite-dimensional and the coefficients `C j n` at positive indices `n` jointly vanish only at
`0` on that kernel, then there is a single `L : ℕ` such that two vectors with the same image
under `P` and the same coefficients `C j n` for all `0 < n ≤ L` are equal.

Here "positive" refers to the index `n > 0`, not to the sign of a coefficient value, and the
finiteness assumption is finite-dimensionality of `LinearMap.ker P`. The ambient space need not
be finite-dimensional, and the component index type is arbitrary. The statement asserts that
some cutoff exists; it computes none, and it supplies no coefficient dictionary. -/
theorem exists_positive_coefficient_cutoff
    {𝕜 V U ι : Type*} [DivisionRing 𝕜]
    [AddCommGroup V] [Module 𝕜 V]
    [AddCommMonoid U] [Module 𝕜 U]
    (P : V →ₗ[𝕜] U)
    [FiniteDimensional 𝕜 (LinearMap.ker P)]
    (C : ι → ℕ → V →ₗ[𝕜] 𝕜)
    (hsep : ∀ F : V, P F = 0 →
      (∀ (j : ι) (n : ℕ), 0 < n → C j n F = 0) → F = 0) :
    ∃ L : ℕ, ∀ F G : V, P F = P G →
      (∀ (j : ι) (n : ℕ), 0 < n → n ≤ L → C j n F = C j n G) →
      F = G := by
  let W := LinearMap.ker P
  let K (L : ℕ) : Submodule 𝕜 W :=
    ⨅ (j : ι) (n : ℕ) (_ : 0 < n) (_ : n ≤ L), LinearMap.ker ((C j n).domRestrict W)
  have hmem (L : ℕ) (x : W) :
      x ∈ K L ↔ ∀ j n, 0 < n → n ≤ L → C j n x.val = 0 := by
    simp [K, Submodule.mem_iInf]
  have hanti : Antitone K :=
    fun a b hab x hx ↦ (hmem a x).mpr fun j n hn hna ↦ (hmem b x).mp hx j n hn (hna.trans hab)
  obtain ⟨L, hL⟩ := IsArtinian.monotone_stabilizes
    (R := 𝕜) (M := W) ⟨fun n ↦ OrderDual.toDual (K n), hanti⟩
  refine ⟨L, fun F G hP hC ↦ sub_eq_zero.mp ?_⟩
  have hdiff : P (F - G) = 0 := by
    rw [sub_eq_add_neg, map_add, hP, ← map_add, add_neg_cancel, map_zero]
  let x : W := ⟨F - G, LinearMap.mem_ker.mpr hdiff⟩
  have hx : x ∈ K L := (hmem L x).mpr fun j n hn hnL ↦ by
    simp [x, map_sub, hC j n hn hnL]
  refine hsep (F - G) hdiff fun j n hn ↦ ?_
  have heq : K L = K (max L n) := hL (max L n) (le_max_left _ _)
  exact (hmem (max L n) x).mp (heq ▸ hx) j n hn (le_max_right _ _)

/-- If the kernel of `P` is finite-dimensional and the positive-index coefficients separate it,
then the augmented key is injective at some cutoff. When the component type is finite, the key
has finitely many coefficient coordinates. -/
theorem exists_positiveCoefficientKey_injective
    {𝕜 V U ι : Type*} [DivisionRing 𝕜]
    [AddCommGroup V] [Module 𝕜 V]
    [AddCommMonoid U] [Module 𝕜 U]
    (P : V →ₗ[𝕜] U)
    [FiniteDimensional 𝕜 (LinearMap.ker P)]
    (C : ι → ℕ → V →ₗ[𝕜] 𝕜)
    (hsep : ∀ F : V, P F = 0 →
      (∀ (j : ι) (n : ℕ), 0 < n → C j n F = 0) → F = 0) :
    ∃ L : ℕ, Function.Injective (positiveCoefficientKey P C L) := by
  obtain ⟨L, hL⟩ := exists_positive_coefficient_cutoff P C hsep
  refine ⟨L, fun F G hFG ↦ ?_⟩
  obtain ⟨hP, hC⟩ := (positiveCoefficientKey_eq_iff P C L).mp hFG
  exact hL F G hP hC

/-- If the positive coefficient key at cutoff `L` is injective, the principal target is
finite-dimensional, and the component type is finite, then the source is finite-dimensional.
Its dimension is bounded by
the principal target dimension plus the number of coefficient coordinates retained by that same
key. -/
theorem finiteDimensional_and_finrank_le_of_positiveCoefficientKey_injective
    {𝕜 V U ι : Type*} [DivisionRing 𝕜]
    [AddCommGroup V] [Module 𝕜 V]
    [AddCommGroup U] [Module 𝕜 U] [FiniteDimensional 𝕜 U]
    [Fintype ι]
    (P : V →ₗ[𝕜] U)
    (C : ι → ℕ → V →ₗ[𝕜] 𝕜)
    (L : ℕ) (hL : Function.Injective (positiveCoefficientKey P C L)) :
    FiniteDimensional 𝕜 V ∧
      Module.finrank 𝕜 V ≤ Module.finrank 𝕜 U + Fintype.card ι * L := by
  let _ : FiniteDimensional 𝕜 V := FiniteDimensional.of_injective _ hL
  refine ⟨inferInstance, (LinearMap.finrank_le_finrank_of_injective hL).trans_eq ?_⟩
  simp [Module.finrank_prod, Module.finrank_pi_fintype]

end TauCeti.PrincipalPartsOfVectorValuedModularForms
