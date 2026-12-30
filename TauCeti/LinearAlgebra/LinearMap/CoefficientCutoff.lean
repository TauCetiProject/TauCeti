/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Prod

import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# A finite positive-index coefficient cutoff

If a linear map `P` has finite-dimensional kernel and the coefficients `C j n` at positive
indices separate that kernel, `exists_positive_coefficient_cutoff` finds one cutoff `L`
such that the coefficients with `0 < n ≤ L`, together with `P`, separate all vectors.

The map `positiveCoefficientKey` bundles these data as a linear map.
`exists_positiveCoefficientKey_injective` gives an injective key at some cutoff. The key has
finitely many coefficient coordinates when the component type is finite. At an injective cutoff,
the retained coefficients of any linearly independent family in the kernel, such as a basis, are
linearly independent (`linearIndependent_of_positiveCoefficientKey_injective`).
`finiteDimensional_and_finrank_le_of_positiveCoefficientKey_injective` gives the dimension bound
at a specified injective cutoff when the principal target is finite-dimensional and the component
type is finite.
-/

public section

namespace LinearMap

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
    P.positiveCoefficientKey C L F =
      (P F, fun j (n : Fin L) ↦ C j ((n : ℕ) + 1) F) :=
  (rfl)

/-- Two keys at the same cutoff agree exactly when the principal data and every coefficient
at a positive index at most the cutoff agree. -/
theorem positiveCoefficientKey_eq_iff
    {𝕜 V U ι : Type*} [Semiring 𝕜]
    [AddCommMonoid V] [Module 𝕜 V]
    [AddCommMonoid U] [Module 𝕜 U]
    (P : V →ₗ[𝕜] U) (C : ι → ℕ → V →ₗ[𝕜] 𝕜) (L : ℕ) {F G : V} :
    P.positiveCoefficientKey C L F = P.positiveCoefficientKey C L G ↔
      P F = P G ∧ ∀ j n, 0 < n → n ≤ L → C j n F = C j n G := by
  simp only [P.positiveCoefficientKey_apply, Prod.mk.injEq]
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
  classical
  -- Specialize the finite-subfamily theorem to the family indexed by a component and a positive
  -- natural number, then take the cutoff to be the largest index in the finite set it returns.
  obtain ⟨s, hs⟩ := Module.Dual.exists_finset_forall_eq_of_separating_ker P
    (fun i : ι × {n : ℕ // 0 < n} ↦ C i.fst i.snd.val)
    (fun F hP hC ↦ hsep F hP fun j n hn ↦ hC (j, ⟨n, hn⟩))
  refine ⟨s.sup fun i ↦ i.snd.val, fun F G hP hC ↦ hs F G hP fun i hi ↦ ?_⟩
  exact hC i.fst i.snd.val i.snd.property (Finset.le_sup (f := fun j ↦ j.snd.val) hi)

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
    ∃ L : ℕ, Function.Injective (P.positiveCoefficientKey C L) := by
  obtain ⟨L, hL⟩ := P.exists_positive_coefficient_cutoff C hsep
  refine ⟨L, fun F G hFG ↦ ?_⟩
  obtain ⟨hP, hC⟩ := (P.positiveCoefficientKey_eq_iff C L).mp hFG
  exact hL F G hP hC

/-- If the key at cutoff `L` is injective, then for every linearly independent family `v` in the
kernel of `P`, for instance a basis, the columns `b ↦ (C j (n + 1) (v b))_(j, n < L)` are linearly
independent: the matrix of retained coefficients of a kernel basis has full column rank. -/
theorem linearIndependent_of_positiveCoefficientKey_injective
    {𝕜 V U ι β : Type*} [Semiring 𝕜]
    [AddCommMonoid V] [Module 𝕜 V]
    [AddCommMonoid U] [Module 𝕜 U]
    (P : V →ₗ[𝕜] U) (C : ι → ℕ → V →ₗ[𝕜] 𝕜) {L : ℕ}
    (hL : Function.Injective (P.positiveCoefficientKey C L))
    {v : β → LinearMap.ker P} (hv : LinearIndependent 𝕜 v) :
    LinearIndependent 𝕜 fun b j (n : Fin L) ↦ C j ((n : ℕ) + 1) (v b) := by
  let f : LinearMap.ker P →ₗ[𝕜] ι → Fin L → 𝕜 :=
    LinearMap.snd 𝕜 U _ ∘ₗ P.positiveCoefficientKey C L ∘ₗ (LinearMap.ker P).subtype
  -- On the kernel the principal coordinate vanishes, so `f` carries all of the key.
  have hf : Function.Injective f := fun G G' h ↦
    Subtype.ext <| hL <| Prod.ext
      (by simp [LinearMap.mem_ker.mp G.property, LinearMap.mem_ker.mp G'.property])
      (by simpa [f] using h)
  -- The images `f (v b)` are exactly the stated coefficient columns.
  have hfv : f ∘ v = fun b j (n : Fin L) ↦ C j ((n : ℕ) + 1) (v b) := by
    funext b
    simp [f]
  rw [← hfv]
  exact hv.map_injOn f hf.injOn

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
    (L : ℕ) (hL : Function.Injective (P.positiveCoefficientKey C L)) :
    FiniteDimensional 𝕜 V ∧
      Module.finrank 𝕜 V ≤ Module.finrank 𝕜 U + Fintype.card ι * L := by
  let _ : FiniteDimensional 𝕜 V := FiniteDimensional.of_injective _ hL
  refine ⟨inferInstance, (LinearMap.finrank_le_finrank_of_injective hL).trans_eq ?_⟩
  simp [Module.finrank_prod, Module.finrank_pi_fintype]

end LinearMap
