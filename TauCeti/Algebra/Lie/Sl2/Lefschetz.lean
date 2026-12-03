/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import TauCeti.Algebra.Lie.Sl2.Associative
import TauCeti.LinearAlgebra.Eigenspace.Anticommute

/-!
# Powers of the raising operator between opposite eigenspaces

Let `H`, `E`, `F` be endomorphisms of a finite-dimensional vector space `M` over a field `K` of
characteristic zero satisfying the `sl₂` relations for the ring commutator,

```text
H * E - E * H = 2 • E,   H * F - F * H = -(2 • F),   E * F - F * E = H.
```

Write `M_μ` for the `μ`-eigenspace of `H`. This file proves that for every `k : ℕ` the power
`E ^ k` maps `M_(-k)` bijectively onto `M_k`, and dually that `F ^ k` maps `M_k` bijectively onto
`M_(-k)`. This is the linear-algebraic form of the hard Lefschetz property of an `sl₂`-module.
It is the input that turns a pair of raising and lowering operators on a graded order, whose
commutator acts on each level by a scalar, into bijections between opposite levels, as in
Stanley's and Proctor's proofs of the Sperner property.

No decomposition of `M` into irreducible modules is used, and `H` may be zero. The argument
rests on the commutation formula `F * E ^ (j + 1) = E ^ (j + 1) * F - (j + 1) • (E ^ j * (H + j))`
(`TauCeti.Sl2.f_mul_e_pow_succ`). If `v ∈ M_(-k)` and `E ^ (j + 1) v = 0` with `j < k`, applying
the formula to `v` and then `E` gives `E ^ (j + 2) (F v) = 0`, where `F v ∈ M_(-k-2)`. Since `M` is
finite-dimensional, `M_(-k)` vanishes for large `k`, so by downward induction on `k` the vector
`F v` vanishes, and then `(j + 1) (j - k) • E ^ j v = 0` gives `E ^ j v = 0`. Hence `E ^ j` is
injective on `M_(-k)` for every `j ≤ k`. The triple `(-H, F, E)` satisfies the same relations, so
`F ^ k` is injective on `M_k`; the two eigenspaces therefore have the same dimension, and the
injection `E ^ k : M_(-k) → M_k` is a bijection.

The eigenspace shifts hold over any commutative ring, and the injectivity statements for a finite
torsion-free module over a domain of characteristic zero. Bijectivity needs more: over `ℤ`, on the
quadratic forms `ℤ x² ⊕ ℤ xy ⊕ ℤ y²` with `E = x ∂/∂y` and `F = y ∂/∂x`, the map
`E ^ 2 : ℤ y² → ℤ x²` is multiplication by `2`.

## Main results

* `TauCeti.Sl2.e_pow_apply_mem_eigenspace` and `TauCeti.Sl2.f_pow_apply_mem_eigenspace`:
  `E ^ j` maps `M_μ` into `M_(μ + 2j)` and `F ^ j` maps it into `M_(μ - 2j)`.
* `TauCeti.Sl2.injOn_e_pow_eigenspace_neg`: `E ^ j` is injective on `M_(-k)` for `j ≤ k`.
* `TauCeti.Sl2.injOn_f_pow_eigenspace`: `F ^ j` is injective on `M_k` for `j ≤ k`.
* `TauCeti.Sl2.bijOn_e_pow_eigenspace_neg`: `E ^ k` maps `M_(-k)` bijectively onto `M_k`.
* `TauCeti.Sl2.bijOn_f_pow_eigenspace`: `F ^ k` maps `M_k` bijectively onto `M_(-k)`.

## References

* R. A. Proctor, *Representations of sl(2, ℂ) on posets and the Sperner property*, SIAM J.
  Algebraic Discrete Methods 3 (1982), 275–280.
* R. P. Stanley, *Algebraic Combinatorics: Walks, Trees, Tableaux, and More*, Springer, 2013,
  Chapter 4.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §7.2.
-/

public section

namespace TauCeti

namespace Sl2

open Module Module.End

variable {M : Type*} [AddCommGroup M]

section CommRing

variable {R : Type*} [CommRing R] [Module R M] {H E F : Module.End R M}

/-- A power `E ^ j` of the raising operator maps the `μ`-eigenspace of the Cartan element into its
`(μ + 2j)`-eigenspace. -/
theorem e_pow_apply_mem_eigenspace (hhe : H * E - E * H = 2 • E) {μ : R} {v : M}
    (hv : v ∈ H.eigenspace μ) (j : ℕ) : (E ^ j) v ∈ H.eigenspace (μ + 2 * j) := by
  rw [mem_eigenspace_iff] at hv ⊢
  have h := congr($(h_mul_e_pow hhe j) v)
  simp only [mul_apply_eq_comp, LinearMap.add_apply, natCast_apply_eq_smul, ofNat_apply, hv] at h
  rw [h, ← map_smul]
  congr 1
  module

/-- A power `F ^ j` of the lowering operator maps the `μ`-eigenspace of the Cartan element into its
`(μ - 2j)`-eigenspace. -/
theorem f_pow_apply_mem_eigenspace (hhf : H * F - F * H = -(2 • F)) {μ : R} {v : M}
    (hv : v ∈ H.eigenspace μ) (j : ℕ) : (F ^ j) v ∈ H.eigenspace (μ - 2 * j) := by
  rw [mem_eigenspace_iff] at hv ⊢
  have h := congr($(h_mul_f_pow hhf j) v)
  simp only [mul_apply_eq_comp, LinearMap.sub_apply, natCast_apply_eq_smul, ofNat_apply, hv] at h
  rw [h, ← map_smul]
  congr 1
  module

/-- The triple `(-H, F, E)` satisfies the `sl₂` relations whenever `(H, E, F)` does. -/
private theorem neg_sl2_relations (hhe : H * E - E * H = 2 • E)
    (hhf : H * F - F * H = -(2 • F)) (hef : E * F - F * E = H) :
    -H * F - F * -H = 2 • F ∧ -H * E - E * -H = -(2 • E) ∧ F * E - E * F = -H := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← neg_neg (2 • F), ← hhf]; noncomm_ring
  · rw [← hhe]; noncomm_ring
  · rw [← hef]; noncomm_ring

variable [IsDomain R] [CharZero R] [IsTorsionFree R M] [Module.Finite R M]

/-- For `j ≤ k`, the power `E ^ j` of the raising operator is injective on the `(-k)`-eigenspace of
the Cartan element. -/
theorem injOn_e_pow_eigenspace_neg (hhe : H * E - E * H = 2 • E)
    (hhf : H * F - F * H = -(2 • F)) (hef : E * F - F * E = H) {j k : ℕ} (hjk : j ≤ k) :
    Set.InjOn (E ^ j) (H.eigenspace (-(k : R))) := by
  -- Only finitely many eigenvalues: the eigenspaces at `-n` vanish for `N ≤ n`.
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → H.eigenspace (-(n : R)) = ⊥ := by
    obtain ⟨N, hN⟩ := (H.finite_hasEigenvalue.preimage (f := fun n : ℕ ↦ -(n : R))
      fun a _ b _ hab ↦ by simpa using hab).bddAbove
    exact ⟨N + 1, fun n hn ↦ not_not.mp fun hne ↦ by
      have := hN (hasEigenvalue_iff.mpr hne); omega⟩
  -- Downward induction on `k`, where `d` bounds the distance from `k` up to `N`, and inside it
  -- induction on `j`.
  suffices key : ∀ d k : ℕ, N ≤ k + d → ∀ v ∈ H.eigenspace (-(k : R)), ∀ j ≤ k,
      (E ^ j) v = 0 → v = 0 by
    rw [← LinearMap.disjoint_ker_iff_injOn, Submodule.disjoint_def]
    exact fun v hv hv' ↦ key N k (by omega) v hv j hjk hv'
  intro d
  induction d with
  | zero =>
    intro k hk v hv _ _ _
    rwa [hN k (by omega), Submodule.mem_bot] at hv
  | succ d ih =>
    intro k hk v hv j hj hjv
    induction j with
    | zero => simpa using hjv
    | succ j ihj =>
      have hFv : F v ∈ H.eigenspace (-((k + 2 : ℕ) : R)) := by
        convert f_pow_apply_mem_eigenspace hhf hv 1 using 2 <;> simp; ring
      -- Apply `F * E ^ (j + 1) = E ^ (j + 1) * F - (j + 1) • (E ^ j * (H + j))` to `v`.
      have hkey : (E ^ (j + 1)) (F v) = (((j : R) + 1) * ((j : R) - k)) • (E ^ j) v := by
        have h := congr($(f_mul_e_pow_succ hef hhe j) v)
        rw [mem_eigenspace_iff] at hv
        simp only [mul_apply_eq_comp, hjv, map_zero, LinearMap.sub_apply, LinearMap.smul_apply,
          LinearMap.add_apply, natCast_apply_eq_smul, hv, eq_comm (a := (0 : M)), sub_eq_zero] at h
        rw [h, show -(k : R) • v + j • v = ((j : R) - k) • v by module, map_smul]
        module
      have hFv0 : F v = 0 := by
        refine ih (k + 2) (by omega) (F v) hFv (j + 2) (by omega) ?_
        rw [pow_succ', mul_apply_eq_comp, hkey, map_smul, ← mul_apply_eq_comp, ← pow_succ', hjv,
          smul_zero]
      have hc : ((j : R) + 1) * ((j : R) - k) ≠ 0 :=
        mul_ne_zero (by exact_mod_cast j.succ_ne_zero)
          (sub_ne_zero.mpr (by exact_mod_cast (by omega : j ≠ k)))
      rw [hFv0, map_zero, eq_comm, smul_eq_zero] at hkey
      exact ihj (by omega) (hkey.resolve_left hc)

/-- For `j ≤ k`, the power `F ^ j` of the lowering operator is injective on the `k`-eigenspace of
the Cartan element. -/
theorem injOn_f_pow_eigenspace (hhe : H * E - E * H = 2 • E)
    (hhf : H * F - F * H = -(2 • F)) (hef : E * F - F * E = H) {j k : ℕ} (hjk : j ≤ k) :
    Set.InjOn (F ^ j) (H.eigenspace (k : R)) := by
  rw [show H.eigenspace (k : R) = (-H).eigenspace (-(k : R)) by simp]
  obtain ⟨hhf', hhe', hfe⟩ := neg_sl2_relations hhe hhf hef
  exact injOn_e_pow_eigenspace_neg (H := -H) (E := F) (F := E) hhf' hhe' hfe hjk

end CommRing

section Field

variable {K : Type*} [Field K] [CharZero K] [Module K M] [FiniteDimensional K M]
  {H E F : Module.End K M}

/-- **The bijectivity theorem for `sl₂`.** The power `E ^ k` of the raising operator maps the
`(-k)`-eigenspace of the Cartan element bijectively onto its `k`-eigenspace. -/
theorem bijOn_e_pow_eigenspace_neg (hhe : H * E - E * H = 2 • E)
    (hhf : H * F - F * H = -(2 • F)) (hef : E * F - F * E = H) (k : ℕ) :
    Set.BijOn (E ^ k) (H.eigenspace (-(k : K))) (H.eigenspace (k : K)) := by
  have hE : ∀ v ∈ H.eigenspace (-(k : K)), (E ^ k) v ∈ H.eigenspace (k : K) := fun v hv ↦ by
    convert e_pow_apply_mem_eigenspace hhe hv k using 2; ring
  have hF : ∀ v ∈ H.eigenspace (k : K), (F ^ k) v ∈ H.eigenspace (-(k : K)) := fun v hv ↦ by
    convert f_pow_apply_mem_eigenspace hhf hv k using 2; ring
  have hEinj : Function.Injective ((E ^ k).restrict hE) := by
    rw [LinearMap.injective_restrict_iff, LinearMap.disjoint_ker_iff_injOn]
    exact injOn_e_pow_eigenspace_neg hhe hhf hef le_rfl
  have hFinj : Function.Injective ((F ^ k).restrict hF) := by
    rw [LinearMap.injective_restrict_iff, LinearMap.disjoint_ker_iff_injOn]
    exact injOn_f_pow_eigenspace hhe hhf hef le_rfl
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective hEinj)
      (LinearMap.finrank_le_finrank_of_injective hFinj))).mp hEinj
  refine ⟨hE, injOn_e_pow_eigenspace_neg hhe hhf hef le_rfl, fun w hw ↦ ?_⟩
  obtain ⟨⟨v, hv⟩, hvw⟩ := hsurj ⟨w, hw⟩
  exact ⟨v, hv, by simpa using congrArg Subtype.val hvw⟩

/-- The power `F ^ k` of the lowering operator maps the `k`-eigenspace of the Cartan element
bijectively onto its `(-k)`-eigenspace. -/
theorem bijOn_f_pow_eigenspace (hhe : H * E - E * H = 2 • E)
    (hhf : H * F - F * H = -(2 • F)) (hef : E * F - F * E = H) (k : ℕ) :
    Set.BijOn (F ^ k) (H.eigenspace (k : K)) (H.eigenspace (-(k : K))) := by
  rw [show H.eigenspace (k : K) = (-H).eigenspace (-(k : K)) by simp,
    show H.eigenspace (-(k : K)) = (-H).eigenspace (k : K) by simp]
  obtain ⟨hhf', hhe', hfe⟩ := neg_sl2_relations hhe hhf hef
  exact bijOn_e_pow_eigenspace_neg (H := -H) (E := F) (F := E) hhf' hhe' hfe k

end Field

end Sl2

end TauCeti
