/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.Associative
public import TauCeti.LinearAlgebra.Eigenspace.Finite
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
the formula to `v` and then `E` gives `E ^ (j + 2) (F v) = 0`, where `F v ∈ M_(-k-2)`. If `F` is
locally nilpotent on `M_(-k)`, then by induction on the exponent of `F` killing `v` the vector
`F v` vanishes, and then `(j + 1) (j - k) • E ^ j v = 0` gives `E ^ j v = 0`. Hence `E ^ j` is
injective on `M_(-k)` for every `j ≤ k`. The triple `(-H, F, E)` satisfies the same relations, so
`F ^ k` is injective on `M_k`; the two eigenspaces therefore have the same dimension, and the
injection `E ^ k : M_(-k) → M_k` is a bijection.

Finite dimension enters only to make `F` nilpotent on `M_(-k)`: the eigenspaces `M_(-n)` vanish
for large `n`, and `F ^ N` maps `M_(-k)` into `M_(-k-2N)`. Otherwise the injectivity statements
hold on a module of any size, as soon as `F` (respectively `E`) is locally nilpotent on the
relevant eigenspace. This is the form needed for integrable modules over Kac–Moody algebras, whose
weight spaces need not be finite-dimensional.

The bijections `E ^ k : M_(-k) → M_k` and `F ^ k : M_k → M_(-k)` also hold on a module of any
dimension on which `E` and `F` act locally nilpotently. There every eigenvector `v` of `H`
lies in a finitely generated subspace stable under `E` and `F`, the span of the vectors
`F ^ l (E ^ j v)`, and the finite-dimensional theorem applies to the restrictions of the operators
to that subspace.

The eigenspace shifts hold over any commutative ring. The locally nilpotent injectivity statements
only require the additive group of the module to be torsion-free; the finite-module corollaries
use a torsion-free module over a domain of characteristic zero. Bijectivity needs more: over `ℤ`,
on the quadratic forms `ℤ x² ⊕ ℤ xy ⊕ ℤ y²` with `E = x ∂/∂y` and `F = y ∂/∂x`, the map
`E ^ 2 : ℤ y² → ℤ x²` is multiplication by `2`.

## Main results

* `TauCeti.Sl2.e_pow_apply_mem_eigenspace` and `TauCeti.Sl2.f_pow_apply_mem_eigenspace`:
  `E ^ j` maps `M_μ` into `M_(μ + 2j)` and `F ^ j` maps it into `M_(μ - 2j)`.
* `TauCeti.Sl2.injOn_e_pow_eigenspace_neg`: `E ^ j` is injective on `M_(-k)` for `j ≤ k`.
* `TauCeti.Sl2.injOn_f_pow_eigenspace`: `F ^ j` is injective on `M_k` for `j ≤ k`.
* `TauCeti.Sl2.injOn_e_pow_eigenspace_neg_of_forall_exists_pow_apply_eq_zero` and
  `TauCeti.Sl2.injOn_f_pow_eigenspace_of_forall_exists_pow_apply_eq_zero`: the same injectivity
  statements on a module of any size, when `F`, respectively `E`, is locally nilpotent on the
  eigenspace.
* `TauCeti.Sl2.bijOn_e_pow_eigenspace_neg`: `E ^ k` maps `M_(-k)` bijectively onto `M_k`.
* `TauCeti.Sl2.bijOn_f_pow_eigenspace`: `F ^ k` maps `M_k` bijectively onto `M_(-k)`.
* `TauCeti.Sl2.exists_fg_stable_of_mem_eigenspace`: an eigenvector on whose strings `E` and `F`
  are nilpotent lies in a finitely generated subspace stable under `E` and `F`.
* `TauCeti.Sl2.bijOn_e_pow_eigenspace_neg_of_locallyNilpotent` and
  `TauCeti.Sl2.bijOn_f_pow_eigenspace_of_locallyNilpotent`: the two bijections on a module of any
  dimension on which `E` and `F` act locally nilpotently.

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

open Filter Module Module.End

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

section LocallyNilpotent

variable [HasUniqueDiv M]

/-- The inductive step behind both injectivity theorems: a vector `v` of `H`-weight `-k` killed by
`E ^ j` with `j ≤ k` vanishes, provided `F v`, of weight `-k - 2`, vanishes as soon as it is killed
by `E ^ (k + 2)`. The proof is an induction on `j` through the commutation formula
`F * E ^ (j + 1) = E ^ (j + 1) * F - (j + 1) • (E ^ j * (H + j))`. -/
private theorem eq_zero_of_e_pow_apply_eq_zero_of_f_apply (hhe : H * E - E * H = 2 • E)
    (hef : E * F - F * E = H) {k : ℕ} {v : M} (hv : v ∈ H.eigenspace (-(k : R)))
    (hF : (E ^ (k + 2)) (F v) = 0 → F v = 0) {j : ℕ} (hjk : j ≤ k) (hjv : (E ^ j) v = 0) :
    v = 0 := by
  induction j with
  | zero => simpa using hjv
  | succ j ihj =>
    -- Apply `F * E ^ (j + 1) = E ^ (j + 1) * F - (j + 1) • (E ^ j * (H + j))` to `v`.
    have hkey : (E ^ (j + 1)) (F v) = (((j : ℤ) + 1) * ((j : ℤ) - k)) • (E ^ j) v := by
      have h := congr($(f_mul_e_pow_succ hef hhe j) v)
      rw [mem_eigenspace_iff] at hv
      simp only [mul_apply_eq_comp, hjv, map_zero, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.add_apply, natCast_apply_eq_smul, hv, eq_comm (a := (0 : M)), sub_eq_zero] at h
      rw [h, show -(k : R) • v + j • v = ((j : ℤ) - k) • v by
        simp only [sub_smul, neg_smul, Nat.cast_smul_eq_nsmul]
        abel, map_zsmul]
      module
    have hFv0 : F v = 0 := by
      refine hF (pow_map_zero_of_le (k := j + 2) (by omega) ?_)
      simp only [pow_apply_eq_iterate, Function.iterate_succ_apply'] at hkey hjv ⊢
      simp [hkey, hjv]
    have hc : ((j : ℤ) + 1) * ((j : ℤ) - k) ≠ 0 :=
      mul_ne_zero (by omega) (by omega)
    rw [hFv0, map_zero, eq_comm, IsAddTorsionFree.zsmul_eq_zero_iff_right hc] at hkey
    exact ihj (by omega) hkey

/-- For `j ≤ k`, the power `E ^ j` of the raising operator is injective on the `(-k)`-eigenspace of
the Cartan element, as soon as the lowering operator `F` is locally nilpotent on that eigenspace.
No finiteness condition is imposed on `M`, so this applies to integrable modules over Kac–Moody
algebras. -/
theorem injOn_e_pow_eigenspace_neg_of_forall_exists_pow_apply_eq_zero
    (hhe : H * E - E * H = 2 • E) (hhf : H * F - F * H = -(2 • F)) (hef : E * F - F * E = H)
    {j k : ℕ} (hF : ∀ v ∈ H.eigenspace (-(k : R)), ∃ n : ℕ, (F ^ n) v = 0) (hjk : j ≤ k) :
    Set.InjOn (E ^ j) (H.eigenspace (-(k : R))) := by
  -- Induction on the exponent `d` of `F` killing `v`, which drops by one from `v` to `F v`.
  suffices key : ∀ d k : ℕ, ∀ v ∈ H.eigenspace (-(k : R)), (F ^ d) v = 0 →
      (E ^ k) v = 0 → v = 0 by
    rw [← LinearMap.disjoint_ker_iff_injOn, Submodule.disjoint_def]
    intro v hv hv'
    obtain ⟨d, hd⟩ := hF v hv
    exact key d k v hv hd (pow_map_zero_of_le hjk hv')
  intro d
  induction d with
  | zero => intro k v _ hv _; simpa using hv
  | succ d ih =>
    intro k v hv hdv hkv
    have hFv : F v ∈ H.eigenspace (-((k + 2 : ℕ) : R)) := by
      convert f_pow_apply_mem_eigenspace hhf hv 1 using 2 <;> simp; ring
    refine eq_zero_of_e_pow_apply_eq_zero_of_f_apply hhe hef hv (ih (k + 2) (F v) hFv ?_)
      le_rfl hkv
    rwa [← mul_apply_eq_comp, ← pow_succ]

/-- For `j ≤ k`, the power `F ^ j` of the lowering operator is injective on the `k`-eigenspace of
the Cartan element, as soon as the raising operator `E` is locally nilpotent on that
eigenspace. -/
theorem injOn_f_pow_eigenspace_of_forall_exists_pow_apply_eq_zero
    (hhe : H * E - E * H = 2 • E) (hhf : H * F - F * H = -(2 • F)) (hef : E * F - F * E = H)
    {j k : ℕ} (hE : ∀ v ∈ H.eigenspace (k : R), ∃ n : ℕ, (E ^ n) v = 0) (hjk : j ≤ k) :
    Set.InjOn (F ^ j) (H.eigenspace (k : R)) := by
  rw [show H.eigenspace (k : R) = (-H).eigenspace (-(k : R)) by simp]
  obtain ⟨hhf', hhe', hfe⟩ := neg_swap_sl2_relations hhe hhf hef
  exact injOn_e_pow_eigenspace_neg_of_forall_exists_pow_apply_eq_zero (H := -H) (E := F) (F := E)
    hhf' hhe' hfe (fun v hv ↦ hE v (by simpa using hv)) hjk

end LocallyNilpotent

variable [IsDomain R] [CharZero R] [IsTorsionFree R M] [Module.Finite R M]

/-- For `j ≤ k`, the power `E ^ j` of the raising operator is injective on the `(-k)`-eigenspace of
the Cartan element. -/
theorem injOn_e_pow_eigenspace_neg (hhe : H * E - E * H = 2 • E)
    (hhf : H * F - F * H = -(2 • F)) (hef : E * F - F * E = H) {j k : ℕ} (hjk : j ≤ k) :
    Set.InjOn (E ^ j) (H.eigenspace (-(k : R))) := by
  let := HasUniqueDiv.of_isTorsionFree R M
  -- Only finitely many eigenvalues: the eigenspaces at `-n` vanish for `N ≤ n`.
  obtain ⟨N, hN⟩ := eventually_atTop.mp <| Nat.cofinite_eq_atTop ▸
    H.eventually_cofinite_eigenspace_eq_bot (μ := fun n : ℕ ↦ -(n : R)) fun a b hab ↦ by
      simpa using hab
  -- Hence `F ^ N` kills `M_(-k)`, as it maps it into `M_(-(k + 2N)) = 0`.
  refine injOn_e_pow_eigenspace_neg_of_forall_exists_pow_apply_eq_zero hhe hhf hef
    (fun v hv ↦ ⟨N, ?_⟩) hjk
  have h := f_pow_apply_mem_eigenspace hhf hv N
  rwa [show -(k : R) - 2 * N = -((k + 2 * N : ℕ) : R) by push_cast; ring, hN _ (by omega),
    Submodule.mem_bot] at h

/-- For `j ≤ k`, the power `F ^ j` of the lowering operator is injective on the `k`-eigenspace of
the Cartan element. -/
theorem injOn_f_pow_eigenspace (hhe : H * E - E * H = 2 • E)
    (hhf : H * F - F * H = -(2 • F)) (hef : E * F - F * E = H) {j k : ℕ} (hjk : j ≤ k) :
    Set.InjOn (F ^ j) (H.eigenspace (k : R)) := by
  rw [show H.eigenspace (k : R) = (-H).eigenspace (-(k : R)) by simp]
  obtain ⟨hhf', hhe', hfe⟩ := neg_swap_sl2_relations hhe hhf hef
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
  obtain ⟨hhf', hhe', hfe⟩ := neg_swap_sl2_relations hhe hhf hef
  exact bijOn_e_pow_eigenspace_neg (H := -H) (E := F) (F := E) hhf' hhe' hfe k

end Field

/-! ### Locally nilpotent raising and lowering operators -/

section LocallyNilpotent

section CommRing

variable {R : Type*} [CommRing R] [Module R M] {H E F : Module.End R M}

/-- **An eigenvector lies in a finite piece of the `sl₂` action.** Let `v` be an eigenvector of
the Cartan element that is killed by a power of the raising operator, such that each `E ^ j v` is
killed by a power of the lowering operator. Then `v` lies in a finitely generated subspace stable
under `E` and `F`: the span of the finitely many nonzero vectors `F ^ l (E ^ j v)`. -/
theorem exists_fg_stable_of_mem_eigenspace (hhe : H * E - E * H = 2 • E)
    (hhf : H * F - F * H = -(2 • F)) (hef : E * F - F * E = H) {c : R} {v : M}
    (hv : v ∈ H.eigenspace c) {a : ℕ} (ha : (E ^ a) v = 0)
    (hf : ∀ j : ℕ, ∃ b : ℕ, (F ^ b) ((E ^ j) v) = 0) :
    ∃ N : Submodule R M, N.FG ∧ (∀ u ∈ N, E u ∈ N) ∧ (∀ u ∈ N, F u ∈ N) ∧ v ∈ N := by
  classical
  choose b hb using hf
  set B := (Finset.range a).sup b
  set N := Submodule.span R
    (Set.range fun p : Fin a × Fin B ↦ (F ^ (p.2 : ℕ)) ((E ^ (p.1 : ℕ)) v))
  -- Every vector `F ^ l (E ^ j v)` of the double string lies in `N`: the others vanish.
  have hmem (j l : ℕ) : (F ^ l) ((E ^ j) v) ∈ N := by
    by_cases hj : j < a
    · by_cases hl : l < B
      · exact Submodule.subset_span ⟨(⟨j, hj⟩, ⟨l, hl⟩), rfl⟩
      · rw [pow_map_zero_of_le ((Finset.le_sup (Finset.mem_range.2 hj)).trans
          (not_lt.1 hl)) (hb j)]
        exact N.zero_mem
    · rw [pow_map_zero_of_le (not_lt.1 hj) ha, map_zero]
      exact N.zero_mem
  -- An operator mapping the double string into `N` preserves `N`.
  have hstable (T : Module.End R M) (hT : ∀ j l : ℕ, T ((F ^ l) ((E ^ j) v)) ∈ N) :
      ∀ u ∈ N, T u ∈ N := fun u hu ↦
    (Submodule.span_le (p := N.comap T)).2 (by rintro _ ⟨p, rfl⟩; exact hT _ _) hu
  refine ⟨N, Submodule.fg_span (Set.finite_range _), hstable E fun j l ↦ ?_,
    hstable F fun j l ↦ ?_, by simpa using hmem 0 0⟩
  · cases l with
    | zero => simpa [pow_succ'] using hmem (j + 1) 0
    | succ l =>
      -- `E Fˡ⁺¹ = Fˡ⁺¹ E + (l + 1) Fˡ (H - l)`, and `E ^ j v` is an eigenvector of `H`.
      have hw := mem_eigenspace_iff.1 (e_pow_apply_mem_eigenspace hhe hv j)
      have key := congr($(e_mul_f_pow_succ hef hhf l) ((E ^ j) v))
      simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.sub_apply, natCast_apply_eq_smul, hw] at key
      rw [key, map_sub, map_smul, map_nsmul]
      refine add_mem ?_ (N.smul_of_tower_mem _ (sub_mem (N.smul_mem _ (hmem _ _))
        (N.smul_of_tower_mem _ (hmem _ _))))
      simpa [pow_succ'] using hmem (j + 1) (l + 1)
  · simpa [pow_succ'] using hmem j (l + 1)

end CommRing

section Field

variable {K : Type*} [Field K] [CharZero K] [Module K M] {H E F : Module.End K M}

omit [CharZero K] in
/-- `E ^ k` maps the `(-k)`-eigenspace of the Cartan element into its `k`-eigenspace. -/
private theorem e_pow_apply_mem_eigenspace_neg (hhe : H * E - E * H = 2 • E) {k : ℕ} {v : M}
    (hv : v ∈ H.eigenspace (-(k : K))) : (E ^ k) v ∈ H.eigenspace (k : K) := by
  convert e_pow_apply_mem_eigenspace hhe hv k using 2
  ring

/-- On a finitely generated subspace `N` stable under `E` and `F`, the power `E ^ k` maps the
vectors of `N` in the `(-k)`-eigenspace bijectively onto those in the `k`-eigenspace. -/
private theorem bijOn_e_pow_inf_eigenspace_neg (hhe : H * E - E * H = 2 • E)
    (hhf : H * F - F * H = -(2 • F)) (hef : E * F - F * E = H) {N : Submodule K M}
    (hN : N.FG) (hE : ∀ u ∈ N, E u ∈ N) (hF : ∀ u ∈ N, F u ∈ N) (k : ℕ) :
    Set.BijOn (E ^ k) (N ⊓ H.eigenspace (-(k : K)) : Set M) (N ⊓ H.eigenspace (k : K) : Set M) := by
  have : FiniteDimensional K N := (Submodule.fg_iff_finiteDimensional N).1 hN
  have hH : ∀ u ∈ N, H u ∈ N := fun u hu ↦ by
    rw [← hef, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp]
    exact N.sub_mem (hE _ (hF u hu)) (hF _ (hE u hu))
  -- The restrictions to `N` satisfy the `sl₂` relations, so the finite-dimensional bijection
  -- `bijOn_e_pow_eigenspace_neg` applies to them.
  let E' : Module.End K N := E.restrict hE
  let F' : Module.End K N := F.restrict hF
  let H' : Module.End K N := H.restrict hH
  have hhe' : H' * E' - E' * H' = 2 • E' :=
    LinearMap.ext fun u ↦ Subtype.ext (by simpa [E', H'] using congr($hhe u))
  have hhf' : H' * F' - F' * H' = -(2 • F') :=
    LinearMap.ext fun u ↦ Subtype.ext (by simpa [F', H'] using congr($hhf u))
  have hef' : E' * F' - F' * E' = H' :=
    LinearMap.ext fun u ↦ Subtype.ext (by simpa [E', F', H'] using congr($hef u))
  have hpow (u : N) : N.subtype ((E' ^ k) u) = (E ^ k) (N.subtype u) := by
    rw [Submodule.subtype_apply, Submodule.subtype_apply, Module.End.pow_restrict,
      LinearMap.coe_restrict_apply]
  -- The eigenvectors of `H` in `N` are the images of the eigenvectors of its restriction.
  rw [← Submodule.coe_inf, ← Submodule.coe_inf, N.inf_genEigenspace H hH,
    N.inf_genEigenspace H hH, Submodule.map_coe, Submodule.map_coe,
    ← Set.bijOn_comp_iff N.subtype_injective.injOn]
  exact (N.subtype_injective.injOn.bijOn_image.comp
    (bijOn_e_pow_eigenspace_neg hhe' hhf' hef' k)).congr fun u _ ↦ hpow u

/-- **The bijectivity theorem for locally nilpotent `sl₂` operators.** If the raising and
lowering operators act locally nilpotently, on a module of any dimension, then `E ^ k` maps the
`(-k)`-eigenspace of the Cartan element bijectively onto its `k`-eigenspace. -/
theorem bijOn_e_pow_eigenspace_neg_of_locallyNilpotent (hhe : H * E - E * H = 2 • E)
    (hhf : H * F - F * H = -(2 • F)) (hef : E * F - F * E = H)
    (he : ∀ m : M, ∃ a : ℕ, (E ^ a) m = 0) (hf : ∀ m : M, ∃ b : ℕ, (F ^ b) m = 0) (k : ℕ) :
    Set.BijOn (E ^ k) (H.eigenspace (-(k : K))) (H.eigenspace (k : K)) := by
  have hN {c : K} {v : M} (hv : v ∈ H.eigenspace c) :=
    exists_fg_stable_of_mem_eigenspace hhe hhf hef hv (he v).choose_spec fun _ ↦ hf _
  refine ⟨fun u hu ↦ e_pow_apply_mem_eigenspace_neg hhe hu, ?_, ?_⟩
  · intro u hu w hw huw
    obtain ⟨N, hNfg, hE, hF, hmem⟩ := hN (sub_mem hu hw)
    rw [← sub_eq_zero]
    exact (bijOn_e_pow_inf_eigenspace_neg hhe hhf hef hNfg hE hF k).injOn
      ⟨hmem, sub_mem hu hw⟩ ⟨N.zero_mem, zero_mem _⟩ (by rw [map_sub, huw, sub_self, map_zero])
  · intro w hw
    obtain ⟨N, hNfg, hE, hF, hmem⟩ := hN hw
    obtain ⟨u, hu, huw⟩ := (bijOn_e_pow_inf_eigenspace_neg hhe hhf hef hNfg hE hF k).surjOn
      ⟨hmem, hw⟩
    exact ⟨u, hu.2, huw⟩

/-- If the raising and lowering operators act locally nilpotently, then `F ^ k` maps the
`k`-eigenspace of the Cartan element bijectively onto its `(-k)`-eigenspace. -/
theorem bijOn_f_pow_eigenspace_of_locallyNilpotent (hhe : H * E - E * H = 2 • E)
    (hhf : H * F - F * H = -(2 • F)) (hef : E * F - F * E = H)
    (he : ∀ m : M, ∃ a : ℕ, (E ^ a) m = 0) (hf : ∀ m : M, ∃ b : ℕ, (F ^ b) m = 0) (k : ℕ) :
    Set.BijOn (F ^ k) (H.eigenspace (k : K)) (H.eigenspace (-(k : K))) := by
  rw [show H.eigenspace (k : K) = (-H).eigenspace (-(k : K)) by simp,
    show H.eigenspace (-(k : K)) = (-H).eigenspace (k : K) by simp]
  obtain ⟨hhf', hhe', hfe⟩ := neg_swap_sl2_relations hhe hhf hef
  exact bijOn_e_pow_eigenspace_neg_of_locallyNilpotent (H := -H) (E := F) (F := E) hhf' hhe' hfe
    hf he k

end Field

end LocallyNilpotent

end Sl2

end TauCeti
