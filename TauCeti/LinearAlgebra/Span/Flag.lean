/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The flag spanned by a finite family

A family `x₁, …, x_r` of vectors of a module spans the increasing sequence of submodules
`X_j = ⟨x₁, …, x_j⟩`, constant equal to `⟨x₁, …, x_r⟩` from `j = r` on. Unlike
`Module.Basis.flag`, the family need not be a basis of the whole module: the flags of isotropic
families attached to Bessel data are the motivating examples.

A linear map is *unipotent along the flag* when it moves each `xₖ` only within
`⟨x₁, …, x_{k-1}⟩`. Such a map preserves every `X_j` and moves the vectors of `X_{j+1}` only within
`X_j`, and the inverse of such an automorphism is again unipotent along the flag.

## Main definitions

* `TauCeti.spanFlag R x j`: the span `⟨x₁, …, x_j⟩` of the first `j` vectors of `x : Fin r → M`.
* `Subgroup.flagStabilizer G x`: the stabilizer of the flag in a group `G` of linear automorphisms.

## Main statements

* `TauCeti.spanFlag_le_iff`, `TauCeti.spanFlag_mono`, `TauCeti.spanFlag_of_le`: the basic order
  properties of the flag; `TauCeti.spanFlag_succ`: each step adjoins one vector;
  `TauCeti.map_spanFlag`, `TauCeti.map_spanFlag_of_apply_eq`: its image under a linear map.
* `TauCeti.mem_spanFlag_iff_symm_mem`: a linear equivalence carrying one family to another
  transports membership in each flag step.
* `TauCeti.mem_spanFlag_iff`: the vectors of `X_j` are the combinations of the whole family whose
  coefficients vanish from `j` on.
* `LinearIndependent.finrank_spanFlag`: the flag of a linearly independent family has dimension
  `j` at step `j ≤ r`.
* `TauCeti.apply_mem_spanFlag_of_sub_mem`, `TauCeti.apply_sub_mem_spanFlag`: a linear map
  unipotent along the flag preserves each `X_j` and moves `X_{j+1}` only within `X_j`.
* `TauCeti.symm_apply_mem_spanFlag`, `TauCeti.symm_apply_sub_mem_spanFlag`: so does the inverse
  of a linear automorphism unipotent along the flag.
* `Subgroup.mem_flagStabilizer_iff`: the flag stabilizer consists of the automorphisms in `G`
  mapping every `X_j` onto itself.
-/

public section

namespace TauCeti

section Basic

variable (R : Type*) {M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {r : ℕ}

/-- The flag spanned by a family `x : Fin r → M`: `spanFlag R x j` is the span `⟨x₁, …, x_j⟩` of
the first `j` vectors (the `x k` with `k < j`, counting from `0`). It is `⊥` for `j = 0` and the
span of the whole family for `j ≥ r`. -/
def spanFlag (x : Fin r → M) (j : ℕ) : Submodule R M :=
  Submodule.span R (x '' {k | (k : ℕ) < j})

variable {R} {x : Fin r → M}

/-- The `j`-th subspace of the flag is the span of the `x k` with `k < j`. -/
theorem spanFlag_def (j : ℕ) : spanFlag R x j = Submodule.span R (x '' {k | (k : ℕ) < j}) :=
  (rfl)

/-- The `j`-th subspace of the flag lies in a submodule `p` exactly when every `xₖ` with `k < j`
does. -/
theorem spanFlag_le_iff {j : ℕ} {p : Submodule R M} :
    spanFlag R x j ≤ p ↔ ∀ k : Fin r, (k : ℕ) < j → x k ∈ p := by
  simp [spanFlag, Submodule.span_le, Set.subset_def]

/-- The vector `xₖ` (counting from `0`) lies in `⟨x₁, …, x_j⟩` for `k < j`. -/
theorem apply_mem_spanFlag {j : ℕ} {k : Fin r} (hk : (k : ℕ) < j) : x k ∈ spanFlag R x j :=
  Submodule.subset_span ⟨k, hk, rfl⟩

/-- The vectors of `⟨x₁, …, x_j⟩` are the combinations of the whole family whose coefficients vanish
from the index `j` on (counting from `0`). -/
theorem mem_spanFlag_iff {j : ℕ} {y : M} :
    y ∈ spanFlag R x j ↔
      ∃ c : Fin r → R, (∀ k : Fin r, j ≤ (k : ℕ) → c k = 0) ∧ ∑ k, c k • x k = y := by
  classical
  have hs : {k : Fin r | (k : ℕ) < j} = ↑(Finset.univ.filter fun k : Fin r ↦ (k : ℕ) < j) := by
    simp
  rw [spanFlag, hs, Submodule.mem_span_image_finset_iff_exists_fun']
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨fun k ↦ if (k : ℕ) < j then c k else 0, fun k hk ↦ by simp [not_lt.2 hk], ?_⟩
    simp [Finset.sum_filter, ite_smul]
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c, Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_⟩
    rw [hc k (by simpa using hk), zero_smul]

/-- The flag starts at `0`. -/
@[simp]
theorem spanFlag_zero : spanFlag R x 0 = ⊥ := by
  simp [spanFlag]

/-- The flag is increasing. -/
theorem spanFlag_mono : Monotone (spanFlag R x) :=
  fun _ _ h ↦ spanFlag_le_iff.2 fun _ hk ↦ apply_mem_spanFlag (hk.trans_le h)

/-- From index `r` on, the flag is the span of the whole family. -/
theorem spanFlag_of_le {j : ℕ} (hj : r ≤ j) : spanFlag R x j = Submodule.span R (Set.range x) := by
  have h : {k : Fin r | (k : ℕ) < j} = Set.univ :=
    Set.eq_univ_of_forall fun k ↦ k.isLt.trans_le hj
  rw [spanFlag, h, Set.image_univ]

/-- Each step of the flag adjoins one vector: `⟨x₁, …, x_{k+1}⟩ = ⟨x₁, …, x_k⟩ ⊔ ⟨x_{k+1}⟩`. -/
@[simp]
theorem spanFlag_succ (k : Fin r) : spanFlag R x (k + 1) = spanFlag R x k ⊔ R ∙ x k := by
  have h : {i : Fin r | (i : ℕ) < k + 1} = insert k {i : Fin r | (i : ℕ) < k} := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Fin.ext_iff]
    omega
  rw [spanFlag, spanFlag, h, Set.image_insert_eq, Submodule.span_insert, sup_comm]

/-- The image of the flag of `x` under a linear map `g` is the flag of `g ∘ x`. -/
theorem map_spanFlag {N : Type*} [AddCommMonoid N] [Module R N] (g : M →ₗ[R] N) (j : ℕ) :
    (spanFlag R x j).map g = spanFlag R (g ∘ x) j := by
  rw [spanFlag, spanFlag, Submodule.map_span, Set.image_comp]

/-- If a linear equivalence sends each `x k` to `y k`, membership in the flag of `y` is
equivalent to membership of the inverse image in the corresponding step of the flag of `x`. -/
theorem mem_spanFlag_iff_symm_mem {N : Type*} [AddCommMonoid N] [Module R N]
    {y : Fin r → N} (e : M ≃ₗ[R] N) (he : ∀ k, e (x k) = y k) (j : ℕ) (z : N) :
    z ∈ spanFlag R y j ↔ e.symm z ∈ spanFlag R x j := by
  rw [← Submodule.mem_map_equiv, map_spanFlag, show e.toLinearMap ∘ x = y from funext he]

/-- A linear map fixing every `xₖ` maps each subspace of the flag onto itself. -/
theorem map_spanFlag_of_apply_eq {g : M →ₗ[R] M} (hg : ∀ k, g (x k) = x k) (j : ℕ) :
    (spanFlag R x j).map g = spanFlag R x j := by
  rw [map_spanFlag]
  exact congrArg (spanFlag R · j) (funext hg)

end Basic

section Finrank

variable {R M : Type*} [Semiring R] [StrongRankCondition R] [AddCommMonoid M] [Module R M] {r : ℕ}
  {x : Fin r → M}

open Module in
/-- The `j`-th subspace `⟨x₁, …, x_j⟩` of the flag of a linearly independent family has dimension
`j` for `j ≤ r`. -/
theorem _root_.LinearIndependent.finrank_spanFlag (hx : LinearIndependent R x) {j : ℕ}
    (hj : j ≤ r) : finrank R (spanFlag R x j) = j := by
  classical
  rw [spanFlag_def, Set.image_eq_range]
  refine (finrank_span_eq_card (b := fun i : {i : Fin r | (i : ℕ) < j} ↦ x i)
    (hx.comp _ Subtype.val_injective)).trans ?_
  simp [Fintype.card_subtype, Fin.card_filter_val_lt, hj]

end Finrank

/-! ### Linear maps unipotent along the flag -/

section Unipotent

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {r : ℕ} {x : Fin r → M}

/-- If a linear map moves each `xₖ` with `k < j` only within `⟨x₁, …, x_{k-1}⟩`, it maps the
`j`-th subspace of the flag into itself. -/
theorem apply_mem_spanFlag_of_sub_mem {g : M →ₗ[R] M} {j : ℕ}
    (hg : ∀ k : Fin r, (k : ℕ) < j → g (x k) - x k ∈ spanFlag R x k) {z : M}
    (hz : z ∈ spanFlag R x j) : g z ∈ spanFlag R x j := by
  have hle : spanFlag R x j ≤ (spanFlag R x j).comap g := by
    refine spanFlag_le_iff.2 fun k hk ↦ ?_
    rw [Submodule.mem_comap, ← sub_add_cancel (g (x k)) (x k)]
    exact add_mem (spanFlag_mono hk.le (hg k hk)) (apply_mem_spanFlag hk)
  exact hle hz

/-- If a linear map moves each `xₖ` with `k ≤ j` only within `⟨x₁, …, x_{k-1}⟩`, it moves every
vector of the `(j + 1)`-st subspace of the flag only within the `j`-th one. -/
theorem apply_sub_mem_spanFlag {g : M →ₗ[R] M} {j : ℕ}
    (hg : ∀ k : Fin r, (k : ℕ) ≤ j → g (x k) - x k ∈ spanFlag R x k) {z : M}
    (hz : z ∈ spanFlag R x (j + 1)) : g z - z ∈ spanFlag R x j := by
  have hle : spanFlag R x (j + 1) ≤ (spanFlag R x j).comap (g - LinearMap.id) :=
    spanFlag_le_iff.2 fun k hk ↦
      spanFlag_mono (Nat.lt_succ_iff.1 hk) (hg k (Nat.lt_succ_iff.1 hk))
  simpa using hle hz

/-- If a linear automorphism `g` and its inverse preserve a submodule `p`, then `g⁻¹` moves a
vector only within `p` when `g` does: `g⁻¹ z - z = -g⁻¹ (g z - z)`. -/
private theorem symm_apply_sub_mem {g : M ≃ₗ[R] M} {p : Submodule R M}
    (hp : ∀ z ∈ p, g.symm z ∈ p) {z : M} (hz : g z - z ∈ p) : g.symm z - z ∈ p := by
  have heq : g.symm z - z = -g.symm (g z - z) := by simp
  rw [heq]
  exact neg_mem (hp _ hz)

/-- The inverse of a linear automorphism moving each `xₖ` only within `⟨x₁, …, x_{k-1}⟩` has the
same property. -/
private theorem symm_apply_sub_mem_spanFlag_apply {g : M ≃ₗ[R] M}
    (hg : ∀ k : Fin r, g (x k) - x k ∈ spanFlag R x k) (k : Fin r) :
    g.symm (x k) - x k ∈ spanFlag R x k := by
  -- Induct on a strict upper bound for `k`: `g⁻¹` preserves `⟨x₁, …, x_{k-1}⟩` by the inductive
  -- hypothesis.
  suffices h : ∀ j : ℕ, ∀ k : Fin r, (k : ℕ) < j → g.symm (x k) - x k ∈ spanFlag R x k from
    h _ k (Nat.lt_succ_self _)
  intro j
  induction j with
  | zero => exact fun k hk ↦ absurd hk (Nat.not_lt_zero _)
  | succ j ih =>
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact ih k hk
    · exact symm_apply_sub_mem
        (fun _ hz ↦ apply_mem_spanFlag_of_sub_mem (g := g.symm.toLinearMap) ih hz) (hg k)

/-- The inverse of a linear automorphism moving each `xₖ` only within `⟨x₁, …, x_{k-1}⟩`
preserves every subspace of the flag. -/
theorem symm_apply_mem_spanFlag {g : M ≃ₗ[R] M}
    (hg : ∀ k : Fin r, g (x k) - x k ∈ spanFlag R x k) {j : ℕ} {z : M}
    (hz : z ∈ spanFlag R x j) : g.symm z ∈ spanFlag R x j :=
  apply_mem_spanFlag_of_sub_mem (g := g.symm.toLinearMap)
    (fun k _ ↦ symm_apply_sub_mem_spanFlag_apply hg k) hz

/-- Let `g` be a linear automorphism moving each `xₖ` only within `⟨x₁, …, x_{k-1}⟩`. If `g`
moves a vector `z` only within the `j`-th subspace of the flag, so does `g⁻¹`. -/
theorem symm_apply_sub_mem_spanFlag {g : M ≃ₗ[R] M}
    (hg : ∀ k : Fin r, g (x k) - x k ∈ spanFlag R x k) {j : ℕ} {z : M}
    (hz : g z - z ∈ spanFlag R x j) : g.symm z - z ∈ spanFlag R x j :=
  symm_apply_sub_mem (fun _ ↦ symm_apply_mem_spanFlag hg) hz

end Unipotent

end TauCeti

/-! ### The flag stabilizer -/

open scoped Pointwise

open TauCeti

namespace Subgroup

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- The stabilizer of the flag `⟨x₁⟩ ⊂ ⟨x₁, x₂⟩ ⊂ ⋯ ⊂ ⟨x₁, …, x_r⟩` in a group `G` of linear
automorphisms. -/
def flagStabilizer (G : Subgroup (M ≃ₗ[R] M)) {r : ℕ} (x : Fin r → M) : Subgroup G :=
  ⨅ j, MulAction.stabilizer G (spanFlag R x j)

variable {G : Subgroup (M ≃ₗ[R] M)} {r : ℕ} {x : Fin r → M}

/-- An element of `G` lies in the flag stabilizer when it maps every subspace of the flag onto
itself. -/
@[simp]
theorem mem_flagStabilizer_iff {g : G} :
    g ∈ G.flagStabilizer x ↔
      ∀ j, (spanFlag R x j).map (g : M ≃ₗ[R] M).toLinearMap = spanFlag R x j := by
  -- The pointwise action of `g` on submodules is `Submodule.map` along `g`.
  have hg : DistribSMul.toLinearMap R M (g : M ≃ₗ[R] M) = (g : M ≃ₗ[R] M).toLinearMap :=
    LinearMap.ext fun y ↦ LinearEquiv.smul_def _ y
  simp only [flagStabilizer, Subgroup.mem_iInf, MulAction.mem_stabilizer_iff]
  refine forall_congr' fun j ↦ ?_
  rw [Subgroup.smul_def, Submodule.pointwise_smul_def, hg]

/-- An element of the flag stabilizer maps every subspace of the flag into itself. -/
theorem apply_mem_spanFlag_of_mem_flagStabilizer {g : G} (hg : g ∈ G.flagStabilizer x) {j : ℕ}
    {y : M} (hy : y ∈ spanFlag R x j) : (g : M ≃ₗ[R] M) y ∈ spanFlag R x j :=
  (mem_flagStabilizer_iff.mp hg j).le (Submodule.mem_map_of_mem hy)

end Subgroup
