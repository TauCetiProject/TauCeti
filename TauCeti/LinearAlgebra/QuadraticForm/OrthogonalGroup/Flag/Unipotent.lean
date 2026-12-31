/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Transvection.Basic
public import TauCeti.LinearAlgebra.Span.Flag

/-!
# The stabilizer of a flag in the special orthogonal group and its unipotent subgroup

Let `Q` be a quadratic form on a module `M` over a commutative ring, with polar form
`B = polar Q`, and let `x₁, …, x_r` be vectors of `M`. Write `X_j = ⟨x₁, …, x_j⟩` for the flag
which they span (`TauCeti.spanFlag`) and `X = X_r`. This file defines two subgroups of `SO(Q)`:

* the stabilizer of the flag, `QuadraticMap.flagStabilizer Q x`;
* the subgroup `QuadraticMap.flagUnipotent Q x` of the transformations acting trivially on the
  successive quotients of the flag and moving the vectors orthogonal to `X` only within `X`; for an
  isotropic flag, the latter means acting trivially on `X^⊥ / X`,

and proves that the second is a normal subgroup of the first. No hypothesis on the vectors is
needed for this. When they are the first halves of mutually orthogonal hyperbolic pairs, the flag
is isotropic and the second subgroup has a complement in the first, the Levi subgroup; see
`TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Flag.Decomposition`.

The names come from the classical case. For an isotropic flag with linearly independent `xᵢ` in a
finite-dimensional nondegenerate quadratic space over a field of characteristic not two, the two
subgroups are the groups of rational points of a parabolic subgroup and of its unipotent radical.
In general only the algebraic statement above is claimed.

## Main definitions

* `QuadraticMap.flagStabilizer`: the stabilizer of the flag in `SO(Q)`.
* `QuadraticMap.flagUnipotent`: the unipotent subgroup of the flag in `SO(Q)`.

## Main results

* `QuadraticMap.flagUnipotent_le_flagStabilizer`,
  `QuadraticMap.normal_flagUnipotent_subgroupOf` (an instance): the unipotent subgroup is a normal
  subgroup of the stabilizer.
* `QuadraticMap.transvection_mem_flagUnipotent`: for `xᵢ` singular and orthogonal to every `xₖ`,
  the Eichler transvection `E_{xᵢ, y}` lies in the unipotent subgroup when `y` is orthogonal to
  `x₁, …, xᵢ`.

## References

* D. Jiang, L. Zhang, *Arthur parameters and cuspidal automorphic modules of classical groups*,
  Ann. of Math. 191 (2020), §2.1 (the parabolic subgroups of isotropic flags) and §2.4 (the
  unipotent group of a complete isotropic flag).
-/

public section

open TauCeti TauCeti.QuadraticMap

open scoped Pointwise

namespace QuadraticMap

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-! ### The flag stabilizer -/

/-- The stabilizer in `SO(Q)` of the flag `⟨x₁⟩ ⊂ ⟨x₁, x₂⟩ ⊂ ⋯ ⊂ ⟨x₁, …, x_r⟩`. -/
noncomputable def flagStabilizer (Q : QuadraticForm R M) {r : ℕ} (x : Fin r → M) :
    Subgroup (specialOrthogonalGroup Q) :=
  ⨅ j, MulAction.stabilizer (specialOrthogonalGroup Q) (spanFlag R x j)

variable {Q : QuadraticForm R M} {r : ℕ} {x : Fin r → M}

@[simp]
theorem mem_flagStabilizer_iff {g : specialOrthogonalGroup Q} :
    g ∈ flagStabilizer Q x ↔
      ∀ j, (spanFlag R x j).map (g : M ≃ₗ[R] M).toLinearMap = spanFlag R x j := by
  -- The pointwise action of `g` on submodules is `Submodule.map` along `g`.
  have hg : DistribSMul.toLinearMap R M (g : M ≃ₗ[R] M) = (g : M ≃ₗ[R] M).toLinearMap :=
    LinearMap.ext fun x ↦ by
      rw [DistribSMul.toLinearMap_apply, LinearEquiv.smul_def, LinearEquiv.coe_toLinearMap]
  simp only [flagStabilizer, Subgroup.mem_iInf, MulAction.mem_stabilizer_iff]
  refine forall_congr' fun j ↦ ?_
  rw [Subgroup.smul_def, Submodule.pointwise_smul_def, hg]

/-- An element of the flag stabilizer maps every subspace of the flag into itself. -/
theorem apply_mem_spanFlag_of_mem_flagStabilizer {g : specialOrthogonalGroup Q}
    (hg : g ∈ flagStabilizer Q x) {j : ℕ} {y : M} (hy : y ∈ spanFlag R x j) :
    (g : M ≃ₗ[R] M) y ∈ spanFlag R x j :=
  (mem_flagStabilizer_iff.mp hg j).le (Submodule.mem_map_of_mem hy)

/-! ### The unipotent subgroup -/

/-- A vector orthogonal to the first `j` of the `xᵢ` is orthogonal to the `j`-th subspace of the
flag. -/
theorem polar_eq_zero_of_mem_spanFlag {v : M} {j : ℕ}
    (hv : ∀ i : Fin r, (i : ℕ) < j → polar Q (x i) v = 0) {y : M} (hy : y ∈ spanFlag R x j) :
    polar Q y v = 0 := by
  have hle : spanFlag R x j ≤ LinearMap.ker (Q.polarBilin.flip v) :=
    spanFlag_le_iff.mpr fun i hi ↦ by simpa using hv i hi
  simpa using hle hy

/-- The *unipotent subgroup* of the flag spanned by `x₁, …, x_r`: the special orthogonal
transformations `n` with `n xᵢ - xᵢ ∈ ⟨x₁, …, x_{i-1}⟩` for every `i` (that is,
`n (x i) - x i ∈ spanFlag R x i` for `i : Fin r`), and `n v - v ∈ X = ⟨x₁, …, x_r⟩` for every `v`
orthogonal to all of the `xᵢ`. For an isotropic flag these conditions say that `n` acts trivially on
the successive quotients of `0 ⊂ ⟨x₁⟩ ⊂ ⋯ ⊂ X` and on `X^⊥ / X`. -/
def flagUnipotent (Q : QuadraticForm R M) {r : ℕ} (x : Fin r → M) :
    Subgroup (specialOrthogonalGroup Q) where
  carrier := {n | (∀ i : Fin r, (n : M ≃ₗ[R] M) (x i) - x i ∈ spanFlag R x i) ∧
    ∀ v, (∀ i, polar Q (x i) v = 0) → (n : M ≃ₗ[R] M) v - v ∈ spanFlag R x r}
  one_mem' := ⟨fun i ↦ by simp, fun v _ ↦ by simp⟩
  mul_mem' := by
    rintro n m ⟨hne, hnv⟩ ⟨hme, hmv⟩
    -- `(n * m) y - y = n (m y - y) + (n y - y)`, and `n` preserves each subspace of the flag.
    have key : ∀ y : M, ((n * m : specialOrthogonalGroup Q) : M ≃ₗ[R] M) y - y =
        (n : M ≃ₗ[R] M) ((m : M ≃ₗ[R] M) y - y) + ((n : M ≃ₗ[R] M) y - y) := fun y ↦ by
      simp only [Subgroup.coe_mul, mul_apply_eq_comp, map_sub]
      abel
    refine ⟨fun i ↦ ?_, fun v hv ↦ ?_⟩
    · rw [key]
      exact add_mem (apply_mem_spanFlag_of_sub_mem (g := (n : M ≃ₗ[R] M).toLinearMap)
        (fun k _ ↦ hne k) (hme i)) (hne i)
    · rw [key]
      exact add_mem (apply_mem_spanFlag_of_sub_mem (g := (n : M ≃ₗ[R] M).toLinearMap)
        (fun k _ ↦ hne k) (hmv v hv)) (hnv v hv)
  inv_mem' := by
    rintro n ⟨hne, hnv⟩
    -- `n⁻¹` moves each vector only within the subspace of the flag within which `n` moves it.
    exact ⟨fun i ↦ by simpa using symm_apply_sub_mem_spanFlag hne (hne i),
      fun v hv ↦ by simpa using symm_apply_sub_mem_spanFlag hne (hnv v hv)⟩

@[simp]
theorem mem_flagUnipotent_iff {n : specialOrthogonalGroup Q} :
    n ∈ flagUnipotent Q x ↔ (∀ i : Fin r, (n : M ≃ₗ[R] M) (x i) - x i ∈ spanFlag R x i) ∧
      ∀ v, (∀ i, polar Q (x i) v = 0) → (n : M ≃ₗ[R] M) v - v ∈ spanFlag R x r :=
  Iff.rfl

/-- An element of the unipotent subgroup moves every vector of the `(j + 1)`-st subspace of the flag
only within the `j`-th one. -/
theorem apply_sub_mem_spanFlag_of_mem_flagUnipotent {n : specialOrthogonalGroup Q}
    (hn : n ∈ flagUnipotent Q x) {j : ℕ} {y : M} (hy : y ∈ spanFlag R x (j + 1)) :
    (n : M ≃ₗ[R] M) y - y ∈ spanFlag R x j :=
  apply_sub_mem_spanFlag (g := (n : M ≃ₗ[R] M).toLinearMap) (fun i _ ↦ hn.1 i) hy

/-- The unipotent subgroup of the empty flag is trivial. -/
@[simp]
theorem flagUnipotent_eq_bot (x : Fin 0 → M) : flagUnipotent Q x = ⊥ := by
  refine eq_bot_iff.mpr fun n hn ↦ ?_
  have h := hn.2
  simp only [IsEmpty.forall_iff, forall_const, spanFlag_zero, Submodule.mem_bot, sub_eq_zero] at h
  exact Subgroup.mem_bot.mpr (Subtype.ext (LinearEquiv.ext h))

/-- The unipotent subgroup stabilizes the flag. -/
theorem flagUnipotent_le_flagStabilizer : flagUnipotent Q x ≤ flagStabilizer Q x :=
  fun n hn ↦ mem_flagStabilizer_iff.mpr fun j ↦
    le_antisymm (Submodule.map_le_iff_le_comap.mpr fun _ hy ↦
      apply_mem_spanFlag_of_sub_mem (g := (n : M ≃ₗ[R] M).toLinearMap) (fun i _ ↦ hn.1 i) hy)
      fun y hy ↦ ⟨(n : M ≃ₗ[R] M).symm y, symm_apply_mem_spanFlag hn.1 hy, by simp⟩

/-- Every element of the flag stabilizer normalizes the unipotent subgroup. -/
theorem mul_mul_inv_mem_flagUnipotent {g n : specialOrthogonalGroup Q}
    (hg : g ∈ flagStabilizer Q x) (hn : n ∈ flagUnipotent Q x) :
    g * n * g⁻¹ ∈ flagUnipotent Q x := by
  set G : M ≃ₗ[R] M := ↑g
  -- `g` and `g⁻¹` both preserve each subspace of the flag.
  have hG {j y} (hy : y ∈ spanFlag R x j) : G y ∈ spanFlag R x j :=
    apply_mem_spanFlag_of_mem_flagStabilizer hg hy
  have hGsymm {j y} (hy : y ∈ spanFlag R x j) : G.symm y ∈ spanFlag R x j := by
    simpa [G] using apply_mem_spanFlag_of_mem_flagStabilizer (inv_mem hg) hy
  have key (y : M) : ((g * n * g⁻¹ : specialOrthogonalGroup Q) : M ≃ₗ[R] M) y - y =
      G ((n : M ≃ₗ[R] M) (G.symm y) - G.symm y) := by
    simp [G, map_sub]
  refine ⟨fun i ↦ ?_, fun v hv ↦ ?_⟩
  · rw [key]
    exact hG (apply_sub_mem_spanFlag_of_mem_flagUnipotent hn
      (hGsymm (apply_mem_spanFlag (Nat.lt_succ_self i))))
  · rw [key]
    refine hG (hn.2 _ fun i ↦ ?_)
    -- `G⁻¹ v` is orthogonal to `xᵢ`, since `G xᵢ` lies in `X` and `v` is orthogonal to `X`.
    rw [← polar_apply_of_mem_orthogonalGroup
      (specialOrthogonalGroup_le_orthogonalGroup Q g.prop), LinearEquiv.apply_symm_apply]
    exact polar_eq_zero_of_mem_spanFlag (fun i _ ↦ hv i) (hG (apply_mem_spanFlag (j := r) i.isLt))

/-- The unipotent subgroup is normal in the flag stabilizer. -/
instance normal_flagUnipotent_subgroupOf :
    ((flagUnipotent Q x).subgroupOf (flagStabilizer Q x)).Normal where
  conj_mem _ hn g := mul_mul_inv_mem_flagUnipotent g.property hn

/-- Let `xᵢ` be singular and orthogonal to every `xₖ`. For `y` orthogonal to `x₁, …, xᵢ`, the
Eichler transvection `E_{xᵢ, y}` lies in the unipotent subgroup: it fixes `x₁, …, xᵢ`, and moves
each later `xₖ` and each `v` orthogonal to the `xₖ` by a multiple of `xᵢ`. -/
theorem transvection_mem_flagUnipotent {i : Fin r} (hi : Q (x i) = 0)
    (hxi : ∀ k, polar Q (x k) (x i) = 0) {y : M} (hy : ∀ k ≤ i, polar Q (x k) y = 0) :
    (⟨transvection Q hi (hy i le_rfl), transvection_mem_specialOrthogonalGroup _ _⟩ :
      specialOrthogonalGroup Q) ∈ flagUnipotent Q x := by
  refine ⟨fun k ↦ ?_, fun v hv ↦ ?_⟩
  · rcases le_or_gt k i with hki | hik
    · simp [hxi k, hy k hki]
    · simpa [transvection_apply, hxi k] using
        neg_mem (Submodule.smul_mem _ (polar Q (x k) y)
          (apply_mem_spanFlag (R := R) (x := x) (j := k) hik))
  · have hvi : polar Q v (x i) = 0 := by rw [polar_comm, hv i]
    simpa [transvection_apply, hvi] using
      neg_mem (Submodule.smul_mem _ (polar Q v y)
        (apply_mem_spanFlag (R := R) (x := x) (j := r) i.isLt))

end QuadraticMap
