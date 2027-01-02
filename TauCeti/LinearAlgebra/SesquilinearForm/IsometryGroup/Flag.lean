/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup
public import TauCeti.LinearAlgebra.Span.Flag

/-!
# The unipotent subgroup of a flag in a group of isometries

Let `B` be a sesquilinear form on a module `M`, let `G` be a group of linear automorphisms of `M`,
and let `x₁, …, x_r` be vectors of `M`. Write `X_j = ⟨x₁, …, x_j⟩` for the flag which they span
(`TauCeti.spanFlag`) and `X = X_r`. This file defines the subgroup `B.flagUnipotent G x` of the
transformations in `G` acting trivially on the successive quotients of the flag and moving the
vectors orthogonal to `X` only within `X`; for an isotropic flag, the latter means acting trivially
on `X^⊥ / X`.

It is contained in the stabilizer `G.flagStabilizer x` of the flag (`Subgroup.flagStabilizer`), and
when `G` preserves `B`, it is a normal subgroup of the stabilizer. No hypothesis on the vectors is
needed for this. The group `G` is a parameter so that the construction applies to the isometry group
of `B` and to its subgroups alike: it gives the unipotent subgroups of flags in the unitary group of
a hermitian space (`TauCeti.SignedHermitianSpace.RelevantFrame.besselUnipotent`) and in the special
orthogonal group of a quadratic form (`QuadraticMap.flagUnipotent`).

The name comes from the isometry groups of finite-dimensional nondegenerate hermitian or quadratic
spaces over a field of characteristic not two, where for an isotropic flag with linearly independent
`xᵢ` the flag stabilizer and the unipotent subgroup are the groups of rational points of a parabolic
subgroup and of its unipotent radical. In general only the algebraic statement above is claimed.

## Main definitions

* `LinearMap.flagUnipotent`: the unipotent subgroup of the flag in `G`.

## Main results

* `LinearMap.flagUnipotent_le_flagStabilizer`: the unipotent subgroup stabilizes the flag.
* `LinearMap.flagStabilizer_le_normalizer_flagUnipotent`,
  `LinearMap.normal_flagUnipotent_subgroupOf`: when `G` preserves `B`, the unipotent subgroup is
  normal in the flag stabilizer.
-/

public section

open TauCeti

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommMonoid N] [Module R N]
  {I₁ I₂ : R →+* R} {B : M →ₛₗ[I₁] M →ₛₗ[I₂] N} {G : Subgroup (M ≃ₗ[R] M)} {r : ℕ} {x : Fin r → M}

/-- A vector orthogonal to the first `j` of the `xᵢ` is orthogonal to the `j`-th subspace of the
flag. -/
theorem apply_eq_zero_of_mem_spanFlag {v : M} {j : ℕ}
    (hv : ∀ i : Fin r, (i : ℕ) < j → B (x i) v = 0) {y : M} (hy : y ∈ spanFlag R x j) :
    B y v = 0 := by
  have hle : spanFlag R x j ≤ LinearMap.ker (B.flip v) :=
    spanFlag_le_iff.mpr fun i hi ↦ by simpa using hv i hi
  simpa using hle hy

/-- The *unipotent subgroup* of the flag spanned by `x₁, …, x_r` in a group `G` of linear
automorphisms, for a sesquilinear form `B`: the `n ∈ G` with `n xᵢ - xᵢ ∈ ⟨x₁, …, x_{i-1}⟩` for
every `i` (that is, `n (x i) - x i ∈ spanFlag R x i` for `i : Fin r`), and
`n v - v ∈ X = ⟨x₁, …, x_r⟩` for every `v` with `B xᵢ v = 0` for all `i`. For an isotropic flag
these conditions say that `n` acts trivially on the successive quotients of `0 ⊂ ⟨x₁⟩ ⊂ ⋯ ⊂ X` and
on `X^⊥ / X`. -/
def flagUnipotent (B : M →ₛₗ[I₁] M →ₛₗ[I₂] N) (G : Subgroup (M ≃ₗ[R] M)) {r : ℕ} (x : Fin r → M) :
    Subgroup G where
  carrier := {n | (∀ i : Fin r, (n : M ≃ₗ[R] M) (x i) - x i ∈ spanFlag R x i) ∧
    ∀ v, (∀ i, B (x i) v = 0) → (n : M ≃ₗ[R] M) v - v ∈ spanFlag R x r}
  one_mem' := ⟨fun i ↦ by simp, fun v _ ↦ by simp⟩
  mul_mem' := by
    rintro n m ⟨hnx, hnv⟩ ⟨hmx, hmv⟩
    -- `(n * m) y - y = n (m y - y) + (n y - y)`, and `n` preserves each subspace of the flag.
    have key (y : M) : ((n * m : G) : M ≃ₗ[R] M) y - y =
        (n : M ≃ₗ[R] M) ((m : M ≃ₗ[R] M) y - y) + ((n : M ≃ₗ[R] M) y - y) := by
      simp only [Subgroup.coe_mul, mul_apply_eq_comp, map_sub]
      abel
    have hn {j y} (hy : y ∈ spanFlag R x j) : (n : M ≃ₗ[R] M) y ∈ spanFlag R x j :=
      apply_mem_spanFlag_of_sub_mem (g := (n : M ≃ₗ[R] M).toLinearMap) (fun k _ ↦ hnx k) hy
    refine ⟨fun i ↦ ?_, fun v hv ↦ ?_⟩
    · rw [key]
      exact add_mem (hn (hmx i)) (hnx i)
    · rw [key]
      exact add_mem (hn (hmv v hv)) (hnv v hv)
  inv_mem' := by
    rintro n ⟨hnx, hnv⟩
    -- `n⁻¹` moves each vector only within the subspace of the flag within which `n` moves it.
    exact ⟨fun i ↦ by simpa using symm_apply_sub_mem_spanFlag hnx (hnx i),
      fun v hv ↦ by simpa using symm_apply_sub_mem_spanFlag hnx (hnv v hv)⟩

@[simp]
theorem mem_flagUnipotent_iff {n : G} :
    n ∈ B.flagUnipotent G x ↔ (∀ i : Fin r, (n : M ≃ₗ[R] M) (x i) - x i ∈ spanFlag R x i) ∧
      ∀ v, (∀ i, B (x i) v = 0) → (n : M ≃ₗ[R] M) v - v ∈ spanFlag R x r :=
  Iff.rfl

/-- An element of the unipotent subgroup moves every vector of the `(j + 1)`-st subspace of the flag
only within the `j`-th one. -/
theorem apply_sub_mem_spanFlag_of_mem_flagUnipotent {n : G} (hn : n ∈ B.flagUnipotent G x) {j : ℕ}
    {y : M} (hy : y ∈ spanFlag R x (j + 1)) : (n : M ≃ₗ[R] M) y - y ∈ spanFlag R x j :=
  apply_sub_mem_spanFlag (g := (n : M ≃ₗ[R] M).toLinearMap) (fun i _ ↦ hn.1 i) hy

/-- The unipotent subgroup of the empty flag is trivial. -/
@[simp]
theorem flagUnipotent_eq_bot (x : Fin 0 → M) : B.flagUnipotent G x = ⊥ := by
  refine eq_bot_iff.mpr fun n hn ↦ ?_
  have h := hn.2
  simp only [IsEmpty.forall_iff, forall_const, spanFlag_zero, Submodule.mem_bot, sub_eq_zero] at h
  exact Subgroup.mem_bot.mpr (Subtype.ext (LinearEquiv.ext h))

/-- The unipotent subgroup stabilizes the flag. -/
theorem flagUnipotent_le_flagStabilizer : B.flagUnipotent G x ≤ G.flagStabilizer x :=
  fun n hn ↦ Subgroup.mem_flagStabilizer_iff.mpr fun _ ↦
    le_antisymm (Submodule.map_le_iff_le_comap.mpr fun _ hy ↦
      apply_mem_spanFlag_of_sub_mem (g := (n : M ≃ₗ[R] M).toLinearMap) (fun i _ ↦ hn.1 i) hy)
      fun y hy ↦ ⟨(n : M ≃ₗ[R] M).symm y, symm_apply_mem_spanFlag hn.1 hy, by simp⟩

/-- When `G` preserves `B`, every element of the flag stabilizer normalizes the unipotent
subgroup. -/
theorem mul_mul_inv_mem_flagUnipotent (hG : G ≤ B.isometryGroup) {g n : G}
    (hg : g ∈ G.flagStabilizer x) (hn : n ∈ B.flagUnipotent G x) :
    g * n * g⁻¹ ∈ B.flagUnipotent G x := by
  set g' : M ≃ₗ[R] M := ↑g
  -- `g` and `g⁻¹` both preserve each subspace of the flag.
  have hgx {j y} (hy : y ∈ spanFlag R x j) : g' y ∈ spanFlag R x j :=
    Subgroup.apply_mem_spanFlag_of_mem_flagStabilizer hg hy
  have hgsymm {j y} (hy : y ∈ spanFlag R x j) : g'.symm y ∈ spanFlag R x j := by
    simpa [g'] using Subgroup.apply_mem_spanFlag_of_mem_flagStabilizer (inv_mem hg) hy
  have key (y : M) : ((g * n * g⁻¹ : G) : M ≃ₗ[R] M) y - y =
      g' ((n : M ≃ₗ[R] M) (g'.symm y) - g'.symm y) := by
    simp [g', mul_apply_eq_comp, map_sub]
  refine ⟨fun i ↦ ?_, fun v hv ↦ ?_⟩
  · rw [key]
    exact hgx (apply_sub_mem_spanFlag_of_mem_flagUnipotent hn
      (hgsymm (apply_mem_spanFlag (Nat.lt_succ_self i))))
  · rw [key]
    refine hgx (hn.2 _ fun i ↦ ?_)
    -- `g⁻¹ v` is orthogonal to `xᵢ`, since `g xᵢ` lies in `X` and `v` is orthogonal to `X`.
    rw [← mem_isometryGroup_iff.mp (hG g.property), LinearEquiv.apply_symm_apply]
    exact apply_eq_zero_of_mem_spanFlag (fun k _ ↦ hv k) (hgx (apply_mem_spanFlag (j := r) i.isLt))

/-- When `G` preserves `B`, the flag stabilizer normalizes the unipotent subgroup. -/
theorem flagStabilizer_le_normalizer_flagUnipotent (hG : G ≤ B.isometryGroup) :
    G.flagStabilizer x ≤ Subgroup.normalizer (B.flagUnipotent G x : Set G) :=
  fun g hg ↦ Subgroup.mem_normalizer_iff.mpr fun n ↦
    ⟨mul_mul_inv_mem_flagUnipotent hG hg, fun h ↦ by
      simpa [mul_assoc] using mul_mul_inv_mem_flagUnipotent hG (inv_mem hg) h⟩

/-- When `G` preserves `B`, the unipotent subgroup is normal in the flag stabilizer. -/
theorem normal_flagUnipotent_subgroupOf (hG : G ≤ B.isometryGroup) :
    ((B.flagUnipotent G x).subgroupOf (G.flagStabilizer x)).Normal where
  conj_mem _ hn g := mul_mul_inv_mem_flagUnipotent hG g.property hn

end LinearMap
