/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.LeviProjection
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.DiscreteValuationRing

/-!
# The Cartan decomposition of a standard Levi subgroup of `GL`

Let `R` be a discrete valuation ring with fraction field `K`, and let `π ∈ Kˣ` be the image of a
uniformizer. Let `b : m → α` label the indices of a square matrix; the block diagonal matrices for
the partition of `m` into the fibres of `b` form the Levi subgroup `M = TauCeti.leviSubgroup b K` of
`GL m K`. Every element of `M` is a product `k · diag(π ^ a i) · k'`, where `k` and `k'` are block
diagonal with entries in `R` and `a` is antitone on each block. This is the Cartan decomposition of
`GL_n(K)` (`TauCeti.exists_monotone_mem_doubleCoset_diagGL_zpow`) in each block; for a constant `b`
it is that decomposition, for an arbitrary finite linearly ordered index type and with the exponents
in decreasing order.

## Main results

* `TauCeti.exists_eq_map_mul_diagonal_zpow_mul_map_of_mem_leviSubgroup`: existence in the Cartan
  decomposition of a standard Levi subgroup.

## References

* I. G. Macdonald, *Spherical Functions on a Group of p-adic Type*, Ramanujan Institute (1971),
  Chapter II, §2.6.
-/

public section

open Matrix

namespace TauCeti

open BlockTriangularGroup

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {ϖ : R} {π : Kˣ}

/-- The Cartan decomposition of `GL m K` for a finite linearly ordered index type `m`, with
decreasing exponents. -/
private theorem exists_antitone_eq_map_mul_diagonal_mul_map {m : Type*} [Fintype m]
    [LinearOrder m] [DecidableEq m] (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) (g : GL m K) :
    ∃ a : m → ℤ, Antitone a ∧ ∃ k k' : GL m R, g = GeneralLinearGroup.map (algebraMap R K) k *
      GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) *
        GeneralLinearGroup.map (algebraMap R K) k' := by
  let e : m ≃ Fin (Fintype.card m) :=
    (Fintype.orderIsoFinOfCardEq m rfl).symm.toEquiv.trans Fin.revPerm
  obtain ⟨a, ha, h⟩ := exists_monotone_mem_doubleCoset_diagGL_zpow hϖ hπ
    (GeneralLinearGroup.reindex K e g)
  obtain ⟨_, ⟨k, rfl⟩, _, ⟨k', rfl⟩, h⟩ := DoubleCoset.mem_doubleCoset.1 h
  refine ⟨a ∘ e, fun i j hij ↦ ha (Fin.rev_le_rev.2
    ((Fintype.orderIsoFinOfCardEq m rfl).symm.monotone hij)),
    GeneralLinearGroup.reindex R e.symm k, GeneralLinearGroup.reindex R e.symm k', ?_⟩
  apply (GeneralLinearGroup.reindex K e).injective
  rw [h, map_mul, map_mul]
  congr 1
  · congr 1
    · ext i j; simp
    · ext i j; simp [diagonal_apply]
  · ext i j; simp

/-- The case of labels in a finite linear order, where the block diagonal matrices are the values
of `TauCeti.BlockTriangularGroup.blockDiagonalHom`. -/
private theorem exists_eq_of_mem_leviSubgroup_of_fintype {m α : Type*} [Fintype m]
    [LinearOrder m] [DecidableEq m] [LinearOrder α] [Finite α] {b : m → α}
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) {g : GL m K} (hg : g ∈ leviSubgroup b K) :
    ∃ a : m → ℤ, (∀ i j, b i = b j → i ≤ j → a j ≤ a i) ∧
      ∃ k ∈ leviSubgroup b R, ∃ k' ∈ leviSubgroup b R,
        g = GeneralLinearGroup.map (algebraMap R K) k *
          GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) *
            GeneralLinearGroup.map (algebraMap R K) k' := by
  have := Fintype.ofFinite α
  obtain ⟨x, hx⟩ := leviProjection_comp_blockDiagonalHom_surjective (b := b) (R := K) ⟨g, hg⟩
  choose a ha k k' h using fun c ↦ exists_antitone_eq_map_mul_diagonal_mul_map hϖ hπ (x c)
  have hmap (y : ∀ c, GL {i // b i = c} R) :
      GeneralLinearGroup.map (algebraMap R K) (blockDiagonalHom R b y) =
        (blockDiagonalHom K b
          fun c ↦ GeneralLinearGroup.map (algebraMap R K) (y c) : GL m K) := by
    ext i j
    simp [coe_blockDiagonalHom_apply, apply_dite (algebraMap R K)]
  have hcast (i : m) (c : α) (hi : b i = c) : a (b i) ⟨i, rfl⟩ = a c ⟨i, hi⟩ := by
    subst hi; rfl
  have hdiag : GeneralLinearGroup.diagonal (fun i ↦ π ^ a (b i) ⟨i, rfl⟩) =
      (blockDiagonalHom K b
        fun c ↦ GeneralLinearGroup.diagonal fun i ↦ π ^ a c i : GL m K) := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [coe_blockDiagonalHom_apply]
    · simp [coe_blockDiagonalHom_apply, hij]
  refine ⟨fun i ↦ a (b i) ⟨i, rfl⟩, fun i j hij h ↦ ?_,
    _, blockDiagonalHom_mem_leviSubgroup k, _, blockDiagonalHom_mem_leviSubgroup k', ?_⟩
  · exact (hcast j (b i) hij.symm).trans_le (ha (b i) h)
  · have hg' : g = blockDiagonalHom K b x := by
      have h := congrArg (fun y : leviSubgroup b K ↦ ((y : GL m K) : Matrix m m K)) hx
      refine Units.ext (h.symm.trans ?_)
      rw [MonoidHom.comp_apply, coe_leviProjection]
      exact blockDiagonalPart_eq_of_mem_leviSubgroup b (blockDiagonalHom_mem_leviSubgroup x)
    rw [hg', hmap, hmap, hdiag, ← Subgroup.coe_mul, ← Subgroup.coe_mul, ← map_mul, ← map_mul]
    exact congrArg (fun y ↦ (blockDiagonalHom K b y : GL m K)) (funext h)

/-- **The Cartan decomposition of a standard Levi subgroup.** Let `R` be a discrete valuation ring
with fraction field `K` and `π` the image in `Kˣ` of a uniformizer. An element of `GL m K` that is
block diagonal for the labels `b` is `k · diag(π ^ a i) · k'` for matrices `k`, `k'` in `GL m R`
that are block diagonal for `b`, and exponents `a` that are antitone on each block. -/
theorem exists_eq_map_mul_diagonal_zpow_mul_map_of_mem_leviSubgroup {m α : Type*} [Fintype m]
    [LinearOrder m] [DecidableEq m] {b : m → α} (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    {g : GL m K} (hg : g ∈ leviSubgroup b K) :
    ∃ a : m → ℤ, (∀ i j, b i = b j → i ≤ j → a j ≤ a i) ∧
      ∃ k ∈ leviSubgroup b R, ∃ k' ∈ leviSubgroup b R,
        g = GeneralLinearGroup.map (algebraMap R K) k *
          GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) *
            GeneralLinearGroup.map (algebraMap R K) k' := by
  -- Only the partition of the index type matters, so the labels may be taken in some `Fin r`.
  let e := Finite.equivFin (Set.range b)
  have hinj : Function.Injective fun x ↦ (e.symm x : α) :=
    Subtype.val_injective.comp e.symm.injective
  have hb : b = (fun x ↦ (e.symm x : α)) ∘ fun i ↦ e (Set.rangeFactorization b i) := by
    ext i
    exact congrArg Subtype.val (e.symm_apply_apply (Set.rangeFactorization b i)).symm
  rw [hb] at hg ⊢
  simp only [leviSubgroup_comp_of_injective _ hinj, Function.comp_apply, hinj.eq_iff] at hg ⊢
  exact exists_eq_of_mem_leviSubgroup_of_fintype hϖ hπ hg

end TauCeti
