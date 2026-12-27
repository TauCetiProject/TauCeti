/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, Claude
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Determinants, negation and reindexing along a double coset of `GL ι R`

The determinant is constant on a double coset `s * {g} * t` as soon as every coefficient has
determinant one, and negating a matrix leaves its `(H, t)`-double coset unchanged whenever `-1`
belongs to `H`. Nothing here is arithmetic: the arguments hold over any commutative ring (resp.
ring) and any finite index type.

The arithmetic consumers — `SL_n(ℤ)`, `GL_n(ℤ)`, and the congruence subgroups inside them —
specialise these in `TauCeti.NumberTheory.HeckeRing.GLn.Basic`.

## Main results

* `DoubleCoset.det_eq_of_mem_doubleCoset_of_det_eq_one`: the determinant is constant on a
  double coset whose coefficient sets have determinant one.
* `DoubleCoset.doubleCoset_neg_of_neg_one_mem_left`: negating a matrix leaves its `(H, t)`-double
  coset unchanged when `-1 ∈ H`.
* `Matrix.GeneralLinearGroup.reindex_mem_doubleCoset_map_range`: reindexing along `e : m ≃ n`
  carries the double coset of `x` under the image of `GL_m(R) → GL_m(S)` into the double coset of
  the reindexed `x` under the image of `GL_n(R) → GL_n(S)`.
* `Matrix.GeneralLinearGroup.reindex_diagonal`: reindexing `diag(d)` along `e` gives
  `diag(d ∘ e⁻¹)`.
* `Matrix.GeneralLinearGroup.reindex_mem_doubleCoset_diagonal`: for a diagonal matrix `x = diag(d)`
  the reindexed `x` is `diag(d ∘ e⁻¹)`.
-/

public section

open Matrix
open scoped Pointwise

namespace DoubleCoset

section Det

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]

/-- The determinant is constant on a double coset `s * {a} * t` whose coefficient sets `s` and
`t` consist of matrices of determinant one. -/
lemma det_eq_of_mem_doubleCoset_of_det_eq_one {s t : Set (GL ι R)}
    (hs : ∀ γ ∈ s, (↑γ : Matrix ι ι R).det = 1)
    (ht : ∀ γ ∈ t, (↑γ : Matrix ι ι R).det = 1) {a b : GL ι R}
    (hb : b ∈ doubleCoset a s t) :
    (↑b : Matrix ι ι R).det = (↑a : Matrix ι ι R).det := by
  obtain ⟨γ₁, hγ₁, γ₂, hγ₂, rfl⟩ := mem_doubleCoset.mp hb
  simp [hs γ₁ hγ₁, ht γ₂ hγ₂]

end Det

/-- Whenever `-1` belongs to the left subgroup `H`, negating a matrix in `GL ι R` leaves its
`(H, t)`-double coset unchanged. -/
lemma doubleCoset_neg_of_neg_one_mem_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [Ring R] {H : Subgroup (GL ι R)} {t : Set (GL ι R)}
    (hneg : (-1 : GL ι R) ∈ H) (g : GL ι R) :
    doubleCoset (-g) H t = doubleCoset g H t := by
  rw [doubleCoset, ← neg_one_mul, ← Set.singleton_mul_singleton, ← mul_assoc,
    Subgroup.subgroup_mul_singleton hneg, ← doubleCoset]

end DoubleCoset

namespace Matrix.GeneralLinearGroup

open DoubleCoset

/-- Reindexing along `e : m ≃ n` carries the double coset of `x` under the image of a ring
homomorphism `f : R →+* S` on `GL_m` into the double coset of `reindex S e x` under the image of
`f` on `GL_n`. -/
theorem reindex_mem_doubleCoset_map_range {m n R S : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] (e : m ≃ n) (f : R →+* S)
    {g x : GL m S} (hg : g ∈ doubleCoset x (map (n := m) f).range (map (n := m) f).range) :
    reindex S e g ∈ doubleCoset (reindex S e x) (map (n := n) f).range (map (n := n) f).range := by
  obtain ⟨_, ⟨y, rfl⟩, _, ⟨z, rfl⟩, rfl⟩ := mem_doubleCoset.mp hg
  exact mem_doubleCoset.mpr ⟨_, ⟨reindex R e y, rfl⟩, _, ⟨reindex R e z, rfl⟩, by
    rw [map_mul, map_mul, reindex_map, reindex_map]⟩

/-- Reindexing the diagonal matrix `diag(d)` along `e : m ≃ n` gives `diag(d ∘ e⁻¹)`. -/
theorem reindex_diagonal {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [CommRing R] (e : m ≃ n) (d : m → Rˣ) :
    reindex R e (GeneralLinearGroup.diagonal d) = GeneralLinearGroup.diagonal (d ∘ e.symm) := by
  ext i j
  simp [diagonal_apply]

/-- Reindexing along `e : m ≃ n` carries the double coset of `diag(d)` under the image of
`GL_m(R) → GL_m(S)` into the double coset of `diag(d ∘ e⁻¹)` under the image of
`GL_n(R) → GL_n(S)`. -/
theorem reindex_mem_doubleCoset_diagonal {m n R S : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [CommRing R] [CommRing S] (e : m ≃ n) (f : R →+* S) {g : GL m S} {d : m → Sˣ}
    (hg : g ∈ doubleCoset (GeneralLinearGroup.diagonal d) (map (n := m) f).range
      (map (n := m) f).range) :
    reindex S e g ∈ doubleCoset (GeneralLinearGroup.diagonal (d ∘ e.symm)) (map (n := n) f).range
      (map (n := n) f).range :=
  reindex_diagonal e d ▸ reindex_mem_doubleCoset_map_range e f hg

end Matrix.GeneralLinearGroup
