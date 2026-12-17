/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Bipartite.StaggeredMass
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum

/-!
# The staggered mass on the path

Adding the staggered (Kogut–Susskind) mass term `m · S`, `S = diagonal ((-1) ^ x)`, to the
open tight-binding chain `-t · A(Pₙ)` opens a spectral gap around `0`: no eigenvalue lies in
`(-|m|, |m|)`, and for odd `n` the bound is attained.

The path is bipartite with parts given by the parity of the vertex (`pathParityColoring`), so
`pathSublattice n` is an instance of `SimpleGraph.coloringSign`. The anticommutation
`S A = -(A S)` comes from `AdjMatrix/ColoringSign.lean`, and the norm identity
`‖(m S - t A) v‖² = m² ‖v‖² + t² ‖A v‖²` and the spectral gap `|m| ≤ |E|` come from
`Bipartite/StaggeredMass.lean`. For odd `n` the bound is
attained: `pathSinVec n ((n + 1) / 2)` lies in the kernel of `A` (`PathGraph/AdjSpectrum.lean`)
and is supported on the even vertices, so it is an eigenvector with eigenvalue `m`.

## Main results

- `TauCeti.pathSublattice` : the sublattice sign matrix `diagonal ((-1) ^ x)` on `Fin n`.
- `TauCeti.pathSublattice_mul_adjMatrix` : `S A(Pₙ) = -(A(Pₙ) S)`.
- `TauCeti.abs_le_abs_of_staggeredPathHamiltonian_mulVec` : every eigenvalue `E` of
  `m S - t A(Pₙ)` satisfies `|m| ≤ |E|`.
- `TauCeti.exists_staggeredPathHamiltonian_mulVec_eq_smul` : for odd `n`, `m` is an eigenvalue,
  so the bound is attained.

## References

* J. Kogut and L. Susskind, *Hamiltonian formulation of Wilson's lattice gauge theories*,
  Phys. Rev. D 11 (1975), 395–408.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §1.4.4.
-/

public section

open Matrix Real SimpleGraph

namespace TauCeti

variable {n : ℕ}

/-- The proper two-colouring of the path graph `Pₙ` by vertex parity (`true` on odd sites):
Mathlib's `pathGraph.bicoloring`, which is `true` on even sites, with the colours swapped. -/
def pathParityColoring (n : ℕ) : (pathGraph n).Coloring Bool :=
  (pathGraph n).recolorOfEquiv Equiv.boolNot (pathGraph.bicoloring n)

@[simp]
theorem pathParityColoring_apply (n : ℕ) (x : Fin n) :
    pathParityColoring n x = decide (Odd (x : ℕ)) := by
  -- `recolorOfEquiv` and `pathGraph.bicoloring` unfold definitionally to `!decide (x % 2 = 0)`;
  -- there is no Mathlib lemma for their application, so `change` exposes that value.
  change (!decide ((x : ℕ) % 2 = 0)) = _
  rcases Nat.mod_two_eq_zero_or_one (x : ℕ) with h | h <;> simp [Nat.odd_iff, h]

/-- The sublattice sign matrix `S = diagonal ((-1) ^ x)` on the vertices of the path. -/
noncomputable def pathSublattice (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal fun x => (-1) ^ (x : ℕ)

/-- The open chain with staggered mass: `m S - t A(Pₙ)`. -/
noncomputable def staggeredPathHamiltonian (t m : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  m • pathSublattice n - t • (pathGraph n).adjMatrix ℝ

theorem pathSublattice_def (n : ℕ) :
    pathSublattice n = diagonal fun x : Fin n => (-1 : ℝ) ^ (x : ℕ) := by
  rw [pathSublattice]

/-- `pathSublattice n` is the colouring sign matrix of the parity colouring
`pathParityColoring n`. -/
theorem pathSublattice_eq_coloringSign (n : ℕ) :
    pathSublattice n = coloringSign ℝ (pathParityColoring n) := by
  ext i j
  simp only [pathSublattice, coloringSign_apply, diagonal_apply, pathParityColoring_apply]
  split_ifs with hij hc
  · exact (decide_eq_true_iff.mp hc).neg_one_pow
  · exact (Nat.not_odd_iff_even.mp (decide_eq_true_iff.not.mp hc)).neg_one_pow
  · rfl

@[simp]
theorem pathSublattice_apply (i j : Fin n) :
    pathSublattice n i j = if i = j then (-1) ^ (i : ℕ) else 0 := by
  simp [pathSublattice, diagonal_apply]

@[simp]
theorem pathSublattice_mulVec (v : Fin n → ℝ) (x : Fin n) :
    (pathSublattice n *ᵥ v) x = (-1) ^ (x : ℕ) * v x := by
  simp [pathSublattice, mulVec_diagonal]

theorem staggeredPathHamiltonian_def (t m : ℝ) (n : ℕ) :
    staggeredPathHamiltonian t m n = m • pathSublattice n - t • (pathGraph n).adjMatrix ℝ := by
  rw [staggeredPathHamiltonian]

@[simp]
theorem staggeredPathHamiltonian_apply (t m : ℝ) (n : ℕ) (i j : Fin n) :
    staggeredPathHamiltonian t m n i j =
      m * pathSublattice n i j - t * (pathGraph n).adjMatrix ℝ i j := by
  simp [staggeredPathHamiltonian_def]

@[simp]
theorem pathSublattice_mul_self : pathSublattice n * pathSublattice n = 1 := by
  rw [pathSublattice_eq_coloringSign, coloringSign_mul_self]

/-- The path is bipartite by parity, so `S` anticommutes with its adjacency matrix. -/
theorem pathSublattice_mul_adjMatrix :
    pathSublattice n * (pathGraph n).adjMatrix ℝ =
      -((pathGraph n).adjMatrix ℝ * pathSublattice n) := by
  rw [pathSublattice_eq_coloringSign, coloringSign_mul_adjMatrix]

/-- `‖(m S - t A) v‖² = m² ‖v‖² + t² ‖A v‖²`. -/
theorem staggeredPathHamiltonian_mulVec_dotProduct_self (t m : ℝ) (v : Fin n → ℝ) :
    (staggeredPathHamiltonian t m n *ᵥ v) ⬝ᵥ (staggeredPathHamiltonian t m n *ᵥ v) =
      m ^ 2 * (v ⬝ᵥ v) +
        t ^ 2 * (((pathGraph n).adjMatrix ℝ *ᵥ v) ⬝ᵥ ((pathGraph n).adjMatrix ℝ *ᵥ v)) := by
  rw [staggeredPathHamiltonian_def, pathSublattice_eq_coloringSign]
  exact coloringSign_sub_adjMatrix_mulVec_dotProduct_self (pathParityColoring n) t m v

/-- **Spectral gap.** Every eigenvalue `E` of `m S - t A(Pₙ)` satisfies `|m| ≤ |E|`. -/
theorem abs_le_abs_of_staggeredPathHamiltonian_mulVec {t m E : ℝ} {v : Fin n → ℝ}
    (hv : v ≠ 0) (hE : staggeredPathHamiltonian t m n *ᵥ v = E • v) : |m| ≤ |E| := by
  rw [staggeredPathHamiltonian_def, pathSublattice_eq_coloringSign] at hE
  exact abs_le_abs_of_coloringSign_sub_adjMatrix_mulVec (pathParityColoring n) hv hE

/-- For odd `n` the middle sine vector is supported on the even vertices, so `S` fixes it. -/
@[simp]
theorem pathSublattice_mulVec_pathSinVec_half (hn : Odd n) :
    pathSublattice n *ᵥ pathSinVec n ((n + 1) / 2) = pathSinVec n ((n + 1) / 2) := by
  ext x
  rw [pathSublattice_mulVec, pathSinVec_apply, mul_div_two_div_succ_of_odd π hn]
  rcases Nat.even_or_odd (x : ℕ) with he | ho
  · rw [he.neg_one_pow, one_mul]
  · have h : (2 * (((x : ℕ) + 1) / 2 : ℕ) : ℝ) = (x : ℕ) + 1 :=
      mod_cast Nat.two_mul_div_two_of_even ho.add_one
    rw [← h, show π / 2 * (2 * ((((x : ℕ) + 1) / 2 : ℕ) : ℝ)) =
      ((((x : ℕ) + 1) / 2 : ℕ) : ℝ) * π by ring, sin_nat_mul_pi, mul_zero]

/-- For odd `n`, `m` is an eigenvalue of `m S - t A(Pₙ)` with eigenvector
`pathSinVec n ((n + 1) / 2)`. -/
theorem staggeredPathHamiltonian_mulVec_pathSinVec_half (hn : Odd n) (t m : ℝ) :
    staggeredPathHamiltonian t m n *ᵥ pathSinVec n ((n + 1) / 2) =
      m • pathSinVec n ((n + 1) / 2) := by
  rw [staggeredPathHamiltonian_def, sub_mulVec, smul_mulVec, smul_mulVec,
    pathSublattice_mulVec_pathSinVec_half hn, adjMatrix_pathGraph_mulVec_pathSinVec_half hn,
    smul_zero, sub_zero]

/-- **The bound is attained.** For odd `n`, `m` is an eigenvalue of `m S - t A(Pₙ)`, so the
bound `abs_le_abs_of_staggeredPathHamiltonian_mulVec` is sharp. -/
theorem exists_staggeredPathHamiltonian_mulVec_eq_smul (hn : Odd n) (t m : ℝ) :
    ∃ v : Fin n → ℝ, v ≠ 0 ∧ staggeredPathHamiltonian t m n *ᵥ v = m • v :=
  ⟨pathSinVec n ((n + 1) / 2), pathSinVec_ne_zero (by obtain ⟨k, rfl⟩ := hn; omega)
    (by obtain ⟨k, rfl⟩ := hn; omega), staggeredPathHamiltonian_mulVec_pathSinVec_half hn t m⟩

end TauCeti
