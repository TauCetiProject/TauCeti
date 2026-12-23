/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.LinearAlgebra.Matrix.Residue.Kernel
public import TauCeti.NumberTheory.HeckeRing.CosetSystem.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Minuscule
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transpose
import TauCeti.LinearAlgebra.Matrix.IdealEntries
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# The single cosets of `GL_n(R) η_j GL_n(R)` and kernels of reductions

Let `R` be a discrete valuation ring with fraction field `K`, uniformizer `ϖ` with image `π` in
`K`, residue field `k`, and `K₀ = GL_n(R)`. For `0 ≤ j ≤ n` let
`η_j = diag(π^{(j)}, 1^{(n - j)})` (`HeckeRing.GLn.minusculeDiag π n j`). This file describes the
double coset `K₀ η_j K₀` and its decomposition into single cosets `K₀ g` by the kernel of the
reduction `kⁿ → kⁿ` of an integral representative of `g`, written `ker g` below:

* `HeckeRing.GLn.mem_doubleCoset_minusculeDiag_iff`: `K₀ η_j K₀` is the set `D_j` of the `g` such
  that `g` and `π g⁻¹` are integral and `det g` has valuation `j`; in terms of an integral matrix
  `A` with image `g`, the conditions are `A * B = ϖ • 1` for an integral `B` and
  `det A ~ ϖ ^ j`. In particular `K₀ g K₀ = D_j` for every `g ∈ D_j`
  (`DoubleCoset.doubleCoset_eq_of_mem`), and `D_j` is empty for `j > n`
  (`Matrix.le_card_of_associated_det`).
* `HeckeRing.GLn.mem_doubleCoset_minusculeDiag_iff_forall_mem_range`: the same description of
  `K₀ η_j K₀` by integrality: `g`, `π g⁻¹` are integral and `det g` is `π ^ j` times a unit of `R`.
* `HeckeRing.GLn.mul_inv_mem_integralGL_iff_residueKer_eq`: two such `g, g'` (of any valuations)
  satisfy `g g'⁻¹ ∈ K₀`, that is `K₀ g = K₀ g'`, exactly when the reductions of their integral
  representatives have the same kernel; that kernel has dimension `j` for `g ∈ D_j`
  (`Matrix.finrank_residueKer_eq_of_associated_det`).
* `HeckeRing.GLn.exists_residueKer_minusculeDiagLift_mul_eq`: every `j`-dimensional subspace of
  `kⁿ` is that kernel for some `η_j u` with `u ∈ K₀`.
* `HeckeRing.GLn.exists_mul_eq_smul_one_and_residueKer_eq`: over any local ring, for a non-unit `ϖ`
  and any finite index type `ι`, every subspace of `k^ι` is the kernel of the reduction of an
  integral `A` with `A B = ϖ 1` for an integral `B`;
  `HeckeRing.GLn.exists_generalLinearGroup_residueKer_eq` gives `A` as the matrix of an element of
  `GL_ι(K)`, for a field `K` in which `ϖ` is not zero.
* `HeckeRing.GLn.forall_mul_inv_apply_mem_range_iff`: for such an `A` with image `g ∈ GL_ι(K)`, a
  matrix `y g⁻¹` is integral exactly when `y` is integral and its reduction kills `ker g`.
* `HeckeRing.GLn.map_det_eq_pow_finrank_residueKer`: a character `χ` of `Kˣ` trivial on `Rˣ` has the
  value `χ(π) ^ dim (ker g)` at `det g`.
* `HeckeRing.GLn.isCosetSystem_minusculeDiag_transpose_reps`: for `j ≤ n` and each
  `j`-dimensional subspace `U` of `kⁿ` let `γ_U` be the image of an integral `A` with `A B = ϖ 1`
  for an integral `B` and with `ker Ā = U`; then the left cosets `γ_Uᵀ K₀` are distinct and their
  union is `K₀ η_j K₀`,
  since transposition preserves `K₀ η_j K₀` and swaps left and right cosets
  (`HeckeRing.GLn.transpose_mem_doubleCoset_minusculeDiag_iff`,
  `HeckeRing.GLn.transpose_inv_mul_transpose_mem_integralGL_iff`).

Together, `K₀ g ↦ ker g` is a bijection from the single cosets `K₀ g ⊆ K₀ η_j K₀` to the
`j`-dimensional subspaces of `kⁿ`, with representatives `η_j u`. The number of left cosets
`g K₀ ⊆ K₀ η_j K₀`, which index the split-place Hecke operators `T^{(j)}`, is computed by
`HeckeRing.GLn.degree_minusculeCoset`.

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Princeton
  University Press (1971), §3.2, Proposition 3.16.
* I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed., Oxford (1995),
  Chapter V, §2.

The description of `K₀ η_j K₀` and of its single cosets by the kernel of the reduction is adapted
from grh-lean (<https://github.com/lsernau/grh-lean>, Apache 2.0, Copyright 2026 Anthropic PBC),
`Lib/Weil/Unramified/HeckeGL.lean`, declarations `New.basicDoubleCoset_eq`,
`New.mul_inv_mem_localIntGL_iff`, `New.basicCosetRep` and
`New.basicCosetRep_mem_and_residueKer_eq`. The integrality criterion
`HeckeRing.GLn.forall_mul_inv_apply_mem_range_iff` is adapted from `New.v_mul_inv_le_one_iff` in the
same file, in the version of <https://github.com/leanprover-community/riemann-hypothesis> (commit
`bc0e48a9c6`, Apache 2.0, descended from grh-lean). The coset system of transposed representatives
`HeckeRing.GLn.isCosetSystem_minusculeDiag_transpose_reps` is adapted from the coverage and
distinctness arguments of `New.heckeFun_basicDoubleCoset_inv` and `New.heckeGL_eq_sum` in the same
file.
-/

public section

open Matrix Module IsLocalRing DoubleCoset TauCeti

namespace HeckeRing.GLn

section LocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R] {ϖ : R} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Representatives for the subspaces of the residue space.** Let `R` be a local ring with residue
field `k`, let `ϖ` be a non-unit, and let `ι` be a finite index type. Every subspace `W` of `k^ι` is
the kernel of the reduction of an integral matrix `A` with `A B = ϖ 1` for an integral `B`: take
`A = D u` with `u ∈ GL_ι(R)` and `D` diagonal, with `dim W` entries `ϖ` and the others `1`. -/
theorem exists_mul_eq_smul_one_and_residueKer_eq (hϖ : ¬IsUnit ϖ)
    (W : Submodule (ResidueField R) (ι → ResidueField R)) :
    ∃ A B : Matrix ι ι R, A * B = ϖ • 1 ∧ A.residueKer = W := by
  classical
  have hle : finrank (ResidueField R) W ≤ (Finset.univ : Finset ι).card := by
    simpa using Submodule.finrank_le W
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq hle
  let D : Matrix ι ι R := diagonal fun i ↦ if i ∈ s then ϖ else 1
  let D' : Matrix ι ι R := diagonal fun i ↦ if i ∈ s then 1 else ϖ
  have hDD' : D * D' = ϖ • 1 := by
    rw [diagonal_mul_diagonal, smul_one_eq_diagonal]
    congr 1
    ext i
    split_ifs <;> simp
  -- the reduction of `D` is diagonal, with entry `0` exactly at the elements of `s`
  have hD : finrank (ResidueField R) D.residueKer = finrank (ResidueField R) W := by
    have hentry (i : ι) : residue R (if i ∈ s then ϖ else 1) ≠ 0 ↔ i ∉ s := by
      split_ifs with hi <;> simp [hi, hϖ]
    rw [residueKer_def, finrank_ker_mulVecLin, diagonal_map (map_zero _), rank_diagonal,
      Fintype.card_congr (Equiv.subtypeEquivRight hentry), Fintype.card_subtype_compl,
      Fintype.card_coe, hs]
    exact Nat.sub_sub_self (by simpa using hle)
  obtain ⟨u, hu⟩ := exists_residueKer_mul_eq D hD.symm
  refine ⟨D * (u : Matrix ι ι R), ((u⁻¹ : GL ι R) : Matrix ι ι R) * D', ?_, hu⟩
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc u.val, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    Matrix.one_mul, hDD']

/-- **Representatives in `GL_ι(K)` for the subspaces of the residue space.** Let `ϖ` be a non-unit
of a local ring `R` whose image in the field `K` is not zero. Every subspace `U` of `k^ι` is the
kernel of the reduction of an integral matrix `A` with `A B = ϖ 1` for an integral `B`, and the
image of `A` is the matrix of some `γ ∈ GL_ι(K)`. -/
theorem exists_generalLinearGroup_residueKer_eq {K : Type*} [Field K] [Algebra R K]
    (hϖ : ¬IsUnit ϖ) (h0 : algebraMap R K ϖ ≠ 0)
    (U : Submodule (ResidueField R) (ι → ResidueField R)) :
    ∃ (γ : GL ι K) (A B : Matrix ι ι R),
      A.map (algebraMap R K) = γ ∧ A * B = ϖ • 1 ∧ A.residueKer = U := by
  obtain ⟨A, B, hAB, hU⟩ := exists_mul_eq_smul_one_and_residueKer_eq hϖ U
  have hdet : (A.map (algebraMap R K)).det ≠ 0 :=
    (isLeftRegular_det_left_of_mul_eq_smul_one (IsRegular.of_ne_zero h0).left
      (map_mul_eq_smul_one _ hAB)).ne_zero
  exact ⟨GeneralLinearGroup.mkOfDetNeZero _ hdet, A, B, rfl, hAB, hU⟩

end LocalRing

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] {ϖ : R}

/-- **The single cosets `GL_n(R) g` and the kernel of the reduction.** Let `g, g' ∈ GL_n(K)` have
integral representatives `A, A'` with `A * B = ϖ • 1` and `A' * B' = ϖ • 1` for integral `B, B'`,
that is, `g`, `g'`, `π g⁻¹` and `π g'⁻¹` are integral. Then `g g'⁻¹ ∈ GL_n(R)` exactly when the
reductions of `A` and `A'` have the same kernel. -/
theorem mul_inv_mem_integralGL_iff_residueKer_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hϖ : Irreducible ϖ) (hinj : Function.Injective (algebraMap R K)) {g g' : GL ι K}
    {A B A' B' : Matrix ι ι R} (hA : A.map (algebraMap R K) = g) (h : A * B = ϖ • 1)
    (hA' : A'.map (algebraMap R K) = g') (h' : A' * B' = ϖ • 1) :
    g * g'⁻¹ ∈ integralGL R K ι ↔ A.residueKer = A'.residueKer := by
  rw [eq_comm, ← exists_eq_mul_iff_residueKer_eq hϖ h' h]
  rw [MonoidHom.mem_range]
  refine exists_congr fun U ↦ ?_
  rw [eq_mul_inv_iff_mul_eq, eq_comm]
  simp only [Units.ext_iff, Units.val_mul, GeneralLinearGroup.val_map_apply, ← hA, ← hA',
    ← Matrix.map_mul]
  exact (Matrix.map_injective hinj).eq_iff

variable {π : Kˣ} {n : ℕ}

/-- **Representatives of the single cosets of `K₀ η_j K₀`.** For every subspace `W` of `kⁿ` of
dimension `j`, the integral representative `diag(ϖ^{(j)}, 1^{(n - j)}) u` of `η_j u` has
reduction with kernel `W` for some `u ∈ GL_n(R)`. -/
theorem exists_residueKer_minusculeDiagLift_mul_eq (hϖ : Irreducible ϖ) {j : ℕ}
    {W : Submodule (ResidueField R) (Fin n → ResidueField R)}
    (hW : finrank (ResidueField R) W = j) :
    ∃ U : GL (Fin n) R,
      (minusculeDiagLift ϖ n j * (U : Matrix (Fin n) (Fin n) R)).residueKer = W := by
  have hj : j ≤ n := by simpa [hW] using Submodule.finrank_le W
  refine exists_residueKer_mul_eq (minusculeDiagLift ϖ n j) ?_
  rw [hW, finrank_residueKer_eq_of_associated_det hϖ
    (minusculeDiagLift_mul_minusculeDiagLiftCompl ϖ n j) (by rw [det_minusculeDiagLift ϖ hj])]

section FiniteIndex

variable {a ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If the image in `K` of an integral matrix `A` with zero reduction is invertible, and the index
type is nonempty, then `R → K` is injective. Otherwise a uniformizer would map to `0`, and so would
`A`, whose entries it divides. -/
theorem injective_algebraMap_of_residueKer_eq_top [Nonempty ι] {γ : GL ι K} {A : Matrix ι ι R}
    (hA : A.map (algebraMap R K) = γ) (hU : A.residueKer = ⊤) :
    Function.Injective (algebraMap R K) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have h0 : algebraMap R K ϖ ≠ 0 := fun h0 ↦ by
    have hA0 : A.map (residue R) = 0 := by
      ext i j
      have hj : Pi.single j 1 ∈ A.residueKer := hU ▸ Submodule.mem_top
      simpa using congrFun (mem_residueKer.1 hj) i
    obtain ⟨C, rfl⟩ := (map_eq_zero_iff_exists_eq_smul (f := residue R)
      (ker_residue.trans hϖ.maximalIdeal_eq)).1 hA0
    refine γ.ne_zero ?_
    rw [← hA]
    ext i j
    simp [h0]
  exact IsDiscreteValuationRing.injective_algebraMap_of_irreducible hϖ (Units.val_mk0 h0).symm

/-- **Integrality of `y γ⁻¹` and the kernel of the reduction.** Let `γ ∈ GL_ι(K)` be the image of an
integral matrix `A` with `A B = ϖ 1` for an integral `B`. For a matrix `y` over `K`, the matrix
`y γ⁻¹` is integral exactly when `y` is the image of an integral matrix `Y` whose reduction kills
the kernel of the reduction of `A`. -/
theorem forall_mul_inv_apply_mem_range_iff (hϖ : Irreducible ϖ) {γ : GL ι K} {A B : Matrix ι ι R}
    (hA : A.map (algebraMap R K) = γ) (hAB : A * B = ϖ • 1) (y : Matrix a ι K) :
    (∀ i j, (y * ((γ⁻¹ : GL ι K) : Matrix ι ι K)) i j ∈ (algebraMap R K).range) ↔
      ∃ Y : Matrix a ι R, Y.map (algebraMap R K) = y ∧
        A.residueKer ≤ LinearMap.ker (Y.map (residue R)).mulVecLin := by
  constructor
  · intro h
    choose Z hZ using fun i j ↦ RingHom.mem_range.1 (h i j)
    have hZ' : (Matrix.of Z).map (algebraMap R K) = y * ((γ⁻¹ : GL ι K) : Matrix ι ι K) :=
      Matrix.ext hZ
    refine ⟨Matrix.of Z * A, ?_, (exists_eq_mul_iff_residueKer_le hϖ hAB).1 ⟨_, rfl⟩⟩
    rw [Matrix.map_mul, hZ', hA, Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.mul_one]
  · rintro ⟨Y, rfl, hker⟩ i j
    obtain ⟨Z, rfl⟩ := (exists_eq_mul_iff_residueKer_le hϖ hAB).2 hker
    rw [Matrix.map_mul, hA, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.mul_one]
    exact ⟨Z i j, rfl⟩

/-- **An unramified character at a representative.** Let `χ` be a character of `Kˣ` trivial on
`Rˣ`, and let `γ ∈ GL_ι(K)` be the image of an integral matrix `A` with `A B = ϖ 1` for an integral
`B`. Then `χ(det γ) = χ(π) ^ d`, where `d` is the dimension of the kernel of the reduction of
`A`. -/
theorem map_det_eq_pow_finrank_residueKer {M : Type*} [Monoid M] (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (χ : Kˣ →* M)
    (hχ : ∀ u : Rˣ, χ (Units.map (algebraMap R K).toMonoidHom u) = 1)
    {γ : GL ι K} {A B : Matrix ι ι R} (hA : A.map (algebraMap R K) = γ) (hAB : A * B = ϖ • 1) :
    χ (GeneralLinearGroup.det γ) = χ π ^ finrank (ResidueField R) A.residueKer := by
  obtain ⟨u, hu⟩ := (associated_det_pow_finrank_residueKer hϖ hAB).symm
  have hdet : GeneralLinearGroup.det γ =
      π ^ finrank (ResidueField R) A.residueKer * Units.map (algebraMap R K).toMonoidHom u := by
    ext
    rw [GeneralLinearGroup.val_det_apply, ← hA, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← hu]
    simp [hπ]
  rw [hdet, map_mul, hχ, mul_one, map_pow]

end FiniteIndex

/-- **The double coset `K₀ η_j K₀`.** For `j ≤ n`, an element `g ∈ GL_n(K)` lies in
`GL_n(R) η_j GL_n(R)` exactly when it is the image of an integral matrix `A` with
`A * B = ϖ • 1` for some integral `B` (so that `π g⁻¹` is integral) and `det A` associated to
`ϖ ^ j`. -/
theorem mem_doubleCoset_minusculeDiag_iff (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    {j : ℕ} (hj : j ≤ n) (g : GL (Fin n) K) :
    g ∈ doubleCoset (minusculeDiag π n j) (integralGL R K (Fin n)) (integralGL R K (Fin n)) ↔
      ∃ A B : Matrix (Fin n) (Fin n) R,
        A.map (algebraMap R K) = g ∧ A * B = ϖ • 1 ∧ Associated A.det (ϖ ^ j) := by
  set D := minusculeDiagLift ϖ n j
  set D' := minusculeDiagLiftCompl ϖ n j
  have hDD' : D * D' = ϖ • 1 := minusculeDiagLift_mul_minusculeDiagLiftCompl ϖ n j
  -- `g = u η_j v` lifts to `u D v`, and `π g⁻¹ = v⁻¹ (π η_j⁻¹) u⁻¹` to `v⁻¹ D' u⁻¹`
  have hlift (u v : GL (Fin n) R) :
      ((u : Matrix (Fin n) (Fin n) R) * D * v) * ((v⁻¹ : GL (Fin n) R) * D' * (u⁻¹ : GL _ R)) =
        ϖ • 1 := by
    simp [Matrix.mul_assoc, ← Matrix.mul_assoc D, hDD']
  have hmap (u v : GL (Fin n) R) :
      ((u : Matrix (Fin n) (Fin n) R) * D * v).map (algebraMap R K) =
      ((GeneralLinearGroup.map (algebraMap R K) u * minusculeDiag π n j *
        GeneralLinearGroup.map (algebraMap R K) v : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
    simp [D, Matrix.map_mul, map_minusculeDiagLift hπ]
  constructor
  · rintro hg
    obtain ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩ := mem_doubleCoset.mp hg
    refine ⟨_, _, hmap u v, hlift u v, ?_⟩
    rw [det_mul, det_mul, det_minusculeDiagLift ϖ hj, mul_assoc]
    exact (associated_unit_mul_left _ _ (isUnits_det_units u)).trans
      (associated_mul_unit_left _ _ (isUnits_det_units v))
  · rintro ⟨A, B, hA, h, hdet⟩
    -- `D u` has the kernel of `Ā` for some `u`, and then `A = v (D u)` for some `v`
    obtain ⟨u, hu⟩ := exists_residueKer_minusculeDiagLift_mul_eq hϖ
      (finrank_residueKer_eq_of_associated_det hϖ h hdet)
    have hDu : D * (u : Matrix (Fin n) (Fin n) R) * ((u⁻¹ : GL (Fin n) R) * D') = ϖ • 1 := by
      simp [Matrix.mul_assoc, hDD']
    obtain ⟨v, hv⟩ := (exists_eq_mul_iff_residueKer_eq hϖ hDu h).mpr hu
    refine mem_doubleCoset.mpr ⟨_, ⟨v, rfl⟩, _, ⟨u, rfl⟩, Units.ext ?_⟩
    rw [← hA, hv, ← Matrix.mul_assoc, hmap v u]

/-- **The double coset `K₀ η_j K₀` by integrality.** For `j ≤ n`, an element `g ∈ GL_n(K)` lies in
`GL_n(R) η_j GL_n(R)`, where `η_j = diag(π^{(j)}, 1^{(n - j)})`, exactly when the entries of `g`
and of `π g⁻¹` lie in `R` and `det g` is `π ^ j` times a unit of `R`. -/
theorem mem_doubleCoset_minusculeDiag_iff_forall_mem_range (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) {j : ℕ} (hj : j ≤ n) (g : GL (Fin n) K) :
    g ∈ doubleCoset (minusculeDiag π n j) (integralGL R K (Fin n)) (integralGL R K (Fin n)) ↔
      (∀ a b, (g : Matrix (Fin n) (Fin n) K) a b ∈ (algebraMap R K).range) ∧
      (∀ a b, (π : K) * ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) a b ∈
        (algebraMap R K).range) ∧
      ∃ u : Rˣ, (g : Matrix (Fin n) (Fin n) K).det = algebraMap R K u * (π : K) ^ j := by
  have hinj := IsDiscreteValuationRing.injective_algebraMap_of_irreducible (K := K) hϖ hπ
  -- the image of the scalar matrix `ϖ • 1` is `π • 1`
  have hscalar : (ϖ • (1 : Matrix (Fin n) (Fin n) R)).map (algebraMap R K) =
      (π : K) • (1 : Matrix (Fin n) (Fin n) K) := by
    ext a b
    by_cases hab : a = b <;> simp [hab, hπ]
  have hg : (g : Matrix (Fin n) (Fin n) K) * ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hg' : ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * g = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [mem_doubleCoset_minusculeDiag_iff hϖ hπ hj]
  constructor
  · rintro ⟨A, B, hA, hAB, u, hu⟩
    -- `B` is an integral representative of `π g⁻¹`
    have hB : B.map (algebraMap R K) =
        (π : K) • ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
      have h := congrArg (fun M ↦
        ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * M.map (algebraMap R K)) hAB
      simp only [Matrix.map_mul, hA, hscalar, ← Matrix.mul_assoc, hg', Matrix.one_mul,
        Matrix.mul_smul, Matrix.mul_one] at h
      exact h
    refine ⟨fun a b ↦ ⟨A a b, by rw [← hA, map_apply]⟩,
      fun a b ↦ ⟨B a b, by rw [← smul_eq_mul, ← Matrix.smul_apply, ← hB, map_apply]⟩,
      u⁻¹, ?_⟩
    have hdet : A.det = ↑u⁻¹ * ϖ ^ j := by rw [Units.eq_inv_mul_iff_mul_eq, mul_comm, hu]
    rw [← hA, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet, map_mul, map_pow, hπ]
  · rintro ⟨hA, hB, u, hu⟩
    choose A hA using fun a b ↦ RingHom.mem_range.mp (hA a b)
    choose B hB using fun a b ↦ RingHom.mem_range.mp (hB a b)
    have hAg : (Matrix.of A).map (algebraMap R K) = g := by
      ext a b
      simp [hA]
    have hBg : (Matrix.of B).map (algebraMap R K) =
        (π : K) • ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
      ext a b
      simp [hB]
    refine ⟨Matrix.of A, Matrix.of B, hAg, Matrix.map_injective hinj ?_, ⟨u⁻¹, ?_⟩⟩
    · dsimp only
      rw [Matrix.map_mul, hAg, hBg, hscalar, Matrix.mul_smul, hg]
    · have hdet : (Matrix.of A).det = u * ϖ ^ j := hinj (by
        rw [RingHom.map_det, RingHom.mapMatrix_apply, hAg, hu, map_mul, map_pow, hπ])
      rw [hdet, mul_comm (u : R), _root_.mul_assoc, Units.mul_inv, mul_one]

/-- **The single cosets of `K₀ η_j K₀` indexed by subspaces.** Let `j ≤ n`, and for each
`j`-dimensional subspace `U` of `kⁿ` let `γ_U ∈ GL_n(K)` be the image of an integral matrix `A` with
`A B = ϖ 1` for an integral `B` and with `ker Ā = U`. Then the cosets `γ_Uᵀ K₀`, one for each such
`U`, are distinct and their union is `K₀ η_j K₀`. -/
theorem isCosetSystem_minusculeDiag_transpose_reps (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) {j : ℕ} (hj : j ≤ n)
    (γ : Submodule (ResidueField R) (Fin n → ResidueField R) → GL (Fin n) K)
    (hγ : ∀ U : Submodule (ResidueField R) (Fin n → ResidueField R),
      finrank (ResidueField R) U = j → ∃ A B : Matrix (Fin n) (Fin n) R,
        A.map (algebraMap R K) = γ U ∧ A * B = ϖ • 1 ∧ A.residueKer = U) :
    Subgroup.IsCosetSystem (integralGL R K (Fin n)) (integralGL R K (Fin n)) (minusculeDiag π n j)
      fun U : {U : Submodule (ResidueField R) (Fin n → ResidueField R) //
          finrank (ResidueField R) U = j} ↦
        (GeneralLinearGroup.transposeMulEquiv (Fin n) (γ U)).unop := by
  have hinj := IsDiscreteValuationRing.injective_algebraMap_of_irreducible hϖ hπ
  set K₀ := integralGL R K (Fin n)
  set tr : GL (Fin n) K → GL (Fin n) K := fun g ↦ (GeneralLinearGroup.transposeMulEquiv _ g).unop
  refine ⟨fun ⟨U, hU⟩ ↦ ?_, fun g hg ↦ ?_, fun ⟨U, hU⟩ ⟨U', hU'⟩ h ↦ Subtype.ext ?_⟩
  · -- each `γ_Uᵀ` lies in `K₀ η_j K₀`, as `det A` is associated to `ϖ ^ dim U = ϖ ^ j`
    obtain ⟨A, B, hA, hAB, hker⟩ := hγ U hU
    rw [transpose_mem_doubleCoset_minusculeDiag_iff, mem_doubleCoset_minusculeDiag_iff hϖ hπ hj]
    refine ⟨A, B, hA, hAB, ?_⟩
    have hdet := associated_det_pow_finrank_residueKer hϖ hAB
    rwa [hker, hU] at hdet
  · -- every `g ∈ K₀ η_j K₀` lies in `γ_Uᵀ K₀` for `U` the kernel of `gᵀ`
    have hg' : tr g ∈ doubleCoset (minusculeDiag π n j) K₀ K₀ :=
      (transpose_mem_doubleCoset_minusculeDiag_iff π j g).2 hg
    obtain ⟨A', B', hA', hAB', hdet⟩ := (mem_doubleCoset_minusculeDiag_iff hϖ hπ hj _).1 hg'
    have hU : finrank (ResidueField R) A'.residueKer = j :=
      finrank_residueKer_eq_of_associated_det hϖ hAB' hdet
    obtain ⟨A, B, hA, hAB, hker⟩ := hγ _ hU
    refine Set.mem_iUnion.2 ⟨⟨_, hU⟩, (mem_leftCoset_iff _).2 (SetLike.mem_coe.2 ?_)⟩
    have hgg : tr (tr g) = g := GeneralLinearGroup.transposeMulEquiv_transposeMulEquiv g
    rw [← hgg, transpose_inv_mul_transpose_mem_integralGL_iff,
      mul_inv_mem_integralGL_iff_residueKer_eq hϖ hinj hA' hAB' hA hAB, hker]
  · -- distinct subspaces give distinct cosets `γ_Uᵀ K₀`
    obtain ⟨A, B, hA, hAB, rfl⟩ := hγ U hU
    obtain ⟨A', B', hA', hAB', rfl⟩ := hγ U' hU'
    have h' := QuotientGroup.eq.mp h
    rw [transpose_inv_mul_transpose_mem_integralGL_iff,
      mul_inv_mem_integralGL_iff_residueKer_eq hϖ hinj hA' hAB' hA hAB] at h'
    exact h'.symm

end HeckeRing.GLn
