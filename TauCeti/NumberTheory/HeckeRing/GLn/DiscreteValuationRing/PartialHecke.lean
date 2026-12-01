/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Echelon.Rows
public import TauCeti.LinearAlgebra.Matrix.ResidueKernel
public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.ResidueKernel
public import TauCeti.RepresentationTheory.HeckeOperator

import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Partial Hecke sums of `GL_n` over a discretely valued field and the hyperplane count

Let `R` be a discrete valuation ring with uniformizer `ϖ`, residue field `k` with `q` elements,
and `K` a field containing `R`, with `ϖ ↦ π`. Let `K₀ = GL_n(R)`. For `0 ≤ j ≤ n` the double
coset `K₀ diag(π, …, π, 1, …, 1) K₀` (`j` entries `π`) is the set of `g ∈ GL_n(K)` whose lattice
`L = g Rⁿ` satisfies `ϖ Rⁿ ⊆ L ⊆ Rⁿ` with `Rⁿ / L` of length `j`; its left cosets `g K₀` are
these lattices (`HeckeRing.GLn.mem_doubleCoset_minusculeDiag_iff`). The **partial cosets**
`HeckeRing.GLn.partialCosets K n ϖ r j` are those `g` whose lattice also contains the first `r`
standard basis vectors `e_0, …, e_{r-1}`, and the **partial Hecke sum**
`Representation.partialHeckeOperator ρ ϖ r j` of a representation `ρ` of `GL_n(K)` is
`T_{r,j} = ∑ ρ(g)`, a `finsum` over the cosets `g K₀` in that set at chosen representatives `g`
(by the `finsum` convention it is `0` if there are infinitely many such cosets). For a finite
residue field there are finitely many (`HeckeRing.GLn.finite_support_indicator_partialCosets`), and
on `K₀`-invariant vectors the sum does not depend on the representatives
(`Representation.heckeOperator_apply_eq_sum`).

In terms of an integral representative `A` of `g` and the integral matrix `B` with
`A * B = ϖ • 1` (so `B` represents `π g⁻¹`), the lattice of `g` contains `e_b` exactly when the
column `b` of `B` is divisible by `ϖ`. For `r = 0` and `j ≤ n` the partial sum is the Hecke
operator of the minuscule double coset, for `j = 0` it is the identity on `K₀`-invariant vectors,
and for `r ≥ n` and `j > 0` it vanishes.

The **hyperplane count** relates the partial sums at `r` and `r + 1`. Let `b_r` be the diagonal
matrix with `π` at the place `r` and `1` elsewhere, and `x` a `K₀`-invariant vector. Dividing the
row `r` of a representative by `ϖ` matches the lattices at `(r + 1, j)` translated by `b_r` with
those at `(r, j + 1)` whose row `r` vanishes modulo `ϖ`. Averaging over the `q^{n-1-r}` unipotent
matrices `n_u` whose row `r` is an echelon row `u = (0, …, 0, 1, *, …, *)` of `kⁿ` and whose other
rows are those of `1`, a lattice at `(r, j + 1)` is counted once for each `u` in the kernel of the
transposed reduction of its representative: there are `q^j` such `u` if the lattice does not
contain `e_r`, and none if it does. For every linear map `ψ` invariant under these unipotent
matrices this gives

`q^{n-1-r} ψ(ρ(b_r) T_{r+1,j} x) = q^j ψ(T_{r,j+1} x - T_{r+1,j+1} x)`.

This is the inductive step of Satake's formula for the Hecke operators of `GL_n`: for an exponent
`ψ = ℓ` of `ρ`, on which `ρ(b_r)` acts by a scalar, it is the recursion of the elementary symmetric
functions.

## Main definitions

* `HeckeRing.GLn.partialCosets K n ϖ r j`: the `g ∈ GL_n(K)` with `ϖ Rⁿ ⊆ g Rⁿ ⊆ Rⁿ`, `Rⁿ / g Rⁿ`
  of length `j`, and `e_0, …, e_{r-1} ∈ g Rⁿ`.
* `Representation.partialHeckeOperator ρ ϖ r j`: the partial Hecke sum `T_{r,j}`.

## Main results

* `HeckeRing.GLn.mul_mem_partialCosets_iff`, `HeckeRing.GLn.map_mul_mem_partialCosets_iff`: the
  partial cosets are right `GL_n(R)`-invariant, and left invariant under the integral matrices
  fixing `e_0, …, e_{r-1}`.
* `HeckeRing.GLn.partialCosets_zero_left`, `HeckeRing.GLn.partialCosets_zero_right`,
  `HeckeRing.GLn.partialCosets_eq_empty`: the cases `r = 0`, `j = 0`, and `r ≥ n`, `j > 0`.
* `HeckeRing.GLn.inv_diagGL_mulSingle_mul_mem_partialCosets_iff`: dividing the row `r` by `ϖ`.
* `Matrix.card_echelonRows_mem_residueKer_transpose`: the number of echelon rows in the kernel of
  the transposed reduction.
* `Representation.partialHeckeOperator_hyperplane_count`: the hyperplane count.

## References

* I. G. Macdonald, *Spherical functions on a group of `p`-adic type*, Publications of the
  Ramanujan Institute 2 (1971).
* I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed., Oxford (1995),
  Chapter V, §2.

The partial sums and the hyperplane count are adapted from grh-lean
(<https://github.com/lsernau/grh-lean>, Apache 2.0, Copyright 2026 Anthropic PBC),
`Lib/LocalGL/Iwahori/HeckeDegrees.lean`, declarations `New.partialCosets`, `New.partialHecke`,
`New.inv_mul_mem_partialCosets_iff`, `New.mem_partialCosets_iff_residueKer`,
`New.card_echelonRows_mem_residueKer` and `New.partialHecke_hyperplane_count`. There the lattices
are described through the valuation of the completion of a number field; here they are described
by integral representatives over a discrete valuation ring.
-/

public section

open Matrix Module IsLocalRing TauCeti Finset

namespace Matrix

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {n : ℕ} {ϖ : R}

open scoped Classical in
/-- **Echelon rows in the kernel of `Āᵀ`.** Let `A * B = ϖ • 1` for a uniformizer `ϖ`, with
`det A` associated to `ϖ ^ (j + 1)`, and let the first `r` columns of `B` be divisible by `ϖ`.
Among the echelon rows `(0, …, 0, 1, *, …, *)` of `kⁿ` with the `1` at `r`, `q ^ j` lie in the
kernel of the reduction of `Aᵀ` if the column `r` of `B` is not divisible by `ϖ`, and none
otherwise. In lattice terms: the lattice `A Rⁿ` contains `e_0, …, e_{r-1}`, the rows `u` counted
are the linear forms `u ⬝ᵥ ·` vanishing on `A Rⁿ` modulo `ϖ`, and there are none exactly when
`e_r ∈ A Rⁿ`. -/
theorem card_echelonRows_mem_residueKer_transpose [Fintype (ResidueField R)]
    (hϖ : Irreducible ϖ) {A B : Matrix (Fin n) (Fin n) R} (h : A * B = ϖ • 1) {j : ℕ}
    (hdet : Associated A.det (ϖ ^ (j + 1))) (r : Fin n) (hB : ∀ b < r, ∀ a, ϖ ∣ B a b) :
    #{u ∈ echelonRows (ResidueField R) r | u ∈ Aᵀ.residueKer} =
      if ∀ a, ϖ ∣ B a r then 0 else Fintype.card (ResidueField R) ^ j := by
  have hBA := (mul_eq_smul_one_comm (mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero)).mp h
  have hT : Aᵀ * Bᵀ = ϖ • 1 := by rw [← transpose_mul, hBA, transpose_smul, transpose_one]
  rw [Fin.card_echelonRows_mem_submodule r _ fun u hu i hi ↦
      (forall_dvd_apply_iff_forall_mem_residueKer_transpose hϖ h i).mp (hB i hi) u hu,
    finrank_residueKer_eq_of_associated_det hϖ hT (by rwa [det_transpose]), Nat.add_sub_cancel]
  simp only [← forall_dvd_apply_iff_forall_mem_residueKer_transpose hϖ h r]

end Matrix

namespace HeckeRing.GLn

section Defs

variable {R : Type*} [CommRing R] (K : Type*) [CommRing K] [Algebra R K] (n : ℕ)

/-- The **partial cosets** `𝓛_{r,j}`: the `g ∈ GL_n(K)` with an integral representative `A` and an
integral `B` with `A * B = ϖ • 1` and `det A` associated to `ϖ ^ j`, such that the first `r` columns
of `B` are divisible by `ϖ`. For a uniformizer `ϖ` these are the `g` whose lattice `g Rⁿ` lies
between `ϖ Rⁿ` and `Rⁿ` with colength `j` and contains the first `r` standard basis vectors; it is a
union of left cosets of `GL_n(R)` (`HeckeRing.GLn.mul_mem_partialCosets_iff`). -/
def partialCosets (ϖ : R) (r j : ℕ) : Set (GL (Fin n) K) :=
  {g | ∃ A B : Matrix (Fin n) (Fin n) R, A.map (algebraMap R K) = g ∧ A * B = ϖ • 1 ∧
    Associated A.det (ϖ ^ j) ∧ ∀ b : Fin n, (b : ℕ) < r → ∀ a, ϖ ∣ B a b}

variable {K n} {ϖ : R} {r j : ℕ} {g : GL (Fin n) K}

/-- The defining property of the partial cosets, for modules that import them: the definition is
not exposed. -/
@[simp]
theorem mem_partialCosets :
    g ∈ partialCosets K n ϖ r j ↔ ∃ A B : Matrix (Fin n) (Fin n) R,
      A.map (algebraMap R K) = g ∧ A * B = ϖ • 1 ∧ Associated A.det (ϖ ^ j) ∧
        ∀ b : Fin n, (b : ℕ) < r → ∀ a, ϖ ∣ B a b :=
  Iff.rfl

variable (K n ϖ j) in
/-- The partial cosets shrink as more basis vectors are required to lie in the lattice. -/
theorem antitone_partialCosets : Antitone fun r ↦ partialCosets K n ϖ r j := by
  rintro r r' h g ⟨A, B, hA, hAB, hdet, hB⟩
  exact ⟨A, B, hA, hAB, hdet, fun b hb ↦ hB b (hb.trans_le h)⟩

/-- The partial cosets are right `GL_n(R)`-invariant. -/
theorem mul_mem_partialCosets (hg : g ∈ partialCosets K n ϖ r j) {k : GL (Fin n) K}
    (hk : k ∈ integralGL R K (Fin n)) : g * k ∈ partialCosets K n ϖ r j := by
  obtain ⟨A, B, hA, hAB, hdet, hB⟩ := hg
  obtain ⟨U, rfl⟩ := hk
  refine ⟨A * U, ((U⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) * B, ?_, ?_, ?_, ?_⟩
  · simp [Matrix.map_mul, hA]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (U : Matrix (Fin n) (Fin n) R)]
    simp [hAB]
  · rw [det_mul]
    exact (associated_mul_unit_left _ _ (isUnits_det_units U)).trans hdet
  · intro b hb a
    rw [Matrix.mul_apply]
    exact Finset.dvd_sum fun c _ ↦ dvd_mul_of_dvd_right (hB b hb c) _

/-- The partial cosets are unions of left cosets of `GL_n(R)`. -/
theorem mul_mem_partialCosets_iff {k : GL (Fin n) K} (hk : k ∈ integralGL R K (Fin n)) :
    g * k ∈ partialCosets K n ϖ r j ↔ g ∈ partialCosets K n ϖ r j :=
  ⟨fun h ↦ by simpa using mul_mem_partialCosets h (inv_mem hk),
    fun h ↦ mul_mem_partialCosets h hk⟩

/-- The indicator of the partial cosets is right `GL_n(R)`-invariant. -/
theorem indicator_partialCosets_mul {S : Type*} [Zero S] [One S] (g : GL (Fin n) K)
    {k : GL (Fin n) K} (hk : k ∈ integralGL R K (Fin n)) :
    (partialCosets K n ϖ r j).indicator (1 : GL (Fin n) K → S) (g * k) =
      (partialCosets K n ϖ r j).indicator 1 g := by
  classical
  simp only [Set.indicator_apply, mul_mem_partialCosets_iff hk, Pi.one_apply]

/-- An invertible matrix whose first `r` columns are those of `1` has the same first `r` columns
in its inverse. -/
private theorem inv_apply_eq_one_apply {U : GL (Fin n) R}
    (hU : ∀ a b : Fin n, (b : ℕ) < r →
      (U : Matrix (Fin n) (Fin n) R) a b = (1 : Matrix (Fin n) (Fin n) R) a b)
    (a b : Fin n) (hb : (b : ℕ) < r) :
    ((U⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) a b =
      (1 : Matrix (Fin n) (Fin n) R) a b := by
  have h : ((U⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) * U = 1 := by simp
  have h' := congrArg (fun M : Matrix (Fin n) (Fin n) R ↦ M a b) h
  simp only [Matrix.mul_apply, hU _ b hb] at h'
  simpa [Matrix.one_apply] using h'

/-- The partial cosets are invariant under left multiplication by `GL_n(R)` elements fixing
the first `r` basis vectors. -/
private theorem map_mul_mem_partialCosets {U : GL (Fin n) R}
    (hU : ∀ a b : Fin n, (b : ℕ) < r →
      (U : Matrix (Fin n) (Fin n) R) a b = (1 : Matrix (Fin n) (Fin n) R) a b)
    (hg : g ∈ partialCosets K n ϖ r j) :
    GeneralLinearGroup.map (algebraMap R K) U * g ∈ partialCosets K n ϖ r j := by
  obtain ⟨A, B, hA, hAB, hdet, hB⟩ := hg
  refine ⟨U * A, B * ((U⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R), ?_, ?_, ?_, ?_⟩
  · simp [Matrix.map_mul, hA]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, hAB]
    simp
  · rw [det_mul]
    exact (associated_unit_mul_left _ _ (isUnits_det_units U)).trans hdet
  · intro b hb a
    rw [Matrix.mul_apply]
    simpa [inv_apply_eq_one_apply hU _ b hb, Matrix.one_apply] using hB b hb a

/-- The partial cosets are invariant under left multiplication by the elements of `GL_n(R)`
fixing the first `r` standard basis vectors. -/
theorem map_mul_mem_partialCosets_iff {U : GL (Fin n) R}
    (hU : ∀ a b : Fin n, (b : ℕ) < r →
      (U : Matrix (Fin n) (Fin n) R) a b = (1 : Matrix (Fin n) (Fin n) R) a b) :
    GeneralLinearGroup.map (algebraMap R K) U * g ∈ partialCosets K n ϖ r j ↔
      g ∈ partialCosets K n ϖ r j := by
  refine ⟨fun h ↦ ?_, map_mul_mem_partialCosets hU⟩
  simpa [← mul_assoc] using map_mul_mem_partialCosets (inv_apply_eq_one_apply hU) h

/-- Membership in the partial cosets read off from any integral representative `A` of `g`, with
`A * B = ϖ • 1`, when `R → K` is injective. -/
theorem mem_partialCosets_iff_of_map_eq (hinj : Function.Injective (algebraMap R K))
    {A B : Matrix (Fin n) (Fin n) R} (hA : A.map (algebraMap R K) = g) (h : A * B = ϖ • 1) :
    g ∈ partialCosets K n ϖ r j ↔
      Associated A.det (ϖ ^ j) ∧ ∀ b : Fin n, (b : ℕ) < r → ∀ a, ϖ ∣ B a b := by
  refine ⟨fun ⟨A', B', hA', h', hdet, hB⟩ ↦ ?_, fun ⟨hdet, hB⟩ ↦ ⟨A, B, hA, h, hdet, hB⟩⟩
  obtain rfl : A = A' := Matrix.map_injective hinj (hA.trans hA'.symm)
  -- `g B = g B'` over `K`, and `g` is invertible
  obtain rfl : B = B' := Matrix.map_injective hinj <| (Units.mul_right_inj g).mp <| by
    rw [← hA, ← Matrix.map_mul, ← Matrix.map_mul, h, h']
  exact ⟨hdet, hB⟩

/-- The partial cosets of colength `0` are the elements of `GL_n(R)`. -/
@[simp]
theorem partialCosets_zero_right (ϖ : R) (r : ℕ) :
    partialCosets K n ϖ r 0 = integralGL R K (Fin n) := by
  ext g
  refine ⟨fun ⟨A, _, hA, _, hdet, _⟩ ↦ mem_integralGL_iff.mpr
    ⟨A, associated_one_iff_isUnit.mp (by simpa using hdet), hA⟩, ?_⟩
  rintro ⟨U, rfl⟩
  refine ⟨U, ϖ • ((U⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R), rfl, by simp,
    by simp, fun b _ a ↦ by simp⟩

end Defs

section Domain

variable {R : Type*} [CommRing R] [IsDomain R] {K : Type*} [CommRing K] [Algebra R K] {n : ℕ}
  {ϖ : R} {π : Kˣ} {r j : ℕ} {g : GL (Fin n) K}

/-- **The lattices of positive colength miss a basis vector.** For `r ≥ n` and `j > 0` there are
no partial cosets: a lattice containing all basis vectors is `Rⁿ`. -/
theorem partialCosets_eq_empty (hϖ : ϖ ≠ 0) (hϖ' : ¬IsUnit ϖ) (hr : n ≤ r) (hj : j ≠ 0) :
    partialCosets K n ϖ r j = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun g ⟨A, B, _, h, hdet, hB⟩ ↦ ?_
  -- `B = ϖ • C` with `A * C = 1`, so `det A` is a unit
  choose C hC using fun a b ↦ hB b (b.isLt.trans_le hr) a
  have hAC : A * Matrix.of C = 1 := smul_right_injective _ hϖ <| by
    simp only
    rw [← Matrix.mul_smul, ← h]
    congr 1
    ext a b
    simp [hC]
  have hunit : IsUnit A.det := IsUnit.of_mul_eq_one _ (by rw [← det_mul, hAC, det_one])
  exact hϖ' (isUnit_of_dvd_unit (dvd_pow_self ϖ hj)
    (hdet.isUnit_iff.mp hunit))

omit [IsDomain R] in
/-- The integral diagonal matrix with `ϖ` at the place `r` and `1` elsewhere represents the
diagonal matrix with `π` at `r`. -/
private theorem map_diagonal_mulSingle (hπ : algebraMap R K ϖ = π) (r : Fin n) :
    (diagonal (Pi.mulSingle r ϖ)).map (algebraMap R K) =
      ((diagGL (Pi.mulSingle r π) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
  rw [diagGL_coe, diagonal_map (map_zero _)]
  congr 1
  ext i
  by_cases hi : i = r
  · subst hi
    simp [hπ]
  · simp [hi]

omit [IsDomain R] in
/-- Multiplying the row `r` of a representative of `b_r⁻¹ g` by `ϖ`: if `b_r⁻¹ g` lies in the
partial cosets at `(r + 1, j)`, then `g` lies in those at `(r, j + 1)` and has an integral
representative whose row `r` is divisible by `ϖ`. -/
private theorem mem_partialCosets_of_inv_diagGL_mulSingle_mul_mem (hπ : algebraMap R K ϖ = π)
    (hϖ : ϖ ∈ nonZeroDivisors R) (r : Fin n)
    (h : (diagGL (Pi.mulSingle r π))⁻¹ * g ∈ partialCosets K n ϖ (r + 1) j) :
    g ∈ partialCosets K n ϖ r (j + 1) ∧
      ∃ A : Matrix (Fin n) (Fin n) R, A.map (algebraMap R K) = g ∧ ∀ c, ϖ ∣ A r c := by
  obtain ⟨A', B', hA', h', hdet, hB⟩ := h
  set D : Matrix (Fin n) (Fin n) R := diagonal (Pi.mulSingle r ϖ)
  -- divide the column `r` of `B'` by `ϖ`
  choose c hc using hB r (Nat.lt_succ_self r)
  set B : Matrix (Fin n) (Fin n) R := Matrix.of fun a b ↦ if b = r then c a else B' a b
  have hBD : B * D = B' := by
    ext a b
    by_cases hb : b = r
    · subst hb
      simp [B, D, hc, mul_comm]
    · simp [B, D, hb]
  have hA : (D * A').map (algebraMap R K) = g := by
    rw [Matrix.map_mul, map_diagonal_mulSingle hπ r, hA', ← Units.val_mul, mul_inv_cancel_left]
  refine ⟨⟨D * A', B, hA, ?_, ?_, fun b hb a ↦ ?_⟩, D * A', hA, fun a ↦ by simp [D]⟩
  · rw [← mul_eq_smul_one_comm hϖ, ← Matrix.mul_assoc, hBD]
    exact (mul_eq_smul_one_comm hϖ).mp h'
  · rw [det_mul, pow_succ', show D.det = ϖ by simp [D, det_diagonal]]
    exact hdet.mul_left ϖ
  · have hbr : b ≠ r := fun h ↦ by subst h; exact hb.false
    simpa [B, hbr] using hB b (hb.trans (Nat.lt_succ_self _)) a

/-- Dividing the row `r` of a representative of `g` by `ϖ`: if `g` lies in the partial cosets at
`(r, j + 1)` and its representative has row `r` divisible by `ϖ`, then `b_r⁻¹ g` lies in those at
`(r + 1, j)`. -/
private theorem inv_diagGL_mulSingle_mul_mem_partialCosets
    (hinj : Function.Injective (algebraMap R K)) (hπ : algebraMap R K ϖ = π) (hϖ : ϖ ≠ 0)
    (r : Fin n) (hg : g ∈ partialCosets K n ϖ r (j + 1)) {A : Matrix (Fin n) (Fin n) R}
    (hA : A.map (algebraMap R K) = g) (hAr : ∀ c, ϖ ∣ A r c) :
    (diagGL (Pi.mulSingle r π))⁻¹ * g ∈ partialCosets K n ϖ (r + 1) j := by
  obtain ⟨A₀, B, hA₀, h, hdet, hB⟩ := hg
  obtain rfl : A₀ = A := Matrix.map_injective hinj (hA₀.trans hA.symm)
  set D : Matrix (Fin n) (Fin n) R := diagonal (Pi.mulSingle r ϖ)
  -- divide the row `r` of `A` by `ϖ`
  choose c hc using hAr
  set A' : Matrix (Fin n) (Fin n) R := Matrix.of fun i b ↦ if i = r then c b else A₀ i b
  have hDA : D * A' = A₀ := by
    ext i b
    by_cases hi : i = r
    · subst hi
      simp [A', D, hc]
    · simp [A', D, hi]
  refine ⟨A', B * D, ?_, ?_, ?_, fun b hb a ↦ ?_⟩
  · rw [Units.val_mul, ← hA, ← hDA, Matrix.map_mul, map_diagonal_mulSingle hπ r,
      ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  · have hϖ0 := mem_nonZeroDivisors_of_ne_zero hϖ
    rw [← Matrix.mul_assoc, (mul_eq_smul_one_comm hϖ0).mp (by rwa [← Matrix.mul_assoc, hDA])]
  · rw [← hDA, det_mul, pow_succ', show D.det = ϖ by simp [D, det_diagonal]] at hdet
    exact hdet.of_mul_left (Associated.refl ϖ) hϖ
  · rw [mul_diagonal]
    by_cases hbr : b = r
    · subst hbr
      simp
    · simpa [Pi.mulSingle_apply, hbr] using
        hB b (by have := Fin.val_ne_of_ne hbr; omega) a

/-- **Dividing the row `r` by `ϖ`.** Let `b_r` be the diagonal matrix with `π` at the place `r`
and `1` elsewhere. Then `b_r⁻¹ g` lies in the partial cosets at `(r + 1, j)` exactly when `g` lies
in those at `(r, j + 1)` and has an integral representative whose row `r` is divisible by `ϖ`:
the lattice of `b_r⁻¹ g` contains `e_r` exactly when that of `g` contains `ϖ e_r`, which always
holds. -/
theorem inv_diagGL_mulSingle_mul_mem_partialCosets_iff
    (hinj : Function.Injective (algebraMap R K)) (hπ : algebraMap R K ϖ = π) (r : Fin n) :
    (diagGL (Pi.mulSingle r π))⁻¹ * g ∈ partialCosets K n ϖ (r + 1) j ↔
      g ∈ partialCosets K n ϖ r (j + 1) ∧
        ∃ A : Matrix (Fin n) (Fin n) R, A.map (algebraMap R K) = g ∧ ∀ c, ϖ ∣ A r c := by
  have hϖ : ϖ ≠ 0 := by
    rintro rfl
    have := hinj.nontrivial
    exact π.ne_zero (by rw [← hπ, map_zero])
  exact ⟨mem_partialCosets_of_inv_diagGL_mulSingle_mul_mem hπ (mem_nonZeroDivisors_of_ne_zero hϖ) r,
    fun ⟨hg, _, hA, hAr⟩ ↦ inv_diagGL_mulSingle_mul_mem_partialCosets hinj hπ hϖ r hg hA hAr⟩

end Domain

section DiscreteValuationRing

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [CommRing K] [Algebra R K] {n : ℕ} {ϖ : R}

/-- **The partial cosets are finitely many cosets.** For a finite residue field, the indicator of
the partial cosets is supported on finitely many left cosets of `GL_n(R)`: a coset `g GL_n(R)` in
it is determined by the kernel of the transposed reduction of a representative of `g`. -/
theorem finite_support_indicator_partialCosets {S : Type*} [Zero S] [One S]
    [Finite (ResidueField R)] (hϖ : Irreducible ϖ) (r j : ℕ) :
    (Function.support fun q : GL (Fin n) K ⧸ integralGL R K (Fin n) ↦
      (partialCosets K n ϖ r j).indicator (1 : GL (Fin n) K → S) q.out).Finite := by
  set s := Function.support fun q : GL (Fin n) K ⧸ integralGL R K (Fin n) ↦
    (partialCosets K n ϖ r j).indicator (1 : GL (Fin n) K → S) q.out
  have hs (q : s) : q.val.out ∈ partialCosets K n ϖ r j := by
    by_contra h
    exact q.property (Set.indicator_of_notMem h _)
  choose A B hA h _ _ using hs
  have hϖ0 := mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero
  have hT (q : s) : (A q)ᵀ * (B q)ᵀ = ϖ • 1 := by
    rw [← transpose_mul, (mul_eq_smul_one_comm hϖ0).mp (h q), transpose_smul, transpose_one]
  have : Finite (Submodule (ResidueField R) (Fin n → ResidueField R)) :=
    Finite.of_injective _ SetLike.coe_injective
  -- `A q'ᵀ = U A qᵀ` makes `q.out⁻¹ q'.out` the image of `Uᵀ ∈ GL_n(R)`
  have : Finite s := Finite.of_injective (fun q : s ↦ (A q)ᵀ.residueKer) fun q q' hqq' ↦ by
    obtain ⟨U, hU⟩ := (exists_eq_mul_iff_residueKer_eq hϖ (hT q) (hT q')).mpr hqq'
    have hA' : A q' = A q * (U : Matrix (Fin n) (Fin n) R)ᵀ := by
      simpa using congrArg transpose hU
    refine Subtype.ext ?_
    rw [← QuotientGroup.out_eq' q.val, ← QuotientGroup.out_eq' q'.val, QuotientGroup.eq]
    refine mem_integralGL_iff.mpr ⟨(U : Matrix (Fin n) (Fin n) R)ᵀ, by simp, ?_⟩
    rw [Units.val_mul, ← hA q', hA', Matrix.map_mul, hA q, ← Matrix.mul_assoc, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, Matrix.one_mul]
  exact Set.toFinite s

end DiscreteValuationRing

section Field

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] {n : ℕ} {ϖ : R} {π : Kˣ} {r j : ℕ} {g : GL (Fin n) K}

/-- **The partial cosets at `r = 0`.** For `j ≤ n` the partial cosets with no condition on basis
vectors form the minuscule double coset `GL_n(R) diag(π^{(j)}, 1^{(n - j)}) GL_n(R)`. -/
theorem partialCosets_zero_left (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) (hj : j ≤ n) :
    partialCosets K n ϖ 0 j =
      DoubleCoset.doubleCoset (minusculeDiag π n j) (integralGL R K (Fin n) : Set (GL (Fin n) K))
        (integralGL R K (Fin n)) := by
  ext g
  rw [mem_doubleCoset_minusculeDiag_iff hϖ hπ hj]
  simp

/-! ### The averaging over echelon rows -/

/-- An element of `GL_n(R)` whose row `r` lifts `u` at the places right of `r` and has `1` at `r`,
and whose other rows are those of `1`. -/
private noncomputable def rowLift (r : Fin n) (u : Fin n → ResidueField R) : GL (Fin n) R :=
  GeneralLinearGroup.mk'' (Matrix.of fun i c ↦ if i = r ∧ r < c then
      Function.surjInv residue_surjective (u c) else (1 : Matrix (Fin n) (Fin n) R) i c) <| by
    have hdiag (i : Fin n) : ¬ (i = r ∧ r < i) := fun ⟨hi, h⟩ ↦ lt_irrefl _ (hi ▸ h)
    rw [det_of_isUpperTriangular]
    · simp [hdiag, Matrix.one_apply]
    · intro i c hci
      have : ¬ (i = r ∧ r < c) := fun ⟨hi, hc⟩ ↦ (hi ▸ hci).asymm hc
      simp [this, Matrix.one_apply, (show c < i from hci).ne']

/-- `rowLift r u` agrees with `1` outside the entries `(r, c)` with `r < c`. -/
private theorem rowLift_apply_of_or (r : Fin n) (u : Fin n → ResidueField R) {i c : Fin n}
    (h : i ≠ r ∨ c ≤ r) :
    (rowLift r u : Matrix (Fin n) (Fin n) R) i c = (1 : Matrix (Fin n) (Fin n) R) i c := by
  have : ¬ (i = r ∧ r < c) := fun ⟨hi, hc⟩ ↦ h.elim (· hi) hc.not_ge
  simp [rowLift, this]

/-- For an echelon row `u`, the row `r` of `rowLift r u` reduces to `u`. -/
private theorem residue_rowLift_apply [Fintype (ResidueField R)] (r : Fin n)
    {u : Fin n → ResidueField R} (hu : u ∈ echelonRows (ResidueField R) r) (c : Fin n) :
    residue R ((rowLift r u : Matrix (Fin n) (Fin n) R) r c) = u c := by
  obtain ⟨hur, hu0⟩ := (mem_echelonRows _ r).mp hu
  rcases lt_trichotomy c r with hc | hc | hc
  · rw [rowLift_apply_of_or r u (Or.inr hc.le), Matrix.one_apply_ne hc.ne', map_zero, hu0 c hc]
  · rw [hc, rowLift_apply_of_or r u (Or.inr le_rfl), Matrix.one_apply_eq, map_one, hur]
  · simp [rowLift, hc, Function.surjInv_eq]

/-- For `g` in the partial cosets at `(r, j + 1)` with representative `A`, and `U ∈ GL_n(R)`
fixing `e_0, …, e_{r-1}`, the element `b_r⁻¹ U g` lies in the partial cosets at `(r + 1, j)`
exactly when the reduction of the row `r` of `U` lies in the kernel of the reduction of `Aᵀ`. -/
private theorem inv_diagGL_mulSingle_mul_map_mul_mem_partialCosets_iff (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (r : Fin n) {A : Matrix (Fin n) (Fin n) R}
    (hA : A.map (algebraMap R K) = g) (hg : g ∈ partialCosets K n ϖ r (j + 1)) {U : GL (Fin n) R}
    (hU : ∀ a b : Fin n, (b : ℕ) < r →
      (U : Matrix (Fin n) (Fin n) R) a b = (1 : Matrix (Fin n) (Fin n) R) a b) :
    (diagGL (Pi.mulSingle r π))⁻¹ * (GeneralLinearGroup.map (algebraMap R K) U * g) ∈
        partialCosets K n ϖ (r + 1) j ↔
      (fun c ↦ residue R ((U : Matrix (Fin n) (Fin n) R) r c)) ∈ Aᵀ.residueKer := by
  have hinj :=
    TauCeti.IsDiscreteValuationRing.injective_of_map_ne_zero (algebraMap R K) hϖ (hπ ▸ π.ne_zero)
  have hUA : ((U : Matrix (Fin n) (Fin n) R) * A).map (algebraMap R K) =
      ((GeneralLinearGroup.map (algebraMap R K) U * g : GL (Fin n) K) : Matrix _ _ K) := by
    simp [Matrix.map_mul, hA]
  have hdvd (x : R) : ϖ ∣ x ↔ residue R x = 0 := by
    rw [residue_eq_zero_iff, hϖ.maximalIdeal_eq, Ideal.mem_span_singleton]
  -- the row `r` of `U A` reduces to the row `r` of `Ū` times `Ā`
  have hrow (c : Fin n) : residue R (((U : Matrix (Fin n) (Fin n) R) * A) r c) =
      ((fun c ↦ residue R ((U : Matrix (Fin n) (Fin n) R) r c)) ᵥ* A.map (residue R)) c := by
    simp [Matrix.mul_apply, vecMul, dotProduct]
  rw [inv_diagGL_mulSingle_mul_mem_partialCosets_iff hinj hπ, map_mul_mem_partialCosets_iff hU,
    and_iff_right hg, mem_residueKer, transpose_map, mulVec_transpose, funext_iff]
  refine ⟨fun ⟨A', hA', hdiv⟩ c ↦ ?_,
    fun h ↦ ⟨_, hUA, fun c ↦ (hdvd _).mpr (by simpa [hrow] using h c)⟩⟩
  obtain rfl : (U : Matrix (Fin n) (Fin n) R) * A = A' :=
    Matrix.map_injective hinj (hUA.trans hA'.symm)
  simpa [hrow] using (hdvd _).mp (hdiv c)

/-- If `b_r⁻¹ n_u g` lies in the partial cosets at `(r + 1, j)`, then `g` lies in those at
`(r, j + 1)`. -/
private theorem mem_partialCosets_of_inv_diagGL_mulSingle_mul_rowLift_mul_mem
    (hinj : Function.Injective (algebraMap R K)) (hπ : algebraMap R K ϖ = π) (r : Fin n)
    (u : Fin n → ResidueField R)
    (h : (diagGL (Pi.mulSingle r π))⁻¹ *
      (GeneralLinearGroup.map (algebraMap R K) (rowLift r u) * g) ∈
        partialCosets K n ϖ (r + 1) j) :
    g ∈ partialCosets K n ϖ r (j + 1) :=
  (map_mul_mem_partialCosets_iff fun _ _ hb ↦ rowLift_apply_of_or r u
    (Or.inr (Fin.le_of_lt hb))).mp
      ((inv_diagGL_mulSingle_mul_mem_partialCosets_iff hinj hπ r).mp h).1

open scoped Classical in
/-- **The count of hyperplanes, on single cosets.** The number of echelon rows `u` with
`b_r⁻¹ n_u g` in the partial cosets at `(r + 1, j)` is `q ^ j` if `g` lies in the partial cosets
at `(r, j + 1)` but not at `(r + 1, j + 1)`, and `0` otherwise. -/
private theorem card_filter_echelonRows_mem_partialCosets [Fintype (ResidueField R)]
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) (r : Fin n) (j : ℕ) (g : GL (Fin n) K) :
    #{u ∈ echelonRows (ResidueField R) r | (diagGL (Pi.mulSingle r π))⁻¹ *
        (GeneralLinearGroup.map (algebraMap R K) (rowLift r u) * g) ∈
          partialCosets K n ϖ (r + 1) j} =
      if g ∈ partialCosets K n ϖ r (j + 1) ∧ g ∉ partialCosets K n ϖ (r + 1) (j + 1) then
        Fintype.card (ResidueField R) ^ j else 0 := by
  have hinj :=
    TauCeti.IsDiscreteValuationRing.injective_of_map_ne_zero (algebraMap R K) hϖ (hπ ▸ π.ne_zero)
  by_cases hg : g ∈ partialCosets K n ϖ r (j + 1)
  · obtain ⟨A, B, hA, h, hdet, hB⟩ := id hg
    rw [filter_congr fun u hu ↦
        (inv_diagGL_mulSingle_mul_map_mul_mem_partialCosets_iff hϖ hπ r hA hg
          fun _ _ hb ↦ rowLift_apply_of_or r u (Or.inr (Fin.le_of_lt hb))).trans
          (by rw [show (fun c ↦ residue R ((rowLift r u : Matrix (Fin n) (Fin n) R) r c)) = u
            from funext (residue_rowLift_apply r hu)]),
      card_echelonRows_mem_residueKer_transpose hϖ h hdet r fun b hb ↦ hB b hb]
    have hmem : g ∈ partialCosets K n ϖ (r + 1) (j + 1) ↔ ∀ a, ϖ ∣ B a r := by
      rw [mem_partialCosets_iff_of_map_eq hinj hA h]
      refine ⟨fun ⟨_, h'⟩ ↦ h' r (Nat.lt_succ_self r), fun h' ↦ ⟨hdet, fun b hb a ↦ ?_⟩⟩
      rcases (Nat.lt_succ_iff_lt_or_eq.mp hb) with hb | hb
      · exact hB b hb a
      · exact Fin.ext hb ▸ h' a
    simp only [hmem, hg, true_and, ite_not]
  · rw [card_eq_zero.mpr (filter_eq_empty_iff.mpr fun u _ hu ↦
      hg (mem_partialCosets_of_inv_diagGL_mulSingle_mul_rowLift_mul_mem hinj hπ r u hu))]
    simp [hg]

/-- **The count of hyperplanes, on the coefficient of one coset.** The indicator of the partial
cosets at `(r + 1, j)`, at `b_r⁻¹ n_u g` and summed over the echelon rows `u`, together with
`q ^ j` times the indicator at `(r + 1, j + 1)`, is `q ^ j` times the indicator at `(r, j + 1)`. -/
private theorem mul_indicator_add_sum_indicator_partialCosets [Fintype (ResidueField R)]
    {S : Type*} [CommSemiring S] (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) (r : Fin n)
    (j : ℕ) (g : GL (Fin n) K) :
    (Fintype.card (ResidueField R) ^ j : S) *
        (partialCosets K n ϖ (r + 1) (j + 1)).indicator 1 g +
      ∑ u ∈ echelonRows (ResidueField R) r, (partialCosets K n ϖ (r + 1) j).indicator 1
        ((diagGL (Pi.mulSingle r π))⁻¹ *
          (GeneralLinearGroup.map (algebraMap R K) (rowLift r u) * g)) =
      (Fintype.card (ResidueField R) ^ j : S) * (partialCosets K n ϖ r (j + 1)).indicator 1 g := by
  classical
  have hanti := antitone_partialCosets K n ϖ (j + 1) (Nat.le_succ r)
  simp only [Set.indicator_apply, Pi.one_apply, sum_boole,
    card_filter_echelonRows_mem_partialCosets hϖ hπ r j g]
  by_cases h₂ : g ∈ partialCosets K n ϖ (r + 1) (j + 1)
  · simp [h₂, hanti h₂]
  · by_cases h₁ : g ∈ partialCosets K n ϖ r (j + 1) <;> simp [h₁, h₂]

end Field

end HeckeRing.GLn

namespace Representation

open HeckeRing.GLn

section Defs

variable {R : Type*} [CommRing R] {K : Type*} [CommRing K] [Algebra R K] {n : ℕ}
  {S V : Type*} [CommSemiring S] [AddCommMonoid V] [Module S V]

/-- The **partial Hecke sum** `T_{r,j} = ∑ ρ(g)` of a representation `ρ` of `GL_n(K)`: the Hecke
operator of the indicator of the partial cosets `HeckeRing.GLn.partialCosets K n ϖ r j`, a `finsum`
over the left cosets `g GL_n(R)` in that set at chosen representatives `g` (`0` by the `finsum`
convention if there are infinitely many such cosets). For a uniformizer `ϖ` these cosets are the
lattices `ϖ Rⁿ ⊆ L ⊆ Rⁿ` of colength `j` containing the first `r` standard basis vectors; for a
finite residue field they are finitely many
(`HeckeRing.GLn.finite_support_indicator_partialCosets`), and on `GL_n(R)`-invariant vectors the
sum does not depend on the representatives (`Representation.heckeOperator_apply_eq_sum`). For
`r = 0` and `j ≤ n` it is the Hecke operator of the minuscule double coset
(`Representation.partialHeckeOperator_zero_left`). -/
noncomputable def partialHeckeOperator (ρ : Representation S (GL (Fin n) K) V) (ϖ : R)
    (r j : ℕ) : Module.End S V :=
  ρ.heckeOperator (integralGL R K (Fin n)) ((partialCosets K n ϖ r j).indicator 1)

/-- The defining equation of `partialHeckeOperator`, for modules that import it: the definition
is not exposed. -/
theorem partialHeckeOperator_def (ρ : Representation S (GL (Fin n) K) V) (ϖ : R) (r j : ℕ) :
    ρ.partialHeckeOperator ϖ r j =
      ρ.heckeOperator (integralGL R K (Fin n)) ((partialCosets K n ϖ r j).indicator 1) :=
  (rfl)

/-- On `GL_n(R)`-invariant vectors, the partial Hecke sum of colength `0` is the identity. -/
theorem partialHeckeOperator_zero_right_apply (ρ : Representation S (GL (Fin n) K) V) (ϖ : R)
    (r : ℕ) {x : V} (hx : x ∈ weightSpace (ρ.comp (integralGL R K (Fin n)).subtype) 1) :
    ρ.partialHeckeOperator ϖ r 0 x = x := by
  have h1 : (1 : GL (Fin n) K) ∈ partialCosets K n ϖ r 0 := by
    rw [partialCosets_zero_right]
    exact one_mem _
  rw [partialHeckeOperator_def, heckeOperator_apply_eq_sum (indicator_partialCosets_mul) hx
    (s := (Finset.univ : Finset Unit)) (r := fun _ ↦ 1) (fun _ _ _ _ _ ↦ rfl) fun g hg ↦ ⟨(),
      Finset.mem_univ _, ?_⟩]
  · simp [-partialCosets_zero_right, h1]
  · have hg' : g ∈ integralGL R K (Fin n) := by
      rw [← SetLike.mem_coe, ← partialCosets_zero_right ϖ r]
      exact Set.mem_of_indicator_ne_zero hg
    exact QuotientGroup.eq.mpr (by simpa using hg')

end Defs

section Domain

variable {R : Type*} [CommRing R] [IsDomain R] {K : Type*} [CommRing K] [Algebra R K] {n : ℕ}
  {ϖ : R} {S V : Type*} [CommSemiring S] [AddCommMonoid V] [Module S V]
  (ρ : Representation S (GL (Fin n) K) V)

/-- For `r ≥ n` and `j > 0` the partial Hecke sum vanishes: no lattice of positive colength
contains all basis vectors. -/
theorem partialHeckeOperator_eq_zero (hϖ : ϖ ≠ 0) (hϖ' : ¬IsUnit ϖ) {r j : ℕ} (hr : n ≤ r)
    (hj : j ≠ 0) : ρ.partialHeckeOperator ϖ r j = 0 := by
  simp [partialHeckeOperator_def, partialCosets_eq_empty hϖ hϖ' hr hj, heckeOperator_def]

end Domain

section Field

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] {n : ℕ} {ϖ : R} {π : Kˣ}

/-- For `r = 0` and `j ≤ n` the partial Hecke sum is the Hecke operator of the minuscule double
coset `GL_n(R) diag(π^{(j)}, 1^{(n - j)}) GL_n(R)`. -/
theorem partialHeckeOperator_zero_left {S V : Type*} [CommSemiring S] [AddCommMonoid V]
    [Module S V] (ρ : Representation S (GL (Fin n) K) V) (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) {j : ℕ} (hj : j ≤ n) :
    ρ.partialHeckeOperator ϖ 0 j =
      ρ.doubleCosetOperator (integralGL R K (Fin n)) (minusculeDiag π n j) := by
  rw [partialHeckeOperator_def, partialCosets_zero_left hϖ hπ hj, doubleCosetOperator_def]

variable {S V : Type*} [CommSemiring S] [AddCommGroup V] [Module S V]
  (ρ : Representation S (GL (Fin n) K) V)

/-- The partial Hecke sums at `(r + 1, j)`, translated by `n_u⁻¹ b_r` and summed over the echelon
rows `u`, together with `q ^ j` times the partial sum at `(r + 1, j + 1)`, give `q ^ j` times the
partial sum at `(r, j + 1)`. -/
private theorem sum_echelonRows_apply_partialHeckeOperator [Fintype (ResidueField R)]
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) {x : V}
    (hx : x ∈ weightSpace (ρ.comp (integralGL R K (Fin n)).subtype) 1) (r : Fin n) (j : ℕ) :
    ∑ u ∈ echelonRows (ResidueField R) r,
        ρ ((GeneralLinearGroup.map (algebraMap R K) (rowLift r u))⁻¹ *
          diagGL (Pi.mulSingle r π)) (ρ.partialHeckeOperator ϖ (r + 1) j x) +
        (Fintype.card (ResidueField R) ^ j : S) • ρ.partialHeckeOperator ϖ (r + 1) (j + 1) x =
      (Fintype.card (ResidueField R) ^ j : S) • ρ.partialHeckeOperator ϖ r (j + 1) x := by
  classical
  have hinj :=
    TauCeti.IsDiscreteValuationRing.injective_of_map_ne_zero (algebraMap R K) hϖ (hπ ▸ π.ne_zero)
  set q : S := Fintype.card (ResidueField R) ^ j
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ → GL (Fin n) K → S,
      ∀ r j, f r j = (partialCosets K n ϖ r j).indicator 1 := ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : (Fin n → ResidueField R) → GL (Fin n) K, ∀ u,
      y u = (GeneralLinearGroup.map (algebraMap R K) (rowLift r u))⁻¹ *
        diagGL (Pi.mulSingle r π) := ⟨_, fun _ ↦ rfl⟩
  have hy' (u : Fin n → ResidueField R) (g : GL (Fin n) K) : (y u)⁻¹ * g =
      (diagGL (Pi.mulSingle r π))⁻¹ *
        (GeneralLinearGroup.map (algebraMap R K) (rowLift r u) * g) := by
    rw [hy, _root_.mul_inv_rev, inv_inv, mul_assoc]
  simp only [partialHeckeOperator_def, ← hf, ← hy]
  have hfin (r j : ℕ) :
      (Function.support fun q : GL (Fin n) K ⧸ integralGL R K (Fin n) ↦ f r j q.out).Finite := by
    rw [hf]
    exact finite_support_indicator_partialCosets hϖ r j
  -- the translate of `f (r + 1) j` by `y u` is supported in `partialCosets K n ϖ r (j + 1)`
  have hsub (u : Fin n → ResidueField R) (g : GL (Fin n) K) (hg : f (r + 1) j ((y u)⁻¹ * g) ≠ 0) :
      f r (j + 1) g ≠ 0 := by
    rw [hf, hy'] at hg
    rw [hf, Set.indicator_of_mem (mem_partialCosets_of_inv_diagGL_mulSingle_mul_rowLift_mul_mem
      hinj hπ r u (Set.mem_of_indicator_ne_zero hg))]
    rwa [Set.indicator_of_mem (Set.mem_of_indicator_ne_zero hg)] at hg
  have htr (u : Fin n → ResidueField R) :
      ρ (y u) (ρ.heckeOperator (integralGL R K (Fin n)) (f (r + 1) j) x) =
        ρ.heckeOperator (integralGL R K (Fin n)) (fun g ↦ f (r + 1) j ((y u)⁻¹ * g)) x := by
    refine (heckeOperator_apply_comp_inv_mul (fun g k hk ↦ ?_) (hfin _ _) hx (y u)).symm
    rw [hf]
    exact indicator_partialCosets_mul g hk
  -- both sides are Hecke operators of functions, which agree by the count of hyperplanes
  have hL := heckeOperator_sum (ρ := ρ) (K := integralGL R K (Fin n))
    (insertNone (echelonRows (ResidueField R) r)) (fun i ↦ i.elim q fun _ ↦ 1)
    (fun i ↦ i.elim (f (r + 1) (j + 1)) fun u g ↦ f (r + 1) j ((y u)⁻¹ * g)) <| by
      rintro (_ | u) -
      · exact hfin _ _
      · exact (hfin r (j + 1)).subset fun q hq ↦ hsub u _ hq
  have hR := heckeOperator_sum (ρ := ρ) (K := integralGL R K (Fin n)) {()} (fun _ ↦ q)
    (fun _ ↦ f r (j + 1)) fun _ _ ↦ hfin _ _
  simp only [sum_insertNone, sum_singleton, Option.elim, one_mul, one_smul] at hL hR
  simp only [htr]
  rw [add_comm, ← LinearMap.smul_apply, ← LinearMap.sum_apply, ← LinearMap.add_apply, ← hL,
    ← LinearMap.smul_apply, ← hR]
  refine congrArg (fun F ↦ ρ.heckeOperator (integralGL R K (Fin n)) F x) (funext fun g ↦ ?_)
  simpa only [hf, hy'] using mul_indicator_add_sum_indicator_partialCosets hϖ hπ r j g

/-- **The hyperplane count.** Let `ϖ` be a uniformizer of `R` with image `π`, `q` the number of
elements of the residue field, `x` a `GL_n(R)`-invariant vector, `r < n`, and `b_r` the diagonal
matrix with `π` at the place `r` and `1` elsewhere. Let `ψ` be a linear map invariant under the
elements of `GL_n(R)` that agree with `1` outside the entries `(r, c)` with `c > r`. Then the
partial Hecke sums `T_{r,j}` satisfy
`q ^ (n - 1 - r) • ψ (ρ b_r (T_{r+1,j} x)) = q ^ j • ψ (T_{r,j+1} x - T_{r+1,j+1} x)`. -/
theorem partialHeckeOperator_hyperplane_count [Finite (ResidueField R)] (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) {x : V}
    (hx : x ∈ weightSpace (ρ.comp (integralGL R K (Fin n)).subtype) 1) (r : Fin n) (j : ℕ)
    {W : Type*} [AddCommMonoid W] [Module S W] (ψ : V →ₗ[S] W)
    (hψ : ∀ U : GL (Fin n) R, (∀ i c : Fin n, i ≠ r ∨ c ≤ r →
        (U : Matrix (Fin n) (Fin n) R) i c = (1 : Matrix (Fin n) (Fin n) R) i c) →
      ∀ z, ψ (ρ (GeneralLinearGroup.map (algebraMap R K) U) z) = ψ z) :
    Nat.card (ResidueField R) ^ (n - 1 - r) •
        ψ (ρ (diagGL (Pi.mulSingle r π)) (ρ.partialHeckeOperator ϖ (r + 1) j x)) =
      Nat.card (ResidueField R) ^ j •
        ψ (ρ.partialHeckeOperator ϖ r (j + 1) x - ρ.partialHeckeOperator ϖ (r + 1) (j + 1) x) := by
  have := Fintype.ofFinite (ResidueField R)
  -- `ψ` does not see the unipotent factors `n_u⁻¹`
  have hψinv (u : Fin n → ResidueField R) (z : V) :
      ψ (ρ ((GeneralLinearGroup.map (algebraMap R K) (rowLift r u))⁻¹ *
        diagGL (Pi.mulSingle r π)) z) = ψ (ρ (diagGL (Pi.mulSingle r π)) z) := by
    rw [map_mul, mul_apply_eq_comp, ← hψ (rowLift r u) (fun i c ↦ rowLift_apply_of_or r u),
      ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  have h := congrArg ψ
    (eq_sub_of_add_eq (sum_echelonRows_apply_partialHeckeOperator ρ hϖ hπ hx r j))
  simp only [map_sum, hψinv, sum_const, card_echelonRows] at h
  rw [Nat.card_eq_fintype_card, show n - 1 - r = r.rev.val by rw [Fin.val_rev]; omega, h,
    ← smul_sub, map_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

end Field

end Representation
