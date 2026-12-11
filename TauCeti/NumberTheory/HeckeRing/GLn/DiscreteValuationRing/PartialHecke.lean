/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Residue.Kernel
public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.PartialCosets
public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.ResidueKernel
public import TauCeti.RepresentationTheory.HeckeOperator

import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Partial Hecke sums of `GL_n` over a discretely valued field and the hyperplane count

Let `R` be a discrete valuation ring with uniformizer `ϖ`, residue field `k` with `q` elements,
and `K` a field containing `R`, with `ϖ ↦ π`. Let `K₀ = GL_n(R)`. For `0 ≤ j ≤ n` the double
coset `K₀ diag(π, …, π, 1, …, 1) K₀` (`j` entries `π`) is the set of `g ∈ GL_n(K)` whose lattice
`L = g Rⁿ` satisfies `ϖ Rⁿ ⊆ L ⊆ Rⁿ` with `Rⁿ / L` of length `j`; its left cosets `g K₀` are
these lattices (`HeckeRing.GLn.mem_doubleCoset_minusculeDiag_iff`). The partial minuscule cosets
`HeckeRing.GLn.partialMinusculeCosets R π n r j` are those `g` whose lattice also contains the
first `r` standard basis vectors `e_0, …, e_{r-1}`, and the **partial Hecke sum**
`Representation.partialHeckeOperator ρ R π r j` of a representation `ρ` of `GL_n(K)` is
`T_{r,j} = ∑ ρ(g)`, a `finsum` over the cosets `g K₀` in that set at chosen representatives `g`
(by the `finsum` convention it is `0` if there are infinitely many such cosets). For a finite
residue field there are finitely many
(`HeckeRing.GLn.finite_support_indicator_partialMinusculeCosets`), and on `K₀`-invariant vectors
the sum does not depend on the representatives (`Representation.heckeOperator_apply_eq_sum`).

In terms of an integral representative `A` of `g` and the integral matrix `B` with
`A * B = ϖ • 1` (so `B` represents `π g⁻¹`), the lattice of `g` contains `e_b` exactly when the
column `b` of `B` is divisible by `ϖ` (`HeckeRing.GLn.mem_partialMinusculeCosets_iff_exists`).
For `r = 0` the partial sum is the Hecke operator of the minuscule double coset, for `j = 0` it is
the identity on `K₀`-invariant vectors, and for `0 < n ≤ r` and `j > 0` it vanishes.

The **hyperplane count** relates the partial sums at `r` and `r + 1`. Let `b_r` be the diagonal
matrix with `π` at the place `r` and `1` elsewhere, and `x` a `K₀`-invariant vector. Dividing the
row `r` of a representative by `ϖ` matches the lattices at `(r + 1, j)` translated by `b_r` with
those at `(r, j + 1)` whose row `r` vanishes modulo `ϖ`. Averaging over the `q^{n-1-r}` unipotent
matrices `n_u` whose row `r` is an echelon row `u = (0, …, 0, 1, *, …, *)` of `kⁿ` and whose other
rows are those of `1`, a lattice at `(r, j + 1)` is counted once for each `u` in the kernel of the
transposed reduction of its representative: there are `q^j` such `u` if the lattice does not
contain `e_r`, and none if it does. For `j + 1 ≤ n` and every linear map `ψ` invariant under
these unipotent matrices this gives

`q^{n-1-r} ψ(ρ(b_r) T_{r+1,j} x) = q^j ψ(T_{r,j+1} x - T_{r+1,j+1} x)`.

This is the inductive step of Satake's formula for the Hecke operators of `GL_n`: for an exponent
`ψ = ℓ` of `ρ`, once `ℓ(ρ(b_r) T_{r+1,j} x)` has been identified with a scalar multiple of
`ℓ(T_{r+1,j} x)` on these partial sums, it supplies the recursion of the elementary symmetric
functions.

## Main definitions

* `Representation.partialHeckeOperator ρ R π r j`: the partial Hecke sum `T_{r,j}`.

## Main results

* `HeckeRing.GLn.inv_diagGL_mulSingle_mul_mem_partialMinusculeCosets_iff`: dividing the row `r`
  by `ϖ`.
* `HeckeRing.GLn.finite_support_indicator_partialMinusculeCosets`: for a finite residue field,
  the partial minuscule cosets are finitely many cosets of `GL_n(R)`.
* `Representation.partialHeckeOperator_zero_left`,
  `Representation.partialHeckeOperator_zero_right_apply`,
  `Representation.partialHeckeOperator_eq_zero_of_le`: the cases `r = 0`, `j = 0`, and
  `0 < n ≤ r`, `j > 0`.
* `Representation.partialHeckeOperator_hyperplane_count`: the hyperplane count, for
  `j + 1 ≤ n`.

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

namespace HeckeRing.GLn

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] {n : ℕ} {ϖ : R} {π : Kˣ} {j : ℕ} {g : GL (Fin n) K}

/-- Multiplying the row `r` of a representative of `b_r⁻¹ g` by `ϖ`: if `b_r⁻¹ g` lies in the
partial minuscule cosets at `(r + 1, j)`, then `g` lies in those at `(r, j + 1)` and has an
integral representative whose row `r` is divisible by `ϖ`. -/
private theorem mem_partialMinusculeCosets_of_inv_diagGL_mulSingle_mul_mem (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (hj : j + 1 ≤ n) (r : Fin n)
    (h : (diagGL (Pi.mulSingle r π))⁻¹ * g ∈ partialMinusculeCosets R π n (r + 1) j) :
    g ∈ partialMinusculeCosets R π n r (j + 1) ∧
      ∃ A : Matrix (Fin n) (Fin n) R, A.map (algebraMap R K) = g ∧ ∀ c, ϖ ∣ A r c := by
  have hϖ0 := mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero
  obtain ⟨A', B', hA', h', hdet, hB⟩ :=
    (mem_partialMinusculeCosets_iff_exists hϖ hπ (Nat.le_of_succ_le hj)).mp h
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
    rw [Matrix.map_mul, map_diagonal_mulSingle (algebraMap R K) hπ r, hA', ← Units.val_mul,
      mul_inv_cancel_left]
  refine ⟨(mem_partialMinusculeCosets_iff_exists hϖ hπ hj).mpr
    ⟨D * A', B, hA, ?_, ?_, fun b hb a ↦ ?_⟩, D * A', hA, fun a ↦ by simp [D]⟩
  · rw [← mul_eq_smul_one_comm hϖ0, ← Matrix.mul_assoc, hBD]
    exact (mul_eq_smul_one_comm hϖ0).mp h'
  · rw [det_mul, pow_succ', show D.det = ϖ by simp [D, det_diagonal]]
    exact hdet.mul_left ϖ
  · have hbr : b ≠ r := fun h ↦ by subst h; exact hb.false
    simpa [B, hbr] using hB b (hb.trans (Nat.lt_succ_self _)) a

/-- Dividing the row `r` of a representative of `g` by `ϖ`: if `g` lies in the partial minuscule
cosets at `(r, j + 1)` and its representative has row `r` divisible by `ϖ`, then `b_r⁻¹ g` lies
in those at `(r + 1, j)`. -/
private theorem inv_diagGL_mulSingle_mul_mem_partialMinusculeCosets (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (hj : j + 1 ≤ n) (r : Fin n)
    (hg : g ∈ partialMinusculeCosets R π n r (j + 1)) {A : Matrix (Fin n) (Fin n) R}
    (hA : A.map (algebraMap R K) = g) (hAr : ∀ c, ϖ ∣ A r c) :
    (diagGL (Pi.mulSingle r π))⁻¹ * g ∈ partialMinusculeCosets R π n (r + 1) j := by
  have hinj :=
    TauCeti.IsDiscreteValuationRing.injective_of_map_ne_zero (algebraMap R K) hϖ (hπ ▸ π.ne_zero)
  obtain ⟨A₀, B, hA₀, h, hdet, hB⟩ := (mem_partialMinusculeCosets_iff_exists hϖ hπ hj).mp hg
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
  refine (mem_partialMinusculeCosets_iff_exists hϖ hπ (Nat.le_of_succ_le hj)).mpr
    ⟨A', B * D, ?_, ?_, ?_, fun b hb a ↦ ?_⟩
  · exact (GeneralLinearGroup.coe_inv_mul_eq_map (algebraMap R K)
      (map_diagonal_mulSingle (algebraMap R K) hπ r) (by rw [hDA, hA])).symm
  · have hϖ0 := mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero
    rw [← Matrix.mul_assoc, (mul_eq_smul_one_comm hϖ0).mp (by rwa [← Matrix.mul_assoc, hDA])]
  · rw [← hDA, det_mul, pow_succ', show D.det = ϖ by simp [D, det_diagonal]] at hdet
    exact hdet.of_mul_left (Associated.refl ϖ) hϖ.ne_zero
  · rw [mul_diagonal]
    by_cases hbr : b = r
    · subst hbr
      simp
    · simpa [Pi.mulSingle_apply, hbr] using
        hB b (by have := Fin.val_ne_of_ne hbr; omega) a

/-- **Dividing the row `r` by `ϖ`.** Let `b_r` be the diagonal matrix with `π` at the place `r`
and `1` elsewhere, and `j + 1 ≤ n`. Then `b_r⁻¹ g` lies in the partial minuscule cosets at
`(r + 1, j)` exactly when `g` lies in those at `(r, j + 1)` and has an integral representative
whose row `r` is divisible by `ϖ`: the lattice of `b_r⁻¹ g` contains `e_r` exactly when that of
`g` contains `ϖ e_r`, which always holds. -/
theorem inv_diagGL_mulSingle_mul_mem_partialMinusculeCosets_iff (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (hj : j + 1 ≤ n) (r : Fin n) :
    (diagGL (Pi.mulSingle r π))⁻¹ * g ∈ partialMinusculeCosets R π n (r + 1) j ↔
      g ∈ partialMinusculeCosets R π n r (j + 1) ∧
        ∃ A : Matrix (Fin n) (Fin n) R, A.map (algebraMap R K) = g ∧ ∀ c, ϖ ∣ A r c :=
  ⟨mem_partialMinusculeCosets_of_inv_diagGL_mulSingle_mul_mem hϖ hπ hj r,
    fun ⟨hg, _, hA, hAr⟩ ↦ inv_diagGL_mulSingle_mul_mem_partialMinusculeCosets hϖ hπ hj r hg hA hAr⟩

/-- **The partial minuscule cosets are finitely many cosets.** For a finite residue field, the
indicator of the partial minuscule cosets is supported on finitely many left cosets of
`GL_n(R)`: a coset `g GL_n(R)` in it is determined by the kernel of the transposed reduction of a
representative of `g`. -/
theorem finite_support_indicator_partialMinusculeCosets {S : Type*} [Zero S] [One S]
    [Finite (ResidueField R)] (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) (r j : ℕ) :
    (Function.support fun q : GL (Fin n) K ⧸ integralGL R K (Fin n) ↦
      (partialMinusculeCosets R π n r j).indicator (1 : GL (Fin n) K → S) q.out).Finite := by
  set s := Function.support fun q : GL (Fin n) K ⧸ integralGL R K (Fin n) ↦
    (partialMinusculeCosets R π n r j).indicator (1 : GL (Fin n) K → S) q.out
  -- every coset in the support lies in the minuscule double coset of colength `min j n`
  have hs (q : s) : ∃ A B : Matrix (Fin n) (Fin n) R,
      A.map (algebraMap R K) = q.val.out ∧ A * B = ϖ • 1 := by
    have hq : q.val.out ∈ partialMinusculeCosets R π n r j := by
      by_contra h
      exact q.property (Set.indicator_of_notMem h _)
    have hD := (mem_partialMinusculeCosets.mp hq).1
    rw [← minusculeDiag_min π n j] at hD
    obtain ⟨A, B, hA, h, -⟩ := (mem_doubleCoset_minusculeDiag_iff hϖ hπ (min_le_right j n) _).mp hD
    exact ⟨A, B, hA, h⟩
  choose A B hA h using hs
  have hT (q : s) : (A q)ᵀ * (B q)ᵀ = ϖ • 1 :=
    transpose_mul_transpose_eq_smul_one (mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero) (h q)
  have : Finite (Submodule (ResidueField R) (Fin n → ResidueField R)) :=
    Finite.of_injective _ SetLike.coe_injective
  -- `A q'ᵀ = U A qᵀ` makes `q.out⁻¹ q'.out` the image of `Uᵀ ∈ GL_n(R)`
  have : Finite s := Finite.of_injective (fun q : s ↦ (A q)ᵀ.residueKer) fun q q' hqq' ↦ by
    obtain ⟨U, hU⟩ := (exists_eq_mul_iff_residueKer_eq hϖ (hT q) (hT q')).mpr hqq'
    have hA' : A q' = A q * (U : Matrix (Fin n) (Fin n) R)ᵀ := by
      simpa using congrArg transpose hU
    refine Subtype.ext ?_
    rw [← QuotientGroup.out_eq' q.val, ← QuotientGroup.out_eq' q'.val, QuotientGroup.eq]
    exact mem_integralGL_iff.mpr ⟨(U : Matrix (Fin n) (Fin n) R)ᵀ, by simp,
      (GeneralLinearGroup.coe_inv_mul_eq_map (algebraMap R K) (hA q) (by rw [← hA', hA q'])).symm⟩
  exact Set.toFinite s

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

/-- `rowLift r u` lies in the two-block parahoric subgroup preserving the first `r` coordinates
modulo the maximal ideal. -/
private theorem rowLift_mem_parahoricSubgroup (r : Fin n) (u : Fin n → ResidueField R) :
    rowLift r u ∈ parahoricSubgroup
      (fun i : Fin n ↦ OrderDual.toDual (if (i : ℕ) < r then 0 else 1 : ℕ)) (maximalIdeal R) := by
  refine (mem_parahoricSubgroup _ _).mpr fun i c hic ↦ ?_
  rw [OrderDual.toDual_lt_toDual] at hic
  by_cases hc : (c : ℕ) < r <;> by_cases hi : (i : ℕ) < r <;> simp [hc, hi] at hic
  rw [rowLift_apply_of_or r u (Or.inr (Fin.le_of_lt hc)),
    Matrix.one_apply_ne (Fin.ne_of_val_ne (by omega))]
  exact zero_mem _

/-- For `g` in the partial minuscule cosets at `(r, j + 1)` with representative `A`, and `U` in
the two-block parahoric subgroup preserving the first `r` coordinates modulo `ϖ`, the element
`b_r⁻¹ U g` lies in the partial minuscule cosets at `(r + 1, j)` exactly when the reduction of the
row `r` of `U` lies in the kernel of the reduction of `Aᵀ`. -/
private theorem inv_diagGL_mulSingle_mul_map_mul_mem_partialMinusculeCosets_iff
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) (hj : j + 1 ≤ n) (r : Fin n)
    {A : Matrix (Fin n) (Fin n) R} (hA : A.map (algebraMap R K) = g)
    (hg : g ∈ partialMinusculeCosets R π n r (j + 1)) {U : GL (Fin n) R}
    (hU : U ∈ parahoricSubgroup
      (fun i : Fin n ↦ OrderDual.toDual (if (i : ℕ) < r then 0 else 1 : ℕ)) (maximalIdeal R)) :
    (diagGL (Pi.mulSingle r π))⁻¹ * (GeneralLinearGroup.map (algebraMap R K) U * g) ∈
        partialMinusculeCosets R π n (r + 1) j ↔
      (fun c ↦ residue R ((U : Matrix (Fin n) (Fin n) R) r c)) ∈ Aᵀ.residueKer := by
  have hinj :=
    TauCeti.IsDiscreteValuationRing.injective_of_map_ne_zero (algebraMap R K) hϖ (hπ ▸ π.ne_zero)
  have hUA : ((U : Matrix (Fin n) (Fin n) R) * A).map (algebraMap R K) =
      ((GeneralLinearGroup.map (algebraMap R K) U * g : GL (Fin n) K) : Matrix _ _ K) := by
    simp [Matrix.map_mul, hA]
  -- the row `r` of `U A` reduces to the row `r` of `Ū` times `Ā`
  have hrow (c : Fin n) : residue R (((U : Matrix (Fin n) (Fin n) R) * A) r c) =
      ((fun c ↦ residue R ((U : Matrix (Fin n) (Fin n) R) r c)) ᵥ* A.map (residue R)) c := by
    simp [Matrix.mul_apply, vecMul, dotProduct]
  rw [inv_diagGL_mulSingle_mul_mem_partialMinusculeCosets_iff hϖ hπ hj,
    mul_mem_partialMinusculeCosets_iff_left hϖ hπ hU, and_iff_right hg, mem_residueKer,
    transpose_map, mulVec_transpose, funext_iff]
  refine ⟨fun ⟨A', hA', hdiv⟩ c ↦ ?_,
    fun h ↦ ⟨_, hUA, fun c ↦ (hϖ.residue_eq_zero_iff_dvd _).mp (by simpa [hrow] using h c)⟩⟩
  obtain rfl : (U : Matrix (Fin n) (Fin n) R) * A = A' :=
    Matrix.map_injective hinj (hUA.trans hA'.symm)
  simpa [hrow] using (hϖ.residue_eq_zero_iff_dvd _).mpr (hdiv c)

/-- If `b_r⁻¹ n_u g` lies in the partial minuscule cosets at `(r + 1, j)`, then `g` lies in those
at `(r, j + 1)`. -/
private theorem mem_partialMinusculeCosets_of_inv_diagGL_mulSingle_mul_rowLift_mul_mem
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) (hj : j + 1 ≤ n) (r : Fin n)
    (u : Fin n → ResidueField R)
    (h : (diagGL (Pi.mulSingle r π))⁻¹ *
      (GeneralLinearGroup.map (algebraMap R K) (rowLift r u) * g) ∈
        partialMinusculeCosets R π n (r + 1) j) :
    g ∈ partialMinusculeCosets R π n r (j + 1) :=
  (mul_mem_partialMinusculeCosets_iff_left hϖ hπ (rowLift_mem_parahoricSubgroup r u)).mp
    ((inv_diagGL_mulSingle_mul_mem_partialMinusculeCosets_iff hϖ hπ hj r).mp h).1

open scoped Classical in
/-- **The count of hyperplanes, on single cosets.** The number of echelon rows `u` with
`b_r⁻¹ n_u g` in the partial minuscule cosets at `(r + 1, j)` is `q ^ j` if `g` lies in those at
`(r, j + 1)` but not at `(r + 1, j + 1)`, and `0` otherwise. -/
private theorem card_filter_echelonRows_mem_partialMinusculeCosets [Fintype (ResidueField R)]
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) (hj : j + 1 ≤ n) (r : Fin n)
    (g : GL (Fin n) K) :
    #{u ∈ echelonRows (ResidueField R) r | (diagGL (Pi.mulSingle r π))⁻¹ *
        (GeneralLinearGroup.map (algebraMap R K) (rowLift r u) * g) ∈
          partialMinusculeCosets R π n (r + 1) j} =
      if g ∈ partialMinusculeCosets R π n r (j + 1) ∧
          g ∉ partialMinusculeCosets R π n (r + 1) (j + 1) then
        Fintype.card (ResidueField R) ^ j else 0 := by
  by_cases hg : g ∈ partialMinusculeCosets R π n r (j + 1)
  · obtain ⟨A, B, hA, h, hdet, hB⟩ := (mem_partialMinusculeCosets_iff_exists hϖ hπ hj).mp hg
    rw [filter_congr fun u hu ↦
        (inv_diagGL_mulSingle_mul_map_mul_mem_partialMinusculeCosets_iff hϖ hπ hj r hA hg
          (rowLift_mem_parahoricSubgroup r u)).trans
          (by rw [show (fun c ↦ residue R ((rowLift r u : Matrix (Fin n) (Fin n) R) r c)) = u
            from funext (residue_rowLift_apply r hu)]),
      card_echelonRows_mem_residueKer_transpose hϖ h hdet r fun b hb ↦ hB b hb]
    have hmem : g ∈ partialMinusculeCosets R π n (r + 1) (j + 1) ↔ ∀ a, ϖ ∣ B a r := by
      rw [mem_partialMinusculeCosets_iff_of_map_eq hϖ hπ hj hA h]
      refine ⟨fun ⟨_, h'⟩ ↦ h' r (Nat.lt_succ_self r), fun h' ↦ ⟨hdet, fun b hb a ↦ ?_⟩⟩
      rcases (Nat.lt_succ_iff_lt_or_eq.mp hb) with hb | hb
      · exact hB b hb a
      · exact Fin.ext hb ▸ h' a
    simp only [hmem, hg, true_and, ite_not]
  · rw [card_eq_zero.mpr (filter_eq_empty_iff.mpr fun u _ hu ↦
      hg (mem_partialMinusculeCosets_of_inv_diagGL_mulSingle_mul_rowLift_mul_mem hϖ hπ hj r u hu))]
    simp [hg]

/-- **The count of hyperplanes, on the coefficient of one coset.** The indicator of the partial
minuscule cosets at `(r + 1, j)`, at `b_r⁻¹ n_u g` and summed over the echelon rows `u`, together
with `q ^ j` times the indicator at `(r + 1, j + 1)`, is `q ^ j` times the indicator at
`(r, j + 1)`. -/
private theorem mul_indicator_add_sum_indicator_partialMinusculeCosets [Fintype (ResidueField R)]
    {S : Type*} [CommSemiring S] (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (hj : j + 1 ≤ n) (r : Fin n) (g : GL (Fin n) K) :
    (Fintype.card (ResidueField R) ^ j : S) *
        (partialMinusculeCosets R π n (r + 1) (j + 1)).indicator 1 g +
      ∑ u ∈ echelonRows (ResidueField R) r, (partialMinusculeCosets R π n (r + 1) j).indicator 1
        ((diagGL (Pi.mulSingle r π))⁻¹ *
          (GeneralLinearGroup.map (algebraMap R K) (rowLift r u) * g)) =
      (Fintype.card (ResidueField R) ^ j : S) *
        (partialMinusculeCosets R π n r (j + 1)).indicator 1 g := by
  classical
  -- requiring `e_r` in the lattice as well shrinks the set
  have hanti {g : GL (Fin n) K} (hg : g ∈ partialMinusculeCosets R π n (r + 1) (j + 1)) :
      g ∈ partialMinusculeCosets R π n r (j + 1) := by
    rw [mem_partialMinusculeCosets] at hg ⊢
    exact ⟨hg.1, fun a b hb ↦ hg.2 a b (hb.trans (Nat.lt_succ_self _))⟩
  simp only [Set.indicator_apply, Pi.one_apply, sum_boole,
    card_filter_echelonRows_mem_partialMinusculeCosets hϖ hπ hj r g]
  by_cases h₂ : g ∈ partialMinusculeCosets R π n (r + 1) (j + 1)
  · simp [h₂, hanti h₂]
  · by_cases h₁ : g ∈ partialMinusculeCosets R π n r (j + 1) <;> simp [h₁, h₂]

end HeckeRing.GLn

namespace Representation

open HeckeRing.GLn

section Defs

variable {K : Type*} [Field K] {n : ℕ} {S V : Type*} [CommSemiring S] [AddCommMonoid V]
  [Module S V]

/-- The **partial Hecke sum** `T_{r,j} = ∑ ρ(g)` of a representation `ρ` of `GL_n(K)`: the Hecke
operator of the indicator of the partial minuscule cosets
`HeckeRing.GLn.partialMinusculeCosets R π n r j`, a `finsum` over the left cosets `g GL_n(R)` in
that set at chosen representatives `g` (`0` by the `finsum` convention if there are infinitely
many such cosets). When `R` is a discrete valuation ring with a uniformizer mapping to `π` and
`j ≤ n`, these cosets are the lattices `ϖ Rⁿ ⊆ L ⊆ Rⁿ` of colength `j` containing the first `r`
standard basis vectors; for a finite residue field they are finitely many
(`HeckeRing.GLn.finite_support_indicator_partialMinusculeCosets`), and on `GL_n(R)`-invariant
vectors the sum does not depend on the representatives
(`Representation.heckeOperator_apply_eq_sum`). For `r = 0` it is the Hecke operator of the
minuscule double coset (`Representation.partialHeckeOperator_zero_left`). -/
noncomputable def partialHeckeOperator (ρ : Representation S (GL (Fin n) K) V) (R : Type*)
    [CommRing R] [Algebra R K] (π : Kˣ) (r j : ℕ) : Module.End S V :=
  ρ.heckeOperator (integralGL R K (Fin n)) ((partialMinusculeCosets R π n r j).indicator 1)

/-- The defining equation of `partialHeckeOperator`, for modules that import it: the definition
is not exposed. -/
theorem partialHeckeOperator_def (ρ : Representation S (GL (Fin n) K) V) (R : Type*) [CommRing R]
    [Algebra R K] (π : Kˣ) (r j : ℕ) :
    ρ.partialHeckeOperator R π r j =
      ρ.heckeOperator (integralGL R K (Fin n)) ((partialMinusculeCosets R π n r j).indicator 1) :=
  (rfl)

/-- On `GL_n(R)`-invariant vectors, the partial Hecke sum of colength `0` is the identity. -/
theorem partialHeckeOperator_zero_right_apply (ρ : Representation S (GL (Fin n) K) V)
    (R : Type*) [CommRing R] [Algebra R K] (π : Kˣ) (r : ℕ) {x : V}
    (hx : x ∈ weightSpace (ρ.comp (integralGL R K (Fin n)).subtype) 1) :
    ρ.partialHeckeOperator R π r 0 x = x := by
  have h1 : (1 : GL (Fin n) K) ∈ partialMinusculeCosets R π n r 0 := by
    rw [partialMinusculeCosets_zero_right]
    exact one_mem _
  rw [partialHeckeOperator_def, heckeOperator_apply_eq_sum (indicator_partialMinusculeCosets_mul)
    hx (s := (Finset.univ : Finset Unit)) (r := fun _ ↦ 1) (fun _ _ _ _ _ ↦ rfl) fun g hg ↦ ⟨(),
      Finset.mem_univ _, ?_⟩]
  · simp [-partialMinusculeCosets_zero_right, h1]
  · have hg' : g ∈ integralGL R K (Fin n) := by
      rw [← SetLike.mem_coe, ← partialMinusculeCosets_zero_right R π n r]
      exact Set.mem_of_indicator_ne_zero hg
    exact QuotientGroup.eq.mpr (by simpa using hg')

/-- For `r = 0` the partial Hecke sum is the Hecke operator of the minuscule double coset
`GL_n(R) η_j GL_n(R)`. -/
theorem partialHeckeOperator_zero_left (ρ : Representation S (GL (Fin n) K) V) (R : Type*)
    [CommRing R] [Algebra R K] (π : Kˣ) (j : ℕ) :
    ρ.partialHeckeOperator R π 0 j =
      ρ.doubleCosetOperator (integralGL R K (Fin n)) (minusculeDiag π n j) := by
  rw [partialHeckeOperator_def, partialMinusculeCosets_zero_left, doubleCosetOperator_def]

end Defs

section Field

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] {n : ℕ} {ϖ : R} {π : Kˣ}

/-- For `0 < n ≤ r` and `0 < j` the partial Hecke sum vanishes: no lattice of positive colength
contains all basis vectors. -/
theorem partialHeckeOperator_eq_zero_of_le {S V : Type*} [CommSemiring S] [AddCommMonoid V]
    [Module S V] (ρ : Representation S (GL (Fin n) K) V) (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) {r j : ℕ} (hn : 0 < n) (hr : n ≤ r) (hj : 0 < j) :
    ρ.partialHeckeOperator R π r j = 0 := by
  simp [partialHeckeOperator_def, partialMinusculeCosets_eq_empty_of_le hϖ hπ hn hr hj,
    heckeOperator_def]

variable {S V : Type*} [CommSemiring S] [AddCommGroup V] [Module S V]
  (ρ : Representation S (GL (Fin n) K) V)

/-- The partial Hecke sums at `(r + 1, j)`, translated by `n_u⁻¹ b_r` and summed over the echelon
rows `u`, together with `q ^ j` times the partial sum at `(r + 1, j + 1)`, give `q ^ j` times the
partial sum at `(r, j + 1)`. -/
private theorem sum_echelonRows_apply_partialHeckeOperator [Fintype (ResidueField R)]
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) {x : V}
    (hx : x ∈ weightSpace (ρ.comp (integralGL R K (Fin n)).subtype) 1) (r : Fin n) {j : ℕ}
    (hj : j + 1 ≤ n) :
    ∑ u ∈ echelonRows (ResidueField R) r,
        ρ ((GeneralLinearGroup.map (algebraMap R K) (rowLift r u))⁻¹ *
          diagGL (Pi.mulSingle r π)) (ρ.partialHeckeOperator R π (r + 1) j x) +
        (Fintype.card (ResidueField R) ^ j : S) • ρ.partialHeckeOperator R π (r + 1) (j + 1) x =
      (Fintype.card (ResidueField R) ^ j : S) • ρ.partialHeckeOperator R π r (j + 1) x := by
  classical
  set q : S := Fintype.card (ResidueField R) ^ j
  -- name the indicators `f` and the translating elements `y` opaquely (through `obtain`, not
  -- `set`), so that `simp` below neither unfolds the indicators nor rewrites the translates
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ → GL (Fin n) K → S,
      ∀ r j, f r j = (partialMinusculeCosets R π n r j).indicator 1 := ⟨_, fun _ _ ↦ rfl⟩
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
    exact finite_support_indicator_partialMinusculeCosets hϖ hπ r j
  -- the translate of `f (r + 1) j` by `y u` is supported in the partial minuscule cosets at
  -- `(r, j + 1)`
  have hsub (u : Fin n → ResidueField R) (g : GL (Fin n) K) (hg : f (r + 1) j ((y u)⁻¹ * g) ≠ 0) :
      f r (j + 1) g ≠ 0 := by
    rw [hf, hy'] at hg
    rw [hf, Set.indicator_of_mem
      (mem_partialMinusculeCosets_of_inv_diagGL_mulSingle_mul_rowLift_mul_mem hϖ hπ hj r u
        (Set.mem_of_indicator_ne_zero hg))]
    rwa [Set.indicator_of_mem (Set.mem_of_indicator_ne_zero hg)] at hg
  have htr (u : Fin n → ResidueField R) :
      ρ (y u) (ρ.heckeOperator (integralGL R K (Fin n)) (f (r + 1) j) x) =
        ρ.heckeOperator (integralGL R K (Fin n)) (fun g ↦ f (r + 1) j ((y u)⁻¹ * g)) x := by
    refine (heckeOperator_apply_comp_inv_mul (fun g k hk ↦ ?_) hx (y u)).symm
    rw [hf]
    exact indicator_partialMinusculeCosets_mul g hk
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
  simpa only [hf, hy'] using mul_indicator_add_sum_indicator_partialMinusculeCosets hϖ hπ hj r g

/-- **The hyperplane count.** Let `ϖ` be a uniformizer of `R` with image `π`, `q` the number of
elements of the residue field, `x` a `GL_n(R)`-invariant vector, `r < n`, `j + 1 ≤ n`, and `b_r`
the diagonal matrix with `π` at the place `r` and `1` elsewhere. Let `ψ` be a linear map invariant
under the elements of `GL_n(R)` that agree with `1` outside the entries `(r, c)` with `c > r`.
Then the partial Hecke sums `T_{r,j}` satisfy
`q ^ (n - 1 - r) • ψ (ρ b_r (T_{r+1,j} x)) = q ^ j • ψ (T_{r,j+1} x - T_{r+1,j+1} x)`. -/
theorem partialHeckeOperator_hyperplane_count [Finite (ResidueField R)] (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) {x : V}
    (hx : x ∈ weightSpace (ρ.comp (integralGL R K (Fin n)).subtype) 1) (r : Fin n) {j : ℕ}
    (hj : j + 1 ≤ n) {W : Type*} [AddCommMonoid W] [Module S W] (ψ : V →ₗ[S] W)
    (hψ : ∀ U : GL (Fin n) R, (∀ i c : Fin n, i ≠ r ∨ c ≤ r →
        (U : Matrix (Fin n) (Fin n) R) i c = (1 : Matrix (Fin n) (Fin n) R) i c) →
      ∀ z, ψ (ρ (GeneralLinearGroup.map (algebraMap R K) U) z) = ψ z) :
    Nat.card (ResidueField R) ^ (n - 1 - r) •
        ψ (ρ (diagGL (Pi.mulSingle r π)) (ρ.partialHeckeOperator R π (r + 1) j x)) =
      Nat.card (ResidueField R) ^ j •
        ψ (ρ.partialHeckeOperator R π r (j + 1) x -
          ρ.partialHeckeOperator R π (r + 1) (j + 1) x) := by
  have := Fintype.ofFinite (ResidueField R)
  -- `ψ` does not see the unipotent factors `n_u⁻¹`
  have hψinv (u : Fin n → ResidueField R) (z : V) :
      ψ (ρ ((GeneralLinearGroup.map (algebraMap R K) (rowLift r u))⁻¹ *
        diagGL (Pi.mulSingle r π)) z) = ψ (ρ (diagGL (Pi.mulSingle r π)) z) := by
    rw [map_mul, mul_apply_eq_comp, ← hψ (rowLift r u) (fun i c ↦ rowLift_apply_of_or r u),
      ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  have h := congrArg ψ
    (eq_sub_of_add_eq (sum_echelonRows_apply_partialHeckeOperator ρ hϖ hπ hx r hj))
  simp only [map_sum, hψinv, sum_const, card_echelonRows] at h
  rw [Nat.card_eq_fintype_card, show n - 1 - r = r.rev.val by rw [Fin.val_rev]; omega, h,
    ← smul_sub, map_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

end Field

end Representation
