/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import TauCeti.LinearAlgebra.Matrix.IsometryMatrices.FiniteField
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Similitude
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.LinearAlgebra.BilinearForm.Diagonalization
import TauCeti.LinearAlgebra.BilinearForm.Henselian
import TauCeti.LinearAlgebra.Matrix.BilinearForm

/-!
# Orthogonal similitudes and the stabilizers of quadrics

For a square matrix `A` over a commutative ring `R`, the similitudes of the bilinear form with
Gram matrix `A` are the pairs `(g, c)` of an invertible matrix and a unit with `gᵀ A g = c A`; they
form the group `Matrix.similitudeGroupOf R (RingHom.id R) A`, whose multiplier has kernel the
isometries `Matrix.isometryMatrices A`. Their image `Matrix.projSimilitudeGroup A` in
`PGL(n, R)` is the stabilizer of `A` up to scalars, that is, of the quadric `xᵀ A x = 0` as a
point of the projective space of quadrics.

Over a finite field `𝔽_q` of odd characteristic and for a nondegenerate symmetric `A`, the
multiplier is onto `𝔽_qˣ` in even rank, since `A` and `c A` have the same determinant modulo
squares and so are congruent, and its image is the subgroup of squares in odd rank. With the
orders of the finite orthogonal groups this gives the orders of the similitude groups and of their
images in `PGL(n, 𝔽_q)`. A degenerate form `fromBlocks A 0 0 0` with nondegenerate part `A` has as
similitudes the block lower triangular matrices with a similitude of `A` in the upper left corner.

Applied to quadric surfaces in `ℙ³`, which over `𝔽_q` with `q` odd are split smooth, non-split
smooth or cones over a smooth conic when geometrically irreducible, this computes the orders of
their stabilizers in `PGL₄(𝔽_q)`:

```text
split smooth quadric ℙ¹ × ℙ¹:  2 (q³ - q)²,
non-split smooth quadric:      2 (q⁶ - q²),
cone over a smooth conic:      q⁷ - q⁶ - q⁵ + q⁴.
```

These are the automorphism-group orders by which point counts of curves on each type of quadric
are divided when counting canonical curves of genus four.

## Main definitions

* `Matrix.projSimilitudeGroup A`: the image in `PGL(n, R)` of the similitudes of `A`.

## Main results

* `Matrix.mk_mem_projSimilitudeGroup_iff`: the class of `g` stabilizes `A` up to scalars exactly
  when `gᵀ A g = c A` for a unit `c`.
* `Matrix.natCard_projSimilitudeGroup_mul_natCard_units`: for `A ≠ 0` over a field,
  `#PGO(A) · #Kˣ = #GO(A)`.
* `Matrix.natCard_similitudeGroupOf_fromBlocks_zero`: the similitudes of a degenerate form.
* `Matrix.IsSymm.exists_transpose_mul_mul_eq_iff_isSquare_det_mul_det`: over a finite field of
  odd characteristic, nondegenerate symmetric matrices are congruent exactly when their
  determinants agree modulo squares.
* `Matrix.natCard_projSimilitudeGroup_of_even`, `Matrix.two_mul_natCard_projSimilitudeGroup_of_odd`:
  `#PGO(A) = #O(A)` in even rank and `2 · #PGO(A) = #O(A)` in odd rank.
* `Matrix.natCard_projSimilitudeGroup_of_card_eq_four_of_isSquare`,
  `Matrix.natCard_projSimilitudeGroup_of_card_eq_four_of_not_isSquare`,
  `Matrix.natCard_projSimilitudeGroup_of_card_eq_four_of_rank_eq_three`: the stabilizers of the
  split and non-split smooth quadric surfaces and of the quadric cone in `PGL₄(𝔽_q)`.

## References

* J. Bergström, C. Faber, S. Payne, *Polynomial point counts and odd cohomology vanishing on
  moduli spaces of stable curves*, Ann. of Math. 199 (2024), §6 and equation (6).
* L. C. Grove, *Classical Groups and Geometric Algebra*, Graduate Studies in Mathematics 39,
  American Mathematical Society (2002).
-/

public section

open scoped MatrixGroups

namespace Matrix

open GeneralLinearGroup

variable {n R : Type*} [Fintype n] [DecidableEq n]

section CommRing

variable [CommRing R] {A : Matrix n n R}

/-- Rescaling a matrix `M` by a scalar `a` rescales `Mᵀ A M` by `a²`. -/
private theorem transpose_mul_scalar_mul_mul_scalar (M : Matrix n n R) (a : R) :
    (M * scalar n a)ᵀ * A * (M * scalar n a) = (a * a) • (Mᵀ * A * M) := by
  rw [scalar_apply, ← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, transpose_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- For the identity in place of the conjugation, a pair `(g, c)` is a similitude of `A` exactly
when `gᵀ A g = c A`. -/
theorem mem_similitudeGroupOf_id_iff {p : GL n R × Rˣ} :
    p ∈ similitudeGroupOf R (RingHom.id R) A ↔
      (p.1 : Matrix n n R)ᵀ * A * p.1 = (p.2 : R) • A := by
  rw [mem_similitudeGroupOf_iff, RingHom.coe_id, map_id]

/-- The similitudes of multiplier one are the invertible matrices preserving `A`; when the
determinant of `A` is regular these are all the matrices preserving `A`. -/
theorem similitudeGroupOf.natCard_ker_multiplier_id (hA : IsRegular A.det) :
    Nat.card (multiplier R (RingHom.id R) A).ker = Nat.card (isometryMatrices A) := by
  have hone (p : (multiplier R (RingHom.id R) A).ker) : p.val.val.2 = 1 :=
    (multiplier_apply _).symm.trans (MonoidHom.mem_ker.mp p.property)
  refine Nat.card_congr (Equiv.ofBijective
    (fun p ↦ ⟨((p.val.val.1 : GL n R) : Matrix n n R), ?_⟩) ⟨fun p q h ↦ ?_, fun X ↦ ?_⟩)
  · have h := mem_similitudeGroupOf_id_iff.mp p.val.property
    rw [hone p, Units.val_one, one_smul] at h
    exact mem_isometryMatrices.mpr h
  · have h' : ((p.val.val.1 : GL n R) : Matrix n n R) = ((q.val.val.1 : GL n R) : Matrix n n R) :=
      congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext (Prod.ext (Units.ext h') ((hone p).trans (hone q).symm)))
  · have hX := isUnit_det_of_mem_isometryMatrices hA X.property
    refine ⟨⟨⟨(nonsingInvUnit X.val hX, 1), ?_⟩, MonoidHom.mem_ker.mpr (multiplier_apply _)⟩, rfl⟩
    rw [mem_similitudeGroupOf_id_iff, Units.val_one, one_smul]
    exact mem_isometryMatrices.mp X.property

/-- **The number of similitudes is a congruence invariant.** For an invertible `P`, conjugation
by `P` matches the similitudes of `Pᵀ A P` with those of `A`, keeping the multiplier. -/
theorem natCard_similitudeGroupOf_transpose_mul_mul {P : Matrix n n R} (hP : IsUnit P.det)
    (A : Matrix n n R) :
    Nat.card (similitudeGroupOf R (RingHom.id R) (Pᵀ * A * P)) =
      Nat.card (similitudeGroupOf R (RingHom.id R) A) := by
  refine Nat.card_congr
    ((MulAut.conj ((nonsingInvUnit P hP, 1) : GL n R × Rˣ)).toEquiv.subtypeEquiv fun p ↦ ?_)
  have hu : ((nonsingInvUnit P hP : GL n R) : Matrix n n R) = P := rfl
  rw [mem_similitudeGroupOf_id_iff, mem_similitudeGroupOf_id_iff]
  simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulAut.conj_apply, Prod.fst_mul,
    Prod.fst_inv, Prod.snd_mul, Prod.snd_inv, one_mul, inv_one, mul_one, Units.val_mul,
    coe_units_inv, hu]
  set g : Matrix n n R := ((p.1 : GL n R) : Matrix n n R)
  have hPP : P⁻¹ * P = 1 := nonsing_inv_mul P hP
  have hPP' : P * P⁻¹ = 1 := mul_nonsing_inv P hP
  constructor
  · intro h
    calc (P * g * P⁻¹)ᵀ * A * (P * g * P⁻¹) = P⁻¹ᵀ * (gᵀ * (Pᵀ * A * P) * g) * P⁻¹ := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = (p.2 : R) • ((P * P⁻¹)ᵀ * A * (P * P⁻¹)) := by
          rw [h]
          simp only [transpose_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (p.2 : R) • A := by rw [hPP', transpose_one, Matrix.one_mul, Matrix.mul_one]
  · intro h
    calc gᵀ * (Pᵀ * A * P) * g = (P⁻¹ * P)ᵀ * (gᵀ * (Pᵀ * A * P) * g) * (P⁻¹ * P) := by
          rw [hPP, transpose_one, Matrix.one_mul, Matrix.mul_one]
      _ = Pᵀ * ((P * g * P⁻¹)ᵀ * A * (P * g * P⁻¹)) * P := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = (p.2 : R) • (Pᵀ * A * P) := by
          rw [h, Matrix.mul_smul, Matrix.smul_mul]

/-- The number of similitudes does not depend on the indexing: reindexing `A` along `e`
reindexes its similitudes along `e`. -/
theorem natCard_similitudeGroupOf_reindex {m : Type*} [Fintype m] [DecidableEq m] (e : n ≃ m)
    (A : Matrix n n R) :
    Nat.card (similitudeGroupOf R (RingHom.id R) (reindex e e A)) =
      Nat.card (similitudeGroupOf R (RingHom.id R) A) := by
  let f : GL n R × Rˣ ≃* GL m R × Rˣ :=
    (Units.mapEquiv (reindexAlgEquiv R R e).toMulEquiv).prodCongr (MulEquiv.refl Rˣ)
  have hf₁ (p : GL n R × Rˣ) : ((f p).1 : Matrix m m R) = reindex e e (p.1 : Matrix n n R) := rfl
  have hf₂ (p : GL n R × Rˣ) : (f p).2 = p.2 := rfl
  refine (Nat.card_congr (f.toEquiv.subtypeEquiv fun p ↦ ?_)).symm
  rw [mem_similitudeGroupOf_id_iff, mem_similitudeGroupOf_id_iff, ← (reindex e e).apply_eq_iff_eq,
    MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, hf₁, hf₂]
  simp [submatrix_smul]

/-- The **projective similitude group** of a square matrix `A`: the image in `PGL(n, R)` of the
invertible matrices `g` with `gᵀ A g = c A` for a unit `c`. When `A` is the Gram matrix of a
quadratic form `xᵀ A x`, this is the stabilizer in `PGL(n, R)` of the form up to scalars, that is
of the quadric hypersurface `xᵀ A x = 0` as a point of the projective space of quadrics. -/
def projSimilitudeGroup (A : Matrix n n R) : Subgroup PGL(n, R) :=
  (similitudeGroupOf R (RingHom.id R) A).map (ProjGenLinGroup.mk.comp (MonoidHom.fst _ _))

/-- The class of `g` in `PGL(n, R)` stabilizes `A` up to scalars exactly when `gᵀ A g = c A` for
a unit `c`: rescaling `g` by a unit `u` rescales the multiplier by `u²`. -/
@[simp]
theorem mk_mem_projSimilitudeGroup_iff {g : GL n R} :
    ProjGenLinGroup.mk g ∈ projSimilitudeGroup A ↔
      ∃ c : Rˣ, (g : Matrix n n R)ᵀ * A * g = (c : R) • A := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ ↦ ⟨(g, c), mem_similitudeGroupOf_id_iff.mpr hc, rfl⟩⟩
  obtain ⟨p, hp, hpg⟩ := Subgroup.mem_map.mp h
  obtain ⟨u, rfl⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp hpg
  refine ⟨u * u * p.2, ?_⟩
  rw [mem_similitudeGroupOf_id_iff] at hp
  rw [Units.val_mul, Units.val_mul, coe_scalar, transpose_mul_scalar_mul_mul_scalar,
    MonoidHom.coe_fst, hp, smul_smul, Units.val_mul]

end CommRing

section Field

variable {K : Type*} [Field K] {A : Matrix n n K}

/-- **The projective similitude group is the similitude group modulo scalars.** For a nonzero
`A` over a field, the scalar matrices `u` are similitudes with multiplier `u²`, and they are
exactly the similitudes becoming trivial in `PGL(n, K)`. -/
theorem natCard_projSimilitudeGroup_mul_natCard_units (hA : A ≠ 0) :
    Nat.card (projSimilitudeGroup A) * Nat.card Kˣ =
      Nat.card (similitudeGroupOf K (RingHom.id K) A) := by
  have : Nonempty n := not_isEmpty_iff.mp fun _ ↦ hA (Subsingleton.elim _ _)
  set f := ((ProjGenLinGroup.mk (n := n) (R := K)).comp (MonoidHom.fst _ _)).comp
    (similitudeGroupOf K (RingHom.id K) A).subtype with hf
  have hrange : f.range = projSimilitudeGroup A := by
    rw [hf, MonoidHom.range_comp, Subgroup.range_subtype]
    rfl
  have hscalar (u : Kˣ) :
      (GeneralLinearGroup.scalar n u, u * u) ∈ similitudeGroupOf K (RingHom.id K) A :=
    mk_scalar_mem_similitudeGroupOf (by simp)
  have hker : Nat.card f.ker = Nat.card Kˣ := by
    refine (Nat.card_congr (Equiv.ofBijective
      (fun u ↦ (⟨⟨(GeneralLinearGroup.scalar n u, u * u), hscalar u⟩, ?_⟩ : f.ker))
      ⟨fun u v h ↦ ?_, fun p ↦ ?_⟩)).symm
    · simp [hf]
    · obtain ⟨i⟩ := ‹Nonempty n›
      have h' := congrArg (fun p : f.ker ↦ ((p.val.val.1 : GL n K) : Matrix n n K) i i) h
      exact Units.ext (by simpa [coe_scalar] using h')
    · have hp : ProjGenLinGroup.mk p.val.val.1 = 1 := p.property
      rw [ProjGenLinGroup.mk_eq_one, center_eq_range_scalar] at hp
      obtain ⟨u, hu⟩ := hp
      refine ⟨u, Subtype.ext (Subtype.ext (Prod.ext hu ?_))⟩
      have h₁ := mem_similitudeGroupOf_id_iff.mp (hscalar u)
      have h₂ := mem_similitudeGroupOf_id_iff.mp p.val.property
      rw [← hu, h₁] at h₂
      exact Units.ext (smul_left_injective K hA h₂)
  rw [← hrange, ← hker, mul_comm, Subgroup.card_ker_mul_card_range]

/-- The Gram matrix of `fromBlocks A 0 0 0` transformed by `g` only involves the first block row
of `g`. -/
private theorem transpose_mul_fromBlocks_zero_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι K) (g : Matrix (ι ⊕ κ) (ι ⊕ κ) K) :
    gᵀ * fromBlocks A 0 0 (0 : Matrix κ κ K) * g =
      fromBlocks (g.toBlocks₁₁ᵀ * A * g.toBlocks₁₁) (g.toBlocks₁₁ᵀ * A * g.toBlocks₁₂)
        (g.toBlocks₁₂ᵀ * A * g.toBlocks₁₁) (g.toBlocks₁₂ᵀ * A * g.toBlocks₁₂) := by
  conv_lhs => rw [← fromBlocks_toBlocks g]
  rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp [Matrix.mul_assoc]

/-- A block lower triangular matrix `fromBlocks P 0 V D` with `P` a similitude of `A` is a
similitude of `fromBlocks A 0 0 0` with the same multiplier. -/
private theorem fromBlocks_mem_similitudeGroupOf_fromBlocks_zero {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] {A : Matrix ι ι K} {g : GL (ι ⊕ κ) K} {c : Kˣ}
    {P : Matrix ι ι K} {V : Matrix κ ι K} {D : Matrix κ κ K}
    (hg : (g : Matrix (ι ⊕ κ) (ι ⊕ κ) K) = fromBlocks P 0 V D) (hP : Pᵀ * A * P = (c : K) • A) :
    (g, c) ∈ similitudeGroupOf K (RingHom.id K) (fromBlocks A 0 0 (0 : Matrix κ κ K)) := by
  rw [mem_similitudeGroupOf_id_iff, transpose_mul_fromBlocks_zero_mul, hg, toBlocks_fromBlocks₁₁,
    toBlocks_fromBlocks₁₂, hP, fromBlocks_smul]
  simp

/-- **Similitudes of a degenerate form with nondegenerate part `A`.** The similitudes of
`fromBlocks A 0 0 0` are the block lower triangular matrices `fromBlocks P 0 V D` with `P` a
similitude of `A` (with the same multiplier), `V` arbitrary and `D` invertible: the radical,
spanned by the last block of coordinates, is preserved, and the induced map on the quotient by
it is a similitude of `A`. -/
theorem natCard_similitudeGroupOf_fromBlocks_zero {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι K} (hA : A.det ≠ 0) :
    Nat.card (similitudeGroupOf K (RingHom.id K) (fromBlocks A 0 0 (0 : Matrix κ κ K))) =
      Nat.card (similitudeGroupOf K (RingHom.id K) A) * Nat.card (Matrix κ ι K) *
        Nat.card (GL κ K) := by
  have hdet (P : GL ι K) (V : Matrix κ ι K) (D : GL κ K) :
      (fromBlocks (P : Matrix ι ι K) 0 V (D : Matrix κ κ K)).det ≠ 0 := by
    rw [det_fromBlocks_zero₁₂]
    exact mul_ne_zero (isUnits_det_units P).ne_zero (isUnits_det_units D).ne_zero
  rw [← Nat.card_prod, ← Nat.card_prod]
  refine (Nat.card_congr (Equiv.ofBijective (fun x ↦
    ⟨(mkOfDetNeZero _ (hdet x.1.1.val.1 x.1.2 x.2), x.1.1.val.2),
      fromBlocks_mem_similitudeGroupOf_fromBlocks_zero rfl
        (mem_similitudeGroupOf_id_iff.mp x.1.1.property)⟩) ⟨fun x y h ↦ ?_, fun q ↦ ?_⟩)).symm
  · have hm := congrArg (fun q ↦ ((q.val.1 : GL (ι ⊕ κ) K) : Matrix (ι ⊕ κ) (ι ⊕ κ) K)) h
    have hc := congrArg (fun q ↦ q.val.2) h
    simp only [mkOfDetNeZero, val_mk', fromBlocks_inj] at hm hc
    obtain ⟨hP, -, hV, hD⟩ := hm
    exact Prod.ext (Prod.ext (Subtype.ext (Prod.ext (Units.ext hP) hc)) hV) (Units.ext hD)
  · set g : Matrix (ι ⊕ κ) (ι ⊕ κ) K := ((q.val.1 : GL (ι ⊕ κ) K) : Matrix (ι ⊕ κ) (ι ⊕ κ) K)
    have hq : gᵀ * fromBlocks A 0 0 (0 : Matrix κ κ K) * g =
        (q.val.2 : K) • fromBlocks A 0 0 (0 : Matrix κ κ K) :=
      mem_similitudeGroupOf_id_iff.mp q.property
    rw [transpose_mul_fromBlocks_zero_mul, fromBlocks_smul, fromBlocks_inj, smul_zero] at hq
    obtain ⟨h₁₁, h₁₂, -, -⟩ := hq
    have hP : g.toBlocks₁₁.det ≠ 0 := by
      intro h0
      have h := congrArg det h₁₁
      rw [det_mul, det_mul, det_transpose, h0, det_smul] at h
      simp only [zero_mul, mul_zero] at h
      exact mul_ne_zero (pow_ne_zero _ q.val.2.ne_zero) hA h.symm
    have hU : g.toBlocks₁₂ = 0 := by
      have hunit : IsUnit (g.toBlocks₁₁ᵀ * A).det := by
        rw [det_mul, det_transpose]
        exact (mul_ne_zero hP hA).isUnit
      rw [← nonsing_inv_mul_cancel_left _ g.toBlocks₁₂ hunit, h₁₂, Matrix.mul_zero]
    have hg : g = fromBlocks g.toBlocks₁₁ 0 g.toBlocks₂₁ g.toBlocks₂₂ := by
      rw [← hU, fromBlocks_toBlocks]
    have hD : g.toBlocks₂₂.det ≠ 0 := by
      have h : g.det ≠ 0 := (isUnits_det_units (q.val.1 : GL (ι ⊕ κ) K)).ne_zero
      rw [hg, det_fromBlocks_zero₁₂] at h
      exact right_ne_zero_of_mul h
    refine ⟨((⟨(mkOfDetNeZero _ hP, q.val.2), ?_⟩, g.toBlocks₂₁), mkOfDetNeZero _ hD),
      Subtype.ext (Prod.ext (Units.ext ?_) rfl)⟩
    · rw [mem_similitudeGroupOf_id_iff]
      exact h₁₁
    · exact hg.symm

/-- **The multipliers in odd rank are the squares.** If `A` is nondegenerate and indexed by a type
with an odd number of elements, the multiplier `c` of a similitude `g` satisfies
`det(g)² = c^{2k+1}`, so `c` is a square, and every square `u²` is the multiplier of the scalar
matrix `u`. -/
theorem similitudeGroupOf.range_multiplier_id_of_odd (hdet : A.det ≠ 0)
    (hn : Odd (Fintype.card n)) :
    (similitudeGroupOf.multiplier K (RingHom.id K) A).range = (powMonoidHom 2).range := by
  ext c
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · obtain ⟨k, hk⟩ := hn
    have h := congrArg det (mem_similitudeGroupOf_id_iff.mp p.property)
    rw [det_mul, det_mul, det_transpose, det_smul, hk] at h
    have hsq : (GeneralLinearGroup.det p.val.1) ^ 2 = p.val.2 ^ (2 * k + 1) := by
      refine Units.ext (mul_right_cancel₀ hdet ?_)
      rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, GeneralLinearGroup.val_det_apply]
      linear_combination h
    refine ⟨GeneralLinearGroup.det p.val.1 * (p.val.2 ^ k)⁻¹, ?_⟩
    rw [← hp, multiplier_apply, powMonoidHom_apply, mul_pow, hsq]
    group
  · rw [← hu]
    exact ⟨⟨(GeneralLinearGroup.scalar n u, u * u), mk_scalar_mem_similitudeGroupOf (by simp)⟩,
      (multiplier_apply _).trans (sq u).symm⟩

end Field

section FiniteField

variable {F : Type*} [Field F] [Finite F] {A : Matrix n n F}

/-- **Congruence of symmetric matrices over a finite field of odd characteristic.** Two
nondegenerate symmetric matrices of the same size are congruent, `B = gᵀ A g` for an invertible
`g`, exactly when their determinants agree modulo squares. -/
theorem IsSymm.exists_transpose_mul_mul_eq_iff_isSquare_det_mul_det (hF : ringChar F ≠ 2)
    {B : Matrix n n F} (hA : A.IsSymm) (hB : B.IsSymm) (hAdet : A.det ≠ 0) (hBdet : B.det ≠ 0) :
    (∃ g : GL n F, (g : Matrix n n F)ᵀ * A * g = B) ↔ IsSquare (A.det * B.det) := by
  classical
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨(g : Matrix n n F).det * A.det, by
    rw [← hg, det_mul, det_mul, det_transpose]; ring⟩, fun hsq ↦ ?_⟩
  have : Finite (IsLocalRing.ResidueField F) :=
    Finite.of_surjective _ IsLocalRing.residue_surjective
  let b := (Pi.basisFun F n).reindex (Fintype.equivFin n)
  have hdet (M : Matrix n n F) : (M.toBilin'.toMatrix b).det = M.det := by
    rw [LinearMap.BilinForm.det_toMatrix_reindex, LinearMap.BilinForm.toMatrix_basisFun,
      LinearMap.BilinForm.toMatrix'_toBilin']
  obtain ⟨e⟩ := ((isSymm_toBilin'_iff_isSymm.mpr hB).equivalent_iff_isSquare_det_mul_det
    (isSymm_toBilin'_iff_isSymm.mpr hA) (Ring.two_ne_zero hF).isUnit b b
    (by rw [hdet]; exact hBdet.isUnit) (by rw [hdet]; exact hAdet.isUnit)).mpr
    (by rw [hdet, hdet, mul_comm]; exact hsq)
  have hcomp : A.toBilin'.comp e.toLinearEquiv.toLinearMap e.toLinearEquiv.toLinearMap =
      B.toBilin' :=
    LinearMap.ext₂ fun x y ↦ e.map_app y x
  have hg : (LinearMap.toMatrix' e.toLinearEquiv.toLinearMap)ᵀ * A *
      LinearMap.toMatrix' e.toLinearEquiv.toLinearMap = B := by
    have h := congrArg LinearMap.BilinForm.toMatrix' hcomp
    rwa [LinearMap.BilinForm.toMatrix'_comp, LinearMap.BilinForm.toMatrix'_toBilin',
      LinearMap.BilinForm.toMatrix'_toBilin'] at h
  refine ⟨mkOfDetNeZero _ fun h0 ↦ hBdet ?_, hg⟩
  simp [← hg, h0]

/-- **The multipliers in even rank are all units.** Over a finite field of odd characteristic, a
nondegenerate symmetric matrix `A` indexed by a type with an even number of elements is congruent
to `c A` for every unit `c`, since `det (c A) = c^{2k} det A`. -/
theorem similitudeGroupOf.range_multiplier_id_of_even (hF : ringChar F ≠ 2) (hA : A.IsSymm)
    (hdet : A.det ≠ 0) (hn : Even (Fintype.card n)) :
    (similitudeGroupOf.multiplier F (RingHom.id F) A).range = ⊤ := by
  refine eq_top_iff.mpr fun c _ ↦ ?_
  obtain ⟨k, hk⟩ := hn
  obtain ⟨g, hg⟩ := (hA.exists_transpose_mul_mul_eq_iff_isSquare_det_mul_det hF
    (hA.smul (c : F)) hdet (by rw [det_smul]; exact mul_ne_zero (pow_ne_zero _ c.ne_zero) hdet)).mpr
    ⟨(c : F) ^ k * A.det, by rw [det_smul, hk]; ring⟩
  exact ⟨⟨(g, c), mem_similitudeGroupOf_id_iff.mpr hg⟩, multiplier_apply _⟩

omit [Finite F] in
/-- In odd characteristic exactly two units square to one, so half of the units are squares. -/
private theorem two_mul_natCard_range_powMonoidHom_two (hF : ringChar F ≠ 2) :
    2 * Nat.card (powMonoidHom 2 : Fˣ →* Fˣ).range = Nat.card F - 1 := by
  classical
  have hker : (powMonoidHom 2 : Fˣ →* Fˣ).ker = rootsOfUnity 2 F := by
    ext u
    rw [MonoidHom.mem_ker, mem_rootsOfUnity, powMonoidHom_apply]
  have h2 : Nat.card (rootsOfUnity 2 F) = 2 :=
    (IsPrimitiveRoot.neg_one (R := F) (ringChar F) hF).card_rootsOfUnity
  rw [← Nat.card_units F, ← Subgroup.card_ker_mul_card_range (powMonoidHom 2 : Fˣ →* Fˣ), hker, h2]

/-- **The order of the orthogonal similitude group in even rank** over a finite field with `q`
elements and odd characteristic: `#GO(A) = (q - 1) · #O(A)`. -/
theorem natCard_similitudeGroupOf_of_even (hF : ringChar F ≠ 2) (hA : A.IsSymm)
    (hdet : A.det ≠ 0) (hn : Even (Fintype.card n)) :
    Nat.card (similitudeGroupOf F (RingHom.id F) A) =
      (Nat.card F - 1) * Nat.card (isometryMatrices A) := by
  rw [← Subgroup.card_ker_mul_card_range (similitudeGroupOf.multiplier F (RingHom.id F) A),
    similitudeGroupOf.natCard_ker_multiplier_id (IsRegular.of_ne_zero hdet),
    similitudeGroupOf.range_multiplier_id_of_even hF hA hdet hn,
    Subgroup.card_top, Nat.card_units, mul_comm]

omit [Finite F] in
/-- **The order of the orthogonal similitude group in odd rank** over a finite field with `q`
elements and odd characteristic: `2 · #GO(A) = (q - 1) · #O(A)`, the multipliers being the
`(q - 1) / 2` nonzero squares. -/
theorem two_mul_natCard_similitudeGroupOf_of_odd (hF : ringChar F ≠ 2) (hdet : A.det ≠ 0)
    (hn : Odd (Fintype.card n)) :
    2 * Nat.card (similitudeGroupOf F (RingHom.id F) A) =
      (Nat.card F - 1) * Nat.card (isometryMatrices A) := by
  rw [← Subgroup.card_ker_mul_card_range (similitudeGroupOf.multiplier F (RingHom.id F) A),
    similitudeGroupOf.natCard_ker_multiplier_id (IsRegular.of_ne_zero hdet),
    similitudeGroupOf.range_multiplier_id_of_odd hdet hn,
    ← two_mul_natCard_range_powMonoidHom_two hF]
  ring

/-- **The order of the projective orthogonal similitude group in even rank**: over a finite field
of odd characteristic, the stabilizer in `PGL(n, F)` of a nondegenerate quadric of even rank has as
many elements as the orthogonal group of its Gram matrix. -/
theorem natCard_projSimilitudeGroup_of_even (hF : ringChar F ≠ 2) (hA : A.IsSymm)
    (hdet : A.det ≠ 0) (hn : Even (Fintype.card n)) :
    Nat.card (projSimilitudeGroup A) = Nat.card (isometryMatrices A) := by
  cases isEmpty_or_nonempty n
  · -- Over the empty index type both groups are trivial.
    have : Subsingleton (GL n F) := ⟨fun _ _ ↦ Units.ext (Subsingleton.elim _ _)⟩
    have : Subsingleton PGL(n, F) := ⟨fun x y ↦ by
      obtain ⟨g, rfl⟩ := ProjGenLinGroup.mk_surjective x
      obtain ⟨h, rfl⟩ := ProjGenLinGroup.mk_surjective y
      rw [Subsingleton.elim g h]⟩
    rw [Subgroup.card_eq_one.mpr (Subsingleton.elim _ ⊥), eq_comm, Nat.card_eq_one_iff_exists]
    exact ⟨1, fun _ ↦ Subtype.ext (Subsingleton.elim _ _)⟩
  · have h := natCard_projSimilitudeGroup_mul_natCard_units (A := A)
      (fun h ↦ hdet (by rw [h, det_zero]))
    rw [natCard_similitudeGroupOf_of_even hF hA hdet hn, Nat.card_units, mul_comm] at h
    exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt Finite.one_lt_card) h

/-- **The order of the projective orthogonal similitude group in odd rank**: over a finite field
of odd characteristic, the stabilizer in `PGL(n, F)` of a nondegenerate quadric of odd rank has
half as many elements as the orthogonal group of its Gram matrix, which contains `-1`. -/
theorem two_mul_natCard_projSimilitudeGroup_of_odd (hF : ringChar F ≠ 2) (hdet : A.det ≠ 0)
    (hn : Odd (Fintype.card n)) :
    2 * Nat.card (projSimilitudeGroup A) = Nat.card (isometryMatrices A) := by
  have : Nonempty n := Fintype.card_pos_iff.mp hn.pos
  have h := two_mul_natCard_similitudeGroupOf_of_odd hF hdet hn
  rw [← natCard_projSimilitudeGroup_mul_natCard_units (fun h ↦ hdet (by rw [h, det_zero])),
    Nat.card_units, ← mul_assoc, mul_comm] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt Finite.one_lt_card) h

/-- Over a finite field, nonzero matrices with equally many similitudes have equally many
projective similitudes. -/
private theorem natCard_projSimilitudeGroup_eq_of_natCard_similitudeGroupOf_eq {m : Type*}
    [Fintype m] [DecidableEq m] {B : Matrix m m F} (hA : A ≠ 0) (hB : B ≠ 0)
    (h : Nat.card (similitudeGroupOf F (RingHom.id F) A) =
      Nat.card (similitudeGroupOf F (RingHom.id F) B)) :
    Nat.card (projSimilitudeGroup A) = Nat.card (projSimilitudeGroup B) := by
  rw [← natCard_projSimilitudeGroup_mul_natCard_units hA,
    ← natCard_projSimilitudeGroup_mul_natCard_units hB] at h
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h

end FiniteField

/-! ### Quadric surfaces in `ℙ³`

Over a finite field of odd characteristic, a geometrically irreducible quadric surface in `ℙ³` is
the zero locus of a quadratic form of rank three or four (these classical facts are background and
are not proved here). In rank four it is smooth: split, isomorphic to `ℙ¹ × ℙ¹`, when the
determinant of its Gram matrix is a square, and non-split otherwise. In rank three it is the cone
over a smooth conic, and in suitable coordinates its Gram matrix is `fromBlocks A 0 0 0` with `A`
a nondegenerate `3 × 3` block. The stabilizers below have orders `2(q³ - q)²`, `2(q⁶ - q²)` and
`q⁷ - q⁶ - q⁵ + q⁴`. -/

section QuadricSurface

variable {F : Type*} [Field F] [Fintype F] {A : Matrix n n F}

/-- **The stabilizer of a smooth quadric surface.** Over a finite field with `q` elements and odd
characteristic and quadratic character `χ`, the stabilizer in `PGL₄(F)` of the quadric of a
nondegenerate symmetric `4 × 4` matrix `A` has `2 q² (q² - χ(det A)) (q² - 1)` elements. -/
theorem natCard_projSimilitudeGroup_of_card_eq_four [DecidableEq F] (hF : ringChar F ≠ 2)
    (hA : A.IsSymm) (hdet : A.det ≠ 0) (hn : Fintype.card n = 4) :
    (Nat.card (projSimilitudeGroup A) : ℤ) =
      2 * (Fintype.card F : ℤ) ^ 2 * ((Fintype.card F : ℤ) ^ 2 - quadraticChar F A.det) *
        ((Fintype.card F : ℤ) ^ 2 - 1) := by
  rw [natCard_projSimilitudeGroup_of_even hF hA hdet (by rw [hn]; decide),
    hA.natCard_isometryMatrices_eq_of_card_eq_two_mul_add_two hF hdet (m := 1) hn]
  simp

/-- **The stabilizer of the split quadric surface** `ℙ¹ × ℙ¹` in `PGL₄(𝔽_q)`, for `q` odd, has
`2 (q³ - q)²` elements: twice the order of `PGL₂(𝔽_q)²`, the factor two exchanging the rulings. -/
theorem natCard_projSimilitudeGroup_of_card_eq_four_of_isSquare (hF : ringChar F ≠ 2)
    (hA : A.IsSymm) (hdet : A.det ≠ 0) (hn : Fintype.card n = 4) (hsq : IsSquare A.det) :
    (Nat.card (projSimilitudeGroup A) : ℤ) =
      2 * ((Fintype.card F : ℤ) ^ 3 - Fintype.card F) ^ 2 := by
  classical
  rw [natCard_projSimilitudeGroup_of_card_eq_four hF hA hdet hn,
    (quadraticChar_one_iff_isSquare hdet).mpr hsq]
  ring

/-- **The stabilizer of the non-split quadric surface** in `PGL₄(𝔽_q)`, for `q` odd, has
`2 (q⁶ - q²)` elements: twice the order of `PGL₂(𝔽_{q²})`. -/
theorem natCard_projSimilitudeGroup_of_card_eq_four_of_not_isSquare (hF : ringChar F ≠ 2)
    (hA : A.IsSymm) (hdet : A.det ≠ 0) (hn : Fintype.card n = 4) (hsq : ¬IsSquare A.det) :
    (Nat.card (projSimilitudeGroup A) : ℤ) =
      2 * ((Fintype.card F : ℤ) ^ 6 - (Fintype.card F : ℤ) ^ 2) := by
  classical
  rw [natCard_projSimilitudeGroup_of_card_eq_four hF hA hdet hn,
    quadraticChar_neg_one_iff_not_isSquare.mpr hsq]
  ring

/-- **The stabilizer of the quadric cone** over a smooth conic in `PGL₄(𝔽_q)`, for `q` odd, has
`q⁷ - q⁶ - q⁵ + q⁴ = q³ · q (q² - 1) · (q - 1)` elements: translations along the vertex,
`PGL₂(𝔽_q)` acting on the conic, and scaling. Here the cone is the quadric of
`fromBlocks A 0 0 0`, for a nondegenerate symmetric `3 × 3` block `A`. -/
theorem natCard_projSimilitudeGroup_fromBlocks_zero_of_card_eq_three {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hF : ringChar F ≠ 2) {A : Matrix ι ι F} (hA : A.IsSymm) (hdet : A.det ≠ 0)
    (hι : Fintype.card ι = 3) :
    (Nat.card (projSimilitudeGroup (fromBlocks A 0 0 (0 : Matrix (Fin 1) (Fin 1) F))) : ℤ) =
      (Fintype.card F : ℤ) ^ 7 - (Fintype.card F : ℤ) ^ 6 - (Fintype.card F : ℤ) ^ 5 +
        (Fintype.card F : ℤ) ^ 4 := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hB : fromBlocks A 0 0 (0 : Matrix (Fin 1) (Fin 1) F) ≠ 0 := fun h ↦ by
    rw [← fromBlocks_zero, fromBlocks_inj] at h
    exact hdet (by rw [h.1, det_zero])
  have h₁ := natCard_projSimilitudeGroup_mul_natCard_units hB
  rw [natCard_similitudeGroupOf_fromBlocks_zero hdet, Nat.card_units,
    Nat.card_congr (Matrix.of (m := Fin 1) (n := ι) (α := F)).symm, Nat.card_fun, Nat.card_fun,
    card_GL_field] at h₁
  have h₂ := two_mul_natCard_similitudeGroupOf_of_odd hF hdet (by rw [hι]; decide)
  have h₃ := hA.natCard_isometryMatrices_eq_of_card_eq_two_mul_add_one hF hdet (m := 1) hι
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, hι, Fin.prod_univ_one, Fin.val_zero,
    pow_zero, pow_one] at h₁ h₂ h₃
  have h₁' : (Nat.card (projSimilitudeGroup (fromBlocks A 0 0 (0 : Matrix (Fin 1) (Fin 1) F))) :
      ℤ) * (Fintype.card F - 1) = (Nat.card (similitudeGroupOf F (RingHom.id F) A) : ℤ) *
        (Fintype.card F : ℤ) ^ 3 * (Fintype.card F - 1) := by
    exact_mod_cast h₁
  have h₂' : 2 * (Nat.card (similitudeGroupOf F (RingHom.id F) A) : ℤ) =
      ((Fintype.card F : ℤ) - 1) * Nat.card (isometryMatrices A) := by
    rw [← Nat.cast_one, ← Nat.cast_sub hq]
    exact_mod_cast h₂
  simp only [one_pow, pow_one, Finset.prod_range_one, zero_add, mul_one] at h₃
  have hq₁ : (Fintype.card F : ℤ) - 1 ≠ 0 := by
    have := Fintype.one_lt_card (α := F)
    omega
  refine mul_right_cancel₀ (mul_ne_zero two_ne_zero hq₁) ?_
  linear_combination 2 * h₁' + ((Fintype.card F : ℤ) ^ 3 * (Fintype.card F - 1)) * h₂' +
    ((Fintype.card F : ℤ) ^ 3 * (Fintype.card F - 1) ^ 2) * h₃

/-- **The stabilizer of a quadric cone**, in arbitrary coordinates: over a finite field with `q`
elements and odd characteristic, the stabilizer in `PGL₄(F)` of the quadric of a symmetric
`4 × 4` matrix of rank three, the cone over a smooth conic, has `q⁷ - q⁶ - q⁵ + q⁴` elements. -/
theorem natCard_projSimilitudeGroup_of_card_eq_four_of_rank_eq_three (hF : ringChar F ≠ 2)
    (hA : A.IsSymm) (hn : Fintype.card n = 4) (hr : A.rank = 3) :
    (Nat.card (projSimilitudeGroup A) : ℤ) =
      (Fintype.card F : ℤ) ^ 7 - (Fintype.card F : ℤ) ^ 6 - (Fintype.card F : ℤ) ^ 5 +
        (Fintype.card F : ℤ) ^ 4 := by
  classical
  have : Invertible (2 : F) := invertibleOfNonzero (Ring.two_ne_zero hF)
  -- Diagonalize `A`; exactly one diagonal entry `d i₀` vanishes.
  obtain ⟨P, d, hP, hPAP⟩ := hA.exists_isUnit_transpose_mul_mul_eq_diagonal
  have hPdet : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  have hd : Fintype.card {i // d i ≠ 0} = 3 := by
    rw [← rank_diagonal, ← hPAP, rank_mul_eq_left_of_isUnit_det P _ hPdet,
      rank_mul_eq_right_of_isUnit_det _ _ (by rwa [det_transpose]), hr]
  have hd₀ : Fintype.card {i // d i = 0} = 1 := by
    have h₁ : Fintype.card {i // d i ≠ 0} = Fintype.card n - Fintype.card {i // d i = 0} :=
      Fintype.card_subtype_compl _
    have h₂ : Fintype.card {i // d i = 0} ≤ Fintype.card n := Fintype.card_subtype_le _
    omega
  obtain ⟨⟨i₀, hi₀⟩, hi⟩ := Fintype.card_eq_one_iff.mp hd₀
  have hdi (i : {i // i ≠ i₀}) : d i ≠ 0 := fun h ↦ i.property (congrArg Subtype.val (hi ⟨i, h⟩))
  -- Move the vanishing entry to a `Fin 1` block.
  let e : n ≃ {i // i ≠ i₀} ⊕ Fin 1 := (Equiv.optionSubtypeNe i₀).symm.trans
    ((Equiv.optionEquivSumPUnit.{0} _).trans (Equiv.sumCongr (Equiv.refl _) (Equiv.ofUnique _ _)))
  have hreindex : reindex e e (diagonal d) =
      fromBlocks (diagonal fun i : {i // i ≠ i₀} ↦ d i) 0 0 (0 : Matrix (Fin 1) (Fin 1) F) := by
    rw [reindex_apply, submatrix_diagonal_equiv, ← diagonal_zero, fromBlocks_diagonal]
    congr 1
    funext i
    cases i <;> simp [e, hi₀]
  have hcard : Fintype.card {i // i ≠ i₀} = 3 := by
    have := Fintype.card_congr e
    rw [Fintype.card_sum, Fintype.card_fin] at this
    omega
  have hdet : (diagonal fun i : {i // i ≠ i₀} ↦ d i).det ≠ 0 := by
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdi i
  have : Nonempty {i // i ≠ i₀} := Fintype.card_pos_iff.mp (by omega)
  have hB : fromBlocks (diagonal fun i : {i // i ≠ i₀} ↦ d i) 0 0
      (0 : Matrix (Fin 1) (Fin 1) F) ≠ 0 := fun h ↦ by
    rw [← fromBlocks_zero, fromBlocks_inj] at h
    exact hdet (by rw [h.1, det_zero])
  rw [natCard_projSimilitudeGroup_eq_of_natCard_similitudeGroupOf_eq
      (fun h ↦ by simp [h, rank_zero] at hr) hB
      (by rw [← hreindex, natCard_similitudeGroupOf_reindex, ← hPAP,
        natCard_similitudeGroupOf_transpose_mul_mul hPdet]),
    natCard_projSimilitudeGroup_fromBlocks_zero_of_card_eq_three hF (isSymm_diagonal _) hdet hcard]

end QuadricSurface

end Matrix
