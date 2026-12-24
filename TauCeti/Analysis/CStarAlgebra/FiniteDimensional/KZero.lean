/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.Order
public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.Pi
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Algebra.GroupWithZero.Pi
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.Matrix.ProjectionKZero.Basic
import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.Stability

/-!
# `K₀` of a finite direct sum of full matrix algebras

Let `F = ∀ i, CStarMatrix (n i) (n i) ℂ` be a finite direct sum of full complex matrix algebras
with nonempty blocks. Its `K₀`-group is `ℤ^ι` in *minimal-projection coordinates*: the
isomorphism `TauCeti.ProjectionKZero.cstarMatrixPiRankEquiv n : K₀(F) ≃+ (ι → ℤ)` sends the class
of a matrix projection `P` over `F` to the family of ranks of its blocks, the `i`-th block being
`P` evaluated in the `i`-th summand and flattened to a scalar matrix. A minimal projection of the
`i`-th summand has coordinates `Pi.single i 1`. For a single full matrix algebra the same
coordinate is `TauCeti.ProjectionKZero.cstarMatrixRankEquiv m : K₀(CStarMatrix m m ℂ) ≃+ ℤ`, the
rank of the flattening.

Under these isomorphisms the ordered `K₀`-group of `F`, with its scale and its order unit, is the
simplicial group `ℤ^ι` with the scale given by the block sizes:

* the class `[1]` of the unit has coordinates `(card (n i))ᵢ`;
* the positive cone `K₀(F)⁺` is `ℕ^ι`, the families with nonnegative coordinates;
* the scale `Σ(F)`, the classes of projections of `F` itself, is the box of families `r` with
  `0 ≤ rᵢ ≤ card (n i)`.

These coordinates are the ones in which the `K₀`-map of a `⋆`-homomorphism between such algebras
is its multiplicity matrix. The module-theoretic counterpart for the algebraic `K₀` of a finite
product of matrix rings over division rings is `TauCeti.KZero.piMatrixRankEquiv`; here the
coordinates are computed on projections, in terms of which the positive cone and the scale of
`TauCeti.ProjectionKZero` are defined.

## Main definitions

* `TauCeti.ProjectionKZero.cstarMatrixRankEquiv m`: `K₀(CStarMatrix m m ℂ) ≃+ ℤ`.
* `TauCeti.ProjectionKZero.cstarMatrixPiRankEquiv n`: `K₀(∀ i, CStarMatrix (n i) (n i) ℂ) ≃+
  (ι → ℤ)`.

## Main statements

* `TauCeti.ProjectionKZero.cstarMatrixRankEquiv_of_mk`,
  `TauCeti.ProjectionKZero.cstarMatrixRankEquiv_orderUnit`,
  `TauCeti.ProjectionKZero.mem_positiveCone_iff_cstarMatrixRankEquiv_nonneg` and
  `TauCeti.ProjectionKZero.mem_scale_iff_cstarMatrixRankEquiv_mem_Icc`: for a single block, the
  coordinate is the rank of the flattening, `[1]` is `card m`, `K₀(Mₘ)⁺ = ℕ` and
  `Σ(Mₘ) = [0, card m]`.
* `TauCeti.ProjectionKZero.cstarMatrixPiRankEquiv_of_mk`: the coordinates of the class of a matrix
  projection are the ranks of its flattened blocks.
* `TauCeti.ProjectionKZero.cstarMatrixPiRankEquiv_of_mk_fin_one`: for a projection of `F` written
  as a `1 × 1` matrix, the coordinates are the ranks of its blocks.
* `TauCeti.ProjectionKZero.cstarMatrixPiRankEquiv_of_mk_single` and
  `TauCeti.ProjectionKZero.cstarMatrixPiRankEquiv_symm_single`: a minimal projection of the
  `i`-th summand has coordinates `Pi.single i 1`.
* `TauCeti.ProjectionKZero.cstarMatrixPiRankEquiv_orderUnit`: `[1]` has coordinates the block
  sizes.
* `TauCeti.ProjectionKZero.orderUnit_eq_sum_of_mk_single`: `[1]` is the sum of the classes of the
  diagonal matrix units of all the summands.
* `TauCeti.ProjectionKZero.cstarMatrixPi_addMonoidHom_ext`: homomorphisms out of `K₀(F)` that agree
  on the classes of minimal projections are equal. Hence the scale generates `K₀(F)`
  (`TauCeti.ProjectionKZero.closure_scale_cstarMatrixPi`). Empty blocks are allowed here.
* `TauCeti.ProjectionKZero.mem_positiveCone_iff_cstarMatrixPiRankEquiv_nonneg`: `K₀(F)⁺ = ℕ^ι`.
* `TauCeti.ProjectionKZero.mem_scale_iff_cstarMatrixPiRankEquiv_mem_Icc`: `Σ(F)` is the box
  `[0, (card (n i))ᵢ]`.

## References

* M. Rørdam, F. Larsen and N. Laustsen, *An Introduction to K-Theory for C⋆-Algebras*,
  Cambridge University Press (2000), Chapters 3 and 7.
* M. Rørdam, *Classification of Nuclear C⋆-Algebras*, Encyclopaedia of Mathematical Sciences 126,
  Springer (2002), Section 1.1.
-/

public section

open Matrix Algebra
open scoped Function StarRing

namespace TauCeti.ProjectionKZero

section Block

variable (m : Type*) [Fintype m] [DecidableEq m] [Nonempty m]

/-- **`K₀` of a full matrix algebra**: `K₀(CStarMatrix m m ℂ) ≃+ ℤ`, sending the class of a matrix
projection to the rank of its flattening
(`TauCeti.ProjectionKZero.cstarMatrixRankEquiv_of_mk`), through
`K₀(CStarMatrix m m ℂ) ≅ K₀(Matrix m m ℂ) ≅ K₀(ℂ) ≅ ℤ`. -/
noncomputable def cstarMatrixRankEquiv : ProjectionKZero (CStarMatrix m m ℂ) ≃+ ℤ :=
  (mapEquiv (CStarMatrix.ofMatrixStarAlgEquiv (n := m) (A := ℂ)).symm.toStarRingEquiv).trans
    ((cornerEquiv (Classical.arbitrary m)).symm.trans (rankAddEquiv ℂ))

variable {m}

-- Not `@[simp]`: the simp normal form of `Algebra.GrothendieckAddGroup.of x` is
-- `AddLocalization.addMonoidOf ⊤ x`, as for `TauCeti.ProjectionKZero.map_of_mk`.
/-- The coordinate of the class of a matrix projection `P` over `CStarMatrix m m ℂ` is the rank
of `P` flattened to a scalar matrix indexed by `k × m`. -/
theorem cstarMatrixRankEquiv_of_mk {k : Type*} [Fintype k] {P : Matrix k k (CStarMatrix m m ℂ)}
    (hP : IsStarProjection P) :
    cstarMatrixRankEquiv m (GrothendieckAddGroup.of (ProjectionMonoid.mk P hP)) =
      (comp k k m m ℂ (P.map CStarMatrix.ofMatrix.symm)).rank := by
  rw [cstarMatrixRankEquiv, AddEquiv.trans_apply, mapEquiv_apply, map_of_mk, AddEquiv.trans_apply,
    cornerEquiv_symm_of, ProjectionMonoid.cornerEquiv_symm_mk, rankAddEquiv_of_mk]
  -- `CStarMatrix.ofMatrixStarAlgEquiv` is `CStarMatrix.ofMatrix` bundled, by definition
  -- (`CStarMatrix.ofMatrix_eq_ofMatrixStarAlgEquiv` is proved by `rfl`).
  rfl

/-- The coordinate of the class of a projection of `CStarMatrix m m ℂ`, written as a `1 × 1`
matrix `P`, is its rank. -/
theorem cstarMatrixRankEquiv_of_mk_fin_one {P : Matrix (Fin 1) (Fin 1) (CStarMatrix m m ℂ)}
    (hP : IsStarProjection P) :
    cstarMatrixRankEquiv m (GrothendieckAddGroup.of (ProjectionMonoid.mk P hP)) =
      (CStarMatrix.ofMatrix.symm (P 0 0)).rank := by
  rw [cstarMatrixRankEquiv_of_mk]
  -- Flattening a `1 × 1` block matrix is reindexing its only entry along `Fin 1 × m ≃ m`.
  have h : comp (Fin 1) (Fin 1) m m ℂ (P.map CStarMatrix.ofMatrix.symm) =
      (CStarMatrix.ofMatrix.symm (P 0 0)).submatrix (Equiv.uniqueProd m (Fin 1))
        (Equiv.uniqueProd m (Fin 1)) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero c]
    simp
  rw [h, rank_submatrix]

/-- The class `[1]` of the unit has coordinate the block size `card m`. -/
@[simp]
theorem cstarMatrixRankEquiv_orderUnit :
    cstarMatrixRankEquiv m (orderUnit (CStarMatrix m m ℂ)) = Fintype.card m := by
  rw [orderUnit_def, cstarMatrixRankEquiv_of_mk_fin_one, Matrix.one_apply_eq]
  exact congrArg Nat.cast (rank_one (n := m) (R := ℂ))

/-- **The scale.** An element of `K₀(CStarMatrix m m ℂ)` is the class of a projection of the
algebra itself exactly when its coordinate lies between `0` and the block size: `Σ(Mₘ)` is
`[0, card m]`. -/
theorem mem_scale_iff_cstarMatrixRankEquiv_mem_Icc {x : ProjectionKZero (CStarMatrix m m ℂ)} :
    x ∈ scale _ ↔ cstarMatrixRankEquiv m x ∈ Set.Icc 0 (Fintype.card m : ℤ) := by
  refine ⟨fun hx ↦ ?_, fun ⟨h0, hle⟩ ↦ ?_⟩
  · obtain ⟨P, hP, rfl⟩ := mem_scale_iff.1 hx
    rw [cstarMatrixRankEquiv_of_mk_fin_one]
    exact ⟨Int.natCast_nonneg _, Int.ofNat_le.2 (rank_le_card_width _)⟩
  · -- Realize the coordinate by a diagonal projection of that rank.
    obtain ⟨p, hp, hrank⟩ := exists_isStarProjection_rank_eq (K := ℂ) (Int.toNat_le.2 hle)
    have ha : IsStarProjection (CStarMatrix.ofMatrix p) :=
      CStarMatrix.isStarProjection_ofMatrix_iff.2 hp
    refine mem_scale_iff.2 ⟨_, ha.map (Matrix.singleNonUnitalStarRingHom _ (0 : Fin 1)),
      (cstarMatrixRankEquiv m).injective ?_⟩
    rw [cstarMatrixRankEquiv_of_mk_fin_one, Matrix.singleNonUnitalStarRingHom_apply,
      Matrix.single_apply_same, Equiv.symm_apply_apply, hrank, Int.toNat_of_nonneg h0]

/-- **The positive cone.** An element of `K₀(CStarMatrix m m ℂ)` lies in the positive cone exactly
when its coordinate is nonnegative: `K₀(Mₘ)⁺ = ℕ`. -/
theorem mem_positiveCone_iff_cstarMatrixRankEquiv_nonneg
    {x : ProjectionKZero (CStarMatrix m m ℂ)} :
    x ∈ positiveCone _ ↔ 0 ≤ cstarMatrixRankEquiv m x := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨k, P, hP, rfl⟩ := mem_positiveCone_iff_exists_mk.1 hx
    rw [cstarMatrixRankEquiv_of_mk]
    exact Int.natCast_nonneg _
  · -- `x` is `xₘ` copies of the element with coordinate `1`, the class of a rank-one projection.
    have h1 : (cstarMatrixRankEquiv m).symm 1 ∈ scale _ := by
      rw [mem_scale_iff_cstarMatrixRankEquiv_mem_Icc, AddEquiv.apply_symm_apply]
      exact ⟨zero_le_one, Int.ofNat_le.2 Fintype.card_pos⟩
    have hx' : x = (cstarMatrixRankEquiv m x).toNat • (cstarMatrixRankEquiv m).symm 1 := by
      rw [← map_nsmul, nsmul_one, Int.toNat_of_nonneg hx, AddEquiv.symm_apply_apply]
    rw [hx']
    exact nsmul_mem (scale_subset_positiveCone h1) _

end Block

variable {ι : Type*} [DecidableEq ι] {n : ι → Type*} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]

/-- The `1 × 1` matrix over `∀ i, CStarMatrix (n i) (n i) ℂ` whose entry is the minimal projection
`Matrix.single p p 1` of the `i`-th summand is a projection. -/
theorem isStarProjection_single_piSingle_single (i : ι) (p : n i) :
    IsStarProjection (Matrix.single (0 : Fin 1) (0 : Fin 1)
      (Pi.single i (CStarMatrix.ofMatrix (Matrix.single p p (1 : ℂ))) :
        ∀ i, CStarMatrix (n i) (n i) ℂ)) := by
  have he : IsStarProjection (CStarMatrix.ofMatrix (Matrix.single p p (1 : ℂ))) :=
    CStarMatrix.isStarProjection_ofMatrix_iff.2
      ⟨by simp [IsIdempotentElem], by simp [IsSelfAdjoint, star_eq_conjTranspose]⟩
  rw [← Matrix.singleNonUnitalStarRingHom_apply,
    ← NonUnitalStarAlgHom.single_apply (R := ℂ) (A := fun i ↦ CStarMatrix (n i) (n i) ℂ)]
  exact (he.map _).map _

/-- The minimal projections `Matrix.single p p 1` and `Matrix.single q q 1` of the `i`-th summand
have the same class. -/
theorem _root_.TauCeti.ProjectionMonoid.mk_single_piSingle_single_eq (i : ι) (p q : n i) :
    ProjectionMonoid.mk _ (isStarProjection_single_piSingle_single i p) =
      ProjectionMonoid.mk _ (isStarProjection_single_piSingle_single i q) := by
  have hs (a b c : n i) : CStarMatrix.ofMatrix (Matrix.single a b (1 : ℂ)) *
      CStarMatrix.ofMatrix (Matrix.single b c (1 : ℂ)) =
      CStarMatrix.ofMatrix (Matrix.single a c (1 : ℂ)) := by
    simp only [← CStarMatrix.ofMatrixStarAlgEquiv_apply, ← map_mul, single_mul_single_same, mul_one]
  have hstar : star (CStarMatrix.ofMatrix (Matrix.single q p (1 : ℂ))) =
      CStarMatrix.ofMatrix (Matrix.single p q (1 : ℂ)) := by
    simp only [← CStarMatrix.ofMatrixStarAlgEquiv_apply, ← map_star, star_eq_conjTranspose,
      conjTranspose_single, star_one]
  refine ProjectionMonoid.mk_eq_mk (isMurrayVonNeumannEquivalent_single_iff.2
    ⟨Pi.single i (CStarMatrix.ofMatrix (Matrix.single q p 1)), isStarPartialIsometry_iff.2 ?_,
      ?_, ?_⟩) <;>
  simp only [← Pi.single_star, ← Pi.single_mul, hstar, hs]

/-- The class `[1]` of the unit is the sum of the classes of the diagonal matrix units of all the
summands. -/
theorem orderUnit_eq_sum_of_mk_single [Fintype ι] :
    orderUnit (∀ i, CStarMatrix (n i) (n i) ℂ) =
      ∑ a : Σ i, n i, GrothendieckAddGroup.of
        (ProjectionMonoid.mk _ (isStarProjection_single_piSingle_single a.1 a.2)) := by
  let P (a : Σ i, n i) : Matrix (Fin 1) (Fin 1) (∀ i, CStarMatrix (n i) (n i) ℂ) :=
    Matrix.single 0 0 (Pi.single a.1 (CStarMatrix.ofMatrix (Matrix.single a.2 a.2 1)))
  have hP (a : Σ i, n i) : IsStarProjection (P a) := isStarProjection_single_piSingle_single a.1 a.2
  have horth : ((Finset.univ : Finset (Σ i, n i)) : Set (Σ i, n i)).Pairwise ((· ⋆⟂ ·) on P) := by
    rintro ⟨i, p⟩ - ⟨j, q⟩ - hab
    rw [Function.onFun, (hP _).isSelfAdjoint.isStarOrtho_iff_mul_eq_zero (hP _).isSelfAdjoint]
    simp only [P, single_mul_single_same]
    rcases eq_or_ne i j with rfl | hij
    · have hpq : p ≠ q := fun h ↦ hab (by rw [h])
      simp only [← CStarMatrix.ofMatrixStarAlgEquiv_apply, ← Pi.single_mul, ← map_mul,
        single_mul_single_of_ne _ _ _ _ hpq, map_zero, Pi.single_zero, Matrix.single_zero]
    · rw [Pi.single_mul_single_of_ne hij, Matrix.single_zero]
  have hsum : ∑ a, P a = 1 := by
    have h (i : ι) : ∑ p : n i, (Pi.single i (CStarMatrix.ofMatrix (Matrix.single p p (1 : ℂ))) :
        ∀ i, CStarMatrix (n i) (n i) ℂ) = Pi.single i 1 := by
      refine (map_sum (AddMonoidHom.single (fun i ↦ CStarMatrix (n i) (n i) ℂ) i) _ _).symm.trans
        (congrArg (Pi.single i) ?_)
      simp only [← CStarMatrix.ofMatrixStarAlgEquiv_apply, ← map_sum, sum_single_eq_diagonal,
        diagonal_one, map_one]
    refine (map_sum (Matrix.singleAddMonoidHom (α := ∀ i, CStarMatrix (n i) (n i) ℂ)
      (0 : Fin 1) (0 : Fin 1)) _ _).symm.trans ?_
    rw [Fintype.sum_sigma, Finset.sum_congr rfl fun i _ ↦ h i, Finset.univ_sum_single]
    refine Matrix.ext fun a b ↦ ?_
    rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b, Matrix.singleAddMonoidHom_apply,
      Matrix.single_apply_same, Matrix.one_apply_eq]
    rfl
  rw [orderUnit_def, ← map_sum, ← ProjectionMonoid.mk_sum_of_pairwise_isStarOrtho hP horth]
  simp only [hsum]

/-- **Minimal projections generate `K₀(F)`.** Two homomorphisms out of
`K₀(∀ i, CStarMatrix (n i) (n i) ℂ)` that agree on the classes of the minimal projections
`Matrix.single p p 1` of the summands are equal. -/
theorem cstarMatrixPi_addMonoidHom_ext [Finite ι] {G : Type*} [AddCommGroup G]
    {f g : ProjectionKZero (∀ i, CStarMatrix (n i) (n i) ℂ) →+ G}
    (h : ∀ i (p : n i), f (GrothendieckAddGroup.of (ProjectionMonoid.mk _
        (isStarProjection_single_piSingle_single i p))) =
      g (GrothendieckAddGroup.of (ProjectionMonoid.mk _
        (isStarProjection_single_piSingle_single i p)))) : f = g := by
  cases nonempty_fintype ι
  ext x
  obtain ⟨y, rfl⟩ := (piEquiv fun i ↦ CStarMatrix (n i) (n i) ℂ).symm.surjective x
  simp only [piEquiv_symm_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases isEmpty_or_nonempty (n i) with _ | hn
  · -- An empty block is the zero algebra, whose inclusion induces zero.
    have : Subsingleton (CStarMatrix (n i) (n i) ℂ) :=
      CStarMatrix.ofMatrix.symm.injective.subsingleton
    rw [map_eq_zero_of_forall_eq_zero fun r ↦ by rw [Subsingleton.elim r 0, map_zero]]
    simp
  · -- Otherwise `K₀` of the block is generated by the class of a minimal projection.
    obtain ⟨p⟩ := id hn
    have he : IsStarProjection (Matrix.single (0 : Fin 1) (0 : Fin 1)
        (CStarMatrix.ofMatrix (Matrix.single p p (1 : ℂ)))) :=
      isStarProjection_single_iff.2 (CStarMatrix.isStarProjection_ofMatrix_iff.2
        (isStarProjection_single_iff.2 (.one _)))
    have hz (z : ProjectionKZero (CStarMatrix (n i) (n i) ℂ)) : z = cstarMatrixRankEquiv (n i) z •
        GrothendieckAddGroup.of (ProjectionMonoid.mk _ he) := by
      apply (cstarMatrixRankEquiv (n i)).injective
      rw [map_zsmul, cstarMatrixRankEquiv_of_mk_fin_one, Matrix.single_apply_same,
        Equiv.symm_apply_apply, ← diagonal_single, rank_diagonal]
      simp [Pi.single_apply]
    rw [hz (y i)]
    simp only [map_zsmul, map_of_mk]
    congr 1
    convert h i p using 4 <;> simp

omit [DecidableEq ι] [∀ i, DecidableEq (n i)] in
/-- The scale of `∀ i, CStarMatrix (n i) (n i) ℂ` generates its `K₀`-group. -/
theorem closure_scale_cstarMatrixPi [Finite ι] :
    AddSubgroup.closure (scale (∀ i, CStarMatrix (n i) (n i) ℂ)) = ⊤ := by
  classical
  rw [← QuotientAddGroup.ker_mk' (AddSubgroup.closure _), AddMonoidHom.ker_eq_top_iff]
  refine cstarMatrixPi_addMonoidHom_ext fun i p ↦ ?_
  rw [zero_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.subset_closure (of_mk_mem_scale _)

variable [Fintype ι] [∀ i, Nonempty (n i)]

variable (n) in
/-- **`K₀` of a finite direct sum of full matrix algebras** in minimal-projection coordinates:
`K₀(∀ i, CStarMatrix (n i) (n i) ℂ) ≃+ (ι → ℤ)`, sending the class of a matrix projection to the
family of the ranks of its flattened blocks
(`TauCeti.ProjectionKZero.cstarMatrixPiRankEquiv_of_mk`). A minimal projection of the `i`-th
summand has coordinates `Pi.single i 1`
(`TauCeti.ProjectionKZero.cstarMatrixPiRankEquiv_of_mk_single`). -/
noncomputable def cstarMatrixPiRankEquiv :
    ProjectionKZero (∀ i, CStarMatrix (n i) (n i) ℂ) ≃+ (ι → ℤ) :=
  (piEquiv _).trans (AddEquiv.piCongrRight fun i ↦ cstarMatrixRankEquiv (n i))

-- Not `@[simp]`: the simp normal form of `Algebra.GrothendieckAddGroup.of x` is
-- `AddLocalization.addMonoidOf ⊤ x`, as for `TauCeti.ProjectionKZero.map_of_mk`.
/-- The `i`-th coordinate of the class of a matrix projection `P` over
`∀ i, CStarMatrix (n i) (n i) ℂ` is the rank of the `i`-th block of `P`, flattened to a scalar
matrix indexed by `k × n i`. -/
theorem cstarMatrixPiRankEquiv_of_mk {k : Type*} [Fintype k]
    {P : Matrix k k (∀ i, CStarMatrix (n i) (n i) ℂ)} (hP : IsStarProjection P) (i : ι) :
    cstarMatrixPiRankEquiv n (GrothendieckAddGroup.of (ProjectionMonoid.mk P hP)) i =
      (comp k k (n i) (n i) ℂ (P.map fun x ↦ CStarMatrix.ofMatrix.symm (x i))).rank := by
  rw [cstarMatrixPiRankEquiv, AddEquiv.trans_apply, AddEquiv.piCongrRight_apply, piEquiv_of_mk,
    cstarMatrixRankEquiv_of_mk, Matrix.map_map]
  simp only [Function.comp_def, NonUnitalStarRingHom.eval_apply]

/-- The `i`-th coordinate of the class of a projection of `∀ i, CStarMatrix (n i) (n i) ℂ`, written
as a `1 × 1` matrix `P`, is the rank of its `i`-th block. -/
theorem cstarMatrixPiRankEquiv_of_mk_fin_one
    {P : Matrix (Fin 1) (Fin 1) (∀ i, CStarMatrix (n i) (n i) ℂ)} (hP : IsStarProjection P)
    (i : ι) :
    cstarMatrixPiRankEquiv n (GrothendieckAddGroup.of (ProjectionMonoid.mk P hP)) i =
      (CStarMatrix.ofMatrix.symm (P 0 0 i)).rank := by
  rw [cstarMatrixPiRankEquiv, AddEquiv.trans_apply, AddEquiv.piCongrRight_apply, piEquiv_of_mk,
    cstarMatrixRankEquiv_of_mk_fin_one, Matrix.map_apply, NonUnitalStarRingHom.eval_apply]

/-- A minimal projection `Matrix.single p p 1` of the `i`-th summand has coordinates
`Pi.single i 1`. -/
theorem cstarMatrixPiRankEquiv_of_mk_single (i : ι) (p : n i) :
    cstarMatrixPiRankEquiv n (GrothendieckAddGroup.of (ProjectionMonoid.mk _
      (isStarProjection_single_piSingle_single i p))) = Pi.single i 1 := by
  ext j
  rw [cstarMatrixPiRankEquiv_of_mk_fin_one, Matrix.single_apply_same]
  by_cases hj : j = i
  · subst hj
    rw [Pi.single_eq_same, Pi.single_eq_same, Equiv.symm_apply_apply, ← diagonal_single,
      rank_diagonal]
    simp [Pi.single_apply]
  · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, Nat.cast_eq_zero]
    exact rank_zero

-- Not `@[simp]`: the minimal projection `Matrix.single p p 1` on the right-hand side is not
-- determined by the left-hand side, since `p` does not occur there.
/-- The element with coordinates `Pi.single i 1` is the class of any minimal projection
`Matrix.single p p 1` of the `i`-th summand. -/
theorem cstarMatrixPiRankEquiv_symm_single (i : ι) (p : n i) :
    (cstarMatrixPiRankEquiv n).symm (Pi.single i 1) =
      GrothendieckAddGroup.of (ProjectionMonoid.mk _
        (isStarProjection_single_piSingle_single i p)) :=
  (AddEquiv.symm_apply_eq _).2 (cstarMatrixPiRankEquiv_of_mk_single i p).symm

/-- The class `[1]` of the unit has coordinates the block sizes `(card (n i))ᵢ`. -/
@[simp]
theorem cstarMatrixPiRankEquiv_orderUnit :
    cstarMatrixPiRankEquiv n (orderUnit (∀ i, CStarMatrix (n i) (n i) ℂ)) =
      fun i ↦ (Fintype.card (n i) : ℤ) := by
  ext i
  rw [orderUnit_def, cstarMatrixPiRankEquiv_of_mk_fin_one, Matrix.one_apply_eq, Pi.one_apply]
  exact congrArg Nat.cast (rank_one (n := n i) (R := ℂ))

/-- **The positive cone.** An element of `K₀(∀ i, CStarMatrix (n i) (n i) ℂ)` lies in the positive
cone exactly when all its coordinates are nonnegative: `K₀(F)⁺ = ℕ^ι`. -/
theorem mem_positiveCone_iff_cstarMatrixPiRankEquiv_nonneg
    {x : ProjectionKZero (∀ i, CStarMatrix (n i) (n i) ℂ)} :
    x ∈ positiveCone _ ↔ 0 ≤ cstarMatrixPiRankEquiv n x := by
  refine ⟨fun hx i ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨k, P, hP, rfl⟩ := mem_positiveCone_iff_exists_mk.1 hx
    rw [cstarMatrixPiRankEquiv_of_mk, Pi.zero_apply]
    exact Int.natCast_nonneg _
  · -- `x` is the sum over `i` of `xᵢ` copies of a minimal projection of the `i`-th summand.
    have hx' : x = ∑ i, (cstarMatrixPiRankEquiv n x i).toNat •
        GrothendieckAddGroup.of (ProjectionMonoid.mk _
          (isStarProjection_single_piSingle_single i (Classical.arbitrary (n i)))) := by
      apply (cstarMatrixPiRankEquiv n).injective
      simp_rw [map_sum, map_nsmul, cstarMatrixPiRankEquiv_of_mk_single]
      ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j
        (fun c _ hc ↦ by rw [Pi.smul_apply, Pi.single_eq_of_ne hc.symm, smul_zero]) (by simp)]
      simp [Int.toNat_of_nonneg (hx j)]
    rw [hx']
    exact sum_mem fun i _ ↦ nsmul_mem (of_mk_mem_positiveCone _) _

/-- **The scale.** An element of `K₀(∀ i, CStarMatrix (n i) (n i) ℂ)` is the class of a projection
of the algebra itself exactly when its coordinates lie between `0` and the block sizes:
`Σ(F)` is the box `[0, (card (n i))ᵢ]`. -/
theorem mem_scale_iff_cstarMatrixPiRankEquiv_mem_Icc
    {x : ProjectionKZero (∀ i, CStarMatrix (n i) (n i) ℂ)} :
    x ∈ scale _ ↔
      cstarMatrixPiRankEquiv n x ∈ Set.Icc 0 fun i ↦ (Fintype.card (n i) : ℤ) := by
  refine ⟨fun hx ↦ ?_, fun ⟨h0, hle⟩ ↦ ?_⟩
  · obtain ⟨P, hP, rfl⟩ := mem_scale_iff.1 hx
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [cstarMatrixPiRankEquiv_of_mk_fin_one, Pi.zero_apply]
      exact Int.natCast_nonneg _
    · rw [cstarMatrixPiRankEquiv_of_mk_fin_one]
      exact Int.ofNat_le.2 (rank_le_card_width _)
  · -- Realize each coordinate by a diagonal projection of that rank in its summand.
    choose p hp hrank using fun i ↦ exists_isStarProjection_rank_eq (K := ℂ)
      (Int.toNat_le.2 (hle i) : _ ≤ Fintype.card (n i))
    have ha : IsStarProjection (fun i ↦ CStarMatrix.ofMatrix (p i) :
        ∀ i, CStarMatrix (n i) (n i) ℂ) :=
      ⟨funext fun i ↦ (CStarMatrix.isStarProjection_ofMatrix_iff.2 (hp i)).isIdempotentElem,
        funext fun i ↦ (CStarMatrix.isStarProjection_ofMatrix_iff.2 (hp i)).isSelfAdjoint⟩
    refine mem_scale_iff.2 ⟨_, ha.map (Matrix.singleNonUnitalStarRingHom _ (0 : Fin 1)),
      (cstarMatrixPiRankEquiv n).injective (funext fun i ↦ ?_)⟩
    rw [cstarMatrixPiRankEquiv_of_mk_fin_one, Matrix.singleNonUnitalStarRingHom_apply,
      Matrix.single_apply_same, Equiv.symm_apply_apply, hrank, Int.toNat_of_nonneg (h0 i)]

end TauCeti.ProjectionKZero
