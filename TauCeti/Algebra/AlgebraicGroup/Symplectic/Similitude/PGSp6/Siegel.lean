/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.PGSp6.Jordan
public import TauCeti.LinearAlgebra.Matrix.Compound
import Mathlib.Tactic.FinCases
import TauCeti.Data.Fin.Basic
import TauCeti.Data.Matrix.Block
import TauCeti.Data.Set.BoolIndicator
import TauCeti.LinearAlgebra.Matrix.Alternating.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Diagonal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence

/-!
# The Siegel parabolic of `PGSp₆` and its Levi coordinate

The similitude group `GSp₆` of the symplectic form `e = x₁₆ + x₂₅ + x₃₄` acts on the Jordan model
`∧²F⁶ ⊗ ν⁻¹` of `PGSp₆` by `(h, r) • x = r⁻¹ (h x hᵀ)` (`TauCeti.PGSp6.jordanRep`), through its
quotient `PGSp₆` by the central pairs `(z, z²)`. This file sets up the Siegel parabolic `P₃`, the
stabilizer of the standard Lagrangian `⟨e₁, e₂, e₃⟩`, and identifies its Levi subgroup `M₃`
modulo the central pairs `(z, z²)` with `GL₃` through the action on the vectors `x₁₂, x₁₃, x₂₃`
spanning `∧²⟨e₁, e₂, e₃⟩`, as Gan and Savin do. These coordinates on `M₃` are those in which the
roots, coroots and Weyl chamber of `TauCeti.PGSp6.simpleCoroot` and its companions are written.

* An element `(h, r)` of `P₃`, with upper-left block `A`, maps `∧²⟨e₁, e₂, e₃⟩` to itself and acts
  there by the matrix `r⁻¹ ∧²A` in the basis `x₁₂, x₁₃, x₂₃`
  (`TauCeti.PGSp6.jordanRep_siegelVector`), where `∧²A` is the exterior square
  `Matrix.exteriorSquareFinThree`, whose entries are the `2 × 2` minors of `A`. This gives the Levi
  coordinate `TauCeti.PGSp6.siegelCoord : P₃ →* GL₃`.
* The Siegel Levi subgroup `M₃` consists of the block diagonal similitudes, those that also
  stabilize the opposite Lagrangian `⟨e₄, e₅, e₆⟩`. The Levi coordinate is surjective on `M₃`, and
  its kernel there is the group of central pairs `(z, z²)`; hence `M₃ / {(z, z²)} ≅ GL₃`
  (`TauCeti.PGSp6.siegelLeviEquiv`).
* Surjectivity comes from Jacobi's identity `∧²(∧²B) = det B • B` for `3 × 3` matrices
  (`Matrix.exteriorSquareFinThree_exteriorSquareFinThree`): the block diagonal similitude
  `(diag(∧²B, σ B σ), det B)`, with `σ = diag(1, -1, 1)`, has Levi coordinate `B`. Conversely an
  element `(h, r)` of the kernel has scalar upper-left block `A = c • 1` with `c² = r`
  (`Matrix.exists_eq_smul_one_of_exteriorSquareFinThree_eq_smul_one`), and the similitude condition
  forces the lower-right block to be `c • 1` too.
* On the diagonal torus the Levi coordinate is `diag(r⁻¹x₁x₂, r⁻¹x₁x₃, r⁻¹x₂x₃)`
  (`TauCeti.PGSp6.siegelCoord_diagonal`).

## Main declarations

* `TauCeti.PGSp6.standardLagrangian`, `TauCeti.PGSp6.oppositeLagrangian`: the Lagrangians
  `⟨e₁, e₂, e₃⟩` and `⟨e₄, e₅, e₆⟩`.
* `TauCeti.PGSp6.siegelParabolic`, `TauCeti.PGSp6.siegelLevi`: the Siegel parabolic `P₃` and its
  Levi subgroup `M₃`, with the block forms `TauCeti.PGSp6.mem_siegelParabolic_iff` and
  `TauCeti.PGSp6.mem_siegelLevi_iff`.
* `TauCeti.PGSp6.siegelCoord`, `TauCeti.PGSp6.siegelLeviCoord`: the Levi coordinate on `P₃` and
  on `M₃`.
* `TauCeti.PGSp6.siegelLeviEquiv`: the identification `M₃ / {(z, z²)} ≃* GL₃`.

## Main results

* `TauCeti.PGSp6.jordanRep_siegelVector`: the Levi coordinate is the action on `x₁₂, x₁₃, x₂₃`.
* `TauCeti.PGSp6.siegelLeviCoord_surjective` and `TauCeti.PGSp6.ker_siegelLeviCoord`: the Levi
  coordinate maps `M₃` onto `GL₃` with kernel the central pairs `(z, z²)`.

## References

* W. T. Gan and G. Savin, *Howe duality and dichotomy for exceptional theta correspondences*,
  arXiv:2102.00372v1, §9 (the Siegel parabolic `P₃` of `PGSp₆` and its Levi subgroup
  `M₃ ≅ GL₃`, acting on `x₁₂, x₁₃, x₂₃`).
-/

public section

namespace TauCeti.PGSp6

open Matrix

open scoped Pointwise

variable {R : Type*} [CommRing R]

/-! ### The standard Lagrangians and the Siegel parabolic -/

variable (R) in
/-- **The standard Lagrangian** `⟨e₁, e₂, e₃⟩` of the symplectic form `e = x₁₆ + x₂₅ + x₃₄`: the
vectors of `F⁶` whose last three coordinates vanish. -/
def standardLagrangian : Submodule R (Fin 6 → R) :=
  Submodule.pi {i | 3 ≤ (i : ℕ)} fun _ ↦ ⊥

variable (R) in
/-- **The opposite Lagrangian** `⟨e₄, e₅, e₆⟩`: the vectors of `F⁶` whose first three coordinates
vanish. -/
def oppositeLagrangian : Submodule R (Fin 6 → R) :=
  Submodule.pi {i | (i : ℕ) < 3} fun _ ↦ ⊥

/-- Membership in the standard Lagrangian: the last three coordinates vanish. -/
theorem mem_standardLagrangian_iff {v : Fin 6 → R} :
    v ∈ standardLagrangian R ↔ ∀ i : Fin 3, v (i.addNat 3) = 0 := by
  simp only [standardLagrangian, Submodule.mem_pi, Set.mem_ofPred_eq, Submodule.mem_bot]
  refine ⟨fun h i ↦ h _ (by simp), fun h i hi ↦ ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j : Fin 3, j.addNat 3 = i := ⟨⟨i - 3, by omega⟩, Fin.ext (by simp; omega)⟩
  exact h j

/-- Membership in the opposite Lagrangian: the first three coordinates vanish. -/
theorem mem_oppositeLagrangian_iff {v : Fin 6 → R} :
    v ∈ oppositeLagrangian R ↔ ∀ i : Fin 3, v (i.castAdd 3) = 0 := by
  simp only [oppositeLagrangian, Submodule.mem_pi, Set.mem_ofPred_eq, Submodule.mem_bot]
  exact ⟨fun h i ↦ h _ (by simp), fun h i hi ↦ h ⟨i, hi⟩⟩

/-- **The standard Lagrangian is isotropic** for the symplectic form `e`. -/
theorem dotProduct_JAntidiag_mulVec_eq_zero_of_mem_standardLagrangian {v w : Fin 6 → R}
    (hv : v ∈ standardLagrangian R) (hw : w ∈ standardLagrangian R) :
    v ⬝ᵥ (JAntidiag 3 R *ᵥ w) = 0 := by
  rw [mem_standardLagrangian_iff] at hv hw
  obtain ⟨hv₃, hv₄, hv₅⟩ : v 3 = 0 ∧ v 4 = 0 ∧ v 5 = 0 := ⟨hv 0, hv 1, hv 2⟩
  obtain ⟨hw₃, hw₄, hw₅⟩ : w 3 = 0 ∧ w 4 = 0 ∧ w 5 = 0 := ⟨hw 0, hw 1, hw 2⟩
  rw [← jordanDiagonal_one_one_one]
  simp [jordanDiagonal_def, dotProduct, mulVec, Fin.sum_univ_succ, hv₃, hv₄, hv₅, hw₃, hw₄, hw₅]

/-- **The opposite Lagrangian is isotropic** for the symplectic form `e`. -/
theorem dotProduct_JAntidiag_mulVec_eq_zero_of_mem_oppositeLagrangian {v w : Fin 6 → R}
    (hv : v ∈ oppositeLagrangian R) (hw : w ∈ oppositeLagrangian R) :
    v ⬝ᵥ (JAntidiag 3 R *ᵥ w) = 0 := by
  rw [mem_oppositeLagrangian_iff] at hv hw
  obtain ⟨hv₀, hv₁, hv₂⟩ : v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 := ⟨hv 0, hv 1, hv 2⟩
  obtain ⟨hw₀, hw₁, hw₂⟩ : w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 := ⟨hw 0, hw 1, hw 2⟩
  rw [← jordanDiagonal_one_one_one]
  simp [jordanDiagonal_def, dotProduct, mulVec, Fin.sum_univ_succ, hv₀, hv₁, hv₂, hw₀, hw₁, hw₂]

/-- An invertible matrix stabilizes the standard Lagrangian exactly when its lower-left `3 × 3`
block vanishes. -/
theorem mem_stabilizer_standardLagrangian_iff {g : GL (Fin 6) R} :
    g ∈ MulAction.stabilizer (GL (Fin 6) R) (standardLagrangian R) ↔
      ∀ i j : Fin 3, (g : Matrix (Fin 6) (Fin 6) R) (i.addNat 3) (j.castAdd 3) = 0 := by
  rw [standardLagrangian, ← parahoricSubgroup_eq_stabilizer_pi (I := ⊥), mem_parahoricSubgroup]
  simp only [decide_notMem_lt_decide_notMem_iff, Ideal.mem_bot]
  refine ⟨fun h i j ↦ h _ _ ⟨by simp, by simp⟩, fun h a b ↦ ?_⟩
  refine Fin.addCases (m := 3) (n := 3) (fun a ↦ ?_) (fun a ↦ ?_) a <;>
    refine Fin.addCases (m := 3) (n := 3) (fun b ↦ ?_) (fun b ↦ ?_) b <;>
    simp [h]

/-- An invertible matrix stabilizes the opposite Lagrangian exactly when its upper-right `3 × 3`
block vanishes. -/
theorem mem_stabilizer_oppositeLagrangian_iff {g : GL (Fin 6) R} :
    g ∈ MulAction.stabilizer (GL (Fin 6) R) (oppositeLagrangian R) ↔
      ∀ i j : Fin 3, (g : Matrix (Fin 6) (Fin 6) R) (i.castAdd 3) (j.addNat 3) = 0 := by
  rw [oppositeLagrangian, ← parahoricSubgroup_eq_stabilizer_pi (I := ⊥), mem_parahoricSubgroup]
  simp only [decide_notMem_lt_decide_notMem_iff, Ideal.mem_bot]
  refine ⟨fun h i j ↦ h _ _ ⟨by simp, by simp⟩, fun h a b ↦ ?_⟩
  refine Fin.addCases (m := 3) (n := 3) (fun a ↦ ?_) (fun a ↦ ?_) a <;>
    refine Fin.addCases (m := 3) (n := 3) (fun b ↦ ?_) (fun b ↦ ?_) b <;>
    simp [h]

variable (R) in
/-- **The Siegel parabolic** `P₃` of the similitude group `GSp₆` of `e`: the similitudes `(h, r)`
whose matrix `h` stabilizes the standard Lagrangian `⟨e₁, e₂, e₃⟩`. -/
def siegelParabolic : Subgroup (GL (Fin 6) R × Rˣ) :=
  ConstantFormSimilitude.pointsSubgroup R 6 (JAntidiag 3 R) R ⊓
    (MulAction.stabilizer (GL (Fin 6) R) (standardLagrangian R)).comap (MonoidHom.fst _ _)

/-- Membership in the Siegel parabolic: a similitude of `e` with vanishing lower-left block. -/
theorem mem_siegelParabolic_iff {p : GL (Fin 6) R × Rˣ} :
    p ∈ siegelParabolic R ↔ p ∈ ConstantFormSimilitude.pointsSubgroup R 6 (JAntidiag 3 R) R ∧
      ∀ i j : Fin 3, (p.1 : Matrix (Fin 6) (Fin 6) R) (i.addNat 3) (j.castAdd 3) = 0 := by
  rw [siegelParabolic, Subgroup.mem_inf, Subgroup.mem_comap, MonoidHom.coe_fst,
    mem_stabilizer_standardLagrangian_iff]

variable (R) in
/-- **The Siegel Levi subgroup** `M₃` of `GSp₆`: the similitudes of `e` stabilizing both the
standard Lagrangian `⟨e₁, e₂, e₃⟩` and the opposite Lagrangian `⟨e₄, e₅, e₆⟩`. -/
def siegelLevi : Subgroup (GL (Fin 6) R × Rˣ) :=
  siegelParabolic R ⊓
    (MulAction.stabilizer (GL (Fin 6) R) (oppositeLagrangian R)).comap (MonoidHom.fst _ _)

/-- Membership in the Siegel Levi subgroup: a similitude of `e` whose matrix is block diagonal. -/
theorem mem_siegelLevi_iff {p : GL (Fin 6) R × Rˣ} :
    p ∈ siegelLevi R ↔ p ∈ ConstantFormSimilitude.pointsSubgroup R 6 (JAntidiag 3 R) R ∧
      (∀ i j : Fin 3, (p.1 : Matrix (Fin 6) (Fin 6) R) (i.addNat 3) (j.castAdd 3) = 0) ∧
      ∀ i j : Fin 3, (p.1 : Matrix (Fin 6) (Fin 6) R) (i.castAdd 3) (j.addNat 3) = 0 := by
  rw [siegelLevi, Subgroup.mem_inf, mem_siegelParabolic_iff, Subgroup.mem_comap,
    MonoidHom.coe_fst, mem_stabilizer_oppositeLagrangian_iff, and_assoc]

/-- The Siegel Levi subgroup lies in the Siegel parabolic. -/
theorem siegelLevi_le_siegelParabolic : siegelLevi R ≤ siegelParabolic R :=
  inf_le_left

/-! ### The Levi coordinate -/

variable (R) in
/-- **The Levi coordinate of the Siegel parabolic**: the element `(h, r)` of `P₃` goes to
`r⁻¹ ∧²A ∈ GL₃`, where `A` is the upper-left `3 × 3` block of `h`, that is, the action of `h` on
the standard Lagrangian `⟨e₁, e₂, e₃⟩`. This is the matrix of the action of `(h, r)` on the
vectors `x₁₂, x₁₃, x₂₃` of the Jordan model `∧²F⁶ ⊗ ν⁻¹`
(`TauCeti.PGSp6.jordanRep_siegelVector`). -/
def siegelCoord : siegelParabolic R →* GL (Fin 3) R :=
  MonoidHom.toHomUnits
    { toFun p := ((p.val.2⁻¹ : Rˣ) : R) •
        exteriorSquareFinThree R
          ((p.val.1 : Matrix (Fin 6) (Fin 6) R).submatrix (Fin.castAdd 3) (Fin.castAdd 3))
      map_one' := by
        simp [Matrix.submatrix_one _ (Fin.castAdd_injective 3 3)]
      map_mul' p q := by
        -- the upper-left block, as a block of the matrix reindexed along `Fin 3 ⊕ Fin 3`
        have hblk (h : Matrix (Fin 6) (Fin 6) R) : h.submatrix (Fin.castAdd 3) (Fin.castAdd 3) =
            (h.submatrix (finSumFinEquiv (m := 3) (n := 3))
              (finSumFinEquiv (m := 3) (n := 3))).toBlocks₁₁ := by
          ext i j
          simp [-Nat.reduceAdd, toBlocks₁₁]
        have hq : ((q.val.1 : Matrix (Fin 6) (Fin 6) R).submatrix
            (finSumFinEquiv (m := 3) (n := 3)) (finSumFinEquiv (m := 3) (n := 3))).toBlocks₂₁ =
              0 := by
          ext i j
          simpa [-Nat.reduceAdd, toBlocks₂₁, Fin.natAdd_eq_addNat] using
            (mem_siegelParabolic_iff.mp q.property).2 i j
        simp only [Subgroup.coe_mul, Prod.fst_mul, Prod.snd_mul, Units.val_mul, mul_inv]
        rw [hblk, hblk, hblk, ← submatrix_mul_equiv _ _ _ (finSumFinEquiv (m := 3) (n := 3)),
          toBlocks₁₁_mul_of_toBlocks₂₁_eq_zero hq, map_mul, smul_mul_smul_comm] }

@[simp]
theorem coe_siegelCoord (p : siegelParabolic R) :
    (siegelCoord R p : Matrix (Fin 3) (Fin 3) R) = ((p.val.2⁻¹ : Rˣ) : R) •
      exteriorSquareFinThree R
        ((p.val.1 : Matrix (Fin 6) (Fin 6) R).submatrix (Fin.castAdd 3) (Fin.castAdd 3)) :=
  (rfl)

variable (R) in
/-- The vectors `x₁₂, x₁₃, x₂₃` spanning `∧²⟨e₁, e₂, e₃⟩` inside `∧²F⁶`, as alternating `6 × 6`
matrices: `x_{ij}` has entry `1` at `(i, j)` and `-1` at `(j, i)`. -/
def siegelVector (k : Fin 3) : Matrix (Fin 6) (Fin 6) R :=
  single ((exteriorSquarePairFinThree k).1.castAdd 3) ((exteriorSquarePairFinThree k).2.castAdd 3)
      1 -
    single ((exteriorSquarePairFinThree k).2.castAdd 3) ((exteriorSquarePairFinThree k).1.castAdd 3)
      1

/-- The vector `x_{ij}` is the alternating matrix with entry `1` at `(i, j)` and `-1` at `(j, i)`,
for the increasing pair `(i, j) = Matrix.exteriorSquarePairFinThree k`. -/
theorem siegelVector_def (k : Fin 3) :
    siegelVector R k =
      single ((exteriorSquarePairFinThree k).1.castAdd 3)
          ((exteriorSquarePairFinThree k).2.castAdd 3) 1 -
        single ((exteriorSquarePairFinThree k).2.castAdd 3)
          ((exteriorSquarePairFinThree k).1.castAdd 3) 1 :=
  (rfl)

/-- The vectors `x₁₂, x₁₃, x₂₃` lie in the Jordan model. -/
theorem siegelVector_mem_jordanSubrep (k : Fin 3) : siegelVector R k ∈ jordanSubrep := by
  refine mem_jordanSubrep_iff.mpr ⟨transpose_single_sub_single _ _ 1, fun a ↦ ?_⟩
  fin_cases k <;> simp [siegelVector, single_apply] <;> grind

/-- **The Levi coordinate is the action on `x₁₂, x₁₃, x₂₃`**: an element `p` of the Siegel
parabolic maps `∧²⟨e₁, e₂, e₃⟩` to itself in the Jordan model, by the matrix `siegelCoord p` in
the basis `x₁₂, x₁₃, x₂₃`. -/
theorem jordanRep_siegelVector (p : siegelParabolic R) (l : Fin 3) :
    jordanRep p.val (siegelVector R l) =
      ∑ k, (siegelCoord R p : Matrix (Fin 3) (Fin 3) R) k l • siegelVector R k := by
  have hp := (mem_siegelParabolic_iff.mp p.property).2
  have hne (a b : Fin 3) : (a.castAdd 3 : Fin 6) ≠ b.addNat 3 :=
    Fin.natAdd_eq_addNat 3 b ▸ Fin.castAdd_ne_natAdd a b
  ext a b
  rw [jordanRep_apply, Matrix.smul_apply, siegelVector, mul_single_sub_single_mul_transpose_apply,
    Matrix.sum_apply]
  refine Fin.addCases (m := 3) (n := 3) (fun a ↦ ?_) (fun a ↦ ?_) a <;>
    refine Fin.addCases (m := 3) (n := 3) (fun b ↦ ?_) (fun b ↦ ?_) b
  · fin_cases a <;> fin_cases b <;>
      simp [siegelVector, Fin.sum_univ_three, pairMinor_eq, single_apply] <;> ring
  all_goals simp [siegelVector, hp, hne, -Nat.reduceAdd]

/-! ### The Levi subgroup -/

/-- The entries of `h e hᵀ` for a block diagonal `h`, between the two Lagrangians. -/
private theorem mul_JAntidiag_mul_transpose_castAdd_addNat {h : Matrix (Fin 6) (Fin 6) R}
    (hl : ∀ i j : Fin 3, h (i.addNat 3) (j.castAdd 3) = 0)
    (hu : ∀ i j : Fin 3, h (i.castAdd 3) (j.addNat 3) = 0) (a b : Fin 3) :
    (h * JAntidiag 3 R * hᵀ) (a.castAdd 3) (b.addNat 3) =
      ∑ k : Fin 3, h (a.castAdd 3) (k.rev.castAdd 3) * h (b.addNat 3) (k.addNat 3) := by
  simp only [Matrix.mul_apply, transpose_apply]
  rw [Fin.sum_univ_add (a := 3) (b := 3)]
  simp [hl, hu, Fin.sum_univ_add (a := 3) (b := 3), JAntidiag_castAdd_addNat]

/-- A block diagonal matrix `h` is a similitude of `e` with multiplier `r` exactly when its blocks
`A` and `D` satisfy `∑ₖ A_{a, 2 - k} D_{b, k} = r δ_{a, 2 - b}`. -/
private theorem mul_JAntidiag_mul_transpose_eq_smul_iff {h : Matrix (Fin 6) (Fin 6) R}
    (hl : ∀ i j : Fin 3, h (i.addNat 3) (j.castAdd 3) = 0)
    (hu : ∀ i j : Fin 3, h (i.castAdd 3) (j.addNat 3) = 0) (r : R) :
    h * JAntidiag 3 R * hᵀ = r • JAntidiag 3 R ↔
      ∀ a b : Fin 3, ∑ k : Fin 3, h (a.castAdd 3) (k.rev.castAdd 3) * h (b.addNat 3) (k.addNat 3) =
        r * if a = b.rev then 1 else 0 := by
  refine ⟨fun H a b ↦ ?_, fun H ↦ ?_⟩
  · rw [← mul_JAntidiag_mul_transpose_castAdd_addNat hl hu, H, Matrix.smul_apply, smul_eq_mul,
      JAntidiag_castAdd_addNat]
  have halt := transpose_mul_mul_transpose_eq_neg h (JAntidiag_transpose (m := 3) (R := R))
  ext i j
  refine Fin.addCases (m := 3) (n := 3) (fun a ↦ ?_) (fun a ↦ ?_) i <;>
    refine Fin.addCases (m := 3) (n := 3) (fun b ↦ ?_) (fun b ↦ ?_) j
  · simp only [Matrix.mul_apply, transpose_apply]
    rw [Fin.sum_univ_add (a := 3) (b := 3)]
    simp [hu, Fin.sum_univ_add (a := 3) (b := 3)]
  · simp [mul_JAntidiag_mul_transpose_castAdd_addNat hl hu, H, JAntidiag_castAdd_addNat]
  · have := congr_fun (congr_fun halt (b.castAdd 3)) (a.addNat 3)
    rw [transpose_apply, Matrix.neg_apply, mul_JAntidiag_mul_transpose_castAdd_addNat hl hu,
      H] at this
    rw [Fin.natAdd_eq_addNat, this, Matrix.smul_apply, JAntidiag_addNat_castAdd]
    simp [eq_comm (a := b), Fin.rev_eq_iff]
  · simp only [Matrix.mul_apply, transpose_apply]
    rw [Fin.sum_univ_add (a := 3) (b := 3)]
    simp [hl, Fin.sum_univ_add (a := 3) (b := 3)]

/-- The sign matrix `σ = diag(1, -1, 1)` is an involution. -/
private theorem diagonal_sign_inv :
    (diagonal fun i ↦ ((![1, -1, 1] : Fin 3 → Rˣ) i : R))⁻¹ =
      diagonal fun i ↦ ((![1, -1, 1] : Fin 3 → Rˣ) i : R) := by
  refine inv_eq_left_inv ?_
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext i
  fin_cases i <;> simp

/-- A section of the Levi coordinate: `B ↦ (diag(∧²B, σ B σ), det B)` with
`σ = diag(1, -1, 1)`. By Jacobi's identity `∧²(∧²B) = det B • B`, its Levi coordinate is `B`. -/
private def leviSection : GL (Fin 3) R →* GL (Fin 6) R × Rˣ :=
  MonoidHom.prod
    (((finSumFinEquiv (m := 3) (n := 3)).reindexGL R).toMonoidHom.comp
      (fromBlocksGL.comp ((Units.map (exteriorSquareFinThree R)).prod
        (MulAut.conj (GeneralLinearGroup.diagonal ![1, -1, 1])).toMonoidHom)))
    GeneralLinearGroup.det

private theorem leviSection_snd (B : GL (Fin 3) R) :
    ((leviSection B).2 : R) = (B : Matrix (Fin 3) (Fin 3) R).det :=
  (rfl)

-- `Nat.reduceAdd` would rewrite the index type `Fin (3 + 3)` of `finSumFinEquiv` to `Fin 6`,
-- after which its `castAdd` and `natAdd` simp lemmas no longer match; hence `-Nat.reduceAdd`.
private theorem leviSection_castAdd_castAdd (B : GL (Fin 3) R) (i j : Fin 3) :
    ((leviSection B).1 : Matrix (Fin 6) (Fin 6) R) (i.castAdd 3) (j.castAdd 3) =
      exteriorSquareFinThree R B i j := by
  simp [-Nat.reduceAdd, leviSection]

private theorem leviSection_addNat_castAdd (B : GL (Fin 3) R) (i j : Fin 3) :
    ((leviSection B).1 : Matrix (Fin 6) (Fin 6) R) (i.addNat 3) (j.castAdd 3) = 0 := by
  simp [-Nat.reduceAdd, leviSection, ← Fin.natAdd_eq_addNat]

private theorem leviSection_castAdd_addNat (B : GL (Fin 3) R) (i j : Fin 3) :
    ((leviSection B).1 : Matrix (Fin 6) (Fin 6) R) (i.castAdd 3) (j.addNat 3) = 0 := by
  simp [-Nat.reduceAdd, leviSection, ← Fin.natAdd_eq_addNat]

private theorem leviSection_addNat_addNat (B : GL (Fin 3) R) (i j : Fin 3) :
    ((leviSection B).1 : Matrix (Fin 6) (Fin 6) R) (i.addNat 3) (j.addNat 3) =
      ((![1, -1, 1] : Fin 3 → Rˣ) i : R) * (B : Matrix (Fin 3) (Fin 3) R) i j *
        ((![1, -1, 1] : Fin 3 → Rˣ) j : R) := by
  simp only [leviSection, MonoidHom.prod_apply, MonoidHom.comp_apply,
    MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulAut.conj_apply, Equiv.coe_reindexGL,
    coe_fromBlocksGL, Units.coe_map, Units.val_mul, GeneralLinearGroup.coe_diagonal_apply,
    coe_units_inv, submatrix_apply, ← Fin.natAdd_eq_addNat]
  simp only [finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₂₂, diagonal_sign_inv, mul_diagonal,
    diagonal_mul]

private theorem leviSection_mem (B : GL (Fin 3) R) : leviSection B ∈ siegelLevi R := by
  have hl := leviSection_addNat_castAdd B
  have hu := leviSection_castAdd_addNat B
  refine mem_siegelLevi_iff.mpr ⟨?_, hl, hu⟩
  rw [mem_pointsSubgroup_JAntidiag_three_iff, mul_JAntidiag_mul_transpose_eq_smul_iff hl hu]
  intro a b
  simp only [leviSection_castAdd_castAdd, leviSection_addNat_addNat,
    exteriorSquareFinThree_apply, leviSection_snd]
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_three, pairMinor_eq, det_fin_three] <;> ring

variable (R) in
/-- **The Levi coordinate** `M₃ → GL₃`: the restriction of `TauCeti.PGSp6.siegelCoord` to the
Siegel Levi subgroup. It is surjective (`TauCeti.PGSp6.siegelLeviCoord_surjective`) with kernel
the central pairs `(z, z²)` (`TauCeti.PGSp6.ker_siegelLeviCoord`), so it identifies the image
`M₃ / {(z, z²)}` of `M₃` in `PGSp₆` with `GL₃`. -/
def siegelLeviCoord : siegelLevi R →* GL (Fin 3) R :=
  (siegelCoord R).comp (Subgroup.inclusion siegelLevi_le_siegelParabolic)

@[simp]
theorem coe_siegelLeviCoord (p : siegelLevi R) :
    (siegelLeviCoord R p : Matrix (Fin 3) (Fin 3) R) = ((p.val.2⁻¹ : Rˣ) : R) •
      exteriorSquareFinThree R
        ((p.val.1 : Matrix (Fin 6) (Fin 6) R).submatrix (Fin.castAdd 3) (Fin.castAdd 3)) :=
  (rfl)

private theorem siegelLeviCoord_leviSection (B : GL (Fin 3) R) :
    siegelLeviCoord R ⟨leviSection B, leviSection_mem B⟩ = B := by
  have hA : ((leviSection B).1 : Matrix (Fin 6) (Fin 6) R).submatrix (Fin.castAdd 3)
      (Fin.castAdd 3) = exteriorSquareFinThree R B := by
    ext i j
    rw [submatrix_apply, leviSection_castAdd_castAdd]
  ext : 1
  rw [coe_siegelLeviCoord, hA, exteriorSquareFinThree_exteriorSquareFinThree, smul_smul,
    ← leviSection_snd, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

/-- **The Levi coordinate is surjective**: every element of `GL₃` is the action on
`x₁₂, x₁₃, x₂₃` of an element of the Siegel Levi subgroup. -/
theorem siegelLeviCoord_surjective : Function.Surjective (siegelLeviCoord R) :=
  fun B ↦ ⟨⟨leviSection B, leviSection_mem B⟩, siegelLeviCoord_leviSection B⟩

/-- A block diagonal similitude whose upper-left block is a scalar `c` and whose multiplier is
`c²` is the central pair `(c, c²)`: the similitude condition forces the lower-right block to be
`c` as well. -/
private theorem eq_scalar_of_mem_siegelLevi {p : GL (Fin 6) R × Rˣ} (hp : p ∈ siegelLevi R)
    {c : Rˣ} (hc : c ^ 2 = p.2)
    (hA : (p.1 : Matrix (Fin 6) (Fin 6) R).submatrix (Fin.castAdd 3) (Fin.castAdd 3) =
      (c : R) • 1) :
    p = (GeneralLinearGroup.scalar (Fin 6) c, c ^ 2) := by
  obtain ⟨hsim, hl, hu⟩ := mem_siegelLevi_iff.mp hp
  set h : Matrix (Fin 6) (Fin 6) R := (p.1 : Matrix (Fin 6) (Fin 6) R)
  -- `Fin.castAdd_inj` and `Fin.addNat_inj`, stated for indices in `Fin 6` rather than `Fin (3 + 3)`
  have hcast (a b : Fin 3) : (a.castAdd 3 : Fin 6) = b.castAdd 3 ↔ a = b := Fin.castAdd_inj
  have hadd (a b : Fin 3) : (a.addNat 3 : Fin 6) = b.addNat 3 ↔ a = b := Fin.addNat_inj 3
  have hne (a b : Fin 3) : (a.castAdd 3 : Fin 6) ≠ b.addNat 3 :=
    Fin.natAdd_eq_addNat 3 b ▸ Fin.castAdd_ne_natAdd a b
  have hA' (i j : Fin 3) : h (i.castAdd 3) (j.castAdd 3) = if i = j then (c : R) else 0 := by
    have := congr_fun (congr_fun hA i) j
    rw [submatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_ite, smul_eq_mul, mul_one,
      smul_zero] at this
    exact this
  have H := (mul_JAntidiag_mul_transpose_eq_smul_iff hl hu (p.2 : R)).mp
    (mem_pointsSubgroup_JAntidiag_three_iff.mp hsim)
  have hD (i j : Fin 3) : h (i.addNat 3) (j.addNat 3) = if i = j then (c : R) else 0 := by
    have hij := H j.rev i
    rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hA', Fin.rev_inj, hk.symm])
      (by simp)] at hij
    simp only [hA', Fin.rev_inj, ↓reduceIte] at hij
    refine c.isUnit.mul_left_cancel (hij.trans ?_)
    rw [← hc, Units.val_pow_eq_pow_val]
    by_cases hij : i = j
    · simp [hij, sq]
    · simp [hij, Ne.symm hij]
  refine Prod.ext (Units.ext ?_) hc.symm
  ext i j
  refine Fin.addCases (m := 3) (n := 3) (fun a ↦ ?_) (fun a ↦ ?_) i <;>
    refine Fin.addCases (m := 3) (n := 3) (fun b ↦ ?_) (fun b ↦ ?_) j <;>
    simp [h, hA', hD, hl, hu, hne, (hne _ _).symm, diagonal_apply, hcast, hadd]

/-- **The kernel of the Levi coordinate**: an element of the Siegel Levi subgroup acts trivially
on `x₁₂, x₁₃, x₂₃` exactly when it is a central pair `(z, z²)`. -/
theorem siegelLeviCoord_eq_one_iff {p : siegelLevi R} :
    siegelLeviCoord R p = 1 ↔ ∃ z : Rˣ, p.val = (GeneralLinearGroup.scalar (Fin 6) z, z ^ 2) := by
  set A := (p.val.1 : Matrix (Fin 6) (Fin 6) R).submatrix (Fin.castAdd 3) (Fin.castAdd 3)
  refine ⟨fun h1 ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
  · -- the exterior square of the upper-left block `A` is `r • 1`, so `A` is a scalar `c`, `c² = r`
    have hW : exteriorSquareFinThree R A = (p.val.2 : R) • 1 := by
      have := congrArg (fun M : GL (Fin 3) R ↦ (p.val.2 : R) • (M : Matrix (Fin 3) (Fin 3) R)) h1
      simpa [coe_siegelLeviCoord, smul_smul, A] using this
    obtain ⟨c, hc, hAc⟩ :=
      exists_eq_smul_one_of_exteriorSquareFinThree_eq_smul_one p.val.2.isUnit hW
    have hcu : IsUnit c := (isUnit_pow_iff two_ne_zero).mp (hc ▸ p.val.2.isUnit)
    exact ⟨hcu.unit, eq_scalar_of_mem_siegelLevi p.property (Units.ext (by simp [hc])) hAc⟩
  · have hs : ((GeneralLinearGroup.scalar (Fin 6) z : GL (Fin 6) R) :
        Matrix (Fin 6) (Fin 6) R).submatrix (Fin.castAdd 3) (Fin.castAdd 3) = (z : R) • 1 := by
      ext i j
      have hcast : (i.castAdd 3 : Fin 6) = j.castAdd 3 ↔ i = j := Fin.castAdd_inj
      simp [diagonal_apply, Matrix.one_apply, hcast]
    ext : 1
    rw [coe_siegelLeviCoord, hz, hs, exteriorSquareFinThree_smul, map_one, smul_smul, Units.val_one,
      ← Units.val_pow_eq_pow_val, Units.inv_mul, one_smul]

/-- **The kernel of the Levi coordinate** is the group of central pairs `(z, z²)`. Hence the Levi
coordinate identifies `M₃ / {(z, z²)}`, the image of the Siegel Levi subgroup in `PGSp₆`, with
`GL₃` (`TauCeti.PGSp6.siegelLeviEquiv`). -/
theorem ker_siegelLeviCoord :
    (siegelLeviCoord R).ker =
      ((GeneralLinearGroup.scalar (Fin 6)).prod (powMonoidHom 2)).range.subgroupOf
        (siegelLevi R) := by
  ext p
  rw [MonoidHom.mem_ker, siegelLeviCoord_eq_one_iff, Subgroup.mem_subgroupOf,
    MonoidHom.mem_range]
  exact exists_congr fun z ↦ eq_comm

variable (R) in
/-- **The Siegel Levi subgroup modulo the central pairs is `GL₃`**: the Levi coordinate identifies
`M₃ / {(z, z²)}`, the image of the Siegel Levi subgroup in `PGSp₆`, with `GL₃`
(`TauCeti.PGSp6.ker_siegelLeviCoord`). -/
noncomputable def siegelLeviEquiv : siegelLevi R ⧸ (siegelLeviCoord R).ker ≃* GL (Fin 3) R :=
  QuotientGroup.quotientKerEquivOfSurjective _ siegelLeviCoord_surjective

@[simp]
theorem siegelLeviEquiv_mk (p : siegelLevi R) :
    siegelLeviEquiv R (p : siegelLevi R ⧸ (siegelLeviCoord R).ker) = siegelLeviCoord R p :=
  (rfl)

/-- **The Levi coordinate on the diagonal torus**: a diagonal similitude `(diag(x₁, …, x₆), r)`
acts on `x₁₂, x₁₃, x₂₃` by `r⁻¹x₁x₂`, `r⁻¹x₁x₃` and `r⁻¹x₂x₃`. -/
theorem siegelCoord_diagonal {x : Fin 6 → Rˣ} {r : Rˣ}
    (hp : (GeneralLinearGroup.diagonal x, r) ∈ siegelParabolic R) :
    siegelCoord R ⟨_, hp⟩ =
      GeneralLinearGroup.diagonal ![r⁻¹ * x 0 * x 1, r⁻¹ * x 0 * x 2, r⁻¹ * x 1 * x 2] := by
  ext k l : 2
  fin_cases k <;> fin_cases l <;> simp [pairMinor_eq, mul_assoc]

end TauCeti.PGSp6
