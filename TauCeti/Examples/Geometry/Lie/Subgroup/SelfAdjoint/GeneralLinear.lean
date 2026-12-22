/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.MinimalParabolic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary

/-!
# The minimal parabolic subgroup of `GL(n, ℝ)` is the upper triangular group

Let `G = GL(m, ℝ)` for a finite index type `m`, and let `𝔞` be the space of diagonal matrices.

* `𝔞` is a maximal abelian subspace of the symmetric matrices
  (`TauCeti.Examples.MinimalParabolic.isMaximalAbelianSymmetric_diagonal`), while in `GL(2, ℝ)`
  the line through `diag(1, -1)` is not: it misses the identity matrix.
* `diag(d)` is regular exactly when the `d i` are distinct
  (`TauCeti.Examples.MinimalParabolic.isRegularElement_diagonal_iff`).
* `M` is the group of diagonal matrices with entries `±1`
  (`TauCeti.Examples.MinimalParabolic.mem_orthogonalCentralizer_iff`).
* When `m` is linearly ordered and `d` is strictly decreasing, `P = M * exp 𝔞 * N` is the group of
  upper triangular matrices (`TauCeti.Examples.MinimalParabolic.minimalParabolic_eq`).
* Maximality of `𝔞` is needed for `P` to contain the centre: for `𝔞 = 0` and `H₀ = 0`, `H₀` is
  regular and `P` is the orthogonal group
  (`TauCeti.Examples.MinimalParabolic.minimalParabolic_bot`).
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup

open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.Examples.MinimalParabolic

variable {m : Type*} [Fintype m] [DecidableEq m]

variable (m) in
/-- The space of diagonal matrices. -/
abbrev diagonalMatrices : Submodule ℝ (Matrix m m ℝ) :=
  (diagonalLinearMap m ℝ ℝ).range

omit [Fintype m] in
theorem mem_diagonalMatrices {X : Matrix m m ℝ} :
    X ∈ diagonalMatrices m ↔ ∃ d, diagonal d = X :=
  Iff.rfl

private theorem mem_linearLieAlgebra_top (X : Matrix m m ℝ) :
    X ∈ (⊤ : Subgroup (GL m ℝ)).linearLieAlgebra :=
  Subgroup.mem_linearLieAlgebra_iff.2 fun _ ↦ Subgroup.mem_top _

/-- A matrix commuting with `diag(d)`, for distinct `d i`, is diagonal. -/
private theorem mem_of_commute {d : m → ℝ} (hd : Function.Injective d) {Z : Matrix m m ℝ}
    (hZ : Commute Z (diagonal d)) : Z ∈ diagonalMatrices m := by
  refine ⟨Z.diag, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, commute_diagonal_iff.1 hZ.symm i j (hd.ne hij)]

private theorem commute_diagonalMatrices {X Y : Matrix m m ℝ} (hX : X ∈ diagonalMatrices m)
    (hY : Y ∈ diagonalMatrices m) : Commute X Y := by
  obtain ⟨d, rfl⟩ := hX
  obtain ⟨e, rfl⟩ := hY
  exact commute_diagonal d e

private theorem exists_injective (m : Type*) [Finite m] : ∃ d : m → ℝ, Function.Injective d :=
  have := Fintype.ofFinite m
  ⟨fun i ↦ (Fintype.equivFin m i : ℕ),
    Nat.cast_injective.comp (Fin.val_injective.comp (Fintype.equivFin m).injective)⟩

/-- **The diagonal matrices are a maximal abelian subspace** of the symmetric matrices, the
symmetric part of the Lie algebra of `GL(m, ℝ)`. -/
theorem isMaximalAbelianSymmetric_diagonal :
    (⊤ : Subgroup (GL m ℝ)).IsMaximalAbelianSymmetric (diagonalMatrices m) where
  isSymm := by
    rintro _ ⟨d, rfl⟩
    exact isSymm_diagonal d
  mem_linearLieAlgebra H _ := mem_linearLieAlgebra_top H
  commute _ hH _ hH' := commute_diagonalMatrices hH hH'
  mem_of_forall_commute Z _ _ hZ := by
    obtain ⟨d, hd⟩ := exists_injective m
    exact mem_of_commute hd (hZ _ ⟨d, rfl⟩)

/-- **`diag(d)` is regular for `GL(m, ℝ)` exactly when the `d i` are distinct.** For `d i = d j`
with `i ≠ j`, the matrix unit `E i j` commutes with `diag(d)` but not with all diagonal
matrices. -/
theorem isRegularElement_diagonal_iff {d : m → ℝ} :
    (⊤ : Subgroup (GL m ℝ)).IsRegularElement (diagonalMatrices m) (diagonal d) ↔
      Function.Injective d := by
  constructor
  · intro h i j hij
    by_contra hne
    have hc : Commute (single i j (1 : ℝ)) (diagonal d) :=
      (commute_diagonal_iff.2 fun k l hkl ↦ by
        rw [single_apply, ite_eq_right]
        rintro ⟨rfl, rfl⟩
        exact hkl hij).symm
    obtain ⟨e, he⟩ := exists_injective m
    have := h.commute_of_commute _ (mem_linearLieAlgebra_top _) hc (diagonal e) ⟨e, rfl⟩
    have h1 := commute_diagonal_iff.1 this.symm i j (he.ne hne)
    simp at h1
  · exact fun hd ↦ ⟨⟨d, rfl⟩, fun Z _ hZ H hH ↦ commute_diagonalMatrices (mem_of_commute hd hZ) hH⟩

/-- **`M` is the group of diagonal sign matrices** for `GL(m, ℝ)` and diagonal `𝔞`. -/
theorem mem_orthogonalCentralizer_iff {k : GL m ℝ} :
    k ∈ (⊤ : Subgroup (GL m ℝ)).orthogonalCentralizer (diagonalMatrices m) ↔
      ∃ ε : m → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ (k : Matrix m m ℝ) = diagonal ε := by
  rw [Subgroup.mem_orthogonalCentralizer]
  constructor
  · rintro ⟨-, hk, hc⟩
    obtain ⟨d, hd⟩ := exists_injective m
    obtain ⟨ε, hε⟩ := mem_of_commute hd (hc _ ⟨d, rfl⟩)
    refine ⟨ε, fun i ↦ ?_, hε.symm⟩
    rw [mem_unitarySubgroup_GL_iff, ← hε] at hk
    have h1 := congrFun (congrFun hk i) i
    simpa [mul_self_eq_one_iff] using h1
  · rintro ⟨ε, hε, hk⟩
    refine ⟨Subgroup.mem_top _, ?_, fun H hH ↦ hk ▸ commute_diagonalMatrices ⟨ε, rfl⟩ hH⟩
    rw [mem_unitarySubgroup_GL_iff, hk, diagonal_transpose, diagonal_mul_diagonal,
      ← diagonal_one]
    congr 1
    funext i
    rcases hε i with h | h <;> simp [h]

/-- An invertible diagonal matrix is a sign matrix times the exponential of a diagonal one. -/
private theorem exists_eq_mul_expUnit {l : GL m ℝ} (hl : (l : Matrix m m ℝ) ∈ diagonalMatrices m) :
    ∃ k ∈ (⊤ : Subgroup (GL m ℝ)).orthogonalCentralizer (diagonalMatrices m),
      ∃ H ∈ diagonalMatrices m, k * expUnit H = l := by
  obtain ⟨a, ha⟩ := hl
  have ha0 (i : m) : a i ≠ 0 := by
    have h1 := (isUnit_iff_isUnit_det _).1 l.isUnit
    rw [← ha, diagonalLinearMap_apply, det_diagonal, isUnit_iff_ne_zero] at h1
    exact Finset.prod_ne_zero_iff.1 h1 i (Finset.mem_univ i)
  let k : GL m ℝ := l * (expUnit (diagonal fun i ↦ Real.log |a i|))⁻¹
  have hk : (k : Matrix m m ℝ) = diagonal fun i ↦ a i * |a i|⁻¹ := by
    rw [Units.val_mul, ← expUnit_neg, expUnit_coe, ← ha, diagonal_neg, exp_diagonal,
      diagonalLinearMap_apply, diagonal_mul_diagonal]
    congr 1
    funext i
    rw [Pi.coe_exp, ← Real.exp_eq_exp_ℝ, Real.exp_neg,
      Real.exp_log (abs_pos.2 (ha0 i))]
  refine ⟨k, mem_orthogonalCentralizer_iff.2 ⟨_, fun i ↦ ?_, hk⟩, _, ⟨_, rfl⟩,
    inv_mul_cancel_right _ _⟩
  rcases (ha0 i).lt_or_gt with h | h
  · right
    rw [abs_of_neg h, inv_neg, mul_neg, mul_inv_cancel₀ h.ne]
  · left
    rw [abs_of_pos h, mul_inv_cancel₀ h.ne']

/-- **The minimal parabolic subgroup of `GL(m, ℝ)` for a strictly decreasing `diag(d)` is the upper
triangular group.** -/
theorem minimalParabolic_eq {m : Type*} [Fintype m] [LinearOrder m] {d : m → ℝ}
    (hd : StrictAnti d) :
    (⊤ : Subgroup (GL m ℝ)).minimalParabolic (diagonalMatrices m) (diagonal d) =
      upperTriangularGroup m ℝ := by
  have hH₀ : diagonal d ∈ diagonalMatrices m := ⟨d, rfl⟩
  have hQ {g : GL m ℝ} : g ∈ (⊤ : Subgroup (GL m ℝ)).dynamicParabolic (diagonal d) ↔
      g ∈ upperTriangularGroup m ℝ := by
    rw [Subgroup.mem_dynamicParabolic_diagonal_iff, UpperTriangularGroup.mem_iff]
    simp only [Subgroup.mem_top, true_and, hd.lt_iff_gt]
    exact Iff.rfl
  refine le_antisymm (fun g hg ↦ hQ.1
    (isMaximalAbelianSymmetric_diagonal.minimalParabolic_le_dynamicParabolic hH₀ hg)) fun g hg ↦ ?_
  -- The Levi factor of `g` commutes with `diag(d)`, so it is diagonal.
  obtain ⟨⟨l, u⟩, ⟨hl, hu, rfl⟩, -⟩ := Subgroup.existsUnique_dynamicLevi_mul_dynamicUnipotent
    isClosed_univ (isSymm_diagonal d) (fun t g _ ↦ ⟨expUnit ((-t) • diagonal d) * g *
      expUnit (t • diagonal d), Subgroup.mem_top _, by simp only [Units.val_mul, expUnit_coe]⟩)
    (hQ.2 hg)
  obtain ⟨k, hk, H, hH, rfl⟩ := exists_eq_mul_expUnit
    (mem_of_commute hd.injective (Subgroup.mem_dynamicLevi.1 hl).2)
  exact (isMaximalAbelianSymmetric_diagonal.mem_minimalParabolic hH₀).2
    ⟨k, hk, H, hH, u, hu, rfl⟩

/-- In `GL(2, ℝ)`, the line through `diag(1, -1)` consists of commuting symmetric matrices but is
not a maximal abelian subspace: it does not contain the identity matrix, which is symmetric and
commutes with it. -/
theorem not_isMaximalAbelianSymmetric_span :
    ¬ (⊤ : Subgroup (GL (Fin 2) ℝ)).IsMaximalAbelianSymmetric
      (Submodule.span ℝ {!![1, 0; 0, -1]}) := by
  intro h
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
    (h.mem_of_forall_commute 1 (mem_linearLieAlgebra_top _) isSymm_one
      fun H _ ↦ Commute.one_left H)
  have h0 := congrFun (congrFun hc 0) 0
  have h1 := congrFun (congrFun hc 1) 1
  simp at h0 h1
  linarith

/-- For `𝔞 = 0`, `0` is a regular element. -/
theorem isRegularElement_bot (G : Subgroup (GL m ℝ)) : G.IsRegularElement ⊥ 0 :=
  ⟨zero_mem _, fun Z _ _ H hH ↦ by rw [(Submodule.mem_bot ℝ).1 hH]; exact Commute.zero_right Z⟩

/-- For `𝔞 = 0`, the group `P` is the orthogonal part of `G`. For `G = GL(m, ℝ)` this misses the
central `2 • 1`, so maximality of `𝔞` is needed for `P` to contain the centre. -/
theorem minimalParabolic_bot (G : Subgroup (GL m ℝ)) :
    G.minimalParabolic ⊥ 0 = G ⊓ unitarySubgroup (GL m ℝ) := by
  have hN : G.dynamicUnipotent 0 = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).2 fun u hu ↦ ?_
    have h1 : u ∈ G.dynamicLevi 0 ⊓ G.dynamicUnipotent 0 :=
      Subgroup.mem_inf.2 ⟨Subgroup.mem_dynamicLevi.2
        ⟨Subgroup.dynamicUnipotent_le G 0 hu, Commute.zero_right _⟩, hu⟩
    rwa [Subgroup.dynamicLevi_inf_dynamicUnipotent, Subgroup.mem_bot] at h1
  rw [Subgroup.minimalParabolic_def, hN, sup_bot_eq]
  simp

end TauCeti.Examples.MinimalParabolic
