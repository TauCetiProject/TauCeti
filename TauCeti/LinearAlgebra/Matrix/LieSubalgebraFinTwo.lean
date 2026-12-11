/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import TauCeti.LinearAlgebra.Matrix.Spanning

/-!
# Lie subalgebras of `𝔤𝔩₂` meeting a complex structure

Let `k ⊆ K` be fields in which `-1` is not a square, such as `ℚ ⊆ ℝ`, and let `J ∈ M₂(K)` be a
complex structure, `J * J = -1`. This file shows that a `k`-subspace `L` of `M₂(k)` which is closed
under commutators and contains the identity and the shadows `J.map π` of `J` under all `k`-linear
forms `π : K → k` is all of `M₂(k)`, unless some non-scalar matrix of `L` commutes with `J`.

This is the Lie-algebra computation behind the Mumford–Tate group of an elliptic curve without
complex multiplication: there `L` is the Lie algebra of the Mumford–Tate group, `J` is the matrix of
multiplication by `i` in a rational basis of `H₁`, and the matrices commuting with `J` are the
complex multiplications.

## Main declarations

* `Matrix.mem_span_range_map_map_algebraMap`: a matrix over `K` is a `K`-linear combination of its
  shadows under the `k`-linear forms `K → k`.
* `TauCeti.eq_top_of_not_commute_of_mul_self_eq_neg_one`: a subspace of `M₂(K)` closed under
  commutators which contains `1`, `J` and a matrix not commuting with `J` is everything.
* `TauCeti.eq_top_of_forall_map_mem_of_mul_self_eq_neg_one`: the statement over `k` above.

## The argument

The shadows of a matrix `X` over `K` determine it: `X` is a `K`-linear combination of the matrices
`(X.map π).map (algebraMap k K)` (`Matrix.mem_span_range_map_map_algebraMap`), because the entries
of `X` lie in a finite-dimensional `k`-subspace of `K` whose coordinate forms extend to `K`. So the
`K`-span `V` of `L` is a Lie subalgebra of `M₂(K)` containing `1` and `J`.

If a matrix `X` of `L` does not commute with `J`, then `Y = X + J X J`, which is `-1/2` times the
double commutator of `X` with `J`, is nonzero and anticommutes with `J`, and `J Y` is the commutator
of `J` and `X`. The four matrices `1, J, Y, J Y` lie in `V` and are linearly independent:
conjugation by `J` negates the first two and fixes the last two, and `a • 1 + b • J` is invertible
unless `a = b = 0`, since `(a • 1 - b • J) * (a • 1 + b • J) = (a ^ 2 + b ^ 2) • 1`. So
`V = M₂(K)`, and then `L = M₂(k)`. If instead every matrix of `L` commutes with `J`, they are all
scalar, so `J` is a scalar `c` with `c ^ 2 = -1`, which is impossible.
-/

public section

open Submodule

namespace Matrix

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- **A matrix is a combination of its shadows.** A matrix `X` over a field extension `K` of `k`
is a `K`-linear combination of the matrices `(X.map π).map (algebraMap k K)`, for `k`-linear forms
`π : K → k`. -/
theorem mem_span_range_map_map_algebraMap {m n : Type*} [Finite m] [Finite n]
    (X : Matrix m n K) :
    X ∈ span K (Set.range fun π : K →ₗ[k] k ↦ (X.map π).map (algebraMap k K)) := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  -- the entries of `X` lie in a finite-dimensional `k`-subspace `U` of `K`
  let U := span k (Set.range fun ij : m × n ↦ X ij.1 ij.2)
  have : FiniteDimensional k U := FiniteDimensional.span_of_finite k (Set.finite_range _)
  let b := Module.finBasis k U
  choose π hπ using fun i ↦ LinearMap.exists_extend (b.coord i)
  have hX : X = ∑ i, (b i : K) • (X.map (π i)).map (algebraMap k K) := by
    ext p q
    have hmem : X p q ∈ U := subset_span ⟨(p, q), rfl⟩
    have hsum : ∑ i, b.repr ⟨X p q, hmem⟩ i • (b i : K) = X p q := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using
        congrArg Subtype.val (b.sum_repr ⟨X p q, hmem⟩)
    refine hsum.symm.trans ?_
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hπi : π i (X p q) = b.repr ⟨X p q, hmem⟩ i := by
      rw [← Module.Basis.coord_apply, ← hπ i]
      rfl
    rw [Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply, hπi, Algebra.smul_def,
      smul_eq_mul, mul_comm]
  have hmem : ∑ i, (b i : K) • (X.map (π i)).map (algebraMap k K) ∈
      span K (Set.range fun π : K →ₗ[k] k ↦ (X.map π).map (algebraMap k K)) :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (subset_span (Set.mem_range_self (π i)))
  rwa [← hX] at hmem

end Matrix

namespace TauCeti

open Matrix

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {n : Type*} [Fintype n] [DecidableEq n]
  {J Y : Matrix n n K}

/-- Over a field in which `-1` is not a square, if `J * J = -1` then `a • 1 + b • J` is
invertible unless `a = b = 0`: it kills no nonzero matrix. -/
private theorem eq_zero_and_eq_zero_of_smul_one_add_smul_mul_eq_zero
    (hK : ¬IsSquare (-1 : K)) (hJ : J * J = -1) (hY : Y ≠ 0) {a b : K}
    (h : (a • 1 + b • J) * Y = 0) : a = 0 ∧ b = 0 := by
  have hsq : (a • (1 : Matrix n n K) - b • J) * (a • 1 + b • J) = (a * a + b * b) • 1 := by
    simp only [sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, hJ, smul_smul, smul_neg]
    module
  have h' := congrArg ((a • (1 : Matrix n n K) - b • J) * ·) h
  rw [← Matrix.mul_assoc, hsq, Matrix.mul_zero, Matrix.smul_mul, Matrix.one_mul] at h'
  have hab : a * a + b * b = 0 := (smul_eq_zero.mp h').resolve_right hY
  by_cases hb : b = 0
  · subst hb
    exact ⟨mul_self_eq_zero.mp (by simpa using hab), rfl⟩
  · exact absurd ⟨a / b, by field_simp; linear_combination -hab⟩ hK

/-- Over a field in which `-1` is not a square, if `J * J = -1` and the nonzero matrix `Y`
anticommutes with `J`, the matrices `1, J, Y, J * Y` are linearly independent. -/
private theorem linearIndependent_one_mul_self_eq_neg_one [Nonempty n] (hK : ¬IsSquare (-1 : K))
    (hJ : J * J = -1) (hYJ : Y * J = -(J * Y)) (hY : Y ≠ 0) :
    LinearIndependent K ![1, J, Y, J * Y] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hg
  -- conjugation by `J` negates `1` and `J` and fixes `Y` and `J * Y`
  have hconj : J * (g 0 • 1 + g 1 • J + g 2 • Y + g 3 • (J * Y)) * J =
      -(g 0 • 1 + g 1 • J) + (g 2 • Y + g 3 • (J * Y)) := by
    have hJYJ : J * Y * J = Y := by
      rw [Matrix.mul_assoc, hYJ, Matrix.mul_neg, ← Matrix.mul_assoc, hJ, neg_mul, Matrix.one_mul,
        neg_neg]
    have hJJYJ : J * (J * Y) * J = J * Y := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hYJ, Matrix.mul_neg, ← Matrix.mul_assoc, hJ,
        neg_mul, Matrix.one_mul, neg_neg]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hJ, hJYJ, hJJYJ, Matrix.neg_mul, Matrix.one_mul, smul_neg]
    module
  rw [hg, Matrix.mul_zero, Matrix.zero_mul] at hconj
  have hsum : (2 : K) • (g 0 • 1 + g 1 • J) = 0 := by
    have hdiff : (2 : K) • (g 0 • 1 + g 1 • J) = (g 0 • 1 + g 1 • J + g 2 • Y + g 3 • (J * Y)) -
        (-(g 0 • 1 + g 1 • J) + (g 2 • Y + g 3 • (J * Y))) := by
      module
    rw [hdiff, hg, ← hconj, sub_zero]
  have h2 : (2 : K) ≠ 0 := fun h2 ↦ hK ⟨1, by linear_combination -h2⟩
  have hA : (g 0 • 1 + g 1 • J) * 1 = 0 := by
    rw [Matrix.mul_one]
    exact (smul_eq_zero.mp hsum).resolve_left h2
  have hB : (g 2 • 1 + g 3 • J) * Y = 0 := by
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
    have hA' : g 0 • (1 : Matrix n n K) + g 1 • J = 0 := by rwa [Matrix.mul_one] at hA
    rw [← hg, hA', zero_add]
  obtain ⟨h0, h1⟩ := eq_zero_and_eq_zero_of_smul_one_add_smul_mul_eq_zero hK hJ one_ne_zero hA
  obtain ⟨h2, h3⟩ := eq_zero_and_eq_zero_of_smul_one_add_smul_mul_eq_zero hK hJ hY hB
  intro i
  fin_cases i <;> assumption

/-- **A Lie subalgebra of `𝔤𝔩₂(K)` through a complex structure and a matrix not commuting with
it is everything.** Let `-1` not be a square in the field `K`, and let `V` be a subspace of
`M₂(K)` closed under commutators which contains `1`, a complex structure `J` (`J * J = -1`) and a
matrix `X` not commuting with `J`. Then `V = M₂(K)`: it contains the four linearly independent
matrices `1, J, Y, J * Y`, for `Y = X + J X J`. -/
theorem eq_top_of_not_commute_of_mul_self_eq_neg_one (hK : ¬IsSquare (-1 : K))
    {V : Submodule K (Matrix (Fin 2) (Fin 2) K)} (hV : ∀ X ∈ V, ∀ Z ∈ V, X * Z - Z * X ∈ V)
    (h1 : 1 ∈ V) {J X : Matrix (Fin 2) (Fin 2) K} (hJ : J * J = -1) (hJV : J ∈ V) (hXV : X ∈ V)
    (hXJ : ¬Commute X J) : V = ⊤ := by
  -- `Y = X + J X J` is nonzero, anticommutes with `J`, and `J Y` is the commutator of `J` and `X`
  obtain ⟨Y, hYdef⟩ : ∃ Y, Y = X + J * X * J := ⟨_, rfl⟩
  have hJY : J * Y = J * X - X * J := by
    rw [hYdef, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hJ, neg_mul, neg_mul,
      Matrix.one_mul]
    abel
  have hYJ : Y * J = -(J * Y) := by
    rw [hJY, hYdef, Matrix.add_mul, Matrix.mul_assoc (J * X) J J, hJ, Matrix.mul_neg,
      Matrix.mul_one]
    abel
  have hY0 : Y ≠ 0 := fun h0 ↦ hXJ (sub_eq_zero.mp (by rw [← hJY, h0, Matrix.mul_zero])).symm
  have hJYV : J * Y ∈ V := hJY ▸ hV J hJV X hXV
  -- `Y` is `-1/2` times the commutator of `J` and `J Y`
  have hYV : Y ∈ V := by
    have h2 : (-2 : K) ≠ 0 := fun h2 ↦ hK ⟨1, by linear_combination h2⟩
    have hdouble : J * (J * Y) - J * Y * J = (-2 : K) • Y := by
      rw [Matrix.mul_assoc J Y J, hYJ, Matrix.mul_neg, sub_neg_eq_add, ← Matrix.mul_assoc, hJ,
        neg_mul, Matrix.one_mul]
      module
    have := V.smul_mem (-2 : K)⁻¹ (hV J hJV _ hJYV)
    rwa [hdouble, smul_smul, inv_mul_cancel₀ h2, one_smul] at this
  refine eq_top_iff.mpr ?_
  rw [← (linearIndependent_one_mul_self_eq_neg_one hK hJ hYJ hY0).span_eq_top_of_card_eq_finrank
    (by simp [Module.finrank_matrix])]
  refine span_le.mpr ?_
  simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union,
    Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
  exact ⟨h1, hJV, hYV, hJYV⟩

omit [DecidableEq n] in
/-- The `K`-span of a `k`-subspace of `Mₙ(k)` closed under commutators is closed under
commutators. -/
private theorem mul_sub_mul_mem_span_range_map {L : Submodule k (Matrix n n k)}
    (hL : ∀ A ∈ L, ∀ B ∈ L, A * B - B * A ∈ L) {X Z : Matrix n n K}
    (hX : X ∈ span K (Set.range fun A : L ↦ (A : Matrix n n k).map (algebraMap k K)))
    (hZ : Z ∈ span K (Set.range fun A : L ↦ (A : Matrix n n k).map (algebraMap k K))) :
    X * Z - Z * X ∈ span K (Set.range fun A : L ↦ (A : Matrix n n k).map (algebraMap k K)) := by
  classical
  induction hX using span_induction with
  | mem X hX =>
    obtain ⟨⟨A, hA⟩, rfl⟩ := hX
    induction hZ using span_induction with
    | mem Z hZ =>
      obtain ⟨⟨B, hB⟩, rfl⟩ := hZ
      dsimp only
      rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, ← map_mul,
        ← map_sub, RingHom.mapMatrix_apply]
      exact subset_span ⟨⟨_, hL A hA B hB⟩, rfl⟩
    | zero => simp
    | add Z Z' _ _ hZ hZ' =>
      convert add_mem hZ hZ' using 1
      noncomm_ring
    | smul c Z _ hZ =>
      convert smul_mem _ c hZ using 1
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
  | zero => simp
  | add X X' _ _ hX hX' =>
    convert add_mem hX hX' using 1
    noncomm_ring
  | smul c X _ hX =>
    convert smul_mem _ c hX using 1
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

/-- **A Lie subalgebra of `𝔤𝔩₂(k)` meeting a complex structure.** Let `k ⊆ K` be fields with `-1`
not a square in `K`, and let `J ∈ M₂(K)` satisfy `J * J = -1`. Let `L` be a `k`-subspace of
`M₂(k)`, closed under commutators, which contains `1` and the shadow `J.map π` of `J` for every
`k`-linear form `π : K → k`. If every matrix of `L` commuting with `J` is scalar, then `L` is all of
`M₂(k)`. -/
theorem eq_top_of_forall_map_mem_of_mul_self_eq_neg_one (hK : ¬IsSquare (-1 : K))
    {L : Submodule k (Matrix (Fin 2) (Fin 2) k)} (hL : ∀ A ∈ L, ∀ B ∈ L, A * B - B * A ∈ L)
    (h1 : 1 ∈ L) {J : Matrix (Fin 2) (Fin 2) K} (hJ : J * J = -1)
    (hJL : ∀ π : K →ₗ[k] k, J.map π ∈ L)
    (hscalar : ∀ A ∈ L, Commute (A.map (algebraMap k K)) J → A ∈ Set.range (scalar (Fin 2))) :
    L = ⊤ := by
  -- the `K`-span `V` of `L` contains `1` and `J`
  let V := span K (Set.range fun A : L ↦ (A : Matrix (Fin 2) (Fin 2) k).map (algebraMap k K))
  have hfV {A : Matrix (Fin 2) (Fin 2) k} (hA : A ∈ L) : A.map (algebraMap k K) ∈ V :=
    subset_span ⟨⟨A, hA⟩, rfl⟩
  have hJV : J ∈ V :=
    span_le.mpr (by rintro _ ⟨π, rfl⟩; exact hfV (hJL π)) (mem_span_range_map_map_algebraMap J)
  by_cases hcomm : ∀ A ∈ L, Commute (A.map (algebraMap k K)) J
  · -- every matrix of `L` is scalar, so `J` would be a scalar with square `-1`
    exfalso
    have hV1 : V ≤ K ∙ (1 : Matrix (Fin 2) (Fin 2) K) := by
      refine span_le.mpr ?_
      rintro _ ⟨⟨A, hA⟩, rfl⟩
      obtain ⟨c, rfl⟩ := hscalar A hA (hcomm A hA)
      exact mem_span_singleton.mpr ⟨algebraMap k K c, by
        dsimp only
        rw [scalar_apply, diagonal_map (map_zero _), smul_one_eq_diagonal]⟩
    obtain ⟨c, hc⟩ := mem_span_singleton.mp (hV1 hJV)
    have h00 := congrFun (congrFun hJ 0) 0
    rw [← hc, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul] at h00
    exact hK ⟨c, by simpa using h00.symm⟩
  · push Not at hcomm
    obtain ⟨A, hA, hAJ⟩ := hcomm
    have hVtop : V = ⊤ := eq_top_of_not_commute_of_mul_self_eq_neg_one hK
      (fun X hX Z hZ ↦ mul_sub_mul_mem_span_range_map hL hX hZ)
      (by simpa only [Matrix.map_one _ (map_zero _) (map_one _)] using hfV h1) hJ hJV (hfV hA) hAJ
    have htop : span k (Set.range (Subtype.val : L → Matrix (Fin 2) (Fin 2) k)) = ⊤ :=
      span_range_map_algebraMap_eq_top_iff.mp hVtop
    rwa [Subtype.range_coe, span_eq] at htop

end TauCeti
