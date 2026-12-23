/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Compactification.OnePoint.MultipleTransitivity
import TauCeti.LinearAlgebra.Projectivization.Basic
import TauCeti.LinearAlgebra.Projectivization.Independence

/-!
# Triple transitivity on projective spaces

Let `K` be a field. Write the points of the projective line `ℙ K (Fin 2 → K)` in column
coordinates: `x = [1 : x]` for `x : K`, `0 = [1 : 0]` and `∞ = [0 : 1]`, with `GL(2, K)` acting by
left multiplication on columns. Transporting the sharp triple transitivity of Möbius
transformations on `OnePoint K` along Mathlib's identification `OnePoint.equivProjectivization`,
this file shows that `GL(2, K)` carries any three pairwise distinct points of the projective line
to `0`, `∞`, `1`, that it acts `3`-transitively, and that the stabilizer of an ordered triple of
pairwise distinct points is the centre of `GL(2, K)`.

In dimension at least three the picture changes: a linear map carries three points of a line to
three points of a line, and a projective space of dimension at least two has three distinct
collinear points as well as three non-collinear ones. So no group acting linearly on a module of
rank at least three, such as its general or special linear group, is `3`-transitive on its
projective space. Collinearity of three points is read here as linear dependence of their
representatives, which such a group preserves (`Projectivization.independent_smul_iff`).

## Main results

* `Projectivization.exists_smul_eq_zero_infty_one`: three pairwise distinct points are carried to
  `0`, `∞`, `1`, and `Projectivization.exists_smul_eq_zero_infty_one_of_injective`: the same for
  three entries of an injective family.
* `Projectivization.instIsMultiplyPretransitiveGLThree`: `GL(2, K)` acts `3`-transitively on the
  projective line.
* `Projectivization.stabilizer_eq_center`: the stabilizer of an ordered triple of pairwise
  distinct points is the centre of `GL(2, K)`.
* `Projectivization.not_isMultiplyPretransitive_three`: if `V` has rank at least three, no group
  acting linearly on `V` is `3`-transitive on `ℙ K V`.
-/

public section

open Function
open scoped LinearAlgebra.Projectivization OnePoint

namespace Projectivization

variable {K : Type*} [Field K]

/-- **`GL(2, K)` carries three pairwise distinct points to `0`, `∞`, `1`.** -/
theorem exists_smul_eq_zero_infty_one {a b c : ℙ K (Fin 2 → K)} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    ∃ g : GL (Fin 2) K, g • a = mk K ![1, 0] (by simp) ∧ g • b = mk K ![0, 1] (by simp) ∧
      g • c = mk K ![1, 1] (by simp) := by
  classical
  set e := OnePoint.equivProjectivization K
  -- Carry `0`, `1`, `∞` of `OnePoint K` to the points corresponding to `b`, `c`, `a`.
  obtain ⟨h, h0, h1, hinf⟩ := OnePoint.exists_smul_zero_one_infty_eq
    (e.symm.injective.ne hbc) (e.symm.injective.ne hab.symm) (e.symm.injective.ne hac.symm)
  have key (p : ℙ K (Fin 2 → K)) (z : OnePoint K) (hz : h • z = e.symm p) : h⁻¹ • p = e z := by
    rw [← e.apply_symm_apply (h⁻¹ • p), OnePoint.equivProjectivization_symm_smul, ← hz,
      inv_smul_smul]
  exact ⟨h⁻¹, by simpa [e] using key a ∞ hinf, by simpa [e] using key b _ h0,
    by simpa [e] using key c _ h1⟩

/-- **`GL(2, K)` carries three entries of an injective family to `0`, `∞`, `1`.** For an injective
family `s` and pairwise distinct indices `i`, `j`, `k`, some invertible matrix carries `s i`, `s j`,
`s k` to `0`, `∞`, `1`. The distinctness of numeral indices is discharged by `decide`. -/
theorem exists_smul_eq_zero_infty_one_of_injective {ι : Type*} {s : ι → ℙ K (Fin 2 → K)}
    (hs : Injective s) (i j k : ι) (hij : i ≠ j := by decide) (hik : i ≠ k := by decide)
    (hjk : j ≠ k := by decide) :
    ∃ g : GL (Fin 2) K, g • s i = mk K ![1, 0] (by simp) ∧ g • s j = mk K ![0, 1] (by simp) ∧
      g • s k = mk K ![1, 1] (by simp) :=
  exists_smul_eq_zero_infty_one (hs.ne hij) (hs.ne hik) (hs.ne hjk)

/-- **`GL(2, K)` acts `3`-transitively on the projective line**: any ordered triple of pairwise
distinct points is carried to any other by an invertible matrix. -/
instance instIsMultiplyPretransitiveGLThree :
    MulAction.IsMultiplyPretransitive (GL (Fin 2) K) (ℙ K (Fin 2 → K)) 3 where
  exists_smul_eq a b := by
    -- Both triples are carried to `(0, ∞, 1)`.
    obtain ⟨g, ha⟩ := exists_smul_eq_zero_infty_one_of_injective a.injective 0 1 2
    obtain ⟨h, hb⟩ := exists_smul_eq_zero_infty_one_of_injective b.injective 0 1 2
    refine ⟨h⁻¹ * g, Embedding.ext fun i ↦ ?_⟩
    rw [smul_apply, mul_smul, inv_smul_eq_iff]
    fin_cases i
    · exact ha.1.trans hb.1.symm
    · exact ha.2.1.trans hb.2.1.symm
    · exact ha.2.2.trans hb.2.2.symm

/-- **The stabilizer of three distinct points is the centre**: an invertible matrix fixes an
ordered triple of pairwise distinct points of the projective line exactly when it is scalar. -/
theorem stabilizer_eq_center (p : Fin 3 ↪ ℙ K (Fin 2 → K)) :
    MulAction.stabilizer (GL (Fin 2) K) p = Subgroup.center (GL (Fin 2) K) := by
  classical
  set e := OnePoint.equivProjectivization K
  ext g
  rw [MulAction.mem_stabilizer_iff]
  refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · obtain ⟨h, h0, h1, h2⟩ := exists_smul_eq_zero_infty_one_of_injective p.injective 0 1 2
    -- The conjugate `h * g * h⁻¹` fixes `0`, `∞`, `1`, so it is central, and hence equal to `g`.
    have hfix (z : OnePoint K) (i : Fin 3) (hz : h • p i = e z) : (h * g * h⁻¹) • z = z := by
      apply e.injective
      rw [OnePoint.equivProjectivization_smul, ← hz, mul_smul, mul_smul, inv_smul_smul,
        ← smul_apply, hg]
    have hc := TauCeti.mem_center_of_smul_zero_one_infty_eq_self (hfix _ 1 (by simpa [e] using h1))
      (hfix _ 2 (by simpa [e] using h2)) (hfix _ 0 (by simpa [e] using h0))
    have hconj : h * g * h⁻¹ = g := by
      have := Subgroup.mem_center_iff.mp hc h⁻¹
      apply mul_right_cancel (b := h⁻¹)
      rw [← this]
      group
    rwa [hconj] at hc
  · rw [Matrix.GeneralLinearGroup.center_eq_range_scalar, MonoidHom.mem_range] at hg
    obtain ⟨u, rfl⟩ := hg
    refine Embedding.ext fun i ↦ ?_
    rw [smul_apply, ← e.apply_symm_apply (p i), ← OnePoint.equivProjectivization_smul,
      TauCeti.scalar_smul_onePoint_eq_self]

section Rank

variable (G K V : Type*) [DivisionRing K] [AddCommGroup V] [Module K V] [Group G]
  [DistribMulAction G V] [SMulCommClass G K V]

/-- **Linear groups are not `3`-transitive in rank at least three.** If `V` has rank at least
three, no group acting linearly on `V` is `3`-transitive on `ℙ K V`. -/
theorem not_isMultiplyPretransitive_three (h : 3 ≤ Module.rank K V) :
    ¬ MulAction.IsMultiplyPretransitive G (ℙ K V) 3 := by
  -- For linearly independent `u`, `v`, `w`, the triple `[u], [v], [u + v]` of distinct points
  -- is dependent, while `[u], [v], [w]` is independent, and a linear action preserves dependence.
  intro hG
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_rank (n := 3) (by exact_mod_cast h)
  have h01 : LinearIndependent K ![f 0, f 1] := by
    convert hf.comp ![0, 1] (by decide) using 1
    ext i
    fin_cases i <;> rfl
  have h02 := LinearIndependent.pair_add_right_iff.2 h01
  have h12 := LinearIndependent.pair_symm_iff.1 (LinearIndependent.pair_add_left_iff.2 h01)
  have hne {u v : V} (huv : LinearIndependent K ![u, v]) :
      mk K u (huv.ne_zero 0) ≠ mk K v (huv.ne_zero 1) :=
    (independent_pair_iff_ne _ _).1 ((independent_mk_iff_LinearIndependent _ _).2 huv)
  -- The points of `f 0`, `f 1`, `f 2` are independent, while those of `f 0`, `f 1`, `f 0 + f 1`
  -- are pairwise distinct but dependent.
  have hx : Independent fun i ↦ mk K (f i) (hf.ne_zero i) := (independent_mk_iff _).2 hf
  have h2 : f 0 + f 1 ≠ 0 := by simpa using h02.ne_zero 1
  set w : Fin 3 → V := ![f 0, f 1, f 0 + f 1]
  have hw (i : Fin 3) : w i ≠ 0 := by fin_cases i <;> simp [w, hf.ne_zero, h2]
  have hy : ¬ Independent fun i ↦ mk K (w i) (hw i) := by
    rw [independent_mk_iff, Fintype.linearIndependent_iff]
    push Not
    refine ⟨![1, 1, -1], ?_, 0, by simp⟩
    simp only [Fin.sum_univ_three, w, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_smul, neg_smul]
    abel
  have hyinj : Injective fun i ↦ mk K (w i) (hw i) := by
    -- The three points `[f 0]`, `[f 1]`, `[f 0 + f 1]` are pairwise distinct.
    have hy3 : (fun i ↦ mk K (w i) (hw i)) =
        ![mk K (f 0) (h01.ne_zero 0), mk K (f 1) (h01.ne_zero 1), mk K (f 0 + f 1) h2] := by
      ext i
      fin_cases i <;> rfl
    rw [hy3]
    refine Fin.cons_injective_iff.2 ⟨?_, Matrix.injective_pair_iff_ne.2 (hne h12)⟩
    rw [Matrix.range_cons_cons_empty, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hne h01, hne h02⟩
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G (⟨_, hyinj⟩ : Fin 3 ↪ ℙ K V) ⟨_, hx.injective⟩
  apply hy
  rw [← independent_smul_iff g]
  have hg' := congrArg DFunLike.coe hg
  simp only [FunLike.coe_smul, Function.Embedding.coeFn_mk] at hg'
  rw [hg']
  exact hx

end Rank

end Projectivization
