/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.Topology.Compactification.OnePoint.MultipleTransitivity
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Center.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjectiveLine
import TauCeti.LinearAlgebra.Projectivization.Action
import TauCeti.LinearAlgebra.Projectivization.Basic
import TauCeti.LinearAlgebra.Projectivization.Collinear
import TauCeti.LinearAlgebra.Projectivization.Independence

/-!
# Double and triple transitivity on projective spaces

Let `K` be a field. Write the points of the projective line `ℙ K (Fin 2 → K)` in column
coordinates: `x = [1 : x]` for `x : K`, `0 = [1 : 0]` and `∞ = [0 : 1]`, with `GL(2, K)` acting by
left multiplication on columns. Transporting the sharp triple transitivity of Möbius
transformations on `OnePoint K` along Mathlib's identification `OnePoint.equivProjectivization`,
this file shows that `GL(2, K)` carries any three pairwise distinct points of the projective line
to `0`, `∞`, `1`, that it acts `3`-transitively, and that the stabilizer of an ordered triple of
pairwise distinct points is the centre of `GL(2, K)`.

For words of at most two points, `GL ι K` acts transitively in every dimension. On the projective
line the stabilizer of `(0)` is the group of upper triangular matrices, that of `(∞, 0)` is the
diagonal torus, so it is `Kˣ × Kˣ`, and the centre stabilizing three points is `Kˣ`.

In dimension at least three the picture changes: a linear map carries three points of a line to
three points of a line, and a projective space of dimension at least two has three distinct
collinear points as well as three non-collinear ones. So no group acting linearly on a module of
rank at least three, such as its general or special linear group, is `3`-transitive on its
projective space. Collinearity of three points is read here as linear dependence of their
representatives, which such a group preserves (`Projectivization.independent_smul_iff`).

## Main definitions

* `TauCeti.Projectivization.zeroEmbedding`, `TauCeti.Projectivization.inftyZeroEmbedding`,
  `TauCeti.Projectivization.inftyZeroOneEmbedding`: the words `(0)`, `(∞, 0)` and `(∞, 0, 1)` of
  points of the projective line.
* `TauCeti.Projectivization.stabilizerInftyZeroEquiv`,
  `TauCeti.Projectivization.stabilizerThreeEquiv`: the stabilizer of `(∞, 0)` is `Kˣ × Kˣ`, and
  that of three pairwise distinct points is `Kˣ`.

## Main results

* `Projectivization.instIsMultiplyPretransitiveGLOne`,
  `Projectivization.instIsMultiplyPretransitiveGLTwo`: `GL ι K` acts `1`- and `2`-transitively on
  the projective space of `ι → K`.
* `Projectivization.instIsPretransitiveGL`: `GL ι K` acts transitively on the projective space
  of `ι → K`.
* `TauCeti.Projectivization.stabilizer_zeroEmbedding`: the stabilizer of `(0)` is the Borel
  subgroup of upper triangular matrices.
* `TauCeti.Projectivization.stabilizer_inftyZeroEmbedding`: the stabilizer of `(∞, 0)` is the
  diagonal torus, and `TauCeti.Projectivization.torusHom_smul_inftyZeroEmbedding`: diagonal matrices
  fix `(∞, 0)`.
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

open Function Projectivization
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

/-- **`GL ι K` acts `2`-transitively on projective space**: any ordered pair of distinct points is
carried to any other by an invertible matrix. -/
instance instIsMultiplyPretransitiveGLTwo {ι : Type*} [Fintype ι] [DecidableEq ι] :
    MulAction.IsMultiplyPretransitive (GL ι K) (ℙ K (ι → K)) 2 :=
  MulAction.IsPretransitive.of_smul_eq (M := Matrix.SpecialLinearGroup ι K)
    Matrix.SpecialLinearGroup.toGL fun {_ _} ↦ Embedding.ext fun _ ↦ by
      rw [smul_apply, smul_apply, Matrix.SpecialLinearGroup.toGL_smul_projectivization]

/-- `GL ι K` acts transitively on projective space, stated for words with one letter. -/
instance instIsMultiplyPretransitiveGLOne {ι : Type*} [Fintype ι] [DecidableEq ι] :
    MulAction.IsMultiplyPretransitive (GL ι K) (ℙ K (ι → K)) 1 :=
  MulAction.is_one_pretransitive_iff.2 MulAction.isPretransitive_of_is_two_pretransitive

/-- **`GL ι K` acts transitively on projective space**: any point is carried to any other by an
invertible matrix. -/
instance instIsPretransitiveGL {ι : Type*} [Fintype ι] [DecidableEq ι] :
    MulAction.IsPretransitive (GL ι K) (ℙ K (ι → K)) :=
  MulAction.isPretransitive_of_is_two_pretransitive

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
  -- The points of `f 0`, `f 1`, `f 2` are independent, while those of `f 0`, `f 1`, `f 0 + f 1`
  -- are pairwise distinct but dependent.
  have hx : Independent fun i ↦ mk K (f i) (hf.ne_zero i) := (independent_mk_iff _).2 hf
  have h2 : f 0 + f 1 ≠ 0 := (LinearIndependent.pair_add_right_iff.2 h01).ne_zero 1
  set w : Fin 3 → V := ![f 0, f 1, f 0 + f 1]
  have hw (i : Fin 3) : w i ≠ 0 := by fin_cases i <;> simp [w, hf.ne_zero, h2]
  have hy : ¬ Independent fun i ↦ mk K (w i) (hw i) := by
    rw [independent_mk_iff, linearIndependent_iff_not_isCollinear_mk (hf.ne_zero 0)
      (hf.ne_zero 1) h2, not_not]
    exact isCollinear_mk_of_smul_add_smul_eq _ _ _ 1 1 (by rw [one_smul, one_smul])
  have hyinj : Injective fun i ↦ mk K (w i) (hw i) := by
    -- The three points `[f 0]`, `[f 1]`, `[f 0 + f 1]` are pairwise distinct.
    have hy3 : (fun i ↦ mk K (w i) (hw i)) =
        ![mk K (f 0) (h01.ne_zero 0), mk K (f 1) (h01.ne_zero 1), mk K (f 0 + f 1) h2] := by
      ext i
      fin_cases i <;> rfl
    rw [hy3]
    exact injective_mk_pair_add h01
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G (⟨_, hyinj⟩ : Fin 3 ↪ ℙ K V) ⟨_, hx.injective⟩
  apply hy
  rw [← independent_smul_iff g]
  have hg' := congrArg DFunLike.coe hg
  simp only [FunLike.coe_smul, Function.Embedding.coeFn_mk] at hg'
  rw [hg']
  exact hx

end Rank

end Projectivization

namespace TauCeti.Projectivization

variable {K : Type*} [Field K]

variable (K) in
/-- The word `(0)` with the single letter `0 = [1 : 0]` of the projective line in column
coordinates. -/
def zeroEmbedding : Fin 1 ↪ ℙ K (Fin 2 → K) :=
  Equiv.embeddingUnique.symm (mk K ![1, 0] (by simp))

/-- The only entry of the word `(0)` is `0 = [1 : 0]`. -/
@[simp]
theorem zeroEmbedding_apply (i : Fin 1) : zeroEmbedding K i = mk K ![1, 0] (by simp) :=
  (rfl)

variable (K) in
/-- The ordered pair `(∞, 0)` of points of the projective line in column coordinates, where
`∞ = [0 : 1]` and `0 = [1 : 0]`. -/
def inftyZeroEmbedding : Fin 2 ↪ ℙ K (Fin 2 → K) :=
  Embedding.embFinTwo (mk_zero_one_ne_mk_one (0 : K))

/-- The first entry of the pair `(∞, 0)` is `∞ = [0 : 1]`. -/
@[simp]
theorem inftyZeroEmbedding_zero : inftyZeroEmbedding K 0 = mk K ![0, 1] (by simp) :=
  Embedding.embFinTwo_apply_zero _

/-- The second entry of the pair `(∞, 0)` is `0 = [1 : 0]`. -/
@[simp]
theorem inftyZeroEmbedding_one : inftyZeroEmbedding K 1 = mk K ![1, 0] (by simp) :=
  Embedding.embFinTwo_apply_one _

variable (K) in
/-- The ordered triple `(∞, 0, 1)` of points of the projective line in column coordinates, where
`∞ = [0 : 1]`, `0 = [1 : 0]` and `1 = [1 : 1]`. -/
def inftyZeroOneEmbedding : Fin 3 ↪ ℙ K (Fin 2 → K) where
  toFun := ![mk K ![0, 1] (by simp), mk K ![1, 0] (by simp), mk K ![1, 1] (by simp)]
  inj' i j h := by
    fin_cases i <;> fin_cases j <;> simp_all [mk_eq_mk_iff_det_eq_zero, Matrix.det_fin_two]

/-- The entries of the triple `(∞, 0, 1)`. -/
@[simp]
theorem coe_inftyZeroOneEmbedding :
    ⇑(inftyZeroOneEmbedding K) =
      ![mk K ![0, 1] (by simp), mk K ![1, 0] (by simp), mk K ![1, 1] (by simp)] :=
  (rfl)

variable (K) in
/-- **The stabilizer of the word `(0)` is the Borel subgroup** of upper triangular matrices. -/
theorem stabilizer_zeroEmbedding :
    MulAction.stabilizer (GL (Fin 2) K) (zeroEmbedding K) = GL2Borel K := by
  rw [← GL2Borel.stabilizer_mk_infty]
  ext g
  simp [MulAction.mem_stabilizer_iff, Embedding.ext_iff]

variable (K) in
/-- The split torus fixes the word `(0)`. -/
theorem range_torusToGL_le_stabilizer_zeroEmbedding :
    (GL2Borel.torusToGL K).range ≤ MulAction.stabilizer (GL (Fin 2) K) (zeroEmbedding K) := by
  rw [stabilizer_zeroEmbedding]
  exact GL2Borel.range_torusToGL_le

variable (K) in
/-- **The stabilizer of the pair `(∞, 0)` is the diagonal torus**: an invertible matrix fixes both
coordinate points of the projective line exactly when it is diagonal. -/
theorem stabilizer_inftyZeroEmbedding :
    MulAction.stabilizer (GL (Fin 2) K) (inftyZeroEmbedding K) =
      diagonalTorus K 2 := by
  ext g
  rw [MulAction.mem_stabilizer_iff, mem_diagonalTorus_iff, Embedding.ext_iff,
    Fin.forall_fin_two, smul_apply, smul_apply, inftyZeroEmbedding_zero, inftyZeroEmbedding_one,
    smul_mk, smul_mk, mk_eq_mk_iff_det_eq_zero, mk_eq_mk_iff_det_eq_zero]
  simp [Matrix.det_fin_two, Matrix.IsDiag, Pairwise, Fin.forall_fin_two]

/-- A matrix is diagonal if and only if it fixes the two coordinate points `∞` and `0`. -/
theorem mem_diagonalTorus_iff_forall_smul_inftyZeroEmbedding_eq {g : GL (Fin 2) K} :
    g ∈ diagonalTorus K 2 ↔ ∀ c, g • inftyZeroEmbedding K c = inftyZeroEmbedding K c := by
  rw [← stabilizer_inftyZeroEmbedding, MulAction.mem_stabilizer_iff, Embedding.ext_iff]
  simp only [smul_apply]

variable (K) in
/-- The stabilizer of the pair `(∞, 0)` in `GL(2, K)` is `Kˣ × Kˣ`, the pair `(a, d)` corresponding
to the diagonal matrix with entries `a` and `d`
(`TauCeti.Projectivization.coe_stabilizerInftyZeroEquiv_symm_apply`). -/
noncomputable def stabilizerInftyZeroEquiv :
    MulAction.stabilizer (GL (Fin 2) K) (inftyZeroEmbedding K) ≃* Kˣ × Kˣ :=
  (MulEquiv.subgroupCongr (stabilizer_inftyZeroEmbedding K)).trans <|
    (diagonalTorusEquiv K 2).symm.trans
      { finTwoArrowEquiv Kˣ with map_mul' := fun _ _ ↦ rfl }

/-- The pair `(a, d)` of units corresponds to the diagonal matrix with entries `a` and `d`. -/
@[simp]
theorem coe_stabilizerInftyZeroEquiv_symm_apply (t : Kˣ × Kˣ) :
    ((stabilizerInftyZeroEquiv K).symm t : GL (Fin 2) K) =
      Matrix.GeneralLinearGroup.diagonal ![t.1, t.2] :=
  coe_diagonalTorusEquiv_apply _

/-- The identification of `Kˣ × Kˣ` with the stabilizer of `(∞, 0)` is the split torus
`TauCeti.GL2Borel.torusHom` of the Borel subgroup. -/
theorem coe_stabilizerInftyZeroEquiv_symm_apply_eq_torusHom (t : Kˣ × Kˣ) :
    ((stabilizerInftyZeroEquiv K).symm t : GL (Fin 2) K) = (GL2Borel.torusHom t : GL2Borel K) :=
  (coe_stabilizerInftyZeroEquiv_symm_apply t).trans (GL2Borel.coe_torusHom_eq_diagonal t).symm

/-- Diagonal matrices fix the pair `(∞, 0)`. -/
theorem torusHom_smul_inftyZeroEmbedding (t : Kˣ × Kˣ) :
    ((GL2Borel.torusHom t : GL2Borel K) : GL (Fin 2) K) • inftyZeroEmbedding K =
      inftyZeroEmbedding K := by
  rw [← coe_stabilizerInftyZeroEquiv_symm_apply_eq_torusHom]
  exact MulAction.mem_stabilizer_iff.1 (SetLike.coe_mem _)

/-- The first unit attached to a matrix stabilizing `(∞, 0)` is its upper-left entry. -/
@[simp]
theorem coe_stabilizerInftyZeroEquiv_apply_fst
    (g : MulAction.stabilizer (GL (Fin 2) K) (inftyZeroEmbedding K)) :
    ((stabilizerInftyZeroEquiv K g).1 : K) = (g : GL (Fin 2) K) 0 0 := by
  conv_rhs => rw [← (stabilizerInftyZeroEquiv K).symm_apply_apply g]
  simp [-MulEquiv.symm_apply_apply]

/-- The second unit attached to a matrix stabilizing `(∞, 0)` is its lower-right entry. -/
@[simp]
theorem coe_stabilizerInftyZeroEquiv_apply_snd
    (g : MulAction.stabilizer (GL (Fin 2) K) (inftyZeroEmbedding K)) :
    ((stabilizerInftyZeroEquiv K g).2 : K) = (g : GL (Fin 2) K) 1 1 := by
  conv_rhs => rw [← (stabilizerInftyZeroEquiv K).symm_apply_apply g]
  simp [-MulEquiv.symm_apply_apply]

/-- The stabilizer in `GL(2, K)` of an ordered triple of pairwise distinct points is `Kˣ`, a unit
corresponding to its scalar matrix
(`TauCeti.Projectivization.coe_stabilizerThreeEquiv_symm_apply`). -/
noncomputable def stabilizerThreeEquiv (p : Fin 3 ↪ ℙ K (Fin 2 → K)) :
    MulAction.stabilizer (GL (Fin 2) K) p ≃* Kˣ :=
  (MulEquiv.subgroupCongr (stabilizer_eq_center p)).trans
    (Matrix.GeneralLinearGroup.scalarEquivCenter (Fin 2) K).symm

/-- A unit corresponds to its scalar matrix in the stabilizer of a triple of distinct points. -/
@[simp]
theorem coe_stabilizerThreeEquiv_symm_apply (p : Fin 3 ↪ ℙ K (Fin 2 → K)) (u : Kˣ) :
    ((stabilizerThreeEquiv p).symm u : GL (Fin 2) K) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) u :=
  Matrix.GeneralLinearGroup.coe_scalarEquivCenter_apply u

/-- The unit attached to a matrix stabilizing three distinct points is its upper-left entry. -/
@[simp]
theorem coe_stabilizerThreeEquiv_apply (p : Fin 3 ↪ ℙ K (Fin 2 → K))
    (g : MulAction.stabilizer (GL (Fin 2) K) p) :
    (stabilizerThreeEquiv p g : K) = (g : GL (Fin 2) K) 0 0 := by
  conv_rhs => rw [← (stabilizerThreeEquiv p).symm_apply_apply g]
  simp [-MulEquiv.symm_apply_apply]

end TauCeti.Projectivization
